// Wars between whole countries. A quarrel that goes on too long can turn into a war: allies join in, armies gather at a city, march across the land and fight for the next place.
// People fall, places change hands, houses are left broken, and it takes both sides weeks to get over it. borders.js decides who quarrels; this file starts, runs and ends the wars.
'use strict';
globalThis.PVWar=function(G){
const {geo:{wx,wd,hyp,idx,we,ea,midX},W,H,S,borders:B}=G,rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0],luck=p=>Math.random()<p;
const {S_HOUSE,S_GRAN,S_WALL,S_TEMPLE,S_MARKET,S_MILL,WA,FA}=G.K,land=B.land,far=(i,j)=>hyp(i%W-j%W,((i/W)|0)-((j/W)|0)),tx=i=>i%W+.5,ty=i=>((i/W)|0)+.5;
const list=()=>Array.isArray(S.wars)?S.wars:(S.wars=[]),names=a=>{const n=a.map(id=>land(id)).filter(Boolean).map(L=>L.name);return n.length<2?n.join(''):n.slice(0,-1).join(', ')+' and '+n[n.length-1]};
const REST=20,ARMY=26,LAST=9,SCAR=26;
const side=(w,id)=>w.s[0].includes(id)?0:w.s[1].includes(id)?1:-1,of=id=>list().find(w=>side(w,id)>=0)||null;
const at=(a,b)=>list().some(w=>{const x=side(w,a),y=side(w,b);return x>=0&&y>=0&&x!==y});
const places=id=>G.towns.filter(t=>t.land===id&&t.founded),folk=id=>G.people.filter(p=>p.town&&p.town.land===id&&p.age>=14).length;
const brave=p=>(p.traits||[]).includes('brave');
const might=p=>{const t=p.town;return(1+(G.has(t,'spears')?.6:0)+(G.has(t,'blasting')?.5:0)+G.ages.arms(t)+(brave(p)?.4:0)+(p.hero?5:0))*clamp(p.health/80,.4,1.1)*(G.gifts.boon(t.land)?1.35:1)};
const tellAll=(msg,icon,i)=>{G.notify(msg,icon,i??-1);G.tl(msg,'war')};
const tieOf=(a,b)=>B.tie(a,b),pairs=(w,f)=>{for(const a of w.s[0])for(const b of w.s[1]){const r=tieOf(a,b);if(r)f(r)}};

// ---------- how a war starts ----------
function can(r){const A=land(r.a),C=land(r.b);return !!A&&!!C&&S.warOn!==false&&!list().length&&r.st==='feud'&&!r.g&&B.shares(r)&&folk(A.id)>=6&&folk(C.id)>=6}
// what each side is called, kept for when a country is gone
function named(w){return w.nm=w.who.map((id,e)=>land(id)?land(id).name:w.nm&&w.nm[e]||'A lost country')}
function start(r,yours){
  if(!can(r))return false;const over=r.over||'land',w={id:S.nextId++,name:'the war over '+over,day:S.day,s:[[r.a],[r.b]],who:[r.a,r.b],will:[100,100],dead:[0,0],took:[],n:0,next:rnd(4,9),idle:0,A:null};
  // friends join the side they are allied with, unless they are friends with both
  const came=[];for(const x of S.ties||[]){if(x.st!=='ally')continue;for(const e of[0,1]){const me=w.who[e],o=x.a===me?x.b:x.b===me?x.a:0;if(!o||side(w,o)>=0||B.isAlly(o,w.who[1-e])||folk(o)<6||!luck(.45+x.mood/200))continue;w.s[e].push(o);came.push(land(o).name+' stands by '+land(me).name)}}
  list().push(w);named(w);const[A,C]=w.who.map(land);pairs(w,q=>{q.st='feud';q.since=S.day;q.mood=Math.min(q.mood,-60);q.shift=0});
  tellAll((yours?'You drove them to it: ':'')+A.name+' and '+C.name+' are at war over '+over+(came.length?'. '+came.join(', and '):''),'spear',r.spot);
  for(const id of[...w.s[0],...w.s[1]])for(const t of places(id))G.log(t,'The country is at war');return true}

// ---------- an army ----------
function slots(s,a,b,n){let dx=wd(tx(b)-tx(a)),dy=ty(b)-ty(a);const d=Math.hypot(dx,dy)||1;dx/=d;dy/=d;return[dx,dy,B.tilesAt(s,dx,dy,'raid',5.6)]}
function call(p,o){G.endTask(p);p.inHouse=false;p.scared=0;p.trip=G.asTrip({k:'war',from:p.town.id,re:(o.n||0)*.1,...o})}
// the way to a place, and open ground just outside it
function road(home,t){
  const w=G.way(home.c,t.c,G.has(home,'boats'));if(!w||w.length>260)return -1;const off=3.6+t.stage*1.3;
  for(let n=w.length-1,best=-1;n>=0;n--){const d=far(w[n],t.c);if(d<2)continue;if(G.ter[w[n]]!==WA&&!G.struct[w[n]]&&G.pass(w[n])){best=w[n];if(d>=off)return best}if(d>off+8)return best}
  return -1}
function raise(w){ // one side gathers its people and picks the next place to march on
  const pow=w.s.map(ids=>ids.reduce((a,id)=>a+folk(id),0)*1),e=w.force?side(w,w.force):luck(clamp(pow[0]/(pow[0]+pow[1])+(w.last===0?-.18:w.last===1?.18:0),.15,.85))?0:1;
  const mine=w.s[e].filter(id=>folk(id)>=6).sort((a,b)=>(b===w.force?1e4:0)-(a===w.force?1e4:0)||folk(b)*rnd(.5,1.5)-folk(a)*rnd(.5,1.5));w.force=0;
  for(const id of mine){const homes=places(id).filter(t=>t.pop>=6);if(!homes.length)continue;const goals=[];
    for(const o of w.s[1-e])for(const t of places(o)){const h=homes.map(q=>[far(q.c,t.c)-q.stage*7,q]).sort((a,b)=>a[0]-b[0])[0];const L=land(o);goals.push([h[0]+t.stage*7+(L&&L.cap===t.id&&places(o).length>1?22:0)+rnd(0,14),t,h[1]])}
    goals.sort((a,b)=>a[0]-b[0]);
    for(const[,t,h]of goals.slice(0,3)){const s=road(h,t);if(s<0)continue;const L=land(id),P=B.crew(L,h.c,ARMY-6,.42,true);for(const o of w.s[e])if(o!==id&&land(o))P.push(...B.crew(land(o),h.c,6,.25,true));
      if(P.length<4)continue;const[dx,dy,T]=slots(s,h.c,t.c);if(!T[0].length||!T[1].length)continue;
      const near=[];for(let r=2;r<7&&near.length<P.length;r++)for(let y=-r;y<=r;y++)for(let x=-r;x<=r;x++){if(Math.max(Math.abs(x),Math.abs(y))!==r)continue;const X=h.c%W+x,Y=((h.c/W)|0)+y;if(Y<0||Y>=H)continue;const i=idx(X,Y);if(G.pass(i)&&G.ter[i]!==WA&&!G.struct[i]&&G.ter[i]!==FA)near.push(i)}
      if(!near.length)near.push(h.c);
      w.A={id:S.nextId++,e,L:id,h:h.id,t:t.id,s,dx,dy,st:'muster',c:0,n:[P.length,0],lost:[0,0],q:0};P.forEach((p,n)=>call(p,{to:t.id,g:w.A.id,x:near[n%near.length],s:0,n}));
      G.notify(L.name+' is gathering an army at '+h.name,'spear',h.c);return true}}
  return false}
const men=A=>G.people.filter(p=>p.trip&&p.trip.k==='war'&&p.trip.g===A.id);
function setOut(w,A){ // the army leaves, and the other side runs to meet it
  const t=G.townById(A.t),h=G.townById(A.h),L=land(A.L);A.st='march';A.c=0;const T=B.tilesAt(A.s,A.dx,A.dy,'raid',5.6);let n=0;
  for(const p of men(A)){p.trip.st='go';p.trip.x=T[0][n%T[0].length];p.trip.n=n;p.trip.t=0;p.trip.re=n*.1;p.path=null;n++}A.n[0]=n;
  const D=B.crew(land(t.land),A.s,16,.6,true,t);D.push(...B.crew(land(t.land),A.s,10,.25,true).filter(p=>!D.includes(p)));for(const o of w.s[1-A.e])if(o!==t.land&&land(o))D.push(...B.crew(land(o),A.s,5,.2,true).filter(p=>!D.includes(p)));
  D.slice(0,ARMY).forEach((p,k)=>call(p,{to:t.id,g:A.id,x:T[1][k%T[1].length],s:1,n:k,st:'go',re:1+k*.1}));A.n[1]=Math.min(D.length,ARMY);
  const m='An army of '+n+' from '+L.name+' is marching from '+h.name+' on '+t.name;G.notify(m,'spear',h.c);G.tl(m,'war')}
function home(A){for(const p of G.people)if(p.trip&&p.trip.k==='war'&&p.trip.g===A.id){p.trip.st='back';p.trip.t=0;p.trip.miss=0;p.trip.re=Math.random();p.path=null;p.act='';p.ox=rnd(-.22,.22);p.oy=rnd(-.18,.18)}}
function off(w,why){const A=w.A;w.A=null;if(!A)return;home(A);w.next=rnd(14,30);if(why)G.notify(why,'flag',A.s)}

// ---------- hour by hour ----------
let spark=0,hq=0;
function tick(dt){
  if(!S.wars||!S.wars.length)return;
  for(const w of S.wars.slice()){const A=w.A;if(!A){w.next-=dt;if(w.next<=0&&S.time>5&&S.time<15&&S.warOn!==false){if(raise(w))w.idle=0;else{w.next=10;w.idle++}}continue}
    A.c+=dt;if(A.st==='fight')sparks(A);A.q-=dt;if(A.q>0)continue;A.q=.5;
    const t=G.townById(A.t),P=men(A),a=P.filter(p=>!p.trip.s),d=P.filter(p=>p.trip.s);
    if(!t||side(w,t.land)!==1-A.e||!land(A.L)){off(w,'The army turned back');continue}
    if(a.length<2){off(w,A.st==='fight'?'':'The army of '+land(A.L).name+' broke up on the way');continue}
    const here=Q=>Q.filter(p=>p.trip.st==='stay').length;
    if(A.st==='muster'){if(here(a)>=a.length*.8&&A.c>2||A.c>12)setOut(w,A);continue}
    if(A.st==='march'){if(here(a)>=a.length*.75||A.c>44&&here(a)>=3){for(const p of a)if(p.trip.st!=='stay'&&far(p.ti,A.s)>12)p.trip.st='back';A.st='fight';A.c=0;const D=d.filter(p=>p.trip.st==='stay').length,L=land(A.L),O=land(t.land);
        A.n=[here(a),d.length];G.notify('Battle for '+t.name+': '+A.n[0]+' from '+names(w.s[A.e])+' against '+D+' from '+names(w.s[1-A.e]),'spear',A.s)}
      else if(A.c>56)off(w,'The army of '+land(A.L).name+' never found a way to '+t.name);continue}
    fight(w,A,t,a.filter(p=>p.trip.st==='stay'),d.filter(p=>p.trip.st==='stay'))}}
function fight(w,A,t,a,d){ // half an hour of it
  const wall=1.08+(G.count(t,S_WALL)?.2:0)+G.ages.wall(t),pa=a.reduce((s,p)=>s+might(p),0),pd=d.reduce((s,p)=>s+might(p),0)*wall+t.stage*1.5+1;
  const hit=(Q,me,foe,x)=>{const k=clamp(.2*foe/Math.max(1,me),.04,.55)/(LAST*2);for(const p of Q){p.health=Math.max(Math.min(p.health,24),p.health-rnd(0,5));if(!luck(p.hero?k*.4:k))continue;
    if(p.town&&p.town.pop>5){const T=p.town;G.fall(p);A.lost[x]++;w.dead[x?1-A.e:A.e]++;T.hurt=(T.hurt||0)+1}else{p.trip.st='back';p.path=null}}};
  hit(a,pa,pd,0);hit(d,pd,pa,1);
  const ra=A.lost[0]/Math.max(1,A.n[0]),rd=A.lost[1]/Math.max(1,A.n[1]);
  if(a.length<2||ra>.4)settle(w,A,t,false);else if(!d.length&&A.c>1.5||rd>.45)settle(w,A,t,true);
  else if(A.c>=LAST)settle(w,A,t,pa*(1-ra)*rnd(.75,1.25)>pd*(1-rd)*rnd(.75,1.25))}
function settle(w,A,t,win){ // who holds the place when the dust is gone
  const L=land(A.L),O=land(t.land),e=A.e,x=win?1-e:e,T=places(O.id),last=T.length<2,cap=O.cap===t.id;w.n++;w.last=e;w.A=null;home(A);w.next=rnd(18,40);
  w.will[e]-=A.lost[0]/Math.max(12,w.s[e].reduce((s,id)=>s+folk(id),0))*170;w.will[1-e]-=A.lost[1]/Math.max(12,w.s[1-e].reduce((s,id)=>s+folk(id),0))*170;
  const fell=A.lost[0]+A.lost[1],tail=fell?'. '+fell+(fell===1?' person':' people')+' fell':'';let msg;t.scar=S.day+(win?SCAR:12);t.scarBy='the war';
  if(!win){w.will[e]-=13;wreck(t,A.s,2);trample(t,A.s,.35);t.tb=Math.max(t.tb||0,24);msg=t.name+' held out against the army of '+L.name;G.log(t,'Held out against '+L.name)}
  else{wreck(t,A.s,4+t.stage*4);trample(t,A.s,.7);w.will[1-e]-=16+t.stage*7+(cap?14:0);
    const keep=last&&(S.lands||[]).length<3||places(L.id).length>=14;
    if(keep){const h=G.townById(A.h)||places(L.id)[0];for(const k of['food','wood','stone']){const v=Math.floor(t[k]*.45);t[k]-=v;if(h)h[k]+=v}w.will[1-e]=last?0:w.will[1-e];msg='The army of '+L.name+' beat '+t.name+' and emptied its stores'}
    else{const to=T.filter(q=>q!==t).sort((p,q)=>far(p.c,t.c)-far(q.c,t.c))[0];let ran=0;if(to&&t.pop>10){for(const p of G.people)if(p.town===t&&!p.trip&&luck(.22)){p.town=to;p.home=-1;G.endTask(p);ran++}}
      t.food*=.6;t.land=L.id;w.took.push([t.id,t.name,L.id]);G.dirty();t.planNow=true;msg=L.name+' took '+(t.stage===2?'the city of ':'')+t.name+' from '+O.name;G.log(t,'Taken by '+L.name+' in the war');if(ran>2)G.log(to,ran+' people fled here from '+t.name);if(last){msg+='. '+O.name+' is no more';w.s[1-e]=w.s[1-e].filter(id=>id!==O.id)}else if(cap)msg+=', its capital'}}
  for(const q of G.towns)if(q.hurt){if(q.hurt>1){q.scar=Math.max(q.scar||0,S.day+10+Math.min(14,q.hurt*2));q.scarBy='the war'}q.grief=(q.grief||0)+q.hurt*.3;q.hurt=0}
  tellAll(msg+tail,win?'spear':'flag',t.c);
  // everyone else thinks less of the ones who marched in
  for(const r of S.ties||[]){const o=r.a===L.id?r.b:r.b===L.id?r.a:0;if(o&&side(w,o)<0)r.mood=clamp(r.mood-5,-100,100)}
  over(w)}
function wreck(t,s,n){ // houses broken in the fighting. A few are gone for good, the rest wait for repairs
  const c=[];for(let y=-15;y<=15;y++)for(let x=-15;x<=15;x++){const X=t.c%W+x,Y=((t.c/W)|0)+y;if(Y<0||Y>=H)continue;const i=idx(X,Y),k=G.struct[i];if(G.structTown[i]===t.id&&(k===S_HOUSE||k===S_GRAN||k===S_WALL||k===S_TEMPLE||k===S_MARKET||k>=S_MILL)&&!dm.has(i))c.push([far(i,s)*(k===S_WALL?.8:1)+rnd(0,7),i,k])}
  c.sort((a,b)=>a[0]-b[0]);let k=0,gone=0,walls=0;for(const[,i,s2]of c){if(k>=n)break;if(s2===S_WALL){if(walls++>=n)continue}else k++;if(s2===S_HOUSE&&n>3&&gone<1+t.stage&&luck(.25)){G.raze(i,'');gone++;continue}hurt(i)}
  redo()}
function hurt(i,more=0){const D=dmg();D.push([i,S.day+more]);if(more)dm.set(i,S.day+more);while(D.length>600){const[j]=D.shift();G.markTile(j);dm.delete(j)}G.markTile(i)}
function trample(t,s,k){for(let y=-9;y<=9;y++)for(let x=-9;x<=9;x++){const X=s%W+x,Y=((s/W)|0)+y;if(Y<0||Y>=H)continue;const i=idx(X,Y);if(G.ter[i]===FA&&G.structTown[i]===t.id&&luck(k)){G.crop[i]=0;G.cropSt[i]=0;G.markTile(i)}}}
const bit=(...a)=>B.bit(...a);
function sparks(A){const now=performance.now();if(now-spark<85)return;spark=now;const s=A.s,w=()=>rnd(-4,4),j=rnd(-.8,.8),k=w(),x=tx(s)+A.dx*j-A.dy*k,y=ty(s)+A.dy*j+A.dx*k;
  for(let n=0;n<4;n++)bit(x,y,.3+Math.random()*.4,n<2?'#ffe27a':'#c9b48c',{vx:rnd(-1.5,1.5),vy:rnd(-1.5,0),vh:rnd(.3,1.8),vz:rnd(-1.5,1.5),life:.6,max:.6,r:rnd(.05,.16),g:n<2?1:0,soft:n<2?0:1});
  if(luck(.35))bit(tx(s)+rnd(-4,4),ty(s)+rnd(-4,4),.4,'#6d665f',{vx:.2,vy:-.8,vh:1.2,vz:0,life:1.6,max:1.6,r:.24,soft:1,grow:1.4});
  if(luck(.5)){const e=luck(.5)?1:-1,q=w();bit(tx(s)-A.dx*3*e-A.dy*q,ty(s)-A.dy*3*e+A.dx*q,.7,'#e9dcc0',{vx:A.dx*6*e,vy:A.dy*6*e,vz:A.dy*6*e,vh:3.2,life:.9,max:.9,r:.06,g:1})}} // spears thrown across

// ---------- how a war ends ----------
function over(w){ // true when one side has had enough
  if(!list().includes(w))return true;w.s=w.s.map(a=>a.filter(id=>land(id)&&places(id).length));const gone=w.s.map((a,e)=>!a.length||!land(w.who[e])||!places(w.who[e]).length);
  if(gone[0]||gone[1]){peace(w,gone[0]&&gone[1]?-1:gone[0]?1:0);return true}
  if(w.will[0]<=0||w.will[1]<=0){const d=w.will[0]-w.will[1];peace(w,Math.abs(d)<7?-1:d>0?0:1);return true}
  if(w.idle>=5){peace(w,-1,'tired');return true}return false}
function peace(w,won,why){
  off(w);S.wars=list().filter(q=>q!==w);S.lastWar=S.day;const days=S.day-w.day+1,D=w.dead[0]+w.dead[1],[a,b]=w.who;
  // what each side still holds of what it took
  const got=won>=0?w.took.filter(([id,,L])=>{const t=G.townById(id);return t&&t.land===L&&w.s[won].includes(L)}).map(q=>q[1]):[];
  pairs(w,r=>{r.st='calm';r.since=S.day;r.last=S.day;r.mood=rnd(-24,-14);r.over='';r.shift=0;r.g=null});for(const ids of w.s)for(const p of ids)for(const q of ids){const r=p<q&&tieOf(p,q);if(r)r.mood=clamp(r.mood+15,-100,100)}
  for(const id of[...w.s[0],...w.s[1]])for(const t of places(id)){t.scar=Math.max(t.scar||0,S.day+Math.min(SCAR,8+w.n*2));t.scarBy='the war';t.grief=(t.grief||0)+.5}
  const N=named(w),end=why==='you'?'You asked for peace, and '+N[0]+' and '+N[1]+' laid down their spears':won<0?N[0]+' and '+N[1]+' made peace. Neither side won':N[won]+' won '+w.name;
  tellAll(end+(got.length?' and keeps '+list2(got):'')+'. The war lasted '+days+(days===1?' day':' days')+(D?', and '+D+(D===1?' person':' people')+' fell':''),'flag',-1);
  if(!Array.isArray(S.wlog))S.wlog=[];S.wlog.push({n:w.name,a:N[0],b:N[1],from:w.day,to:S.day,dead:w.dead.slice(),won,got:got.slice(0,6),m:w.s.map(a=>Math.max(0,a.length-1))});S.wlog=S.wlog.slice(-12)}
const list2=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+' and '+a[a.length-1];

// ---------- each midnight ----------
function day(){
  for(const w of list().slice()){named(w);w.will[0]-=2.2;w.will[1]-=2.2;if(S.warOn===false)peace(w,-1);else over(w)}
  if(S.warOn!==false&&!list().length&&S.day-(S.lastWar??(S.lastWar=S.day-REST+6))>=REST)for(const r of S.ties||[])if(r.st==='feud'&&S.day-r.since>=3&&r.mood<=-18&&can(r)&&luck(.2+(G.gifts.nature(land(r.a))<-4||G.gifts.nature(land(r.b))<-4?.04:0))){start(r);break}
  mend()}
function mend(){ // every place repairs a building or two a day, once it has caught its breath and has the wood
  const D=dmg();if(!D.length)return;const left=new Map();S.dmg=D.filter(([i,d])=>{const k=G.struct[i];if(!k||G.structTown[i]<0||!(k===S_HOUSE||k===S_GRAN||k===S_WALL||k===S_TEMPLE||k===S_MARKET||k>=S_MILL))return false;const t=G.townById(G.structTown[i]);if(!t)return false;
    if(S.day-d<5)return true;if(!left.has(t))left.set(t,1+(t.pop/45|0));const n=left.get(t);if(n<=0||t.wood<20||!luck(.7))return true;left.set(t,n-1);t.wood-=8;G.markTile(i);return false});redo()}
const dmg=()=>Array.isArray(S.dmg)?S.dmg:(S.dmg=[]);let dm=new Map();
function redo(){dm=new Map(dmg())}
const broken=i=>dm.size>0&&dm.has(i),fresh=i=>{const d=dm.get(i);return d!==undefined&&S.day-d<2};
const scarred=t=>!!t&&t.scar>S.day,busy=t=>!!t&&!!t.land&&!!of(t.land);

// ---------- the soldiers ----------
function march(a,dt){
  const T=a.trip,h=G.townById(T.from),w=list().find(q=>q.A&&q.A.id===T.g),A=w&&w.A,boat=G.has(h,'boats');if(!A&&T.st!=='back'){T.st='back';T.miss=0;a.path=null;a.act=''}
  if(T.st==='stay'){if(A.st!=='fight'){a.act='';if(A.st==='march')a.face=(T.s?-A.dx:A.dx)<0?-1:1;return}
    a.walk+=dt*.3;a.act='hunt';a.health=Math.max(a.health,20);const n=performance.now()/1000,q=.18+Math.max(0,Math.sin(n*5.3+T.n*2.3+(T.s?3.1:0)))*.7,z=T.s?-1:1,c=Math.sin(n*3.7+T.n)*.22;a.ox=A.dx*q*z-A.dy*c;a.oy=A.dy*q*z+A.dx*c;a.face=(T.s?-A.dx:A.dx)<0?-1:1;return}
  const goal=T.st==='back'?h.c:T.x;
  if(!a.path){
    if(a.ti===goal)a.path=[];else{if(T.t<T.re)return;let p=null;
      if(T.st==='go'&&!T.s&&A&&A.st==='march'&&T.miss<2){ // the army keeps to one road
        const q=G.townById(A.h),r=q&&G.way(q.c,A.s,G.has(q,'boats'));if(r&&far(a.ti,q.c)<14){let b=0,bd=1e9;const n=Math.min(r.length,14);for(let k=0;k<n;k++){const d=far(r[k],a.ti);if(d<bd){bd=d;b=k}}const x=a.ti===r[b]?[]:G.route(a.ti,r[b],1500),y=x&&G.route(A.s,T.x,900);if(x&&y)p=x.concat(r.slice(b+1),y)}}
      p=p||G.route(a.ti,goal,9000)||(boat?G.wayTo(a.ti,goal,true):null);
      if(!p){T.re=T.t+2;if(++T.miss>3){if(T.st==='go'){T.st='back';T.miss=0}else G.endTrip(a)}return}a.path=p}
    a.pi=0;a.nx=-1}
  if(a.pi<a.path.length){const k=G.walk(a,a.path[a.pi],dt,boat||T.st==='go'&&!!A&&G.has(G.townById(A.h),'boats'));if(k==='blocked'){a.path=null;T.re=T.t+.3;if(++T.miss>12)G.endTrip(a);return}if(k)a.pi++;if(a.pi<a.path.length)return}
  a.path=null;if(T.st==='go')T.st='stay';else G.endTrip(a)}
function text(p){const T=p.trip,w=list().find(q=>q.A&&q.A.id===T.g),A=w&&w.A,t=G.townById(T.to),n=t?t.name:'the battle';
  if(T.st==='back'||!A)return 'On the way home from the war';if(A.st==='fight'&&T.st==='stay')return(T.s?'Defending ':'Fighting for ')+n;
  if(T.s)return 'Getting ready to defend '+n;return A.st==='muster'?'Joining the army that will march on '+n:'Marching on '+n}
const face=T=>{const w=list().find(q=>q.A&&q.A.id===T.g);return w?w.A.s:-1};
// where to look: the army on the move, or the battle
function spots(){const out=[];for(const w of S.wars||[]){const A=w.A;if(!A)continue;let i=A.s,mv=0;if(A.st!=='fight'){const p=G.people.find(p=>p.trip&&p.trip.g===A.id&&p.trip.k==='war'&&!p.trip.s);if(!p)continue;i=p.ti;mv=1}out.push({a:w.who[0],b:w.who[1],spot:i,st:'war',mv,g:null})}return out}

// ---------- by your hand ----------
function strike(id){const w=of(id);if(!w)return false;w.force=id;w.next=Math.min(w.next,1);return true}
function calm(id){const w=list().find(q=>q.id===id);if(!w)return false;peace(w,-1,'you');return true}
function html(esc){const N=(ids)=>ids.map(land).filter(Boolean).map(L=>`<b style="color:${L.col}">${esc(L.name)}</b>`).join(' and ');
  return list().map(w=>{const A=w.A,t=A&&G.townById(A.t),h=A&&G.townById(A.h),s=spots()[0],now=!A||!t||!h?'Both sides are resting':A.st==='fight'?'Fighting for '+t.name:A.st==='march'?'An army is marching on '+t.name:'An army is gathering at '+h.name,will=w.will.map(v=>clamp(Math.round(v),0,100));
    return `<h4>At war</h4><div class="tie"><h5>${N(w.s[0])} against ${N(w.s[1])}</h5><div class="deal" style="color:#ff6b5b">${esc(w.name[0].toUpperCase()+w.name.slice(1))}, since day ${w.day+1}</div><div class="deal">${esc(now)}</div>
    <div class="deal">Fallen: ${w.dead[0]} and ${w.dead[1]}${w.took.length?'. Taken: '+esc(list2(w.took.slice(-5).map(q=>q[1]))):''}</div><div class="deal">Will to go on: ${will[0]}% and ${will[1]}%</div>
    <div class="seg wrap">${s?`<button data-go="${s.spot}">See the ${A.st==='fight'?'battle':'army'}</button>`:''}<button data-peace="${w.id}">Make peace</button></div></div>`}).join('')}
function history(esc){const L=Array.isArray(S.wlog)?S.wlog:[],run=list();if(!L.length&&!run.length)return '';
  return '<h4>Wars</h4><ul class="tl">'+run.map(w=>`<li class="k-war"><span>Day ${w.day+1} to now</span>${esc(names(w.s[0])+' against '+names(w.s[1])+', '+w.name+'. '+(w.dead[0]+w.dead[1])+' fallen so far')}</li>`).join('')+L.slice().reverse().map(w=>`<li class="k-war"><span>Day ${w.from+1}${w.to>w.from?' to '+(w.to+1):''}</span>${esc(w.a+(w.m&&w.m[0]>0?' and friends':'')+' against '+w.b+(w.m&&w.m[1]>0?' and friends':'')+', '+w.n+'. '+(w.won<0?'Nobody won':[w.a,w.b][w.won]+' won'+(w.got&&w.got.length?' and kept '+list2(w.got):''))+'. Fallen: '+w.dead[0]+' and '+w.dead[1])}</li>`).join('')+'</ul>'}
function townHtml(t){return (busy(t)?'<div class="stats"><span style="color:#ff6b5b">The country is at war</span></div>':'')+(scarred(t)?`<div class="stats"><span>Getting over ${t.scarBy||'the war'} until day ${t.scar+1}: fewer births, less food and less trade</span></div>`:'')}
function load(){ // a saved world can come from anywhere
  const num=(v,d)=>isFinite(v)&&v!==null?+v:d,two=(a,d)=>[0,1].map(k=>num(Array.isArray(a)?a[k]:d,d));
  S.wars=list().filter(w=>w&&Array.isArray(w.s)&&w.s.length===2&&w.s.every(a=>Array.isArray(a)&&a.some(land))&&Array.isArray(w.who)&&w.who.length===2).slice(0,1);
  for(const w of S.wars){w.s=w.s.map(a=>a.filter(land));w.will=two(w.will,60);w.dead=two(w.dead,0);w.took=(Array.isArray(w.took)?w.took:[]).filter(Array.isArray);w.name=String(w.name||'the war');w.day=num(w.day,S.day);w.next=num(w.next,12);w.n=num(w.n,0);w.idle=num(w.idle,0);
    const A=w.A;if(A&&!(A.s>=0&&A.s<W*H&&G.townById(A.t)&&G.townById(A.h)&&land(A.L)&&['muster','march','fight'].includes(A.st)&&isFinite(A.dx)&&isFinite(A.dy)))w.A=null;else if(A){A.n=two(A.n,1);A.lost=two(A.lost,0);A.c=num(A.c,0);A.q=0;A.e=A.e?1:0}else w.A=null}
  S.dmg=dmg().filter(q=>Array.isArray(q)&&q[0]>=0&&q[0]<W*H&&isFinite(q[1]));if(S.wlog!==undefined&&!Array.isArray(S.wlog))S.wlog=[];S.wlog=(S.wlog||[]).filter(w=>w&&Array.isArray(w.dead)&&isFinite(w.from));redo()}
return{start,can,at,of,busy,scarred,broken,fresh,tick,day,march,text,face,spots,strike,calm,html,history,townHtml,load,wreck,hurt,peace,raise,places,get list(){return list()}}};
