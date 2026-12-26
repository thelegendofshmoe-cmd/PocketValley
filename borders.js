// What happens where two countries touch: they meet, make friends, celebrate, become one country, or fall out over land and push the border back and forth.
// Each pair of neighbors has a tie with a mood from -100 to 100. Nobody dies in an ordinary quarrel. gifts.js adds help and invasions after a gift from the player. game.js calls day(), tick() and march(); both views draw posts() and spots().
'use strict';
globalThis.PVBorders=function(G){
const {W,H,S}=G,N=W*H,{WA,FO,HI,MO,FA,RU}=G.K;
const rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0];
const land=id=>(S.lands||[]).find(L=>L.id===id),key=(a,b)=>a<b?a*64+b:b*64+a,tk=r=>key(r.a,r.b);
const ties=()=>S.ties||(S.ties=[]),tie=(a,b)=>ties().find(r=>tk(r)===key(a,b))||null,byKey=k=>ties().find(r=>tk(r)===k)||null;
const tx=i=>i%W+.5,ty=i=>((i/W)|0)+.5,far=(i,j)=>Math.hypot(i%W-j%W,((i/W)|0)-((j/W)|0));
const both=r=>[land(r.a),land(r.b)],names=r=>{const[a,b]=both(r);return a.name+' and '+b.name};
const nearest=(L,i)=>{let b=null,bd=1e9;for(const t of G.members(L)){if(!t.founded)continue;const d=far(t.c,i);if(d<bd){bd=d;b=t}}return b};

// ---------- where countries touch ----------
let touch=new Map(),seenVer=-1,postList=[];
function scan(){
  if(seenVer===G.ownVer)return touch;seenVer=G.ownVer;touch=new Map();const own=G.own;
  if((S.lands||[]).length>1)for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=y*W+x,o=own[i];if(!o)continue;
    for(const[dx,dy]of[[1,0],[0,1]])for(let k=1;k<4;k++){const X=x+dx*k,Y=y+dy*k;if(X>=W||Y>=H)break;const j=Y*W+X,p=own[j];if(!p)continue;if(p!==o){const q=key(o,p);let t=touch.get(q);if(!t)touch.set(q,t={at:[]});t.at.push(o<p?[i,j]:[j,i])}break}}
  // a pair of flags every few steps along the line
  postList=[];for(const[k,t]of touch){const mine=[];for(const[i,j]of t.at){if(mine.some(q=>far(q,i)<6))continue;const ok=n=>G.pass(n)&&G.ter[n]!==WA&&!G.struct[n]&&!G.road[n]&&!G.plan[n];if(!ok(i)&&!ok(j))continue;mine.push(i);if(ok(i))postList.push({i,k,l:own[i]});if(ok(j))postList.push({i:j,k,l:own[j]})}}
  return touch}
const posts=()=>{scan();return postList};
const sides=t=>t?t.at.length:0;
// a place on the line that both can walk to, not too far from home
function findSpot(r){
  const t=scan().get(tk(r));if(!t)return -1;const[A,B]=both(r),c=[];
  for(const[i,j]of t.at){const s=G.pass(i)&&G.ter[i]!==WA?i:G.pass(j)&&G.ter[j]!==WA?j:-1;if(s<0||G.struct[s])continue;const a=nearest(A,s),b=nearest(B,s);if(a&&b)c.push([far(a.c,s)+far(b.c,s)+Math.abs(far(a.c,s)-far(b.c,s))+rnd(0,6),s,a,b])}
  c.sort((p,q)=>p[0]-q[0]);const tried=[];
  for(const[,s,a,b]of c){if(tried.some(q=>far(q,s)<5))continue;tried.push(s);if(tried.length>4)break;const w1=G.way(a.c,s,G.has(a,'boats')),w2=w1&&G.way(b.c,s,G.has(b,'boats'));if(w1&&w2&&w1.length<200&&w2.length<200)return s}
  return -1}
function ground(i){let f=0,h=0,w=0,m=0,x0=i%W,y0=(i/W)|0;for(let y=-4;y<=4;y++)for(let x=-4;x<=4;x++){const X=x0+x,Y=y0+y;if(X<0||Y<0||X>=W||Y>=H)continue;const k=G.ter[Y*W+X];if(k===FO)f++;else if(k===HI)h++;else if(k===WA)w++;else if(k===MO)m++}
  const b=Math.max(f,h,w,m);return b<9?'meadows':b===f?'woods':b===w?'shore':b===h?'hills':'mountain pass'}
function claim(r){const t=scan().get(tk(r)),i=r.spot>=0?r.spot:t?t.at[(t.at.length/2)|0][0]:-1,q=i>=0?[nearest(land(r.a),i),nearest(land(r.b),i)].filter(Boolean).sort((a,b)=>far(a.c,i)-far(b.c,i))[0]:null;return 'the '+(i>=0?ground(i):'land')+(q?' near '+q.name:'')}

// ---------- gatherings at the border ----------
const NEED={meet:2,fest:7,stand:6,aid:6,raid:14},LAST={meet:3,fest:9,stand:6,aid:4,raid:8},AWAY=g=>g.k==='aid'||g.k==='raid';
function tilesAt(s,dx,dy,k,R=4.3){ // the ground around the spot: each side gets its own half, closest first
  const q=[s],see=new Set(q),A=[],B=[];
  for(let n=0;n<q.length&&q.length<(R>5?130:90);n++){const i=q[n],x=i%W,y=(i/W)|0;for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]]){const X=x+a,Y=y+b;if(X<0||Y<0||X>=W||Y>=H||Math.hypot(X+.5-tx(s),Y+.5-ty(s))>R)continue;const j=Y*W+X;if(see.has(j)||!G.pass(j)||G.ter[j]===WA||G.struct[j])continue;see.add(j);q.push(j)}}
  for(const i of q){const vx=tx(i)-tx(s),vy=ty(i)-ty(s),d=vx*dx+vy*dy,e=Math.abs(vx*dy-vy*dx);if(i===s)continue;const v=k==='stand'||k==='raid'?Math.abs(Math.abs(d)-1.25)*2+e:Math.abs(Math.hypot(vx,vy)-(k==='fest'?2.3:1.2))+Math.random()*.4;(d<0?A:B).push([v,i])}
  const o=a=>a.sort((p,q)=>p[0]-q[0]).map(p=>p[1]);return[o(A),o(B)]}
function crew(L,s,n,part=.2,fit,only){ // who goes: grown, well and not busy hauling, from the nearest places. fit: heroes and the brave first
  const out=[],all=fit?G.people.filter(p=>p.town&&p.town.land===L.id).sort((a,b)=>rank(b)-rank(a)):G.people;for(const t of G.members(L).filter(t=>t.founded&&(only?t===only:t.pop>=5&&far(t.c,s)<90)).sort((a,b)=>far(a.c,s)-far(b.c,s)).slice(0,3)){
    let left=Math.max(1,Math.floor(t.pop*part));for(const p of all){if(out.length>=n||left<=0)break;if(p.town!==t||p.trip||p.held||p.carry||p.dead||p.sick>0||p.age<14||p.age>p.life-4||p.health<60||Math.hypot(p.x-tx(t.c),p.y-ty(t.c))>16)continue;out.push(p);left--}}
  return out}
const rank=p=>(p.hero?9:0)+((p.traits||[]).includes('brave')?1:0);
function gather(r,k,why){
  if(r.g)return false;const s=findSpot(r);if(s<0)return false;const[A,B]=both(r),a=nearest(A,s),b=nearest(B,s);
  const n=NEED[k];if(!send(r,k,s,[crew(A,s,n),crew(B,s,n)],[a,b],{why:why||''}))return false;r.spot=s;return true}
function send(r,k,s,P,[a,b],o){ // two groups set out for one spot. a and b: a place on each side, to know who stands where
  if(r.g)return false;let dx=tx(b.c)-tx(a.c),dy=ty(b.c)-ty(a.c);const d=Math.hypot(dx,dy)||1;dx/=d;dy/=d;const T=tilesAt(s,dx,dy,k);
  if(!T[0].length||!T[1].length||!P[0].length||!P[1].length)return false;
  const id=S.nextId++;r.g={id,k,s,t:0,on:0,dx,dy,n:[P[0].length,P[1].length],...o};
  P.forEach((c,e)=>c.forEach((p,m)=>{G.endTask(p);p.inHouse=false;p.scared=0;p.trip=G.asTrip({from:p.town.id,to:(e?a:b).id,k,tie:tk(r),g:id,x:T[e][m%T[e].length],s:e,n:m,re:m*.12})}));
  return true}
const goers=r=>G.people.filter(p=>p.trip&&p.trip.g===r.g.id);
function boom(r){ // fireworks in both colors
  const x=tx(r.g.s)+rnd(-3,3),y=ty(r.g.s)+rnd(-3,3),h=rnd(4.5,7.5),c=[land(r.a).col,land(r.b).col,'#fff2b0'],col=pick(c);
  for(let k=0;k<34;k++){const a=k*2.4,u=1-2*(k+.5)/34,q=Math.sqrt(1-u*u)*3.1;bit(x,y,h,k%5?col:'#fff6d8',{vx:Math.cos(a)*q,vy:-u*2.6,vh:u*3.1+.6,vz:Math.sin(a)*q,life:rnd(.9,1.5),max:1.5,r:.2,soft:1,glow:.85})}
  for(let k=0;k<7;k++)bit(x,y,h*k/7,'#ffd98a',{vx:0,vy:0,vh:.2,vz:0,life:.25+k*.03,max:.5,r:.09,soft:1,glow:.9})}
function bit(x,y,h,col,o){if(G.particles.length<650)G.particles.push({x,y:G.in3()?y:y-h*.55,h:h+G.ground(x,y),vx:0,vy:0,vh:0,vz:0,life:1,max:1,col,r:.12,g:0,...o})}
let boomT=0;
function tick(dt){
  for(const r of ties()){const g=r.g;if(!g)continue;g.t+=dt;const P=goers(r);
    if(!g.on){const here=[0,0],all=[0,0];for(const p of P){all[p.trip.s]++;if(p.trip.st==='stay')here[p.trip.s]++}
      if(!all[0]||!all[1]){finish(r,null);continue}
      const slow=AWAY(g)?34:20;if(here[0]>=all[0]*.7&&here[1]>=all[1]*.7||g.t>slow&&here[0]&&here[1]){g.on=1;g.t=0;begin(r)}else if(g.t>slow+14)finish(r,null);continue}
    const now=performance.now();
    if(g.k==='fest'&&now-boomT>420){boomT=now;boom(r)}
    if((g.k==='stand'&&now-boomT>260||g.k==='raid'&&now-boomT>110)){boomT=now;if(g.k==='raid'&&Math.random()<.25)bit(tx(g.s)+rnd(-3,3),ty(g.s)+rnd(-3,3),.4,'#6d665f',{vx:.2,vy:-.8,vh:1.2,vz:0,life:1.6,max:1.6,r:.22,soft:1,grow:1.4});const x=tx(g.s)+rnd(-1.6,1.6)*(g.k==='raid'?1.8:1)*g.dy+(g.k==='raid'?rnd(-.7,.7):0),y=ty(g.s)-rnd(-1.6,1.6)*(g.k==='raid'?1.8:1)*g.dx+(g.k==='raid'?rnd(-.7,.7):0);for(let k=0;k<5;k++)bit(x,y,.25+Math.random()*.4,k<2?'#ffe27a':'#c9b48c',{vx:rnd(-1.5,1.5),vy:rnd(-1.5,0),vh:rnd(.3,1.8),vz:rnd(-1.5,1.5),life:.6,max:.6,r:rnd(.05,.16),g:k<2?1:0,soft:k<2?0:1})}
    if(g.t>LAST[g.k])finish(r,P)}}
const say=(msg,icon,r,kind='land')=>{G.notify(msg,icon,r.spot>=0?r.spot:-1);G.tl(msg,kind)};
function begin(r){const g=r.g,[A,B]=both(r);if(AWAY(g)){G.gifts.begin(r);return}
  if(g.k==='stand')G.notify('People of '+A.name+' and '+B.name+' face each other over '+claim(r),'spear',g.s);
  else if(g.k==='fest')G.notify(g.why==='fete'?A.name+' and '+B.name+' are dancing at the border together':g.why==='union'?A.name+' and '+B.name+' are holding a great feast at the border':A.name+' and '+B.name+' are celebrating at the border','flag',g.s);
  else G.notify('Messengers from '+A.name+' and '+B.name+' are talking at the border','people',g.s)}
function finish(r,P){const g=r.g;r.g=null;const went=!!P;
  for(const p of G.people)if(p.trip&&p.trip.g===g.id){p.ox=rnd(-.22,.22);p.oy=rnd(-.18,.18)}
  const[A,B]=both(r);if(!A||!B)return;
  if(AWAY(g)){G.gifts.finish(r,P,g);return}
  if(g.k==='meet'){if(g.why==='peace')peace(r);else{r.mood=clamp(r.mood+rnd(-26,30)+(r.luck||0)*10,-60,60);r.met=1;
      say(!went?names(r)+' have heard of each other':r.mood>=12?names(r)+' met at the border and got along well':r.mood>-12?names(r)+' met at the border and agreed to keep to their own side':names(r)+' met at the border and argued about '+claim(r),'people',r)}}
  else if(g.k==='fest'){r.mood=clamp(r.mood+(went?8:0),-100,100);if(g.why==='union')union(r);else if(g.why==='fete')turn(r,true)}
  else if(g.k==='stand'&&went)push(r,P);
  r.last=S.day}

// ---------- making up and falling out ----------
function ally(r){r.st='ally';r.since=S.day;r.mood=Math.max(r.mood,45);say(names(r)+' are allies now','flag',r);for(const L of both(r))G.log(G.townById(L.cap)||G.members(L)[0],'Became allies with '+(L.id===r.a?land(r.b):land(r.a)).name);gather(r,'fest','ally')}
function feud(r){r.st='feud';r.since=S.day;r.last=S.day-9;r.mood=Math.min(r.mood,-40);r.spot=findSpot(r);r.over=claim(r);say(names(r)+' have fallen out over '+r.over,'spear',r);if(!gather(r,'stand'))r.last=S.day}
function peace(r){r.st='calm';r.since=S.day;r.mood=rnd(2,18);r.over='';say(names(r)+' made peace','flag',r)}
// the side with more people, spears and nerve takes a strip of land
function push(r,P){
  const pow=[0,0];for(const p of P){const t=p.town,w=1+(G.has(t,'spears')?.6:0)+(G.has(t,'blasting')?.5:0)+((p.traits||[]).includes('brave')?.5:0);pow[p.trip.s]+=w}
  const q=[pow[0]*rnd(.65,1.35),pow[1]*rnd(.65,1.35)],e=q[0]>=q[1]?0:1,L=both(r),win=L[e],lose=L[1-e],a=nearest(win,r.spot),b=nearest(lose,r.spot);
  for(const p of P)if(p.trip.s!==e)p.health=Math.max(Math.min(p.health,30),p.health-rnd(8,24));
  r.mood=clamp(r.mood+7,-100,100);if(!a||!b)return;
  const sg=e?-1:1;r.shift=clamp((r.shift||0)+sg*2.4,-7,7);G.dirty();
  if(b.stage===0&&r.shift*sg>=4.7&&far(b.c,r.spot)<14&&b.id!==lose.cap&&G.members(lose).length>2){r.shift=0;b.land=win.id;G.log(b,'Went over to '+win.name);say(b.name+' went over from '+lose.name+' to '+win.name,'flag',r);return}
  say(win.name+' pushed the border back near '+b.name,'spear',r)}
// the strips won and lost, laid over the land each settlement holds. Nobody loses the ground right around a home
function tug(){const own=G.own;for(const r of ties()){const v=Math.abs(r.shift||0);if(v<1||!(r.spot>=0))continue;const win=r.shift>0?r.a:r.b,lose=win===r.a?r.b:r.a,R=16,sx=r.spot%W,sy=(r.spot/W)|0;let q=[];const T=G.towns.filter(t=>t.land===lose&&far(t.c,r.spot)<R+5),see=new Set();
    const free=i=>{const d=far(i,r.spot);return d<R&&own[i]===lose&&!see.has(i)&&!T.some(t=>far(t.c,i)<3+t.stage*2)};
    const step=(from,k)=>{const out=[];for(const i of from){const x=i%W,y=(i/W)|0;for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]])for(let n=1;n<=(k?1:3);n++){const X=x+a*n,Y=y+b*n;if(X<0||Y<0||X>=W||Y>=H)break;const j=Y*W+X;if(!k&&!own[j])continue;if(free(j)&&k<v*(1-(far(j,r.spot)/R)**2)){see.add(j);out.push(j)}break}}return out};
    for(let y=Math.max(0,sy-R);y<=Math.min(H-1,sy+R);y++)for(let x=Math.max(0,sx-R);x<=Math.min(W-1,sx+R);x++)if(own[y*W+x]===win)q.push(y*W+x);
    for(let k=0;k<8&&q.length;k++)q=step(q,k);for(const i of see)own[i]=win}}
// two allies become one country, ruled from the bigger one's capital
function union(r){
  const[A,B]=both(r),pop=L=>G.members(L).reduce((a,t)=>a+t.pop,0),big=pop(A)>=pop(B)?A:B,small=big===A?B:A,cap=G.townById(big.cap);
  for(const t of G.members(small)){t.land=big.id;G.log(t,small.name+' and '+big.name+' became one country')}
  S.lands.splice(S.lands.indexOf(small),1);
  // trade and ties of the smaller one carry over
  for(const x of(S.trade||[]).slice()){if(x.a!==small.id&&x.b!==small.id)continue;S.trade.splice(S.trade.indexOf(x),1);const o=x.a===small.id?x.b:x.a;if(o===big.id)continue;const out=x.a===small.id?x.ab:x.ba,inn=x.a===small.id?x.ba:x.ab;
    let y=S.trade.find(z=>z.a===Math.min(o,big.id)&&z.b===Math.max(o,big.id));if(!y)S.trade.push(y={a:Math.min(o,big.id),b:Math.max(o,big.id),day:x.day,n:0,ab:{},ba:{},last:x.last});y.n+=x.n;const add=(d,s)=>{for(const g in s)d[g]=(d[g]||0)+s[g]};add(y.a===big.id?y.ab:y.ba,out);add(y.a===big.id?y.ba:y.ab,inn)}
  for(const x of ties().slice()){if(x===r||(x.a!==small.id&&x.b!==small.id))continue;const o=x.a===small.id?x.b:x.a;drop(x);if(!tie(o,big.id))ties().push({a:Math.min(o,big.id),b:Math.max(o,big.id),st:x.st,mood:x.mood,since:x.since,luck:x.luck,met:x.met,last:S.day,spot:-1,over:x.over||'',g:null})}
  drop(r);S.oneDay=S.day;G.dirty();if(cap)cap.planNow=true;
  const msg=small.name+' and '+big.name+' are one country now: '+big.name+', ruled from '+(cap?cap.name:'its capital');G.notify(msg,'crown',cap?cap.c:-1);G.tl(msg,'land')}
function drop(r){const k=ties().indexOf(r);if(k>=0)ties().splice(k,1);r.g=null}

// ---------- each midnight ----------
const GOOD=[r=>'A couple from '+names(r)+' were married at the border',r=>'Hunters from '+names(r)+' brought down a deer together',r=>land(r.b).name+' brought a lost child home to '+land(r.a).name,r=>land(r.a).name+' and '+land(r.b).name+' held a market day at the border'],
  BAD=[r=>'Hunters from '+land(r.a).name+' were caught taking deer in '+land(r.b).name,r=>'Someone moved the border stones between '+names(r),r=>names(r)+' both claim '+claim(r),r=>'Goats from '+land(r.b).name+' ate a field in '+land(r.a).name];
const needy=L=>G.members(L).some(t=>t.founded&&(G.lack(t,'food')>.5||G.lack(t,'water')>.6));
function day(){
  for(const r of ties().slice())if(!land(r.a)||!land(r.b))drop(r);
    else if(r.shift)r.shift=Math.abs(r.shift)<.4?0:r.shift*.99;
  if((S.lands||[]).length<2)return;
  for(const[k,t]of scan()){const a=k>>6,b=k&63;if(sides(t)<3||tie(a,b)||!land(a)||!land(b))continue;const tr=(S.trade||[]).find(x=>x.a===a&&x.b===b);
    const r={a,b,st:'calm',mood:tr?Math.min(12,3+tr.n/4):0,since:S.day,luck:Math.round(rnd(-1,1)*100)/100,met:0,last:S.day,spot:-1,over:'',g:null};ties().push(r);r.spot=findSpot(r);
    say(names(r)+' now share a border','flag',r);if(!gather(r,'meet','first'))r.met=1}
  for(const r of ties().slice()){if(!ties().includes(r)||r.g||G.war.at(r.a,r.b))continue;const t=scan().get(tk(r)),n=sides(t);
    if(n<3){r.mood*=.97;if(r.st==='feud'&&S.day-r.since>5)peace(r);continue}
    const[A,B]=both(r),tr=(S.trade||[]).find(x=>x.a===r.a&&x.b===r.b),fresh=tr&&S.day-tr.last<5;
    r.luck=Math.round(clamp((r.luck||0)+rnd(-.17,.17),-1,1)*100)/100;let d=r.luck*2.3+rnd(-2,2)+(fresh?1.6:0)-Math.min(1.8,n/40)-r.mood*.05;
    let close=0;for(const a of G.members(A))for(const b of G.members(B))if(far(a.c,b.c)<13)close++;d-=Math.min(1.6,close*.6);
    if(needy(A)!==needy(B)&&!fresh)d-=1.2;
    if(r.st==='feud')d=Math.max(d,0)+(S.day-r.since>4?3:.6);if(r.st==='ally')d+=.8;
    r.mood=clamp(r.mood+d,-100,100);
    if(r.st!=='feud'&&Math.random()<.2){const good=Math.random()<.5+r.mood/220+r.luck*.15;G.tl(pick(good?GOOD:BAD)(r),'land');r.mood=clamp(r.mood+(good?1:-1)*rnd(6,12),-100,100)}
    turn(r)}}
function turn(r,now){ // what the mood leads to
  const age=S.day-r.since;if(G.war.at(r.a,r.b))return;
  if(r.st==='calm'){if(r.mood>=45&&(now||age>=5))ally(r);else if(r.mood<=-40&&(now||age>=4))feud(r)}
  else if(r.st==='ally'){if(r.mood<8){r.st='calm';r.since=S.day;say(names(r)+' are no longer allies','flag',r)}
    else if(r.mood>=62&&age>=20&&S.day-(r.ask||-99)>=30){r.ask=S.day; // with only two left, or most of the time, it is up to whoever watches over them
      if(S.lands.length>3&&S.day-(S.oneDay??-99)>=50&&Math.random()<.5)join(r);else say(names(r)+' would like to become one country. You can join them in the list of places','flag',r)}}
  else if(r.mood>-8&&(now||age>=5)||age>=22){if(!gather(r,'meet','peace'))peace(r)}
  else if(S.day-(r.last||0)>=4)if(!gather(r,'stand'))r.last=S.day}
function join(r){if(r.g||G.war.of(r.a)||G.war.of(r.b))return false;say(names(r)+' have agreed to become one country','crown',r);if(!gather(r,'fest','union'))union(r);return true}
// a hand from above. Works once a day for each border
function nudge(k,what){
  const r=byKey(k);if(!r||!land(r.a)||!land(r.b))return false;
  if(what==='war')return G.war.start(r,true);if(G.war.at(r.a,r.b))return false;
  if(what==='join'){if(r.st!=='ally'||r.g)return false;return join(r)}
  if(r.nd===S.day||r.g)return false;r.nd=S.day;r.mood=clamp(r.mood+(what==='kind'?34:-34),-100,100);
  G.tl(what==='kind'?'You softened hearts in '+names(r):'You stirred up trouble between '+names(r),'power');const was=r.st;turn(r,true);
  if(r.st===was&&!r.g)G.notify(what==='kind'?names(r)+' think better of each other':names(r)+' trust each other less','people',r.spot);return true}
// facing the same monster brings neighbors together
function ordeal(what){for(const r of ties()){if(r.od===S.day||G.war.at(r.a,r.b)||r.st==='ally'&&r.mood>70)continue;r.od=S.day;r.mood=clamp(r.mood+14,-100,100);G.tl(names(r)+' drew closer when '+what+' came','land');if(!r.g)turn(r,true)}}

// ---------- the people on their way to the border ----------
function march(a,dt){
  const T=a.trip,home=G.townById(T.from),r=byKey(T.tie),g=r&&r.g&&r.g.id===T.g?r.g:null,boat=G.has(home,'boats');
  if(!g&&T.st!=='back'){T.st='back';T.miss=0;T.re=0;a.path=null;a.act=''}
  if(T.st==='stay'){
    if(!g.on){a.act='';return}
    a.walk+=dt*.3;const w=performance.now()/1000;
    if(g.k==='raid'){a.act='hunt';a.health=Math.max(a.health,20);const q=.18+Math.max(0,Math.sin(w*5.3+T.n*2.3+(T.s?3.1:0)))*.62,z=T.s?-1:1,c=Math.sin(w*3.7+T.n)*.2;a.ox=g.dx*q*z-g.dy*c;a.oy=g.dy*q*z+g.dx*c}
    else if(g.k==='stand'){a.act='hunt';const q=Math.max(0,Math.sin(w*3.1+T.n*1.9+(T.s?3.1:0)))*.42,z=T.s?-1:1;a.ox=g.dx*q*z;a.oy=g.dy*q*z}
    else if(g.k==='fest'){a.act='play';const an=w*1.1+T.n*.9+T.s*3.1;a.ox=Math.cos(an)*.3;a.oy=Math.sin(an)*.25}
    else a.act='trade';
    a.face=tx(g.s)<a.x?-1:1;return}
  const goal=T.st==='go'?T.x:home.c;
  if(!a.path){
    if(a.ti===goal)a.path=[];else{if(T.t<T.re)return;const p=G.route(a.ti,goal,9000)||(boat?G.wayTo(a.ti,goal,true):null);
      if(!p){T.re=T.t+2;if(++T.miss>3){if(T.st==='go'){T.st='back';T.miss=0}else G.endTrip(a)}return}a.path=p}
    a.pi=0;a.nx=-1}
  if(a.pi<a.path.length){const k=G.walk(a,a.path[a.pi],dt,boat);if(k==='blocked'){a.path=null;T.re=T.t+.3;if(++T.miss>12)G.endTrip(a);return}if(k)a.pi++;if(a.pi<a.path.length)return}
  a.path=null;if(T.st==='go')T.st='stay';else G.endTrip(a)}
function text(p){const T=p.trip,r=byKey(T.tie),L=r&&land(T.s?r.a:r.b),n=L?L.name:'the neighbors';
  if(T.k==='raid'||T.k==='aid'){const g=r&&r.g,t=g&&G.townById(g.to),A=g&&g.from===(T.s?r.b:r.a),o=t?t.name:n;if(T.st==='back')return T.k==='raid'?'On the way home from the battle':'On the way home from helping out';
    if(T.k==='raid')return A?(T.st==='stay'?'Fighting for ':'Marching to invade ')+o:(T.st==='stay'?'Defending ':'Running to defend ')+o;
    return A?(T.st==='stay'?'Helping the people of ':T.amt?'Bringing '+T.amt+' '+T.good+' to ':'Going to help ')+o:'Welcoming help from '+n}
  if(T.st==='back')return 'On the way home from the border';
  if(T.k==='stand')return T.st==='stay'?'Standing up to '+n:'Marching to the border with '+n;
  if(T.k==='fest')return T.st==='stay'?'Celebrating with '+n:'Going to a feast with '+n;
  return T.st==='stay'?'Talking with '+n:'Carrying a message to '+n}

// ---------- what the Places sheet says ----------
const WORD=r=>G.war.at(r.a,r.b)?'At war':r.g&&r.g.k==='raid'?land(r.g.from).name+' is invading':r.g&&r.g.k==='aid'?land(r.g.from).name+' is sending help':r.g&&r.g.k==='fest'&&r.g.why==='union'?'Becoming one country':r.st==='ally'?'Allies':r.st==='feud'?'Fallen out over '+(r.over||'land'):r.mood>=20?'Getting friendly':r.mood<=-18?'Growing cold':'Keeping to their own side';
function html(esc,open){
  const R=ties().filter(r=>land(r.a)&&land(r.b));if(!R.length)return '';
  return '<h4>Neighbors</h4>'+R.map(r=>{const[A,B]=both(r),k=tk(r),war=G.war.at(r.a,r.b),used=r.nd===S.day||r.g,col=r.st==='ally'?'#ffd166':r.st==='feud'?'#ff6b5b':'var(--dim)';
    return `<div class="tie"><h5><b style="color:${A.col}">${esc(A.name)}</b> and <b style="color:${B.col}">${esc(B.name)}</b></h5><div class="deal" style="color:${col}">${esc(WORD(r))}${r.st!=='calm'?', since day '+(r.since+1):''}</div><div class="mood"><i style="left:${(r.mood+100)/2}%"></i></div>${shares(r)?G.gifts.tieHtml(r,esc):''}
    <div class="seg wrap">${r.g&&AWAY(r.g)?`<button data-go="${r.g.s}">${r.g.k==='raid'?'See the battle':'See the helpers'}</button>`:r.spot>=0?`<button data-go="${r.spot}">See the border</button>`:''}${war?'':`<button data-tie="${k}" data-do="kind"${used?' disabled':''}>Bring closer</button><button data-tie="${k}" data-do="cruel"${used?' disabled':''}>Stir up trouble</button>`}${G.war.can(r)?`<button data-tie="${k}" data-do="war" class="${open===k?'on':''}">${open===k?'Yes, start a war':'Start a war'}</button>`:''}${r.st==='ally'&&!r.g&&!G.war.of(r.a)&&!G.war.of(r.b)?`<button data-tie="${k}" data-do="join" class="${open===k?'on':''}">${open===k?'Yes, make them one country':'Join into one'}</button>`:''}</div></div>`}).join('')}
// what stands at each border: used by both views
const spots=()=>{const out=[];for(const r of ties()){if(!land(r.a)||!land(r.b))continue;const g=r.g,w=g&&AWAY(g);const at=G.war.at(r.a,r.b);if(r.spot>=0&&(r.st!=='calm'||g&&!w)&&!(at&&S.wars[0].A))out.push(w||at?{...r,g:null,st:at?'war':r.st}:r);if(w)out.push({a:r.a,b:r.b,spot:g.s,st:g.k==='raid'?'feud':'ally',g:null})}return out.concat(G.war.spots())};
const shares=r=>sides(scan().get(tk(r)))>=3;
// a saved world can come from anywhere, so check it
function load(){if(!Array.isArray(S.ties))S.ties=[];S.ties=S.ties.filter(r=>r&&land(r.a)&&land(r.b)&&r.a<r.b);for(const r of S.ties){r.mood=clamp(+r.mood||0,-100,100);if(!['calm','ally','feud'].includes(r.st))r.st='calm';if(!(r.spot>=0&&r.spot<N))r.spot=-1;if(r.g&&!(r.g.s>=0&&r.g.s<N&&NEED[r.g.k]))r.g=null;if(r.g&&AWAY(r.g)&&(!G.townById(r.g.to)||r.g.from!==r.a&&r.g.from!==r.b))r.g=null;r.g=r.g||null;r.shift=clamp(+r.shift||0,-7,7)}seenVer=-1}
return {shares,tilesAt,bit,crew,send,goers,day,tick,march,text,html,nudge,ordeal,posts,spots,load,tie,byKey,land,scan,gather,ally,feud,union,join,turn,tug,isFeud:(a,b)=>{const r=tie(a,b);return !!r&&r.st==='feud'||G.war.at(a,b)},isAlly:(a,b)=>{const r=tie(a,b);return !!r&&r.st==='ally'}};
};
