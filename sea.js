// Ships. A place that knows boats sends settlers over the open sea, all the way to a far shore, where they found a new place
// or join people who sailed before them. Everything is on one round map, so a ship can also sail off one side and come in on the other.
'use strict';
globalThis.PVSea=function(G){
const {W,H,S,geo:{wx,wd,hyp,idx,we,ea},K:{WA,BR}}=G,N=W*H,rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0];
const X=i=>i%W+.5,Y=i=>((i/W)|0)+.5,far=(i,j)=>hyp(i%W-j%W,((i/W)|0)-((j/W)|0));
const CREW=10,KNOTS=8,ROOM=250; // people on a ship, tiles an hour, how much land is worth settling
const ships=()=>Array.isArray(S.ships)?S.ships:(S.ships=[]),folk=n=>n+(n===1?' person':' people');

// ---------- which water is the open sea, and which land is which ----------
const SEA=new Uint8Array(N),LM=new Int32Array(N),D=new Int32Array(N),P=new Int32Array(N),QU=new Int32Array(N);let size=[0],mapAt=-1;
const wet=i=>G.ter[i]===WA||G.ter[i]===BR,near4=i=>[we(i),ea(i),i-W,i+W];
function survey(fresh){
  const k=S.day*24+(S.time|0);if(!fresh&&mapAt===k)return;mapAt=k;
  SEA.fill(0);LM.fill(0);size=[0];let sea=0,most=0,id=0;const flood=(s,ok,mark,at)=>{let n=0;QU[n++]=s;mark[s]=at;for(let k=0;k<n;k++){const u=QU[k];for(const j of near4(u))if(j>=0&&j<N&&!mark[j]&&ok(j)){mark[j]=at;QU[n++]=j}}return n};
  const lake=new Int32Array(N);for(let i=0;i<N;i++)if(!lake[i]&&wet(i)){const n=flood(i,wet,lake,++id);if(n>most){most=n;sea=id}}
  for(let i=0;i<N;i++)if(lake[i]===sea&&sea)SEA[i]=1;
  const dry=j=>!lake[j]&&G.pass(j);for(let i=0;i<N;i++)if(!LM[i]&&dry(i))size.push(flood(i,dry,LM,size.length))}
// every way over the water from one spot: how far, and the tile before
function chart(from,to=-1){
  D.fill(-1);let n=0;D[from]=0;P[from]=-1;QU[n++]=from;
  for(let k=0;k<n;k++){const u=QU[k],x=u%W,y=(u/W)|0;if(u===to)return true;
    for(let d=0;d<8;d++){const b=y+[0,0,1,-1,1,-1,1,-1][d];if(b<0||b>=H)continue;const j=idx(x+[1,-1,0,0,1,1,-1,-1][d],b);
      if(D[j]>=0||!wet(j)||d>3&&(!wet(y*W+j%W)||!wet(b*W+x)))continue;D[j]=D[u]+1;P[j]=u;QU[n++]=j}}
  return to<0||D[to]>=0}
// a straight line over the water, tile by tile, or nothing if land is in the way
function line(a,b){
  const x=a%W,y=(a/W)|0,dx=wd(b%W-x),dy=((b/W)|0)-y,n=Math.max(Math.abs(dx),Math.abs(dy)),L=[];
  for(let k=1;k<=n;k++){const i=idx(Math.round(x+dx*k/n),Math.round(y+dy*k/n));if(!wet(i))return null;L.push(i)}return L}
function course(from,to){ // the way there, with the zigzags pulled straight
  if(!chart(from,to))return null;const p=[];for(let i=to,g=0;i>=0&&g++<N;i=P[i])p.push(i);p.reverse();
  const out=[p[0]];for(let k=0;k<p.length-1;){let j=Math.min(p.length-1,k+56),L=null;for(;j>k+1;j-=3)if(L=line(p[k],p[j]))break;if(!L){j=k+1;L=[p[j]]}out.push(...L);k=j}
  return out}
// where a ship can lie near a place: the water tile, and the shore beside it
function berth(t,r=15){
  let best=null,bv=1e9;const cx=t.c%W,cy=(t.c/W)|0;
  for(let y=Math.max(1,cy-r);y<=Math.min(H-2,cy+r);y++)for(let x=cx-r;x<=cx+r;x++){const i=idx(x,y);if(!SEA[i]||G.ter[i]!==WA)continue;
    for(const j of near4(i)){if(!G.pass(j)||t.hf[j]===Infinity)continue;const e=Math.hypot(x-cx,y-cy)+(G.struct[j]===G.K.S_DOCK?-6:0);if(e<bv){bv=e;best={w:i,d:j}}}}
  return best}
const waterBy=j=>near4(j).find(i=>i>=0&&i<N&&SEA[i]&&G.ter[i]===WA);

// ---------- who can go ----------
const ready=t=>t.founded&&G.has(t,'boats')&&t.pop>=16;
let plan=null,planAt=-1;
function harbor(fresh){ // the best place to sail from. people from inland walk to the coast and go aboard there
  const k=S.day*24+(S.time|0);if(!fresh&&planAt===k)return plan;planAt=k;plan=null;
  const T=G.towns.filter(ready).sort((a,b)=>b.pop+b.stage*20-a.pop-a.stage*20);if(!T.length)return null;survey(fresh);
  // the big places first, but everyone gets a turn
  const last=S.lastPort||0;T.sort((a,b)=>(a.id===last)-(b.id===last));
  for(const t of T){const b=berth(t);if(b)return plan={t,...b}}
  for(const t of T.slice(0,3)){const d=G.shore(t.c,i=>G.pass(i)&&waterBy(i)!==undefined);if(d>=0)return plan={t,w:waterBy(d),d}}
  return null}
const out=()=>ships().filter(s=>s.st==='load'||s.st==='out');
function why(){ // what stops a ship from leaving, in words, or nothing
  if(ships().some(s=>s.st==='load'))return 'A ship is taking people aboard right now.';if(out().length>2)return 'Three ships are out at sea right now.';
  if(!G.towns.some(t=>t.founded&&G.has(t,'boats')))return 'No place here knows how to build boats yet. They think of it once they fish and build with wood. The Sage gift can help.';
  if(!G.towns.some(ready))return 'The places with boats are too small. One needs at least 16 people.';
  return harbor()?'':'No place with boats can reach the open sea.'}
// where to: a shore with room for a village, on land these people can't walk to. x0 and x1 keep it to one side of the globe
function shoreFor(from,home,x0=0,x1=W){
  const own=G.towns.map(t=>t.c),C=[];for(let i=W;i<N-W;i++)if(SEA[i]&&D[i]>0&&i%W>=x0&&i%W<x1)for(const j of near4(i))if(LM[j]&&size[LM[j]]>=ROOM&&LM[j]!==home){C.push(i,j);break}
  let best=null,bv=-1e9;const taken=new Set(own.map(c=>LM[c]));
  for(let k=0,g=0;C.length&&k<12&&g<400;g++){const q=((Math.random()*C.length/2)|0)*2,i=C[q],j=C[q+1];if(own.some(c=>far(c,j)<26))continue;k++;const c=G.site(j);if(c<0||LM[c]!==LM[j]||own.some(o=>far(o,c)<22))continue;
    const v=Math.min(4000,G.room(c))/500-far(c,j)*.12+rnd(0,3)+(taken.has(LM[j])?0:3)-D[i]*.012;if(v>bv){bv=v;best={w:i,d:j,c}}}
  return best}
function goal(h){ // new land, or now and then the people who went before
  chart(h.w);const home=LM[h.d],kin=kinOf(h.t).name,room=G.towns.length<G.max-2;
  const over=G.towns.filter(t=>t.founded&&LM[t.c]!==home&&t.id!==h.t.id),mine=over.filter(t=>t.kin&&t.kin.name===kin||G.landOf(t)&&G.landOf(t).name===kin);
  if(room&&!(mine.length&&Math.random()<.3)){const b=shoreFor(h.w,home)||shoreFor(h.w,-1);if(b)return{...b,to:0}}
  for(const t of(mine.length?mine:over).sort((a,b)=>a.pop-b.pop).slice(0,6)){const b=berth(t,22);if(b&&D[b.w]>0)return{...b,c:-1,to:t.id}}
  return null}
function crew(t,n){
  const ok=p=>!p.trip&&!p.held&&!p.dead&&!p.sick&&p.health>50&&!p.hero&&!(p.id===(G.sel&&G.sel.id)),mem=G.people.filter(p=>p.town===t),A=mem.filter(p=>ok(p)&&p.age>=14&&p.age<44),out=[],add=p=>{if(p&&out.length<n&&!out.includes(p)&&ok(p)&&!p.carry)out.push(p)};
  A.sort((a,b)=>(b.partner?1:0)-(a.partner?1:0)+(a.age-b.age)*.02+rnd(-.4,.4));
  for(const p of A){if(out.length>=n)break;if(out.includes(p))continue;const q=p.partner&&G.byId(p.partner);add(p);if(q&&q.town===t)add(q);let c=0;for(const id of p.kids||[]){const k=G.byId(id);if(k&&k.town===t&&k.age<14&&c<2){c++;add(k)}}}
  return out}
function sendShip(){
  if(why())return false;const h=harbor(true);if(!h)return false;const t=h.t,n=Math.min(CREW,Math.floor(t.pop*.4)),C=crew(t,n);if(C.length<4)return false;
  const g=goal(h);if(!g)return false;const T=g.to?G.townById(g.to):null;
  const id=S.nextId++,s={id,st:'load',from:t.id,town:t.name,kin:kinOf(t),b:h.w,d:h.d,e:g.w,f:g.d,c:g.c,to:g.to,x:X(h.w),y:Y(h.w),yaw:Math.atan2(wd(X(h.w)-X(h.d)),Y(h.w)-Y(h.d))+1.57,t:0,n:C.length,ppl:[],p:null,pi:0,tech:t.tech.slice(),col:G.flagCol(t)};
  ships().push(s);S.lastPort=t.id;C.forEach((p,k)=>{G.endTask(p);p.inHouse=false;p.scared=0;p.trip=G.asTrip({from:t.id,to:t.id,k:'ship',g:id,x:h.d,n:k,re:k*.15})});
  const w=Math.min(t.wood*.4,80),f=Math.min(t.food*.35,140);t.wood-=w;t.food-=f;s.wood=Math.round(w)+20;s.food=Math.round(f)+40;S.lastShip=S.day;
  const msg=t.name+(T?' is sending a ship to '+T.name:' is sending a ship to settle a far shore');G.notify(msg,'ship',h.d);G.tl(msg,'land');G.log(t,'Sent a ship across the sea');return true}
const kinOf=t=>{const L=G.landOf(t);return L?{name:L.name,col:L.col}:{name:t.name,col:t.col}};

// ---------- people on their way to the ship ----------
function walk(a,dt){
  const T=a.trip,s=ships().find(q=>q.id===T.g&&q.st==='load'),home=G.townById(T.from),boat=G.has(home,'boats');
  if(!s&&T.st!=='back'){T.st='back';T.miss=0;T.re=0;a.path=null}
  const goal=T.st==='go'?T.x:home.c;
  if(!a.path){if(a.ti===goal)a.path=[];else{if(T.t<T.re)return;const p=G.route(a.ti,goal,9000)||(boat?G.wayTo(a.ti,goal,true):null);
      if(!p){T.re=T.t+2;if(++T.miss>3){if(T.st==='go'){if(s)s.n--;T.st='back';T.miss=0}else G.endTrip(a)}return}a.path=p}a.pi=0;a.nx=-1}
  if(a.pi<a.path.length){const k=G.walk(a,a.path[a.pi],dt,boat);if(k==='blocked'){a.path=null;T.re=T.t+.3;if(++T.miss>12){if(T.st==='go'&&s)s.n--;G.endTrip(a)}return}if(k)a.pi++;if(a.pi<a.path.length)return}
  a.path=null;if(T.st==='go'){s.ppl.push(pack(a));G.leave(a)}else G.endTrip(a)}
const text=p=>p.trip.st==='back'?'On the way home from the shore':(s=>s&&s.to&&G.townById(s.to)?'Going aboard a ship for '+G.townById(s.to).name:'Going aboard a ship for a far shore')(ships().find(q=>q.id===p.trip.g));
const pack=p=>({id:p.id,name:p.name,age:p.age,life:p.life,shirt:p.shirt,skin:p.skin,hair:p.hair,fam:p.fam,traits:(p.traits||[]).slice(),immune:p.immune||0,health:Math.max(60,p.health),partner:p.partner,parents:(p.parents||[]).slice(),kids:(p.kids||[]).slice()});
function unload(list,t,at){ // everyone gets a new number in the new land, and keeps the family that came along
  const m=new Map(),made=[];for(const q of list){const i=G.near(at),p=G.person(i,t,+q.age||20);for(const k of['name','life','shirt','skin','hair','fam','traits','immune','health'])if(q[k]!==undefined&&q[k]!==null)p[k]=q[k];
    if(!Array.isArray(p.traits))p.traits=[];p.x+=rnd(-.3,.3);p.y+=rnd(-.3,.3);m.set(q.id,p.id);made.push([p,q])}
  const to=a=>(Array.isArray(a)?a:[]).map(i=>m.get(i)).filter(i=>i);for(const[p,q]of made){p.partner=m.get(q.partner)||null;p.parents=to(q.parents);p.kids=to(q.kids)}
  for(const[p]of made){const o=made.find(b=>b[0].id===p.partner);if(o)o[0].partner=p.id}
  return made.map(a=>a[0])}

// ---------- ships under way ----------
const drop=s=>{const k=S.ships.indexOf(s);if(k>=0)S.ships.splice(k,1)};
function home(s,why){drop(s);const t=G.townById(s.from);if(t){unload(s.ppl,t,s.d);t.wood+=s.wood;t.food+=s.food}else if(s.ppl.length){s.to=0;s.c=-1;s.f=s.d;land(s);return}G.notify('The ship from '+s.town+' stayed home: '+why,'ship',s.d)}
function tick(dt){
  if(!S.ships||!S.ships.length)return;
  for(const s of S.ships.slice()){s.t+=dt;
    if(s.st==='load'){const wait=G.people.some(p=>p.trip&&p.trip.g===s.id&&p.trip.k==='ship'&&p.trip.st==='go');
      if(wait&&s.t<60)continue;
      if(s.ppl.length<3){home(s,'too few people came aboard');continue}
      survey(true);s.p=wet(s.b)&&wet(s.e)?course(s.b,s.e):null;if(!s.p){home(s,'the way is shut');continue}
      s.pi=0;s.st='out';s.t=0;G.notify('The ship from '+s.town+' has set sail with '+folk(s.ppl.length),'ship',s.b);continue}
    let go=KNOTS*(s.tech&&s.tech.includes('steamships')?2:1)*Math.min(1,.35+s.t*.2)*dt;
    while(go>0&&s.pi<s.p.length){const q=Math.min(s.pi+1,s.p.length-1),j=s.p[q];
      // somebody put land in the way: find another way round, or go ashore right here
      if(!wet(j)){const i=s.p[s.pi],p=wet(i)&&wet(s.e)?course(i,s.e):null;if(p){s.p=p;s.pi=0;continue}s.f=near4(i).find(k=>k>=0&&k<N&&G.pass(k))??-1;s.c=-1;s.to=0;s.pi=s.p.length;break}
      const k=s.p[s.pi],tx=X(k)+wd(j%W-k%W)/2,ty=(Y(j)+Y(k))/2,dx=wd(tx-s.x),dy=ty-s.y,d=Math.hypot(dx,dy);
      if(d>.01){const a=Math.atan2(dx,dy),e=Math.atan2(Math.sin(a-s.yaw),Math.cos(a-s.yaw));s.yaw+=e*Math.min(1,dt*3+go*.35)}
      if(d<=go){s.x=wx(tx);s.y=ty;s.pi++;go-=d}else{s.x=wx(s.x+dx/d*go);s.y+=dy/d*go;go=0}}
    if(s.pi>=s.p.length){survey();land(s)}}}

// ---------- landing ----------
function land(s){
  drop(s);const n=s.ppl.length;let t=s.to?G.townById(s.to):null,at=s.f??-1;const T=G.towns.filter(q=>q.founded);
  if(!t&&T.length&&(G.towns.length>=G.max||T.some(q=>at>=0&&far(q.c,at)<16)))t=T.reduce((a,b)=>far(b.c,Math.max(at,0))<far(a.c,Math.max(at,0))?b:a);
  if(t){if(at<0||!G.pass(at)||t.hf[at]===Infinity&&far(at,t.c)>3)at=t.c;unload(s.ppl,t,at);t.food+=s.food;t.wood+=s.wood;const x=G.share({tech:s.tech},t);
    const m=(s.town?'A ship from '+s.town+' brought ':'')+folk(n)+' to '+t.name+(x?', and they know '+x.toLowerCase():'');G.notify(m,'ship',t.c);G.tl(m,'land');G.log(t,folk(n)+' came by ship');return t}
  if(at<0||!G.pass(at))at=G.near(at>=0?at:(H>>1)*W+(W>>1));let c=s.c>=0&&G.pass(s.c)&&!G.struct[s.c]?s.c:G.site(at);if(c<0)c=at;
  t=G.town(c,{tech:s.tech});t.food=s.food;t.wood=s.wood;t.kin=s.kin;const nm=s.town&&'New '+s.town.replace(/^New /,'');if(nm&&!t.old&&!G.towns.some(q=>q.name===nm))t.name=nm;
  unload(s.ppl,t,at);G.fields();const m=folk(n)+' from '+s.town+' stepped ashore on a far coast';G.notify(m,'flag',at);G.tl(m,'land');return t}
// people who were at sea when an older, flat world was opened: they land at once, on the side of the globe they were bound for
function bring(v,x0,to){
  survey(true);const kin=v.kin&&v.kin.name,side=G.towns.filter(t=>t.founded&&t.c%W>=x0&&t.c%W<x0+W/2),same=side.filter(t=>t.id===to||t.name===v.town||t.kin&&t.kin.name===kin||G.landOf(t)&&G.landOf(t).name===kin);
  const s={town:String(v.town||''),kin:v.kin,ppl:v.ppl,tech:Array.isArray(v.tech)?v.tech:[],food:+v.food||30,wood:+v.wood||10,to:to&&G.townById(to)?to:0,c:-1,f:-1};
  if(!s.to&&same.length)s.to=same[0].id;if(!s.to){D.fill(1);const b=shoreFor(0,0,x0,x0+W/2);if(b){s.c=b.c;s.f=b.d}else if(side.length)s.to=side[0].id}
  land(s)}

// ---------- once a day ----------
function day(){
  if(why())return;const first=!S.lastShip,big=G.people.length;if(first?big<110||S.day<12:S.day-S.lastShip<14)return;
  if(Math.random()<(first?.14:.09))sendShip()}

// ---------- the World sheet ----------
function html(esc){
  const w=why(),L=out();
  return `<h4>Across the sea</h4><p>${L.length?L.map(s=>`The ship from ${esc(s.town)} is ${s.st==='load'?'taking people aboard':'at sea with '+folk(s.ppl.length)}.`).join(' '):w?'':'A ship can take settlers to a far shore.'}${w&&!L.some(s=>s.st==='load')?' '+esc(w):''}</p><div class="seg wrap">${w?'':'<button data-sea="send">Send a ship</button>'}${L.length?'<button data-sea="see">Follow a ship</button>':''}</div>`}
let seen=0;
function act(k){const L=out();if(k==='see'){const s=L[seen++%(L.length||1)];return s?{id:s.id,x:s.x,y:s.y}:true}
  if(sendShip()){const s=S.ships[S.ships.length-1];return{id:s.id,x:s.x,y:s.y}}G.notify('Not enough people are free to go right now. Try again in a while','ship',-1);return true}

// ---------- saving. A saved world can come from anywhere, so check it ----------
const spot=i=>i>=0&&i<N;
function load(){S.ships=ships().filter(s=>s&&Array.isArray(s.ppl)&&isFinite(s.x)&&isFinite(s.y)&&spot(s.b)&&spot(s.d)&&spot(s.e)&&(s.st==='load'||s.st==='out'&&Array.isArray(s.p)&&s.p.length&&s.p.every(spot)));planAt=mapAt=-1}
function clear(){planAt=mapAt=-1}
return{tick,day,walk,text,html,act,load,clear,bring,send:sendShip,why,survey,harbor,goal,course,get SEA(){return SEA},get LM(){return LM},get size(){return size},get list(){return ships()}}};
