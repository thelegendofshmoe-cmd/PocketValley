// Ages. After the first inventions a city can work out iron, then steam, then electric light, and everything that follows from them:
// castles and windmills, factories and railways, cars and planes. Each country gets there in its own time, so one can run trains while its neighbor still carries spears.
'use strict';
globalThis.PVAges=function(G){
const {geo:{wx,wd,hyp,idx},W,H,S,RAIL,K:{WA,MO,FO,HI,FA,RU,BR,S_DOCK,S_TEMPLE,S_CENTER,S_MILL,S_KEEP,S_FACT,S_STATION,S_POWER,S_HOSP,S_AIR,S_PAD,P_MILL,P_KEEP,P_FACT,P_STATION,P_POWER,P_HOSP,P_AIR,P_PAD}}=G,N=W*H;
const rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,luck=p=>Math.random()<p,X=i=>i%W+.5,Y=i=>((i/W)|0)+.5,far=(i,j)=>hyp(i%W-j%W,((i/W)|0)-((j/W)|0));
const NAMES=['Simple tools','Iron age','Steam age','Electric age'],has=G.has;
const TRAIN=24,FLY=40,REACH=95,CAR=2.1; // tiles an hour, tiles an hour, the longest railway line, how much faster a car is than a walk
const era=t=>!t?0:has(t,'electricity')?3:has(t,'steam')?2:has(t,'iron')?1:0;
const landEra=L=>{let e=0;for(const t of G.towns)if(t.land===L.id)e=Math.max(e,era(t));return e};
const sites=(t,s)=>G.sites(t).filter(i=>G.struct[i]===s&&!G.war.broken(i));
const works=(t,s)=>G.count(t,s)>0&&sites(t,s).length>0;

// ---------- who can work out what ----------
// Iron takes a town, steam and electric light take a city. Everything after that can also be learned from someone who knows it
const can=(t,x)=>x.id==='starships'&&!G.far(t)?false:x.age===1?t.stage>0:t.stage===2;
const KEYS={iron:1,steam:2,electricity:3},WHAT=['','with metal tools, windmills and castles','with factories, trains and steamships','with city lights, cars and planes'];
function learned(t,x){ // true when this is the start of an age and has been announced
  const e=KEYS[x.id];if(!e)return false;const L=G.landOf(t),o=L||t;if((o.era||0)>=e)return true;o.era=e;const first=!(S.seen&&S.seen['age'+e]);if(first){S.seen=S.seen||{};S.seen['age'+e]=1}
  const who=L?L.name:t.name;G.notify((first?'The '+NAMES[e]+' begins! ':'')+who+(first?' is first, '+WHAT[e]+' to come':' has entered the '+NAMES[e]),'age'+e,t.c);G.tl(who+' entered the '+NAMES[e]+(first?', before anyone else':''),'idea');return true}
function spread(){ // inside a country the leading place passes on what it knows, faster along a railway
  for(const L of S.lands){const M=G.towns.filter(t=>t.land===L.id&&t.founded);let lead=null,b=0;for(const t of M){const n=G.TECH.reduce((s,x)=>s+(x.age&&has(t,x.id)?1:0),0);if(n>b){b=n;lead=t}}
    L.era=Math.max(L.era||0,era(lead));if(!lead)continue;
    for(const t of M)if(t!==lead&&t.pop>=8&&luck(joined(t,lead)?.5:.2)){const x=G.TECH.find(x=>x.age&&!has(t,x.id)&&has(lead,x.id)&&x.req.every(r=>has(t,r)));if(x){G.learn(t,x);G.log(t,lead.name+' showed them '+x.name.toLowerCase())}}}}

// ---------- electric light ----------
const LIT=new Set();
function power(){ // a power station lights its own place, and every place of the same country within reach that knows how
  LIT.clear();const P=G.towns.filter(t=>has(t,'electricity')&&works(t,S_POWER));
  for(const t of G.towns){if(t.founded&&has(t,'electricity')&&P.some(q=>q===t||q.land&&q.land===t.land&&far(q.c,t.c)<REACH))LIT.add(t.id);t.cars=LIT.has(t.id)&&has(t,'cars')}}
const lit=t=>!!t&&LIT.has(t.id);

// ---------- what gets built ----------
// two by two tiles of open ground, not on a street, as near as it goes
function lot(t,r0,r1,n,want){
  const cx=t.c%W,cy=(t.c/W)|0;let best=null,bv=1e9;
  for(let y=-r1;y<=r1;y++)for(let x=-r1;x<=r1;x++){const d=Math.max(Math.abs(x),Math.abs(y));if(d<r0||d>r1)continue;const q=[];let v=d+Math.random()*2.5,ok=true;
    for(let k=0;k<n&&ok;k++){const yy=cy+y+(k>>1);if(yy<2||yy>H-3){ok=false;break}const j=idx(cx+x+(k&1),yy);if(!G.open(t,j)||!(t.hf[j]<60)){ok=false;break}q.push(j);if(want)v+=want(j)}
    if(ok&&v<bv){bv=v;best=q}}
  return best}
function build(t,type,q,wood,msg){if(!q)return false;if(q.length>1)G.block(t,type,wood,q);else{G.plan1(t,type,q[0],wood)}if(msg)G.news('plan'+type,msg,'town',q[0]);return true}
const LIST=[[P_MILL,'mill'],[P_KEEP,'keep'],[P_FACT,'fact'],[P_STATION,'station'],[P_POWER,'power'],[P_HOSP,'hosp'],[P_AIR,'air'],[P_PAD,'pad']],BY=Object.fromEntries(LIST.map(q=>[q[1],q[0]]));
function plans(t){
  if(!era(t)||t.stage<1&&t.pop<14)return;for(const[p]of LIST)if(G.pending(t,p))return;const w=t.wood,n=s=>G.count(t,s),st=t.stage;
  if(has(t,'electricity')&&st===2&&w>=50&&!n(S_POWER)&&build(t,P_POWER,lot(t,7,17,4),45,t.name+' is building a power station'))return;
  if(has(t,'factories')&&st===2&&w>=50&&n(S_FACT)<1+(t.pop>=85?1:0)&&build(t,P_FACT,lot(t,6,16,4),45,t.name+' is building a factory'))return;
  if(has(t,'railways')&&st>=1&&w>=30&&!n(S_STATION)&&partner(t)&&build(t,P_STATION,lot(t,4,14,1,j=>G.ter[j]===HI?3:0),25,t.name+' is building a railway station'))return;
  if(has(t,'medicine')&&st>=1&&w>=40&&!n(S_HOSP)&&build(t,P_HOSP,lot(t,2,13,1),35,t.name+' is building a hospital'))return;
  if(has(t,'mills')&&w>=25&&n(S_MILL)<Math.min(3,Math.ceil(t.pop/30))&&G.fields(t)>2&&build(t,P_MILL,lot(t,4,15,1,j=>G.ter[j]===HI?-1:0),20,t.name+' is building a windmill'))return;
  if(G.moonshot(t)&&build(t,P_PAD,lot(t,8,20,4,j=>G.ter[j]===HI?3:0),55,t.name+' is building a launch pad'))return;
  if(has(t,'planes')&&st===2&&lit(t)&&w>=50&&!n(S_AIR)&&build(t,P_AIR,lot(t,8,18,4,j=>G.ter[j]===HI?3:0),40,t.name+' is laying out an airfield'))return;
  if(has(t,'castles')&&st>=1&&w>=50&&!n(S_KEEP)&&build(t,P_KEEP,lot(t,5,14,4,j=>G.ter[j]===HI?-.6:0),45,t.name+' is raising a castle'))return}
const DONE={[P_MILL]:[S_MILL,'a windmill'],[P_KEEP]:[S_KEEP,'a castle'],[P_FACT]:[S_FACT,'a factory'],[P_STATION]:[S_STATION,'a railway station'],[P_POWER]:[S_POWER,'a power station'],[P_HOSP]:[S_HOSP,'a hospital'],[P_AIR]:[S_AIR,'an airfield'],[P_PAD]:[S_PAD,'a launch pad']};
function built(t,type,i){const d=DONE[type];if(!d)return 0;G.log(t,'Built '+d[1]);if(type!==P_MILL&&type!==P_STATION)G.tl(t.name+' built '+d[1],'build');
  if(type===P_POWER)G.news('built'+type,'The lights came on in '+t.name,'age3',i);else G.news('built'+type,t.name+' finished '+d[1],'town',i);return d[0]}

// ---------- what it does for them ----------
const work=t=>!t?1:(has(t,'iron')?1.2:1)*(t.fx?1.35:1)*(lit(t)?1.1:1);
const harvest=t=>1+(t.mx?.3:0)+(t.fx?.3:0)+(lit(t)?.3:0);
// every country has its own bent for inventing, so one can be an age or two ahead of the next
function bent(L){if(!(L.bent>0))L.bent=.3+Math.random()*1.5;return L.bent}
const brains=t=>{const L=G.landOf(t);return(L?has(t,'iron')||t.tech.length>=14?bent(L):1:.8)*(t.fx?1.1:1)*(lit(t)?1.2:1)};
const care=t=>!!t&&!!t.hx;
const arms=t=>(has(t,'iron')?.15:0)+(has(t,'armor')?.4:0)+(t.fx?.6:0)+(has(t,'planes')&&lit(t)?.9:0);
const wall=t=>works(t,S_KEEP)?.3:0;
function flags(){for(const t of G.towns){t.mx=works(t,S_MILL)?1:0;t.fx=works(t,S_FACT)?1:0;t.hx=works(t,S_HOSP)?1:0}}

// ---------- railways ----------
const lines=()=>Array.isArray(S.rails)?S.rails:(S.rails=[]);
const friends=(a,b)=>!!a.land&&(a.land===b.land||G.borders.isAlly(a.land,b.land));
const linked=(a,b)=>lines().some(r=>r.n>=r.p.length&&(r.a===a.id&&r.b===b.id||r.a===b.id&&r.b===a.id));
function group(t){const g=new Set([t.id]);for(let go=true;go;){go=false;for(const r of lines())if(r.n>=r.p.length&&g.has(r.a)!==g.has(r.b)){g.add(r.a);g.add(r.b);go=true}}return g}
const joined=(a,b)=>lines().length>0&&group(a).has(b.id);
const partner=t=>G.towns.some(q=>q!==t&&q.founded&&q.stage>0&&friends(t,q)&&far(q.c,t.c)<REACH&&has(q,'railways'));
const ground=j=>{const b=G.ter[j],y=(j/W)|0;if(y<3||y>H-4||b===BR)return Infinity;if(G.struct[j]||G.plan[j])return Infinity;return RAIL[j]?.8:b===MO?4.5:b===WA?4:b===HI?1.7:b===FA?2.2:b===FO?1.3:G.road[j]?1.6:1};
function lay(){ // once a day: the nearest two stations of a country that no train joins yet
  const T=G.towns.filter(t=>t.founded&&works(t,S_STATION)),R=lines();if(T.length<2)return;
  const deg=t=>R.filter(r=>r.a===t.id||r.b===t.id).length;let best=null,bd=REACH;
  for(const a of T)for(const b of T){if(a.id>=b.id||!friends(a,b)||deg(a)>2||deg(b)>2)continue;const d=far(a.c,b.c);if(d>=bd||R.some(r=>r.n<r.p.length&&(r.a===a.id||r.b===a.id||r.a===b.id||r.b===b.id))||joined(a,b)||(S.noRail||{})[a.id+'-'+b.id]>S.day)continue;bd=d;best=[a,b]}
  if(!best)return;const[a,b]=best,s=sites(a,S_STATION)[0],e=sites(b,S_STATION)[0],p=G.dig(s,e,j=>j===s||j===e?1:ground(j),bd*3.2+60);
  if(!p){S.noRail=S.noRail||{};S.noRail[a.id+'-'+b.id]=S.day+12;return}
  p.unshift(s);R.push({id:S.nextId++,a:a.id,b:b.id,p,n:1,x:0,d:1,w:0});G.log(a,'Started a railway to '+b.name);G.log(b,'Started a railway to '+a.name);G.news('rail1',a.name+' and '+b.name+' are laying a railway','train',s)}
function grow(){ // both ends pay for the track and lay a few tiles an hour
  for(const r of lines())if(r.n<r.p.length){const a=G.townById(r.a),b=G.townById(r.b);if(!a||!b)continue;r.f=(r.f||0)+(a.wood+b.wood>30?1.8:.6);
    while(r.f>=1&&r.n<r.p.length){r.f--;const j=r.p[r.n++];const t=a.wood>b.wood?a:b;t.wood=Math.max(0,t.wood-.25);if(!G.struct[j]){RAIL[j]=1;G.track(j)}}
    if(r.n>=r.p.length){r.x=0;r.d=1;r.w=1;G.tl('A railway joined '+a.name+' and '+b.name,'build');G.log(a,'The railway to '+b.name+' is open');G.log(b,'The railway to '+a.name+' is open');G.news('rail2','The first train runs from '+a.name+' to '+b.name,'train',r.p[0])}}}
function mark(){RAIL.fill(0);for(const r of lines())for(let k=1;k<Math.min(r.n,r.p.length-1);k++)RAIL[r.p[k]]=1}
function check(){ // a line that lost a station, or that something was built or broken on, is given up and laid again later
  const R=lines(),keep=R.filter(r=>{const a=G.townById(r.a),b=G.townById(r.b),L=r.p.length;return a&&b&&G.struct[r.p[0]]===S_STATION&&G.struct[r.p[L-1]]===S_STATION&&!r.p.some((j,k)=>k>0&&k<L-1&&G.struct[j])});
  if(keep.length!==R.length){S.rails=keep;mark()}}
const running=r=>{const a=G.townById(r.a),b=G.townById(r.b);return r.n>=r.p.length&&!!a&&!!b&&friends(a,b)};
const GOODS=['food','wood','stone'];
function trains(dt){
  for(const r of lines()){if(r.n<r.p.length)continue;const a=G.townById(r.a),b=G.townById(r.b);if(!a||!b||!friends(a,b)){r.stop=1;continue}r.stop=0;
    if(r.w>0){r.w-=dt;if(r.w<=0){const f=r.d>0?a:b,t=r.d>0?b:a;r.g='';let bv=6;for(const g of GOODS){const v=(f[g]/Math.max(8,f.pop)-t[g]/Math.max(8,t.pop))*Math.min(f.pop,t.pop)*.35;if(v>bv){bv=v;r.g=g}}r.m=r.g?Math.floor(Math.min(60,bv)):0;if(r.g)f[r.g]-=r.m}continue}
    const L=r.p.length-1;r.x+=r.d*TRAIN*dt*clamp(.25+Math.min(r.x,L-r.x)/5,.25,1);
    if(r.d>0&&r.x>=L||r.d<0&&r.x<=0){r.x=r.d>0?L:0;const t=r.d>0?b:a;if(r.g)t[r.g]+=r.m;r.g='';r.m=0;t.tb=Math.max(t.tb||0,20);r.d=-r.d;r.w=rnd(.7,1.3)}}}

// ---------- planes ----------
let planes=[];
function fly(dt){
  for(const o of planes){
    if(o.w>0){o.w-=dt;if(o.w<=0){const g=target(o);if(!g){o.w=2;continue}o.b=g.i;o.land=g.land;o.q=0;o.dx=wd(X(g.i)-o.x);o.dy=Y(g.i)-o.y;o.D=Math.max(4,Math.hypot(o.dx,o.dy));o.sx=o.x;o.sy=o.y}continue}
    const h0=o.h0||0;o.q=Math.min(1,o.q+FLY*dt*clamp(.3+Math.min(o.q*o.D,o.land?(1-o.q)*o.D:9)/7,.3,1)/o.D);o.x=wx(o.sx+o.dx*o.q);o.y=o.sy+o.dy*o.q;
    const up=Math.min(1,h0+o.q*o.D/9),dn=o.land?Math.min(1,(1-o.q)*o.D/9):1;o.h=5.2*Math.min(up,dn);o.yaw=Math.atan2(o.dx,o.dy);
    if(o.q>=1){if(o.land){o.h0=0;o.w=rnd(1.5,4);const a=G.townById(o.t),b=G.townById(G.structTown[o.b]);if(a&&b&&a!==b){b.tb=Math.max(b.tb||0,20);if(a.land!==b.land)for(const r of S.ties||[])if(r.a===a.land&&r.b===b.land||r.a===b.land&&r.b===a.land)r.mood=Math.min(100,r.mood+.5)}}else{o.h0=1;o.w=.001}}}}
function target(o){const a=G.townById(o.t);if(!a)return null;const F=[];for(const t of G.towns)if(t.founded&&!G.war.at(a.land,t.land))for(const i of G.sites(t))if(G.struct[i]===S_AIR&&!G.war.broken(i)&&i!==o.b)F.push(i);
  const near=F.filter(i=>far(i,o.i)<320);if(o.h0){return{i:o.i,land:1}} // back home after a look around
  if(near.length&&luck(.8))return{i:near[(Math.random()*near.length)|0],land:1};
  const V=G.towns.filter(t=>t.founded&&t!==a&&far(t.c,a.c)<110);if(V.length)return{i:V[(Math.random()*V.length)|0].c,land:0};return{i:idx((o.i%W)+(rnd(-40,40)|0),clamp(((o.i/W)|0)+(rnd(-40,40)|0),6,H-7)),land:0}}
function fleet(){ // one plane for every airfield
  const want=[];for(const t of G.towns)if(t.founded&&lit(t))for(const i of G.sites(t))if(G.struct[i]===S_AIR&&!G.war.broken(i))want.push([t.id,i]);
  planes=planes.filter(o=>want.some(q=>q[1]===o.i));for(const[t,i]of want.slice(0,14))if(!planes.some(o=>o.i===i))planes.push({id:i,t,i,b:i,x:X(i)+.5,y:Y(i)+.5,h:0,h0:0,q:0,w:rnd(.5,3),yaw:1.57})}

// ---------- time ----------
function tick(dt){if(lines().length)trains(dt);if(planes.length)fly(dt)}
function hour(){flags();power();if(lines().length)grow();fleet()}
function day(){check();spread();lay()}
function load(){const ok=i=>Number.isInteger(i)&&i>=0&&i<N;S.rails=lines().filter(r=>r&&Array.isArray(r.p)&&r.p.length>1&&r.p.every(ok)&&isFinite(r.x)&&isFinite(r.n));for(const r of S.rails)r.x=clamp(r.x,0,r.p.length-1);planes=[];mark();G.reindex();flags();power();fleet()}
const spotOf=(p,x)=>{const k=clamp(Math.floor(x),0,p.length-1),q=Math.min(p.length-1,k+1),f=x-k;return{x:wx(X(p[k])+wd(X(p[q])-X(p[k]))*f),y:Y(p[k])+(Y(p[q])-Y(p[k]))*f}};
const at=id=>{const r=lines().find(r=>r.id===id);if(r)return spotOf(r.p,r.x);const o=planes.find(o=>o.id===id);return o||null};
// a line in World, and which train or plane to ride along with next
const html=()=>{const[n,m]=count();return n||m?`<h4>Trains and planes</h4><p>${[n?n+(n===1?' railway is':' railways are')+' running':'',m?m+(m===1?' plane is':' planes are')+' flying':''].filter(Boolean).join(' and ')}.</p><div class="seg wrap">${n?'<button data-ride="train">Follow a train</button>':''}${m?'<button data-ride="plane">Follow a plane</button>':''}</div>`:''};
let turn=0;
function ride(k){const L=k==='train'?lines().filter(running):planes;if(!L.length)return null;const o=L[(turn++)%L.length],p=at(o.id);return p&&{id:o.id,x:p.x,y:p.y}}
const wheels=a=>a.town&&a.town.cars&&a.age>=14&&(a.trip||(a.id*7919)%10<7)?CAR:1;
const count=()=>[lines().filter(r=>r.n>=r.p.length).length,planes.length];
return{era,landEra,can,learned,plans,built,BY,LIST,work,harvest,brains,care,arms,wall,lit,wheels,tick,hour,day,load,at,joined,html,ride,NAMES,name:e=>NAMES[e],count,get lines(){return lines()},get planes(){return planes},running}};
