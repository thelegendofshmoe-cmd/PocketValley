// New lands across the sea. A place that knows boats sends a ship with settlers, and there is a second map on the other side.
// Only one of the two maps runs at a time: the other rests as text inside the same save and waits for you.
// People, ideas and goods cross by ship. A ship bound for the resting land is kept in the mail until you go there.
'use strict';
globalThis.PVSea=function(G){
const {W,H,S,K:{WA,BR}}=G,N=W*H,rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0];
const X=i=>i%W+.5,Y=i=>((i/W)|0)+.5,far=(i,j)=>Math.hypot(i%W-j%W,((i/W)|0)-((j/W)|0));
const CREW=10,KNOTS=4.2,VOYAGE=14; // people on a ship, tiles an hour, hours out of sight
const none=()=>({at:0,name:'',mail:[],voy:[],rest:null,info:null});
let Q=none();
const ships=()=>Array.isArray(S.ships)?S.ships:(S.ships=[]),nameOf=k=>k?Q.name:'the old land',Cap=s=>s[0].toUpperCase()+s.slice(1);
const folk=n=>n+(n===1?' person':' people');

// ---------- open water: every water tile that leads off the map, and the next tile on the way out ----------
const D=new Int32Array(N),P=new Int32Array(N),QU=new Int32Array(N);
function chart(){
  D.fill(-1);let n=0;const ter=G.ter,wet=i=>ter[i]===WA||ter[i]===BR;
  const put=i=>{if(D[i]<0&&ter[i]===WA){D[i]=0;P[i]=-1;QU[n++]=i}};
  for(let x=0;x<W;x++){put(x);put(N-W+x)}for(let y=0;y<H;y++){put(y*W);put(y*W+W-1)}
  for(let k=0;k<n;k++){const u=QU[k],x=u%W,y=(u/W)|0;
    for(let d=0;d<8;d++){const a=x+[1,-1,0,0,1,1,-1,-1][d],b=y+[0,0,1,-1,1,-1,1,-1][d];if(a<0||b<0||a>=W||b>=H)continue;const j=b*W+a;
      if(D[j]>=0||!wet(j)||d>3&&(!wet(y*W+a)||!wet(b*W+x)))continue;D[j]=D[u]+1;P[j]=u;QU[n++]=j}}}
const wayOut=i=>{const p=[];for(let g=0;i>=0&&g++<N;i=P[i])p.push(i);return p};
// where a ship can lie near a place: the water tile, and the shore beside it
function berth(t,r=15){
  let best=null,bv=1e9;const cx=t.c%W,cy=(t.c/W)|0;
  for(let y=Math.max(0,cy-r);y<=Math.min(H-1,cy+r);y++)for(let x=Math.max(0,cx-r);x<=Math.min(W-1,cx+r);x++){const i=y*W+x;if(D[i]<0||G.ter[i]!==WA)continue;
    for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]]){const u=x+a,v=y+b;if(u<0||v<0||u>=W||v>=H)continue;const j=v*W+u;if(!G.pass(j)||t.hf[j]===Infinity)continue;const e=Math.hypot(x-cx,y-cy)+(G.struct[j]===G.K.S_DOCK?-6:0);if(e<bv){bv=e;best={w:i,d:j}}}}
  return best}

// ---------- who can go ----------
const ready=t=>t.founded&&G.has(t,'boats')&&t.pop>=16;
let plan=null,planAt=-1;
function harbor(fresh){ // the best place to sail from. where no water leads off the map they walk to its edge and sail from the far coast
  const k=S.day*24+(S.time|0);if(!fresh&&planAt===k)return plan;planAt=k;plan=null;
  const T=G.towns.filter(ready).sort((a,b)=>b.pop+b.stage*20-a.pop-a.stage*20);if(!T.length)return null;chart();
  for(const t of T){const b=berth(t);if(b)return plan={t,...b,land:0}}
  for(const t of T.slice(0,3)){const e=G.edge(t.c);if(e>=0)return plan={t,w:e,d:e,land:1}}
  return null}
const out=()=>ships().find(s=>s.st==='load'||s.st==='out');
function why(){ // what stops a ship from leaving, in words, or nothing
  if(out())return 'A ship is already getting under way.';if(Q.voy.length)return 'A ship is out at sea right now.';
  if(Q.mail.length>2)return 'Ships are already waiting to land there.';
  if(!G.towns.some(t=>t.founded&&G.has(t,'boats')))return 'No place here knows how to build boats yet. They think of it once they fish and build with wood. The Sage gift can help.';
  if(!G.towns.some(ready))return 'The places with boats are too small. One needs at least 16 people.';
  return harbor()?'':'No place with boats can reach the sea or the edge of the map.'}
function crew(t,n){
  const ok=p=>!p.trip&&!p.held&&!p.dead&&!p.sick&&p.health>50&&!p.hero&&!(p.id===(G.sel&&G.sel.id)),mem=G.people.filter(p=>p.town===t),A=mem.filter(p=>ok(p)&&p.age>=14&&p.age<44),out=[],add=p=>{if(p&&out.length<n&&!out.includes(p)&&ok(p)&&!p.carry)out.push(p)};
  A.sort((a,b)=>(b.partner?1:0)-(a.partner?1:0)+(a.age-b.age)*.02+rnd(-.4,.4));
  for(const p of A){if(out.length>=n)break;if(out.includes(p))continue;const q=p.partner&&G.byId(p.partner);add(p);if(q&&q.town===t)add(q);let c=0;for(const id of p.kids||[]){const k=G.byId(id);if(k&&k.town===t&&k.age<14&&c<2){c++;add(k)}}}
  return out}
function sendShip(){
  if(why())return false;const h=harbor(true);if(!h)return false;const t=h.t,n=Math.min(CREW,Math.floor(t.pop*.4)),C=crew(t,n);if(C.length<4)return false;
  const id=S.nextId++,s={id,st:'load',from:t.id,town:t.name,kin:kinOf(t),b:h.w,d:h.d,land:h.land,x:X(h.w),y:Y(h.w),yaw:h.land?0:Math.atan2(X(h.w)-X(h.d),Y(h.w)-Y(h.d))+1.57,t:0,n:C.length,ppl:[],p:null,pi:0,tech:t.tech.slice(),col:G.flagCol(t)};
  ships().push(s);C.forEach((p,k)=>{G.endTask(p);p.inHouse=false;p.scared=0;p.trip=G.asTrip({from:t.id,to:t.id,k:'ship',g:id,x:h.d,n:k,re:k*.15})});
  const w=Math.min(t.wood*.4,80),f=Math.min(t.food*.35,140);t.wood-=w;t.food-=f;s.wood=Math.round(w)+20;s.food=Math.round(f)+40;S.lastShip=S.day;
  const msg=t.name+(Q.name?' is sending a ship to '+nameOf(1-Q.at):' is sending a ship to look for new land');G.notify(msg,'ship',h.d);G.tl(msg,'land');G.log(t,'Sent a ship across the sea');return true}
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
const text=p=>p.trip.st==='back'?'On the way home from the shore':'Going aboard a ship for '+(Q.name?nameOf(1-Q.at):'new lands');
const pack=p=>({id:p.id,name:p.name,age:p.age,life:p.life,shirt:p.shirt,skin:p.skin,hair:p.hair,fam:p.fam,traits:(p.traits||[]).slice(),immune:p.immune||0,health:Math.max(60,p.health),partner:p.partner,parents:(p.parents||[]).slice(),kids:(p.kids||[]).slice()});
function unload(list,t,at){ // everyone gets a new number in the new land, and keeps the family that came along
  const m=new Map(),made=[];for(const q of list){const i=G.near(at),p=G.person(i,t,+q.age||20);for(const k of['name','life','shirt','skin','hair','fam','traits','immune','health'])if(q[k]!==undefined&&q[k]!==null)p[k]=q[k];
    if(!Array.isArray(p.traits))p.traits=[];p.x+=rnd(-.3,.3);p.y+=rnd(-.3,.3);m.set(q.id,p.id);made.push([p,q])}
  const to=a=>(Array.isArray(a)?a:[]).map(i=>m.get(i)).filter(i=>i);for(const[p,q]of made){p.partner=m.get(q.partner)||null;p.parents=to(q.parents);p.kids=to(q.kids)}
  for(const[p]of made){const o=made.find(b=>b[0].id===p.partner);if(o)o[0].partner=p.id}
  return made.map(a=>a[0])}

// ---------- ships under way ----------
function tick(dt){
  for(const v of Q.voy.slice()){v.t-=dt;if(v.t<=0){Q.voy.splice(Q.voy.indexOf(v),1);ashore(v)}}
  if(!S.ships||!S.ships.length)return;
  for(const s of S.ships.slice()){s.t+=dt;
    if(s.st==='load'){const wait=G.people.some(p=>p.trip&&p.trip.g===s.id&&p.trip.k==='ship'&&p.trip.st==='go');
      if(wait&&s.t<36)continue;
      if(s.ppl.length<3){drop(s);const t=G.townById(s.from);if(t){unload(s.ppl,t,s.d);t.wood+=s.wood;t.food+=s.food}G.notify('The ship from '+s.town+' stayed home: too few people came aboard','ship',s.d);continue}
      if(s.land){leave(s);continue}
      chart();if(D[s.b]<0){if(s.t<60)continue;leave(s);continue}
      s.p=wayOut(s.b);s.pi=0;s.st='out';G.notify('The ship from '+s.town+' has set sail with '+folk(s.ppl.length),'ship',s.b);continue}
    if(!Array.isArray(s.p)||!s.p.length){s.st==='in'?land(s):leave(s);continue}
    let go=KNOTS*Math.min(1,.35+s.t*.2)*dt;
    while(go>0&&s.pi<s.p.length){const j=s.p[Math.min(s.pi+1,s.p.length-1)],k=s.p[s.pi],tx=(X(j)+X(k))/2,ty=(Y(j)+Y(k))/2,dx=tx-s.x,dy=ty-s.y,d=Math.hypot(dx,dy);
      if(d>.01){const a=Math.atan2(dx,dy),e=Math.atan2(Math.sin(a-s.yaw),Math.cos(a-s.yaw));s.yaw+=e*Math.min(1,dt*3+go*.35)}
      if(d<=go){s.x=tx;s.y=ty;s.pi++;go-=d}else{s.x+=dx/d*go;s.y+=dy/d*go;go=0}}
    if(s.pi>=s.p.length)s.st==='in'?land(s):leave(s)}}
const drop=s=>{const k=S.ships.indexOf(s);if(k>=0)S.ships.splice(k,1)};
function leave(s){drop(s);Q.voy.push({t:VOYAGE,to:1-Q.at,town:s.town,kin:s.kin,ppl:s.ppl,tech:s.tech,food:s.food,wood:s.wood,col:s.col});G.notify((s.land?'The settlers from '+s.town+' reached the coast and sailed away':'The ship from '+s.town+' is out of sight'),'ship',s.land?s.d:s.p?s.p[s.p.length-1]:s.b);planAt=-1}
function ashore(v){
  if(v.to===Q.at){arrive(v);return}
  const first=!Q.name;if(first)Q.name=(v.ppl[0]&&v.ppl[0].fam||'Far')+' Isles';Q.mail.push(v);if(Q.mail.length>6)Q.mail.shift();
  const msg=first?'The ship from '+v.town+' found new land across the sea: '+Q.name:'The ship from '+v.town+' reached '+nameOf(v.to);G.tl(msg,'land');G.notify(msg+'. Tap to go there','ship',go);G.button()}

// ---------- landing ----------
function beach(){ // a stretch of coast with room for a village
  let best=null,bv=-1e9;const own=G.towns.map(t=>t.c);
  for(let k=0,g=0;k<14&&g<6000;g++){const i=(Math.random()*N)|0;if(D[i]<0||G.ter[i]!==WA)continue;const j=[i-1,i+1,i-W,i+W].find(q=>q>=0&&q<N&&far(q,i)<1.1&&G.pass(q));if(j===undefined)continue;
    if(own.some(c=>far(c,j)<26))continue;k++;const c=G.site(j);if(c<0)continue;const v=Math.min(4000,G.room(c))/400-far(c,j)*.12+rnd(0,2)-Math.abs(D[i]-22)*.04;if(v>bv){bv=v;best={w:i,d:j,c}}}
  return best}
function arrive(v){ // a ship comes in sight of the land you are looking at
  chart();const T=G.towns.filter(t=>t.founded),same=T.filter(t=>t.kin&&v.kin&&t.kin.name===v.kin.name||t.name===v.town||G.landOf(t)&&v.kin&&G.landOf(t).name===v.kin.name);
  const settle=!T.length||Q.at===1&&T.length<9&&(!same.length||Math.random()<.45);let to=null,b=null;
  if(settle)b=beach();
  if(!b){const c=(same.length?same:T).slice().sort((p,q)=>(q.name===v.town?99:0)+q.pop*.1-(p.name===v.town?99:0)-p.pop*.1);for(const t of c.slice(0,8)){const q=berth(t,22);if(q){b=q;to=t;break}}if(!b)to=c[0]||null}
  const s={id:S.nextId++,st:'in',from:0,town:v.town,kin:v.kin,b:b?b.w:-1,d:b?b.d:-1,c:b&&b.c>=0?b.c:-1,to:to?to.id:0,land:0,t:0,n:v.ppl.length,ppl:v.ppl,tech:v.tech||[],food:v.food||30,wood:v.wood||10,col:v.col||'#fff',x:0,y:0,yaw:0,p:null,pi:0};
  if(b){const p=wayOut(b.w).reverse();s.p=p.slice(-24);s.x=X(s.p[0]);s.y=Y(s.p[0]);const q=s.p[Math.min(4,s.p.length-1)];s.yaw=Math.atan2(X(q)-s.x,Y(q)-s.y);ships().push(s);
    const m='A ship from '+nameOf(1-Q.at)+' is coming in'+(to?' to '+to.name:'');G.notify(m,'ship',s.p[0]);return s}
  land(s);return s}
function land(s){
  drop(s);const n=s.ppl.length;let t=s.to?G.townById(s.to):null,at=s.d;
  if(!t&&s.c<0){t=G.towns.filter(q=>q.founded).sort((a,b)=>b.pop-a.pop)[0]||null;if(t)at=t.c}
  if(t){if(at<0||!G.pass(at)&&t.hf[at]===Infinity)at=t.c;s.d=at;unload(s.ppl,t,at);t.food+=s.food;t.wood+=s.wood;const x=G.share({tech:s.tech},t);
    const m=(s.town?'A ship brought ':'')+folk(n)+' from '+nameOf(1-Q.at)+' to '+t.name+(x?', and they know '+x.toLowerCase():'');G.notify(m,'ship',t.c);G.tl(m,'land');G.log(t,folk(n)+' came by ship');return t}
  if(at<0)at=G.near((H>>1)*W+(W>>1));let c=s.c>=0&&G.pass(s.c)?s.c:G.site(at);if(c<0)c=at;s.d=at;
  t=G.town(c,{tech:s.tech});t.food=s.food;t.wood=s.wood;t.kin=s.kin;const nm=s.town&&'New '+s.town.replace(/^New /,'');if(nm&&!t.old&&!G.towns.some(q=>q.name===nm))t.name=nm;
  unload(s.ppl,t,at);G.fields();const m=folk(n)+' from '+s.town+' stepped ashore'+(Q.at?' in '+Q.name:'');G.notify(m,'flag',at);G.tl(m,'land');return t}

// ---------- once a day ----------
function day(){
  if(why())return;const first=!Q.name,big=G.people.length;if(first?big<110||S.day<12:S.day-(S.lastShip||0)<(Q.at?34:22))return;
  if(Q.at&&big<60)return;if(Math.random()<(first?.14:.07))sendShip()}

// ---------- going from one land to the other ----------
let busy=false;
const KEEP=['speed','flat','showRoutes','showPlans','showLands','events','warOn','brush','deerAmt','wolves'];
const about=()=>({day:S.day,pop:G.people.length,places:G.towns.filter(t=>t.founded).length,lands:(S.lands||[]).length});
async function go(){
  if(busy||!Q.name)return false;busy=true;const off=G.veil('Sailing to '+nameOf(1-Q.at));
  try{await new Promise(r=>setTimeout(r,60));
    let d=null;if(Q.rest){d=JSON.parse(await G.unzip(Q.rest));if(!d)throw 0}
    const q=Q,here=G.raw(),info=about(),keep={};for(const k of KEEP)keep[k]=S[k];const seen={...(S.seen||{})},when=[S.day,S.time],back=()=>{G.deserialize(JSON.parse(here));Q=q;G.button()};let ok=false;
    try{if(d)ok=G.deserialize(d);else{G.make();S.day=when[0];S.time=when[1];S.hist.from=S.day;S.seen=seen;ok=true}}catch(_){ok=false}
    if(!ok){back();G.notify('That land could not be opened. Nothing was changed','ship',-1);return false}
    Q=q;for(const k of KEEP)if(keep[k]!==undefined)S[k]=keep[k];S.paused=false;
    q.at=1-q.at;q.rest=here;q.info=info;let s=null;for(const v of q.mail.splice(0))s=arrive(v)||s;
    G.opened(s?s.p?[s.x,s.y]:s.d>=0?[X(s.d),Y(s.d)]:null:null,s?s.id:0);
    // the resting land is squeezed before the save, so both fit easily
    const z=await G.zip(here);if(Q===q&&q.rest===here)q.rest=z;G.store();return true
  }catch(_){G.notify('The ship could not leave just now. Try again','ship',-1);return false}
  finally{busy=false;off();G.button()}}

// ---------- the World sheet ----------
function html(esc){
  const w=why(),o=out(),b=`<button data-sea="send"${w?' disabled':''}>Send a ship</button>`;
  const now=o?`The ship from ${esc(o.town)} is ${o.st==='load'?'taking people aboard':'on its way out'}.`:Q.voy.length?`The ship from ${esc(Q.voy[0].town)} is at sea with ${folk(Q.voy[0].ppl.length)}.`:'';
  if(!Q.name)return `<h4>Across the sea</h4><p>${now||(w?esc(w):'No one has crossed the sea yet. A ship can take settlers to look for new land.')}</p>${now?'':`<div class="seg">${b}</div>`}`;
  const i=Q.info,to=nameOf(1-Q.at),m=Q.mail.reduce((a,v)=>a+v.ppl.length,0);
  return `<h4>Across the sea</h4><p>You are in ${esc(nameOf(Q.at))}. ${esc(Cap(to))} ${i?`is resting on day ${i.day+1} with ${folk(i.pop)} and waits for you`:'is waiting to be settled'}.${m?` ${folk(m)} will step ashore when you get there.`:''}</p>${now?`<p>${now}</p>`:w?`<p>${esc(w)}</p>`:''}
  <div class="seg wrap"><button data-sea="go" class="on">Go to ${esc(to)}</button>${now?'':b}</div>`}
function act(k){if(k==='go'){go();return true}if(k==='send'){if(sendShip()){const s=out();return s?s.d:true}G.notify('Not enough people are free to go right now. Try again in a while','ship',-1)}return true}

// ---------- saving. A saved world can come from anywhere, so check it ----------
const okV=v=>v&&typeof v==='object'&&Array.isArray(v.ppl)&&(v.to===0||v.to===1)&&typeof v.town==='string';
const save=()=>Q.name||Q.voy.length?{...Q}:undefined;
function load(d){
  Q=none();if(d&&typeof d==='object'){Q.at=d.at===1?1:0;Q.name=typeof d.name==='string'?d.name.slice(0,40):'';Q.voy=(Array.isArray(d.voy)?d.voy:[]).filter(okV);Q.mail=(Array.isArray(d.mail)?d.mail:[]).filter(okV);Q.rest=typeof d.rest==='string'?d.rest:null;const i=d.info;Q.info=i&&isFinite(i.day)&&isFinite(i.pop)?{day:+i.day,pop:+i.pop}:null;if(Q.at&&!Q.name)Q.name='Far Isles'}
  S.ships=ships().filter(s=>s&&Array.isArray(s.ppl)&&isFinite(s.x)&&isFinite(s.y)&&['load','out','in'].includes(s.st));planAt=-1;G.button()}
function clear(){Q=none();planAt=-1;G.button()}
return{tick,day,walk,text,go,html,act,save,load,clear,send:sendShip,why,arrive,get list(){return ships()},get found(){return !!Q.name},get at(){return Q.at},get other(){return nameOf(1-Q.at)},get mail(){return Q.mail.length},get q(){return Q}}};
