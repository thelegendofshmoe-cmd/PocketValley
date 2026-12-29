// The Moon. It hangs beside the globe from the start. A country with electric light, planes and a factory can work out rockets, build a launch pad and fly there.
// Whoever goes really leaves home: the people on the Moon are listed by name, live in a base that grows with every rocket, and have children there.
'use strict';
// where the bases stand, all on the same side so the Sun and the Earth are always in their sky
globalThis.PVMoonSpots=[[320,120],[333,124],[307,125],[325,108],[313,107],[328,136],[311,138],[342,111],[298,112],[340,137]];
globalThis.PVMoon=function(G){
const {geo:{wd,hyp},W,H,S,K:{S_PAD,S_FACT,S_AIR,P_PAD}}=G,SPOTS=globalThis.PVMoonSpots;
const rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,luck=p=>Math.random()<p,pick=a=>a[(Math.random()*a.length)|0];
const UP=2.6,WAY=7,DOWN=2.2,READY=.35; // hours to climb, to cross over and to land; how far along a rocket is when it stands on the pad
const MOST=8,folk=n=>n===1?'1 person':n+' people';
// what each flight adds to a base
const ADDS=['','a flag','a dome to live in','solar panels and a rover','a greenhouse','a dish to call home','a garden under glass'],TOP=6;
const box=()=>S.moon||(S.moon={sites:[],shots:[],first:null,id:1});
const sites=()=>S.moon?S.moon.sites:[],shots=()=>S.moon?S.moon.shots:[];
const key=t=>t.land||-t.id,siteOf=k=>sites().find(s=>s.key===k),all=()=>sites().reduce((n,s)=>n+s.folk.length,0);
const pads=t=>G.sites(t).filter(i=>G.struct[i]===S_PAD&&!G.war.broken(i));
const mates=t=>t.land?G.towns.filter(q=>q.land===t.land&&q.founded):[t];
const does=(t,s)=>mates(t).some(q=>G.sites(q).some(i=>G.struct[i]===s&&!G.war.broken(i)));

// ---------- the launch pad ----------
// one to a country, in a city with electric light, once it has a factory and an airfield
const wants=t=>G.has(t,'rockets')&&t.stage===2&&G.ages.lit(t)&&t.wood>=60&&does(t,S_FACT)&&does(t,S_AIR)&&!mates(t).some(q=>G.count(q,S_PAD)>0||G.pending(q,P_PAD));

// ---------- getting a rocket ready, and flying it ----------
function crew(t,i,n){ // two grown people from the launch town who are free, a couple if there is one
  const ok=p=>p.town===t&&!p.trip&&!p.held&&!p.dead&&!p.sick&&p.health>50&&!p.hero&&!p.carry&&p.id!==(G.sel&&G.sel.id)&&p.age>=18&&p.age<46;
  const A=G.people.filter(ok).sort((a,b)=>hyp(a.x-i%W,a.y-((i/W)|0))-hyp(b.x-i%W,b.y-((i/W)|0)));if(t.pop<14||A.length<n)return[];
  for(const p of A.slice(0,30)){const q=p.partner&&A.find(q=>q.id===p.partner);if(q&&n>1)return[p,q]}
  return A.slice(0,n)}
const suit=p=>({name:p.name,fam:p.fam||'',age:p.age,life:p.life,shirt:p.shirt,skin:p.skin,hair:p.hair});
function ready(){ // once an hour: every working pad gets on with its next rocket
  for(const t of G.towns){if(!t.founded||!G.has(t,'rockets'))continue;const i=pads(t)[0];if(i===undefined)continue;const k=key(t),B=box();let o=B.shots.find(o=>o.key===k&&o.st==='prep');
    if(B.shots.some(o=>o.key===k&&o.st!=='prep')||t.land&&G.war.any(t.land))continue;
    const s=siteOf(k);if(!o){if(!s&&B.sites.length+B.shots.filter(o=>!siteOf(o.key)).length>=SPOTS.length)continue;if(s&&S.day-s.last<4+Math.min(8,s.n))continue;
      const L=G.landOf(t);B.shots.push(o={id:B.id++,key:k,town:t.id,from:t.name,name:L?L.name:t.name,col:G.flagCol(t),i,st:'prep',q:0,t:0,folk:[]});if(!s&&!B.shots.some(q=>q!==o&&q.key===k))G.notify(o.from+' is building a rocket to the Moon','rocket',i);G.log(t,'Started on a rocket')}
    if(o.i!==i||o.town!==t.id){o.i=i;o.town=t.id;o.from=t.name}
    o.q+=(G.ages.lit(t)?1:.4)*(1+.06*Math.min(8,mates(t).length))/(24*(s?2:3));if(o.q<1)continue;
    if(G.hard&&!G.hard.through(o)){o.q=.45;G.log(t,'Space junk hit a rocket');G.notify('Space junk hit a rocket from '+o.from+'. It came back for repairs','rocket',i);continue}
    const room=s?MOST-s.folk.length:2,n=room>1?2:room,C=n>0?crew(t,i,n):[];if(!s&&!C.length){o.q=.98;continue}
    o.folk=C.map(suit);const nm=C.map(p=>p.name);for(const p of C)G.leave(p);o.st='up';o.t=0;o.q=1;
    const who=nm.length?nm.join(' and '):'supplies';G.notify('Lift-off! A rocket from '+o.from+' is taking '+who+' to the Moon','rocket',i);G.log(t,'A rocket took '+who+' to the Moon');if(!s)G.tl('A rocket left '+o.from+' for the Moon with '+who+' aboard','event')}
  for(const o of shots().slice())if(o.st==='prep'&&!G.towns.some(t=>t.id===o.town&&t.founded&&pads(t).includes(o.i)))S.moon.shots.splice(S.moon.shots.indexOf(o),1)}
function tick(dt){
  if(!S.moon)return;
  for(const o of shots().slice()){if(o.st==='prep')continue;o.t+=dt;if(o.st==='up'&&o.t>=UP){o.st='go';o.t-=UP}if(o.st==='go'&&o.t>=WAY){o.st='down';o.t-=WAY;place(o)}if(o.st==='down'&&o.t>=DOWN)land(o)}
  for(const s of sites())for(const f of s.folk)walk(s,f,dt)}
function place(o){ // which free spot a new base gets
  if(siteOf(o.key)||o.p)return;const used=new Set([...sites().map(s=>s.p),...shots().map(q=>q.p)]);let p=0;while(used.has(p)&&p<SPOTS.length-1)p++;o.p=p}
function land(o){
  const B=S.moon;B.shots.splice(B.shots.indexOf(o),1);let s=siteOf(o.key);const fresh=!s,p=o.p||0;
  if(!s){B.sites.push(s={key:o.key,name:o.name,col:o.col,day:S.day,p,x:SPOTS[p][0],y:SPOTS[p][1],n:0,last:S.day,folk:[]})}
  s.n++;s.last=S.day;s.name=o.name;s.col=o.col;const L=LAND[(s.n-1)%LAND.length];
  for(const f of o.folk){const g={...f,x:L[0]+rnd(-.6,.6),y:L[1]+rnd(.5,1),in:0,w:rnd(.2,1)};s.folk.push(g)}
  const nm=o.folk.map(f=>f.name).join(' and '),go=()=>G.show(s);
  if(fresh&&!B.first){B.first={day:S.day,name:o.folk[0]?full(o.folk[0]):'',land:o.name};G.notify(B.first.name+' of '+o.name+' is the first person on the Moon!','moon',go);G.tl(B.first.name+' of '+o.name+' became the first person on the Moon','event')}
  else if(fresh){G.notify(o.name+' has landed on the Moon','moon',go);G.tl(nm+' of '+o.name+' landed on the Moon','event')}
  else{const a=s.n<=TOP?ADDS[s.n]:'';G.notify('The base of '+s.name+' on the Moon has '+(a||(nm?folk(o.folk.length)+' more':'fresh supplies')),'moon',go);if(a)G.tl(s.name+' set up '+a+' on the Moon','build')}}
const full=f=>f.fam?f.name+' '+f.fam:f.name;

// ---------- life on the Moon ----------
// where things stand in a base, in tiles from its middle, and how much room they take
const LAND=[[3.4,1.7],[4.1,-1.3],[2.2,3.9]],PARTS={flag:[1.5,1.5],dome:[0,0],sun:[[-1.5,-3.2],[0,-3.3],[1.5,-3.2]],green:[-3.4,-.9],dish:[2.6,-3.1],big:[-1.6,4.1]};
const BLOCK=[[2,0,0,1.15],[3,-1.5,-3.2,.8],[3,0,-3.3,.8],[3,1.5,-3.2,.8],[4,-3.4,-.9,1.15],[5,2.6,-3.1,.6],[6,-1.6,4.1,1.75],[1,3.4,1.7,.75],[2,4.1,-1.3,.75],[3,2.2,3.9,.75]];
function walk(s,f,dt){ // out for a few hours, then back inside for a few
  if(f.w>0){f.w-=dt;if(f.w<=0){if(f.in){f.in=0;f.x=PARTS.dome[0]+rnd(-.2,.2);f.y=PARTS.dome[1]+1.2}if(s.n>=2&&luck(.3)){f.tx=0;f.ty=1.15;f.go=1}else{const a=rnd(0,6.283),r=rnd(1.4,5.4);f.tx=Math.cos(a)*r;f.ty=Math.sin(a)*r;f.go=0}}return}
  const dx=(f.tx||0)-f.x,dy=(f.ty||0)-f.y,d=Math.hypot(dx,dy),v=1.5*dt;f.far=(f.far||0)+dt;
  if(d<=Math.max(v,.25)||f.far>9){f.far=0;if(f.go&&d<1){f.in=1;f.w=rnd(2,6)}else f.w=rnd(.4,2.2);f.go=0;return}
  f.x+=dx/d*Math.min(v,.4);f.y+=dy/d*Math.min(v,.4);
  for(const b of BLOCK)if(s.n>=b[0]&&!(f.go&&b[0]===2&&!b[1])){const X=f.x-b[1],Y=f.y-b[2],e=Math.hypot(X,Y)||.01;if(e<b[3]){f.x=b[1]+(X-Y*.35)/e*b[3];f.y=b[2]+(Y+X*.35)/e*b[3]}}}
function day(){
  if(!S.moon)return;
  for(const s of sites()){const L=G.lands&&G.landOf({land:s.key});if(L){s.name=L.name;s.col=L.col||s.col}
    for(const f of s.folk.slice()){f.age++;if(f.age>=f.life){s.folk.splice(s.folk.indexOf(f),1);const one=S.moon.first&&S.moon.first.name===full(f)&&!S.moon.gone;if(one)S.moon.gone=1;if(one||!s.folk.length)G.tl(full(f)+(one?', the first person on the Moon, died there':' died on the Moon')+', aged '+Math.floor(f.age)+(s.folk.length?'':'. The base of '+s.name+' is empty'),'death')}}
    const A=s.folk.filter(f=>f.age>=18&&f.age<44);if(s.n>=2&&A.length>1&&s.folk.length<MOST&&luck(.07)){const[a,b]=A,c={name:G.name(),fam:a.fam,age:0,life:rnd(55,80),shirt:pick([a,b]).shirt,skin:pick([a,b]).skin,hair:pick([a,b]).hair,x:0,y:1.2,in:1,w:rnd(2,6)};s.folk.push(c);
      const first=!S.moon.born;S.moon.born=1;if(first||!s.kid)G.tl(full(c)+' was born on the Moon to '+a.name+' and '+b.name+(first?', the first ever':''),'birth');s.kid=1;if(first)G.notify(full(c)+' is the first child born on the Moon','moon',()=>G.show(s))}}}

// ---------- words ----------
const flying=()=>shots().filter(o=>o.st!=='prep');
function state(){ // where things stand, in a line or two
  const n=all(),B=sites(),F=flying(),P=shots().filter(o=>o.st==='prep'),out=[];
  if(B.length)out.push(n?folk(n)+(n===1?' lives':' live')+' on the Moon, in '+(B.length===1?'the base':B.length+' bases')+' of '+B.map(s=>s.name).join(', ').replace(/, ([^,]*)$/,' and $1')+'.':'Nobody lives there now.');
  if(F.length)out.push('A rocket from '+F[0].from+' is '+(F[0].st==='up'?'climbing':F[0].st==='go'?'on its way':'coming down')+'.');
  else if(P.length)out.push(P[0].from+' is getting a rocket ready.');
  else if(!B.length){const T=G.towns.filter(t=>t.founded),k=id=>T.some(t=>G.has(t,id));out.push(k('rockets')?'A country knows how to build rockets. It still needs a lit city with a launch pad, and a factory and an airfield somewhere in the country.':k('planes')?'Nobody has been there yet. The countries that fly planes are working on it.':'Nobody has been there yet. A country needs electric light and planes before it can work out rockets.')}
  return out.join(' ')}
function html(esc,here,home='Earth'){const F=flying().some(o=>o.st==='up');return`<h4>The Moon</h4><p>${esc(state())}</p><div class="seg wrap">${here?`<button data-moon="${here==='moon'?'home':'go'}">${here==='moon'?'Back to '+esc(home):'Go to the Moon'}</button>`:''}${F&&here!=='moon'?'<button data-moon="see">See the rocket</button>':''}</div>`}
const about=s=>({title:s.name,sub:'Landed on day '+(s.day+1)+' · '+(s.n===1?'1 rocket':s.n+' rockets')+' so far',folk:s.folk.map(f=>full(f)+', '+(f.age<1?'born here':Math.floor(f.age))),next:s.n<TOP?'The next rocket brings '+ADDS[s.n+1]+'.':''});
const act=k=>{const o=flying().find(o=>o.st==='up');return k==='see'&&o?{i:o.i}:null};

// ---------- saving. A saved world can come from anywhere, so check it ----------
const num=(v,d)=>isFinite(v)&&v!==null?+v:d,str=v=>String(v||'').slice(0,40),hex=(v,d)=>/^#[0-9a-f]{3,8}$/i.test(v)?v:d;
const man=f=>({name:str(f.name)||'Someone',fam:str(f.fam),age:num(f.age,20),life:num(f.life,65),shirt:hex(f.shirt,'#dddddd'),skin:hex(f.skin,'#c98f66'),hair:hex(f.hair,'#4a3020'),x:clamp(num(f.x,1),-8,8),y:clamp(num(f.y,2),-8,8),in:f.in?1:0,w:num(f.w,1),tx:clamp(num(f.tx,0),-8,8),ty:clamp(num(f.ty,2),-8,8),go:f.go?1:0,far:0});
function load(){
  const m=S.moon;if(!m||typeof m!=='object'||!Array.isArray(m.sites)||!Array.isArray(m.shots)){S.moon=null;return}
  const used=new Set(),man2=a=>(Array.isArray(a)?a:[]).filter(f=>f&&typeof f==='object').slice(0,MOST).map(man);
  m.sites=m.sites.filter(s=>s&&isFinite(s.key)&&s.p>=0&&s.p<SPOTS.length&&!used.has(s.p)&&used.add(s.p)).map(s=>({key:+s.key,name:str(s.name),col:hex(s.col,'#ffffff'),day:num(s.day,0),p:s.p|0,x:SPOTS[s.p|0][0],y:SPOTS[s.p|0][1],n:Math.max(1,num(s.n,1)|0),last:num(s.last,0),kid:s.kid?1:0,folk:man2(s.folk)}));
  m.shots=m.shots.filter(o=>o&&['prep','up','go','down'].includes(o.st)&&o.i>=0&&o.i<W*H).map(o=>({id:num(o.id,0),key:num(o.key,0),town:num(o.town,0),from:str(o.from),name:str(o.name),col:hex(o.col,'#ffffff'),i:o.i|0,st:o.st,q:num(o.q,0),t:num(o.t,0),folk:man2(o.folk),p:o.p>=0&&o.p<SPOTS.length?o.p|0:0}));
  m.id=num(m.id,1);m.first=m.first&&typeof m.first==='object'?{day:num(m.first.day,0),name:str(m.first.name),land:str(m.first.land)}:null;m.born=m.born?1:0;m.gone=m.gone?1:0}
return{wants,ready,tick,day,html,state,about,act,load,all,full,get sites(){return sites()},get shots(){return shots()},LAND,PARTS,UP,WAY,DOWN,READY,TOP}};
