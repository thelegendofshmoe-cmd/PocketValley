// The second planet. A country with a finished base on the Moon can build a starship there and send settlers off to find another world.
// Once they have found one, the yellow button goes there. Only one planet moves on at a time: the other one rests, squeezed small, exactly as it was left.
'use strict';
// what a planet looks like: its ground (in the order of the ground kinds), sea near the shore and out deep, a tint for grass and pines, one for leafy trees,
// one for the light and one for the air, and four hues for the flat map (grass, woods, hills, water)
globalThis.PVLooks=[
{pal:[[118,170,70],[84,136,56],[146,164,88],[132,133,142],[176,162,118],[224,206,150],[120,100,80],[176,162,118],[146,136,124],[118,170,70]],sea:[[.33,.66,.70],[.10,.34,.55]],grass:[1,1,1],leaf:[1,1,1],air:[1,1,1],hue:[96,122,78,206]},
{pal:[[206,134,92],[156,92,84],[190,122,98],[134,108,116],[176,146,118],[238,204,168],[120,92,80],[176,146,118],[150,122,112],[206,134,92]],sea:[[.42,.76,.66],[.07,.42,.42]],grass:[.62,1.02,1.75],leaf:[.42,.98,1.9],air:[1.16,.92,.90],hue:[20,176,12,172]},
{pal:[[136,136,198],[104,92,160],[158,142,192],[118,116,146],[168,156,150],[232,216,206],[104,92,104],[168,156,150],[140,130,146],[136,136,198]],sea:[[.40,.78,.80],[.06,.40,.56]],grass:[1.35,.66,2.3],leaf:[1.75,.52,1.9],air:[1.02,.90,1.14],hue:[272,318,290,188]},
{pal:[[214,186,84],[172,130,54],[198,160,86],[140,130,118],[170,160,118],[240,222,170],[122,102,76],[170,160,118],[156,140,116],[214,186,84]],sea:[[.38,.72,.52],[.06,.40,.34]],grass:[2.1,1.02,.72],leaf:[2.05,.42,.62],air:[1.10,1.02,.84],hue:[46,8,40,156]},
{pal:[[100,186,168],[62,142,142],[128,180,172],[126,136,152],[160,164,150],[226,224,206],[104,104,100],[160,164,150],[140,144,142],[100,186,168]],sea:[[.44,.60,.84],[.16,.22,.56]],grass:[1.1,1.02,2.5],leaf:[2.0,1.15,2.7],air:[.98,1.0,1.12],hue:[168,196,172,226]}];
globalThis.PVPlanet=function(G){
const {W,H,S,moon,geo:{wx,hyp}}=G,N=W*H,LOOKS=globalThis.PVLooks;
const rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0],folk=n=>n===1?'1 person':n+' people',Cap=s=>s.charAt(0).toUpperCase()+s.slice(1);
const NAMES=['Tovra','Ilmen','Caldessa','Oruna','Vessia','Merrow','Solenne','Brakka','Yarrow','Quill','Nerida','Halcyra','Ombra','Tessaly','Zephra','Korrin'],HOME='Earth';
const PARTS=6,GAP=20,THINK=20,COST=1800,UP=3.2,WAY=30,LEAST=4,MOST=6; // days to build, days before the next one, days a base needs to work it out, how much there is to work out, hours to climb and to cross over, how few and how many go
const SPOT=[-5.3,-5.0],MW=128,MH=64,DROP=3.8; // where it stands beside a base, the size of the small picture of a resting planet, seconds to come down
// Q is the other planet: {name, look, info, rest: its squeezed save, map, mail: people on their way to it or waiting there}
let Q=null,busy=false,landing=null;
const here=()=>S.world&&S.world.name||HOME,look=()=>S.world?S.world.look|0:0;
const star=()=>S.moon&&S.moon.star||null,baseOf=k=>moon.sites.find(s=>s.key===k);
const knows=k=>G.towns.some(t=>t.founded&&(t.land||-t.id)===k&&G.has(t,'starships'));
const mind=k=>G.towns.filter(t=>t.founded&&(t.land||-t.id)===k&&G.has(t,'rockets')).sort((a,b)=>(b.prog.starships||0)-(a.prog.starships||0)||b.pop-a.pop)[0]; // who works it out first
const base=t=>{const s=baseOf(t.land||-t.id);return!!s&&s.n>=4}; // you have to live on the Moon before you can think of going further
const them=F=>{const n=F.map(f=>f.name);return n.length<3?n.join(' and '):n[0]+', '+n[1]+' and '+(n.length-2)+' more'};

// ---------- building it, and the way there ----------
function ready(){ // once an hour
  if(!S.moon)return;let o=star();
  // a finished base works on it too, together with the biggest city back home
  for(const s of moon.sites)if(s.n>=moon.TOP&&!knows(s.key)){const t=mind(s.key);if(t)t.prog.starships=(t.prog.starships||0)+COST/(24*THINK)}
  if(!o){if(S.day-(S.moon.starDay??-99)<GAP)return;const s=moon.sites.find(s=>s.n>=moon.TOP&&knows(s.key));if(!s)return;
    S.moon.star={key:s.key,st:'build',q:0,t:0,folk:[]};const m=s.name+' is building a starship at its base on the Moon';G.notify(m,'rocket',()=>G.show(s));if(!S.moon.starDay)G.tl(m,'build');return}
  if(o.st!=='build')return;const s=baseOf(o.key);if(!s){S.moon.star=null;return}
  o.q=Math.min(1,o.q+(knows(o.key)?1:.3)/(24*PARTS));if(o.q<1||s.folk.length<LEAST)return;
  // couples in their best years first
  const F=s.folk.slice().sort((a,b)=>(b.age>=16&&b.age<46)-(a.age>=16&&a.age<46)||a.age-b.age).slice(0,Math.min(MOST,Math.max(LEAST,s.folk.length-2)));
  if(F.filter(f=>f.age>=16).length<2)return;for(const f of F)s.folk.splice(s.folk.indexOf(f),1);
  o.folk=F.map(suit);o.st='up';o.t=0;S.moon.starDay=S.day;const to=Q?'for '+Q.name:'to look for another planet',m='The starship of '+s.name+' is leaving the Moon '+to+', with '+them(o.folk)+' aboard';
  G.notify(m,'rocket',()=>G.show(s));G.tl(m,'event')}
const suit=f=>({name:f.name,fam:f.fam||'',age:f.age,life:f.life,shirt:f.shirt,skin:f.skin,hair:f.hair});
function tick(dt){step();const o=star();if(!o||o.st==='build')return;o.t+=dt;if(o.st==='up'&&o.t>=UP){o.st='go';o.t-=UP}if(o.st==='go'&&o.t>=WAY){S.moon.star=null;found(o)}}
function found(o){
  const s=baseOf(o.key),by=s?s.name:'',fresh=!Q;
  if(fresh){const L=LOOKS.map((_,k)=>k).filter(k=>k&&k!==look());Q={name:pick(NAMES.filter(n=>n!==here())),look:pick(L),info:null,rest:null,map:'',mail:[]}}
  Q.mail.push({by,from:here(),day:S.day,folk:o.folk});if(Q.mail.length>12)Q.mail.shift();
  const m=fresh?(by||'The settlers')+' found a new planet and named it '+Q.name:folk(o.folk.length)+' from '+here()+' reached '+Q.name;G.notify(m+(fresh?'! Tap the yellow button to go there':''),'planet',go);G.tl(fresh?m+'. '+them(o.folk)+' will be the first to live there':m,'event');G.button()}

// ---------- going there and back ----------
const KEEP=['speed','flat','showRoutes','showPlans','showLands','events','warOn','brush','deerAmt','wolves'];
function tiny(){let s='';for(let y=0;y<MH;y++)for(let x=0;x<MW;x++){const i=(((y+.5)/MH*H)|0)*W+(((x+.5)/MW*W)|0);s+=G.burn[i]>0&&G.ter[i]!==4?'x':G.ter[i]}return s}
const waiting=()=>Q?Q.mail.reduce((n,v)=>n+v.folk.length,0):0;
// leaving says that this planet is over: it is not kept, and whoever lives on its Moon comes along
async function go(leaving){
  leaving=leaving===true;if(busy||landing||!Q||G.boom)return false;busy=true;let off=null;
  try{
    G.away();await G.flight(()=>{off=G.veil((leaving?'Leaving '+here()+' for ':'On the way to ')+Q.name)});if(!off)off=G.veil('On the way to '+Q.name);await new Promise(r=>setTimeout(r,60));
    const q=Q,old={name:here(),look:look(),info:{day:S.day,pop:G.people.length,places:G.towns.filter(t=>t.founded).length},map:tiny()},keep={};for(const k of KEEP)keep[k]=S[k];
    if(leaving){const o=star(),F=[...(o&&o.st!=='build'?o.folk:[]),...moon.sites.flatMap(s=>s.folk.map(suit))].slice(0,24);if(F.length)q.mail.push({by:'',from:old.name,day:S.day,folk:F})}
    let d=null;if(q.rest)d=JSON.parse(await G.unzip(q.rest));
    const text=G.raw();let ok=false;
    try{if(d)ok=G.open(d);else{G.make();ok=G.towns.length>0}}catch(_){ok=false}
    if(!ok){G.open(JSON.parse(text));Q=q;G.button();G.notify(q.name+' could not be opened just now. Nothing was changed','planet',-1);return false}
    S.world={...(d&&S.world||{}),name:q.name,look:q.look};Q=leaving?null:{...old,rest:text,mail:[]};for(const k of KEEP)if(keep[k]!==undefined)S[k]=keep[k];S.paused=false;
    const fresh=!d;if(fresh)S.speed=Math.min(1,S.speed);arrive(q.mail,fresh,old.name,leaving);G.opened();
    // the resting planet is squeezed before the save, so both fit easily
    const mine=Q;if(mine){const z=await G.zip(text);if(mine.rest===text)mine.rest=z}G.store();return true
  }catch(_){G.notify('The trip did not work just now. Try again','planet',-1);return false}
  finally{busy=false;if(off)off();G.button()}}
function spot(){ // open ground near the biggest place, or near the band that has just come
  const t=G.towns.slice().sort((a,b)=>(b.pop||0)-(a.pop||0))[0],near=G.people.find(p=>!t||p.town===t),c=t&&t.founded?t.c:near?near.ti:-1;let best=-1,bv=1e9;
  const cx=c<0?W/2:c%W,cy=c<0?H/2:(c/W)|0,r0=c<0?0:t&&t.founded?6:2;
  for(let r=1;r<60&&best<0;r+=8)for(let y=-r-8;y<=r+8;y++)for(let x=-r-8;x<=r+8;x++){const d=Math.hypot(x,y),Y=cy+y|0;if(d<r0||Y<4||Y>H-5)continue;const X=wx(cx+x)|0,i=Y*W+X;if(!G.open1(i))continue;
    let v=d;for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]])if(!G.open1(((Y+b)*W+(wx(X+a)|0))))v+=6;if(v<bv){bv=v;best=i}}
  for(let k=0;k<6000&&best<0;k++){const i=(Math.random()*N)|0;if(G.open1(i)&&Math.abs(((i/W)|0)-H/2)<H*.38)best=i}
  return best}
function arrive(mail,fresh,from,leaving){
  const F=mail.flatMap(v=>v.folk.map(f=>({...f,age:Math.min(f.age,f.life-4)}))),by=mail.length?mail[mail.length-1].by:'';
  if(fresh){ // the first ones are the band that this world starts with. The trip was long, so some were born on the way
    const P=G.people.slice();for(let k=F.length;k<P.length;k++){const a=F.length?pick(F):null;F.push({...suit(P[k]),fam:a?a.fam:P[k].fam,skin:a?a.skin:P[k].skin,hair:a?a.hair:P[k].hair,age:rnd(2,9),life:rnd(55,80)})}
    P.forEach((p,k)=>dress(p,F[k]));for(const f of F.slice(P.length)){const q=G.person(P[0].ti,P[0].town,f.age);dress(q,f)}
    G.towns[0].food=Math.max(G.towns[0].food,45);G.towns[0].wood=Math.max(G.towns[0].wood,20)}
  if(!F.length){if(!(S.world.c>=0))S.world.c=-1;return}
  const c=spot();if(c<0){if(fresh)hello(F,by,from,leaving);else settle(F,G.towns[0]?G.towns[0].c:-1,from,leaving);return}
  S.world.c=c;if(!fresh)S.world.due={F,c,from,gone:leaving?1:0};landing={t:0,T:DROP,c,x:c%W+.5,y:((c/W)|0)+.5,fresh,then(){if(fresh)hello(F,by,from,leaving);else step()}};G.look(landing.x,landing.y)}
function step(){const d=S.world&&S.world.due;if(!d||landing)return;S.world.due=null;settle(d.F,d.c,d.from,d.gone)}
const dress=(p,f)=>{p.name=f.name;p.fam=f.fam;p.age=f.age;p.life=f.life;p.shirt=f.shirt;p.skin=f.skin;p.hair=f.hair};
function hello(F,by,from,leaving){const A=F.filter(f=>f.age>=16);G.notify('Welcome to '+here()+'! They start again with simple tools','planet',-1);
  G.tl(them(A.length?A:F)+' landed on '+here()+' after the long trip from '+from+(by?', sent by '+by:'')+(leaving?'. '+from+' is gone':''),'event')}
function settle(F,c,from,leaving){
  let t=null,b=1e9;for(const q of G.towns){const d=hyp(q.c%W-c%W,((q.c/W)|0)-((c/W)|0));if(d<b){b=d;t=q}}
  if(!t||b>40)t=c<0?null:G.band(c)||t;if(!t)return;const at=c>=0?c:t.c;for(const f of F){const p=G.person(at,t,f.age);dress(p,f)}t.food+=25;t.wood+=10;
  const m=folk(F.length)+' from '+from+' landed near '+t.name;G.notify(m,'planet',at);G.log(t,m);G.tl(m+(leaving?'. '+from+' is gone':''),'event')}
function fall(ds){const l=landing;if(!l)return;l.t+=ds;if(l.t>=l.T){landing=null;l.then();G.store()}}

// ---------- words ----------
const part=s=>s.n>=moon.TOP?Math.max(0,...G.towns.filter(t=>t.founded&&(t.land||-t.id)===s.key).map(t=>(t.prog.starships||0)/COST)):0,far=B=>Math.max(...B.map(part)),best=B=>B.slice().sort((a,b)=>part(b)-part(a))[0].name;
function state(){
  const o=star(),s=o&&baseOf(o.key),out=[];
  if(o)out.push(o.st==='build'?(s?s.name:'A country')+' is building a starship on the Moon. It is '+Math.min(99,Math.round(o.q*100))+'% done'+(o.q>=1&&s&&s.folk.length<LEAST?', and waits for more people to come up to the base':'')+'.':'A starship with '+folk(o.folk.length)+' is on its way '+(Q?'to '+Q.name:'to look for another planet')+'.');
  if(Q){const i=Q.info,w=waiting();out.unshift('You are on '+here()+'. '+(i?Q.name+' is resting on day '+(i.day+1)+' with '+folk(i.pop)+', and waits for you.':Q.name+' has just been found, and nobody has built anything there yet.')+(w?' '+Cap(folk(w))+' will land there when you come.':''))}
  else if(!o){const B=moon.sites;out.push(G.towns.some(t=>G.has(t,'starships'))?'A country knows how to build a starship. It will start once its base on the Moon is finished.':B.some(s=>s.n>=moon.TOP&&mind(s.key))?'The base of '+best(B)+' is working out how to build a starship. It is '+Math.min(99,Math.round(far(B)*100))+'% there.':B.length?'The people on the Moon look at the stars and wonder. A country with a big enough base there can work out starships.':'Nobody has looked for one yet. People have to live on the Moon first.')}
  return out.join(' ')}
const html=esc=>`<h4>Another planet</h4><p>${esc(state())}</p>${Q?`<div class="seg wrap"><button data-far="go" class="on">Go to ${esc(Q.name)}</button></div>`:''}`;
const siteLine=s=>{const o=star();return o&&o.st==='build'&&o.key===s.key?'A starship is being built here, '+Math.min(99,Math.round(o.q*100))+'% done.':s.n>=moon.TOP?knows(s.key)?'':'The base is finished. Next they need to work out starships.':''};

// ---------- saving. A saved world can come from anywhere, so check it ----------
const num=(v,d)=>isFinite(v)&&v!==null?+v:d,str=(v,n=40)=>String(v||'').slice(0,n),hex=(v,d)=>/^#[0-9a-f]{3,8}$/i.test(v)?v:d,lk=v=>v>0&&v<LOOKS.length?v|0:0;
const man=f=>({name:str(f.name)||'Someone',fam:str(f.fam),age:clamp(num(f.age,20),0,99),life:clamp(num(f.life,65),10,99),shirt:hex(f.shirt,'#dddddd'),skin:hex(f.skin,'#c98f66'),hair:hex(f.hair,'#4a3020')}),men=a=>(Array.isArray(a)?a:[]).filter(f=>f&&typeof f==='object').slice(0,24).map(man);
function load(d){ // d is what serialize() kept under far
  landing=null;const w=S.world;S.world=w&&typeof w==='object'?{name:str(w.name)||HOME,look:lk(w.look),c:w.c>=0&&w.c<N?w.c|0:-1,due:w.due&&w.due.c>=0&&w.due.c<N&&men(w.due.F).length?{F:men(w.due.F),c:w.due.c|0,from:str(w.due.from)||HOME,gone:w.due.gone?1:0}:null}:null;
  if(S.moon){const o=S.moon.star;S.moon.star=o&&['build','up','go'].includes(o.st)?{key:num(o.key,0),st:o.st,q:clamp(num(o.q,0),0,1),t:num(o.t,0),folk:men(o.folk)}:null;if(o&&o.st!=='build'&&S.moon.star&&!S.moon.star.folk.length)S.moon.star=null;S.moon.starDay=S.moon.starDay===undefined?undefined:num(S.moon.starDay,0)}
  Q=d&&typeof d==='object'&&d.name?{name:str(d.name),look:lk(d.look),info:d.info&&typeof d.info==='object'?{day:num(d.info.day,0),pop:num(d.info.pop,0),places:num(d.info.places,0)}:null,rest:typeof d.rest==='string'&&d.rest?d.rest:null,map:str(d.map,MW*MH),
    mail:(Array.isArray(d.mail)?d.mail:[]).filter(v=>v&&typeof v==='object').slice(-12).map(v=>({by:str(v.by),from:str(v.from)||HOME,day:num(v.day,0),folk:men(v.folk)})).filter(v=>v.folk.length)}:null;
  G.button()}
// A new world in place of this one. The planet that rests stays as it is, so the two never share a name
function renew(was){S.world=Q&&Q.name===HOME?{name:was.name===HOME?pick(NAMES):was.name,look:was.look||1,c:-1}:null}
return{ready,tick,go,fall,html,state,base,load,renew,siteLine,waiting,SPOT,UP,WAY,MW,MH,get other(){return Q},get star(){return star()},get landing(){return landing},get busy(){return busy},get here(){return here()},get look(){return look()},get ship(){return S.world&&S.world.c>=0?S.world.c:-1},get kept(){return Q||undefined}}};
