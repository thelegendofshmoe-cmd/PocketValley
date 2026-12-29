// The plague that stays, and the nuke that ends a world. game.js calls hour() once a village hour and tick() in real seconds; view3d.js draws both in 3D.
'use strict';
globalThis.PVDoom=function(G){
const {geo:{wx,wd,hyp,idx,we,ea,midX},W,H,S}=G,N=W*H,{G:GR,FO,HI,MO,WA,SA,RU,FA,TU,BR,S_CENTER}=G.K;
const rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,many=(n,a,b)=>n+' '+(n===1?a:b),far=(x,y,X,Y)=>hyp(x-X,y-Y);
const now=()=>S.day*24+S.time,cx=t=>t.c%W+.5,cy=t=>((t.c/W)|0)+.5;

// ---------- plague ----------
// S.pl holds the places where it hangs in the air; S.plg counts the whole outbreak. A sick person carries it (pl 1, or 2 for someone who won't live) and can start it somewhere else.
const LONG=20,SHORT=12,MOST=16;
const zones=()=>Array.isArray(S.pl)?S.pl:(S.pl=[]);
const power=()=>S.plg?clamp((1-(now()-S.plg.t0)/(22*24))*1.6,0,1):0;
function risk(p){const t=p.town,hardy=(p.traits||[]).includes('hardy');return(hardy?.36:.56)*(p.age<5||p.age>p.life*.85?1.35:1)*(t&&G.temple(t)?.72:1)}
function infect(p){if(p.dead||p.pl)return false;p.pl=Math.random()<risk(p)?2:1;p.sick=rnd(30,56);p.immune=0;S.plg.n++;return true}
function air(x,y,r,days,gen){const z={x,y,r,t0:now(),T:days*24,gen};zones().push(z);return z}
function plague(x,y){
  if(!S.plg||!zones().length)S.plg={t0:now(),n:0,dead:0,seen:[]};S.plg.t0=now();
  const old=zones().find(z=>far(z.x,z.y,x,y)<4);if(old){old.t0=now();old.T=LONG*24;old.gen=0;old.r=7}else{if(zones().length>=MOST)zones().shift();air(x,y,7,LONG,0)}
  let n=0;for(const p of G.people)if(far(p.x,p.y,x,y)<7&&infect(p))n++;
  const t=G.nearestTown(x,y,11);if(t){if(!S.plg.seen.includes(t.id))S.plg.seen.push(t.id);G.log(t,'The plague came')}
  G.notify(t?'Plague in '+t.name+(n?': '+many(n,'person is','people are')+' sick':'')+'. It will hang over the place for weeks':'A plague hangs over this spot. Whoever walks in will catch it','plague',((y|0)*W)+(x|0));
  G.tl('You sent a plague'+(t?' on '+t.name:''),'power')}
// how fast a person with the plague fades, and who they pass it to. Called while they are awake or asleep, once an hour of their life
function toll(p){return(p.pl===2?rnd(3,4.4):1.3)*(G.care(p.town)?.35:1)} // a hospital saves most of them
function spread(p,near){if(!S.plg)return;const k=.3*power();if(k<=0)return;for(const q of near(p.x,p.y,1.9))if(q!==p&&!q.pl&&!(q.immune>0)&&Math.random()<k*((q.traits||[]).includes('hardy')?.6:1))infect(q)}
function gone(p){if(S.plg)S.plg.dead++}
function cure(x,y,r){let n=0;for(let k=zones().length-1;k>=0;k--){const z=zones()[k];if(far(z.x,z.y,x,y)<r+z.r*.5){zones().splice(k,1);n++}}return n}
function heal(p){p.sick=0;p.pl=0;p.immune=Math.max(p.immune,240)}
function hour(){
  const Z=zones();if(!Z.length&&!S.plg)return;const k=.34*power(),at=new Map();
  for(const p of G.people){if(p.pl){if(p.town&&p.town.founded&&far(p.x,p.y,cx(p.town),cy(p.town))<12)at.set(p.town,(at.get(p.town)||0)+1);continue}
    if(p.immune>0||p.held)continue;for(const z of Z)if(far(p.x,p.y,z.x,z.y)<z.r){if(Math.random()<k)infect(p);break}}
  // someone brought it home: now it hangs over this place too
  if(power()>.15)for(const[t,n]of at)if(n>=2&&Z.length<MOST&&!Z.some(z=>far(z.x,z.y,cx(t),cy(t))<z.r+3)){const z=air(cx(t),cy(t),4.5+t.stage*1.5,SHORT,1);z.r=Math.min(z.r,7);
    if(!S.plg.seen.includes(t.id)){S.plg.seen.push(t.id);G.notify('The plague has reached '+t.name,'plague',t.c);G.tl('The plague reached '+t.name,'power');G.log(t,'The plague came')}}
  for(const[t,n]of at)if(n>2){t.scar=Math.max(t.scar||0,S.day+12);t.scarBy='the plague'}
  for(let q=Z.length-1;q>=0;q--)if(now()-Z[q].t0>Z[q].T)Z.splice(q,1);
  if(!Z.length&&!G.people.some(p=>p.pl)){const g=S.plg;S.plg=null;const pl=g.seen.length;const m='The plague is over. '+(g.dead?many(g.dead,'person','people')+' died'+(pl>1?' in '+pl+' places':''):'Nobody died');G.notify(m,'plague',-1);G.tl(m,'power')}}
const zoneAt=(x,y)=>zones().find(z=>far(z.x,z.y,x,y)<z.r);
const fade=z=>clamp(Math.min((now()-z.t0)/3+.35,(z.T-(now()-z.t0))/60),0,1);
function townHtml(t){let n=0;for(const p of G.people)if(p.town===t&&p.pl)n++;return n||zoneAt(cx(t),cy(t))?`<div class="stats"><span style="color:#9fd45a">Plague here: ${n} sick now</span></div>`:''}

// ---------- the nuke ----------
let b=null,rings=null;const FALL=2.6,LAST=17;
function launch(x,y,then){
  if(b)return false;x=wx(x);y=clamp(y,1,H-1);rings=[];let most=0;
  for(let i=0;i<N;i++){const d=hyp(i%W+.5-x,((i/W)|0)+.5-y)|0;(rings[d]||(rings[d]=[])).push(i);if(d>most)most=d}
  b={k:'nuke',id:1,x,y,h:30,t:0,r:0,w:0,T:LAST,most,done:-1,then:then||'',people:G.people.length,places:G.towns.filter(t=>t.founded).length,day:S.day+1,before:G.keep()};
  G.quiet(true);G.start(b);return true}
const speed=e=>e<.5?14:14+Math.min(46,(e-.5)*26);
function tick(ds){
  if(!b)return;b.t+=ds;if(b.t<FALL){const q=b.t/FALL;b.h=30*(1-q*q);return}
  if(b.r===0){S.shake=2.6;S.flash=2.2;b.h=0}const e=b.t-FALL;if(e<6)S.shake=Math.max(S.shake,.5*(1-e/6));
  b.w+=speed(e)*ds+.01;b.r=Math.min(b.most+2,b.w); // w goes on past the edge of the map, over the ice at the poles
  const to=Math.min(b.most,b.r|0);if(to>b.done){for(let d=b.done+1;d<=to;d++)for(const i of rings[d]||[])burnt(i,d);b.done=to}
  for(let k=G.people.length-1;k>=0;k--){const p=G.people[k];if(far(p.x,p.y,b.x,b.y)<b.r)G.vanish(p)}
  for(const a of G.animals.slice())if(far(a.x,a.y,b.x,b.y)<b.r)G.killAnimal(a);
  for(const t of G.towns.slice())if(far(cx(t),cy(t),b.x,b.y)<b.r)G.killTown(t);
  if(b.t>=LAST&&b.done>=b.most){const o=b;b=null;rings=null;S.melt=now();G.quiet(false);G.over(o)}}
const melt=()=>S.melt>=0?clamp(1.2-(now()-S.melt)/(38*24),0,1):0; // how much of the ice at the poles is gone: nearly all for a week, then it freezes over again as the land turns green
function burnt(i,d){ // one tile after the wave has gone over it. Far from the middle a few black walls stay up
  const h=G.hash(i+7);if(G.struct[i]&&(G.struct[i]===S_CENTER||d<30||h>.3))G.struct[i]=0;
  G.wipe(i);const t=G.ter[i];if(t===WA||t===MO||t===TU)return;
  if(d<4)G.ter[i]=RU;else if(d<6.5)G.ter[i]=h<.6?HI:RU;else if(t===FO||t===FA||t===BR)G.ter[i]=t===BR?WA:h<.12?RU:GR;else if(t===GR&&h<.05)G.ter[i]=RU;
  if(G.ter[i]!==WA)G.burn[i]=rnd(700,1250);if(t===FO&&h>.93)G.setFire(i,rnd(4,14))}
// ---------- drawing on the flat map ----------
function draw2(c,T){const E=(x,y,a,b2,f)=>{c.fillStyle=f;c.beginPath();c.ellipse(x,y,a,b2,0,0,7);c.fill()};
  for(const z of zones()){const q=fade(z);E(z.x,z.y,z.r,z.r*.94,`rgba(120,160,40,${.2*q})`);for(let k=0;k<18;k++){const a=k*2.4+T*.05*(k%2?1:-1),d=z.r*Math.sqrt((k+.5)/18);E(z.x+Math.cos(a)*d+Math.sin(T*.23+k)*.6,z.y+Math.sin(a)*d+Math.cos(T*.2+k)*.6,1.7,1.1,`rgba(140,176,52,${.2*q})`)}}
  if(!b)return;const e=b.t-FALL;if(e<0){const y=b.y-b.h*.55;E(b.x,b.y,1+b.h*.05,.6,'rgba(0,0,0,.35)');E(b.x,y,.5,1,'#5e6e62');E(b.x,y,.5,.25,'#ffcf3a');return}
  if(b.r<b.most){c.strokeStyle='rgba(255,150,60,.85)';c.lineWidth=3;c.beginPath();c.arc(b.x,b.y,Math.max(.1,b.r-1.5),0,7);c.stroke();c.strokeStyle='rgba(255,240,200,.95)';c.lineWidth=1;c.beginPath();c.arc(b.x,b.y,b.r,0,7);c.stroke()}
  const up=1-Math.exp(-e*.42),end=clamp((b.T-b.t)/3.5,0,1),hot=clamp(1-e/7,0,1),col=k=>`rgba(${90+155*hot+k|0},${80+70*hot+k|0},${74+k|0},${.92*end})`,top=b.y-3-up*13,cap=2.5+up*7;
  for(let k=0;k<9;k++){const q=k/8;E(b.x,b.y+(top-b.y)*q,1.3+(1-q)*(1-q)*2,1.2,col(k*3))}for(let k=0;k<12;k++){const a=k/12*6.283+T*.1;E(b.x+Math.cos(a)*cap*.65,top+Math.sin(a)*cap*.25,cap*.42,cap*.34,col(k*2))}E(b.x,top-cap*.25,cap*.6,cap*.4,col(26))}
return{draw2,plague,toll,spread,gone,cure,heal,hour,zoneAt,fade,townHtml,launch,tick,get zones(){return zones()},get boom(){return b},get melt(){return melt()},power,
  stop(){b=null;rings=null;G.quiet(false)},
  load(){if(!(S.melt>=0)){const e=(S.tl||[]).filter(e=>e&&/^A nuke ended this world/.test(e.txt)).pop();if(e)S.melt=(e.d-1)*24+(e.h||0)} // worlds burnt before the ice could melt
    S.pl=zones().filter(z=>z&&isFinite(z.x)&&isFinite(z.y)&&isFinite(z.t0)&&z.r>0&&z.T>0);if(S.plg&&!(isFinite(S.plg.t0)&&Array.isArray(S.plg.seen)))S.plg=null;if(!S.plg&&S.pl.length)S.pl=[];if(!S.plg)for(const p of G.people)p.pl=0}};
};
