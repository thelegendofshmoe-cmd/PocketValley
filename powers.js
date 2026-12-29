// The big powers: things that arrive, stay a while and do something to the valley. Aliens, a dragon, a twister, a volcano, a falling star and a wave of spring.
// They move in real seconds, not in village hours, so they can be watched at any speed. game.js calls tick() and draw2(); view3d.js draws the same list in 3D.
'use strict';
globalThis.PVPowers=function(G){
const {geo:{wx,wd,hyp,idx,we,ea,midX},W,H,S}=G,{G:GR,FO,HI,MO,WA,SA,RU,FA,TU,BR,S_HOUSE,S_CENTER,S_GRAN,S_WALL,S_TEMPLE,S_MARKET,S_MILL}=G.K;
const rnd=(a,b)=>a+Math.random()*(b-a),ri=(a,b)=>Math.floor(rnd(a,b+1)),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0];
const inb=(x,y)=>y>=0&&y<H,at=(x,y)=>idx(Math.floor(wx(x)),clamp(y|0,0,H-1));
let list=[],shots=[],bookT=0;
const byId=id=>list.find(o=>o.id===id);
const near=(x,y,r)=>G.people.filter(p=>!p.held&&!p.dead&&hyp(p.x-x,p.y-y)<r);
const add=o=>{o.id=S.nextId++;o.t=0;list.push(o);return o};
const bit=(x,y,h,col,o={})=>{if(G.particles.length<700)G.particles.push({x,y:G.in3()?y:y-h*.55,h:h+G.ground(x,y),vx:rnd(-1,1),vy:-rnd(.2,1),vh:rnd(.2,1),vz:rnd(-.7,.7),life:1,max:1,col,r:.12,g:0,...o})};
const say=(msg,icon,x,y,kind='power')=>{G.notify(msg,icon,at(x,y));if(kind)G.tl(msg,kind)};
// smooth flight toward a spot: speeds up, then eases in
function glide(o,x,y,h,sp,ds){const dx=wd(x-o.x),dy=y-o.y,d=hyp(dx,dy),v=Math.min(sp,d*2.2),k=1-Math.exp(-ds*3.2);
  o.vx=(o.vx||0)+((d>.01?dx/d*v:0)-(o.vx||0))*k;o.vy=(o.vy||0)+((d>.01?dy/d*v:0)-(o.vy||0))*k;o.x+=o.vx*ds;o.y+=o.vy*ds;o.h+=(h-o.h)*(1-Math.exp(-ds*1.9));return d}

// ---------- shared effects ----------
function letGo(p,x,y){ // set someone back on the ground
  p.held=0;p.up=0;const j=G.nearestPassable(at(x,y)),k=j>=0?j:p.ti;p.ti=k;p.x=k%W+.5;p.y=((k/W)|0)+.5;p.path=null;p.nx=-1;if(p.kind)p.tx=-1;else G.endTask(p)}
function lift(p,id){p.held=id;p.up=0;p.act='';p.inHouse=false;p.path=null;if(p.kind)p.target=null}
function burst(x,y,n,cols,sp=5){for(let k=0;k<n;k++)bit(x,y,.3,pick(cols),{vx:rnd(-sp,sp),vy:rnd(-sp-1,sp*.4),vh:rnd(1,sp+2),vz:rnd(-sp,sp),life:rnd(.6,1.5),max:1.5,r:rnd(.08,.22),g:1})}
const FIRE=['#ffcf4a','#ff7a2e','#ff5226','#fff2b0'],SMOKE='#5d5753';
const flammable=i=>G.ter[i]===FO||G.ter[i]===GR||G.ter[i]===FA;
// A building hit by a power comes down, or stays as a black shell until its people mend it weeks later. o keeps count for the report at the end
const BUILT=k=>k===S_HOUSE||k===S_GRAN||k===S_WALL||k===S_TEMPLE||k===S_MARKET||k>=S_MILL;
function smash(i,down,o){const k=G.struct[i];if(!BUILT(k))return false;const t=G.townById(G.structTown[i]);if(!t)return false;const was=G.war.broken(i);if(was&&Math.random()<.5)return false;
  if((k===S_HOUSE||k===S_GRAN||k===S_WALL)&&Math.random()<(was?.8:down))G.raze(i,'');else if(was)return false;else{G.war.hurt(i,5)}
  scar(i,300);if(o&&k!==S_WALL&&!was)o.fell=(o.fell||0)+1;t.scar=Math.max(t.scar||0,S.day+12);t.scarBy=o&&NAMES[o.k]||'the disaster';return true}
const NAMES={ufo:'the aliens',mother:'the aliens',dragon:'the dragon',twister:'the twister',volcano:'the volcano',meteor:'the falling star',quake:'the earthquake',flood:'the flood'};
const scar=(i,h)=>{const b=G.ter[i];if(b===WA||b===MO||b===TU||b===BR)return;if(G.burn[i]<h){G.burn[i]=h*rnd(.7,1.2);G.markTile(i)}}; // black ground that takes weeks to green over
function ignite(x,y,home,o){if(!inb(x|0,y|0))return;const i=at(x,y),k=G.struct[i];if(BUILT(k)){if(Math.random()<home&&smash(i,.4,o)&&k!==S_WALL&&!G.fire[i])G.setFire(i,rnd(2,6));return}if(flammable(i)&&k!==S_CENTER){scar(i,o?260:0);G.setFire(i,rnd(2.5,5))}}
function harm(p,d,o){const was=p.health;p.health-=d;p.scared=1.5;if(o&&was>0&&p.health<=0)o.dead=(o.dead||0)+1}
function hurt(x,y,r,d,o){for(const p of near(x,y,r))harm(p,d*(1-hyp(p.x-x,p.y-y)/r*.6),o);for(const a of G.animals.slice())if(!a.held&&hyp(a.x-x,a.y-y)<r*.7)G.killAnimal(a)}
const toll=o=>{const b=[];if(o.fell)b.push(o.fell+(o.fell>1?' buildings':' building')+' in ruins');if(o.dead)b.push(o.dead+(o.dead>1?' people':' person')+' dead');return b.join(' and ')};
const boss=o=>o.mom?byId(o.mom)||o:o; // saucers report to their mother ship
// villagers with spears or blasting powder, and the brave ones, fight anything low enough to reach
function defend(o,ds,reach=4.6){
  o.def=(o.def||0)-ds;if(o.def>0||o.h>6.5)return;o.def=rnd(.9,1.4);
  let n=0;for(const p of near(o.x,o.y,reach)){if(p.age<14||p.age>p.life*.9||p.inHouse||!p.town)continue;const boom=G.has(p.town,'blasting'),arm=boom||G.has(p.town,'spears')||(p.traits||[]).includes('brave');
    if(!arm||n>=3||Math.random()<.35)continue;n++;p.scared=0;const g=G.ground(p.x,p.y);
    shots.push({k:boom&&Math.random()<.5?'rocket':'spear',x0:p.x,y0:p.y,h0:.6,x:p.x,y:p.y,h:.6,g,to:o.id,t:0,T:.55,by:p.town.id});p.face=wd(o.x-p.x)<0?-1:1}
  if(n&&!o.fought){o.fought=1;const t=G.nearestTown(o.x,o.y,14);if(t&&!list.some(q=>q!==o&&q.mom&&q.mom===o.mom&&q.fought))G.notify(t.name+' is fighting back!','spear',at(o.x,o.y))}}
function scare(o,r,ds){o.sc=(o.sc||0)-ds;if(o.sc>0)return;o.sc=.45;for(const p of near(o.x,o.y,r))if(!(p.traits||[]).includes('brave')||Math.random()<.2)p.scared=Math.max(p.scared,.6)}
function hit(o,s){const boom=s.k==='rocket';if(Math.random()>(boom?.55:.42)){return}
  o.hp-=boom?8:3;o.hitT=.25;burst2(o,boom?16:5);if(o.hp<=0&&o.st!=='fall'&&o.st!=='out'){o.by=s.by;if(o.k==='ufo'){drop(o);o.st='fall';o.vh=0;o.t=0}else if(o.k==='dragon')beaten(o)}}
function burst2(o,n){for(let k=0;k<n;k++)bit(o.x,o.y,o.h,pick(FIRE),{vx:rnd(-3,3),vy:rnd(-3,1),vh:rnd(-1,3),vz:rnd(-3,3),life:.7,max:.7,r:rnd(.06,.16),g:1})}

// ---------- aliens ----------
function invade(x,y){const a=rnd(0,6.283),m=add({k:'mother',x:wx(x+Math.cos(a)*30),y:clamp(y+Math.sin(a)*30,-14,H+14),h:19,ax:x,ay:y,st:'in',got:[],deer:0,lost:0});
  for(let k=0;k<7;k++)scout(x,y,m,k*.7);
  const t=G.nearestTown(x,y,16);say('Aliens! Flying saucers are coming'+(t?' for '+t.name:''),'ufo',x,y,null);G.tl('You called an alien invasion'+(t?' to '+t.name:''),'power')}
function scout(x,y,m,wait){const a=rnd(0,6.283),q=m||{x:wx(x+Math.cos(a)*24),y:clamp(y+Math.sin(a)*24,-10,H+10),h:14};
  return add({k:'ufo',mom:m?m.id:0,x:q.x+rnd(-2,2),y:q.y+rnd(-2,2),h:q.h-1,ax:x,ay:y,st:'in',wait,hp:m?44:12,got:[],deer:0,taken:0,tx:x+rnd(-5,5),ty:y+rnd(-5,5)})}
const who=(o)=>G.people.find(p=>p.id===o.tg)||G.animals.find(p=>p.id===o.tg);
function drop(o){const p=o.st==='beam'&&who(o);if(p&&p.held===o.id)letGo(p,p.x,p.y)}
function aim(o){ // choose who is next
  let c=G.animals.filter(a=>!a.held&&hyp(a.x-o.ax,a.y-o.ay)<13);
  if(o.mom){const q=G.people.filter(p=>!p.held&&!p.dead&&(!p.inHouse||S.time<5||S.time>21)&&hyp(p.x-o.ax,p.y-o.ay)<12);if(q.length&&Math.random()<.85)c=q;else c.push(...q)}
  c.sort((a,b)=>hyp(a.x-o.x,a.y-o.y)-hyp(b.x-o.x,b.y-o.y));const free=c.slice(0,10).filter(q=>!list.some(u=>u!==o&&u.tg===q.id&&u.st==='go'));
  return free.length?pick(free.slice(0,5)):null}
const UFO={
  in(o,ds){if(o.wait>0){o.wait-=ds;const m=byId(o.mom);if(m){o.x=m.x;o.y=m.y;o.h=m.h-.6}return}if(glide(o,o.tx,o.ty,4.4,9,ds)<1.2)o.st='seek'},
  seek(o,ds){glide(o,o.tx,o.ty,4.4,4,ds);o.w=(o.w||0)-ds;if(o.w>0)return;o.w=.5;
    if(o.taken>=(o.mom?4:2)||(!o.mom&&o.t>26)){o.st='home';return}
    if(o.mom&&Math.random()<.5){for(let k=0;k<40;k++){const X=wx(o.ax+rnd(-10,10)),Y=o.ay+rnd(-10,10);if(!inb(X|0,Y|0))continue;const i=at(X,Y);if(BUILT(G.struct[i])&&!G.war.broken(i)||k>30&&(G.ter[i]===FO||G.ter[i]===FA)){o.st='zap';o.tx=(X|0)+.5;o.ty=(Y|0)+.5;o.z=.8;return}}}
    const q=aim(o);if(q){o.st='go';o.tg=q.id;o.w=6}else{o.tx=o.ax+rnd(-7,7);o.ty=o.ay+rnd(-7,7)}},
  go(o,ds){const q=who(o);o.w-=ds;if(!q||q.held||o.w<=0){o.st='seek';o.w=0;return}if(glide(o,q.x,q.y,3.5,7,ds)<.45&&o.h<4.2){o.st='beam';o.b=0;o.bx=q.x;o.by0=q.y;lift(q,o.id);
      if(!q.kind&&!o.told){o.told=1;if(!list.some(u=>u!==o&&u.mom===o.mom&&u.told))G.notify(q.name+' is being beamed up!','ufo',at(o.x,o.y))}}},
  beam(o,ds){const q=who(o);o.b+=ds;if(!q||q.held!==o.id){o.st='seek';return}glide(o,o.bx,o.by0,3.5,2,ds);const e=clamp(o.b/1.9,0,1);q.up=Math.max(.02,e*e*(o.h-.2));q.x=wx(q.x+wd(o.x-q.x)*Math.min(1,ds*2));q.y+=(o.y-q.y)*Math.min(1,ds*2);
    if(Math.random()<ds*14)bit(o.x+rnd(-.6,.6),o.y+rnd(-.6,.6),.2,'#a8ffd0',{vx:0,vy:-2,vh:2.4,vz:0,life:.9,max:.9,r:.05});
    if(e>=1){o.taken++;if(q.kind){const k=G.animals.indexOf(q);if(k>=0)G.animals.splice(k,1);q.dead=true;o.deer++}else{q.up=-1;o.got.push(q.id)}o.st='seek';o.w=.4}},
  zap(o,ds){glide(o,o.tx,o.ty+.1,3.8,6,ds);if(hyp(o.x-o.tx,o.y-o.ty)<1.2&&(o.z-=ds)<=0){shots.push({k:'ray',x0:o.x,y0:o.y,h0:o.h,x:o.tx,y:o.ty,h:0,t:0,T:.3});ignite(o.tx,o.ty,1,boss(o));for(let k=0;k<4;k++)ignite(o.tx+rnd(-1.6,1.6),o.ty+rnd(-1.6,1.6),.5,boss(o));burst(o.tx,o.ty,16,['#b6ff9a','#eaffd0','#ffb14a'],4);hurt(o.tx,o.ty,1.9,60,boss(o));o.st='seek';o.w=.8;o.tx=o.ax+rnd(-6,6);o.ty=o.ay+rnd(-6,6)}},
  home(o,ds){const m=byId(o.mom);if(m){if(glide(o,m.x,m.y,m.h-.4,8,ds)<.9&&o.h>m.h-2){m.got.push(...o.got);for(const id of o.got){const p=G.people.find(q=>q.id===id);if(p)p.held=m.id}m.deer+=o.deer;o.got=[];o.deer=0;o.taken=0;if(m.st==='stay'){o.st='in';o.tx=o.ax+rnd(-5,5);o.ty=o.ay+rnd(-5,5)}else o.gone=true}}
    else{o.up=(o.up||4)+ds*7;o.x+=(o.vx||0)*ds;o.h+=o.up*ds;if(o.h>34){for(const id of o.got){const p=G.people.find(q=>q.id===id);if(p)letGo(p,o.ax,o.ay)}o.gone=true}}},
  fall(o,ds){o.vh-=ds*7;o.h+=o.vh*ds;o.x=wx(o.x+Math.cos(o.t*7)*ds*2.4);o.y=clamp(o.y+Math.sin(o.t*7)*ds*2.4,.5,H-.5);bit(o.x,o.y,o.h,SMOKE,{life:1.3,max:1.3,r:.2,soft:1,grow:1.2,vx:0,vz:0});if(o.h<=.2)crash(o)},
};
function crash(o){o.gone=true;const x=o.x,y=o.y,t=G.townById(o.by)||G.nearestTown(x,y,18),m=byId(o.mom);S.shake=Math.max(S.shake,.7);S.flash=Math.max(S.flash,.25);burst(x,y,46,[...FIRE,'#9fb4c4','#5ce0b0'],5);
  for(let k=0;k<9;k++)ignite(x+rnd(-2,2),y+rnd(-2,2),.7,m||o);hurt(x,y,2,70,m||o);for(const id of o.got){const p=G.people.find(q=>q.id===id);if(p){letGo(p,x+rnd(-1.5,1.5),y+rnd(-1.5,1.5));p.scared=1}}
  if(m)m.lost++;if(!t)return;t.stone+=12;const first=!m||!m.taught;let x2=null;if(first){if(m)m.taught=1;x2=G.teach(t)}
  say(t.name+' shot down a flying saucer!'+(x2?' The wreck taught them '+x2.toLowerCase():' They kept the metal'),'ufo',x,y);G.log(t,'Shot down a flying saucer')}
const MOTHER={
  in(o,ds){if(glide(o,o.ax,o.ay,10.5,7,ds)<2){o.st='stay';o.t=0;o.z=5}},
  stay(o,ds){glide(o,o.ax+Math.sin(o.t*.3)*2,o.ay+Math.cos(o.t*.23)*2,10.5,2,ds);const mine=list.filter(u=>u.mom===o.id&&!u.gone&&u.st!=='fall');
    if((o.z-=ds)<=0){o.z=rnd(4.5,6.5);blast(o)}if(o.t>42||!mine.length&&o.t>16){o.st='call';for(const u of mine){drop(u);u.st='home'}}},
  call(o,ds){glide(o,o.ax,o.ay,10,2,ds);for(const u of list)if(u.mom===o.id&&u.st!=='home'&&u.st!=='fall'){drop(u);u.st='home'}if(!list.some(u=>u.mom===o.id&&!u.gone)){o.st='give';o.w=1;o.b=0;o.back=0;o.star=0;o.names=[]}},
  give(o,ds){glide(o,o.ax,o.ay,7,2,ds);o.b+=ds;o.w-=ds;if(o.w>0)return;o.w=.55;
    const id=o.got.pop();if(id===undefined){if(o.deer>0){const j=G.nearestPassable(at(o.ax,o.ay));if(j>=0)for(let k=0;k<Math.min(6,o.deer);k++)G.makeAnimal('deer',j).x+=rnd(-.5,.5);o.deer=0;return}
      o.st='out';o.vh=.5;const n=o.back,m=o.star;say((o.lost>=6?'The aliens gave up and left':'The aliens left')+(toll(o)?', with '+toll(o):'')+(n?'. '+n+(n>1?' people':' person')+' came back full of strange ideas':'')+(m?(n?', and ':'. ')+(o.names[0]||'')+(m>1?' and '+(m-1)+' more':'')+' went to see the stars':''),'ufo',o.ax,o.ay);return}
    const p=G.people.find(q=>q.id===id);if(!p)return;if(Math.random()<.5&&G.people.length>12){o.star++;o.names.push(p.name);G.depart(p);return}
    letGo(p,o.ax+rnd(-2,2),o.ay+rnd(-2,2));p.up=o.h-.4;landT=4;p.health=100;p.immune=Math.max(p.immune,150);p.sick=0;o.back++;if(p.town)G.inspire(p.town,.12);for(let k=0;k<8;k++)bit(p.x+rnd(-.4,.4),p.y+rnd(-.4,.4),rnd(0,2),'#a8ffd0',{life:1.1,max:1.1,r:.06})},
  out(o,ds){o.vh+=ds*9;o.h+=o.vh*ds;o.x+=ds*o.vh*.3;if(o.h>46)o.gone=true},
};
// the big ray from the mother ship: a black hole in the ground where houses stood
function blast(o){let X=0,Y=0,best=-1;for(let k=0;k<26;k++){const x=o.ax+rnd(-10,10),y=o.ay+rnd(-10,10);if(!inb(x|0,y|0))continue;let n=Math.random();for(let q=0;q<9;q++){const i=at(x+(q%3-1)*1.6,y+((q/3|0)-1)*1.6);if(BUILT(G.struct[i])&&!G.war.broken(i))n++;if(G.struct[i]===S_CENTER)n-=2}if(n>best){best=n;X=x;Y=y}}if(best<0)return;
  shots.push({k:'ray',big:1,x0:o.x,y0:o.y,h0:o.h-.8,x:X,y:Y,h:0,t:0,T:.8});S.shake=Math.max(S.shake,.6);S.flash=Math.max(S.flash,.22);burst(X,Y,40,['#b6ff9a','#eaffd0','#ffb14a','#8c8c94'],7);
  for(let dy=-3;dy<=3;dy++)for(let dx=-3;dx<=3;dx++){const x=Math.floor(X)+dx,y=(Y|0)+dy,d=hyp(dx,dy);if(!inb(x,y)||d>3.3)continue;const i=idx(x,y);if(d<2.4)smash(i,.75,o);scar(i,420);if(d<1.2&&!G.struct[i]&&flammable(i))G.reshape(i,RU);else if(Math.random()<.3)ignite(x+.5,y+.5,0,o)}
  hurt(X,Y,3.2,115,o);G.settle()}
// ---------- dragon ----------
function dragon(x,y){const a=rnd(0,6.283);add({k:'dragon',x:wx(x+Math.cos(a)*28),y:clamp(y+Math.sin(a)*28,-12,H+12),h:11,ax:x,ay:y,st:'in',hp:130+7*Math.min(36,G.people.filter(p=>p.age>=14&&p.town&&hyp(p.x-x,p.y-y)<15&&(G.has(p.town,'spears')||G.has(p.town,'blasting'))).length),an:a+3.14,yaw:0,w:2});const t=G.nearestTown(x,y,16);say('A dragon is coming'+(t?' for '+t.name:'')+'!','dragon',x,y,null);G.tl('You woke a dragon'+(t?' near '+t.name:''),'power')}
function beaten(o){o.st='out';o.vh=0;const t=G.townById(o.by);if(t){t.tb=(t.tb||0)+24;say(t.name+' drove off the dragon'+(toll(o)?', but it left '+toll(o):'! They will tell this story for years'),'dragon',o.x,o.y);G.log(t,'Drove off a dragon')}}
const DRAGON={
  fly(o,x,y,h,sp,ds){const dx=wd(x-o.x),dy=y-o.y,to=Math.atan2(dx,dy);let e=(to-o.yaw)%6.2832;if(e>3.1416)e-=6.2832;if(e<-3.1416)e+=6.2832;const tn=clamp(e,-ds*2.3,ds*2.3);o.yaw+=tn;o.bank=(o.bank||0)+((ds?tn/ds:0)*.22-(o.bank||0))*Math.min(1,ds*4);o.sp=(o.sp||6)+(sp-(o.sp||6))*Math.min(1,ds*2);o.x+=Math.sin(o.yaw)*o.sp*ds;o.y+=Math.cos(o.yaw)*o.sp*ds;o.h+=(h-o.h)*(1-Math.exp(-ds*1.5));return hyp(dx,dy)},
  in(o,ds){if(DRAGON.fly(o,o.ax,o.ay,6,9,ds)<8){o.st='turn';o.t=0}},
  turn(o,ds){o.an+=ds*.8;DRAGON.fly(o,o.ax+Math.cos(o.an)*7,o.ay+Math.sin(o.an)*7,5.6,6,ds);o.w-=ds;if(o.t>50){o.st='out';o.vh=0;if(o.t<900)say('The dragon flew home'+(toll(o)?' and left '+toll(o):''),'dragon',o.ax,o.ay,toll(o)?'power':null);return}
    if(o.w<=0){o.w=rnd(.5,1.2);let best=null;for(let k=0;k<70;k++){const X=wx(o.ax+rnd(-11,11)),Y=o.ay+rnd(-11,11);if(!inb(X|0,Y|0))continue;const i=at(X,Y);if(G.struct[i]===S_HOUSE&&!G.war.broken(i)||k>60&&(G.ter[i]===FO||G.ter[i]===FA)){best=[X,Y];break}}if(best&&hyp(best[0]-o.x,best[1]-o.y)>4){o.st='dive';o.tx=best[0];o.ty=best[1];o.b=0;o.d=0}}},
  dive(o,ds){o.d+=ds;const d=DRAGON.fly(o,o.tx,o.ty,2.7,8,ds);if(o.b>0||d<4.4&&o.h<4.4){o.b+=ds;const sx=Math.sin(o.yaw),sy=Math.cos(o.yaw);o.brT=.12;
      for(let k=0;k<3;k++)if(Math.random()<ds*30)bit(o.x+sx*1.5,o.y+sy*1.5,o.h+.2,pick(FIRE),{vx:sx*rnd(6,10)+rnd(-1,1),vz:sy*rnd(6,10)+rnd(-1,1),vy:sy*rnd(4,8)+1.5,vh:-rnd(2,4.5),life:.75,max:.75,r:rnd(.14,.3)});
      if((o.fl=(o.fl||0)-ds)<=0){o.fl=.06;const q=rnd(1.4,5.6),X=o.x+sx*q+rnd(-1.5,1.5),Y=o.y+sy*q+rnd(-1.5,1.5);ignite(X,Y,.85,o);for(const p of near(X,Y,1.5))harm(p,26,o)}
      if(o.b>1.7)o.st='turn'}else if(o.d>4)o.st='turn'},
  out(o,ds){o.vh+=ds*2;DRAGON.fly(o,o.x+Math.sin(o.yaw)*9,o.y+Math.cos(o.yaw)*9,o.h+4,10,ds);if(o.h>24||o.vh>14)o.gone=true},
};
// ---------- twister ----------
function twister(x,y){add({k:'twister',x,y,h:0,T:30,an:rnd(0,6.283),fly:[]});const t=G.nearestTown(x,y,14);say('A twister touched down'+(t?' near '+t.name:''),'twister',x,y,null);G.tl('You sent a twister'+(t?' near '+t.name:''),'power')}
function spin(o,ds){
  o.pw=clamp(Math.min(o.t/1.2,(o.T-o.t)/1.8),0,1);o.an+=Math.sin(o.t*.9+o.id)*ds*1.1;let vx=Math.cos(o.an),vy=Math.sin(o.an);if((o.y<4&&vy<0)||(o.y>H-4&&vy>0))o.an=-o.an;
  if(o.sx===undefined){o.sx=o.x;o.sy=o.y}{const d=hyp(o.sx-o.x,o.sy-o.y);if(d>9){let q=Math.atan2(o.sy-o.y,wd(o.sx-o.x))-o.an;q=Math.atan2(Math.sin(q),Math.cos(q));o.an+=q*Math.min(1,ds*.9)}}
  o.x=wx(o.x+Math.cos(o.an)*2*ds);o.y=clamp(o.y+Math.sin(o.an)*2*ds,.5,H-.5);scare(o,4.5,ds);
  if((o.w=(o.w||0)-ds)<=0&&o.pw>.6){o.w=.12;for(let k=0;k<3;k++){const a=rnd(0,6.283),q=2.7*Math.sqrt(Math.random()),X=Math.floor(o.x+Math.cos(a)*q),Y=(o.y+Math.sin(a)*q)|0;if(!inb(X,Y))continue;const i=idx(X,Y),b=G.ter[i];
      if(G.fire[i]>0)G.setFire(i,0);let c=b===WA?'#dff1ff':'#a8906a';
      if(b===FO){c='#5f8f3f';G.woodA[i]-=.34;if(G.woodA[i]<.2)G.reshape(i,GR);else G.markTile(i)}else if(b===FA){G.crop[i]=0;G.cropSt[i]=0;G.markTile(i);c='#e0c860'}else if(G.bush[i]&&G.berry[i]>0){G.berry[i]=0;G.berrySt[i]=0;G.markTile(i)}
      if(BUILT(G.struct[i])&&G.struct[i]!==S_WALL&&Math.random()<.42&&smash(i,.6,o)){c='#a8703f';for(let q=0;q<8;q++)chip(o,'#a8703f')}else if(G.struct[i]===S_WALL&&Math.random()<.4)smash(i,.6,o);else if(b===GR&&!G.road[i]&&!G.struct[i])scar(i,150);
      chip(o,c)}
    if(o.fly.length<12){for(const p of near(o.x,o.y,2.1))if(!p.inHouse&&o.fly.length<12)up(o,p);for(const a of G.animals)if(!a.held&&o.fly.length<12&&hyp(a.x-o.x,a.y-o.y)<2.1)up(o,a)}}
  if(!o.lk){o.lk=new Map()}for(let k=o.fly.length-1;k>=0;k--){const f=o.fly[k],p=G.people.find(q=>q.id===f.p)||G.animals.find(q=>q.id===f.p);if(!p||p.held!==o.id){o.fly.splice(k,1);continue}
    f.t+=ds;f.a+=ds*(5.5-f.t*.6);const e=clamp(f.t/f.T,0,1),h=Math.sin(e*2.2)*f.H,r=.5+h*.28;p.x=wx(o.x+Math.cos(f.a)*r);p.y=clamp(o.y+Math.sin(f.a)*r,.1,H-.1);p.up=Math.max(.02,h);
    if(e>=1||o.t>o.T-.6){o.fly.splice(k,1);const a=f.a+1.2;letGo(p,o.x+Math.cos(a)*rnd(2.5,4),o.y+Math.sin(a)*rnd(2.5,4));if(p.kind){if(Math.random()<.25)G.killAnimal(p);else{p.flee=1.5;p.fx=wd(p.x-o.x);p.fy=p.y-o.y}}else{harm(p,rnd(22,72),o);o.n=(o.n||0)+1}for(let q=0;q<4;q++)bit(p.x,p.y,.1,'#b9a88a',{life:.7,max:.7})}}
  if(o.t>=o.T){o.gone=true;const b=[];if(o.n)b.push(o.n+(o.n>1?' people':' person')+' thrown about');if(toll(o))b.push(toll(o));say('The twister died down'+(b.length?': '+b.join(', '):''),'twister',o.x,o.y,b.length?'power':null)}}
const chip=(o,c)=>{const a=rnd(0,6.283),q=rnd(.4,1.6);bit(o.x+Math.cos(a)*q,o.y+Math.sin(a)*q,rnd(.2,1),c,{vx:-Math.sin(a)*rnd(3,6),vz:Math.cos(a)*rnd(3,6),vy:-rnd(1,4),vh:rnd(3,6),life:rnd(.7,1.3),max:1.3,r:rnd(.06,.15),g:1})};
function up(o,p){lift(p,o.id);o.fly.push({p:p.id,a:Math.atan2(p.y-o.y,wd(p.x-o.x)),t:0,T:rnd(1.8,3),H:rnd(2.2,4.6)})}
// ---------- volcano ----------
function volcano(x,y){const X=(x|0)+.5,Y=(y|0)+.5;add({k:'volcano',x:X,y:Y,h:0,T:23,r:0,flow:[],arms:[0,1,2].map(k=>({a:k*2.09+rnd(-.4,.4),r:1.6,w:0}))});const t=G.nearestTown(x,y,16);say('The ground is rumbling'+(t?' near '+t.name:'')+': a volcano!','volcano',x,y,null);G.tl('You raised a volcano'+(t?' near '+t.name:''),'power')}
function erupt(o,ds){
  S.shake=Math.max(S.shake,o.t<5?.35:o.t<18?.12:0);scare(o,6,ds);
  if(!o.hit&&o.t>1.5){o.hit=1;hurt(o.x,o.y,4.5,95,o)}
  if(o.t<5.5&&(o.w=(o.w||0)-ds)<=0){o.w=.55;o.r=Math.min(3.7,o.r+.45);let ch=false;const R=4;for(let dy=-R;dy<=R;dy++)for(let dx=-R;dx<=R;dx++){const X=Math.floor(o.x+dx),Y=(o.y+dy)|0;if(!inb(X,Y))continue;const d=hyp(dx,dy)+(G.hash(idx(X,Y))-.5)*.7;if(d>o.r)continue;const i=idx(X,Y),to=d<o.r-1.3?MO:HI;if(G.ter[i]===MO||G.ter[i]===to||G.struct[i]===S_CENTER)continue;smash(i,1,o);if(G.reshape(i,to))ch=true;if(Math.random()<.5)bit(X+.5,Y+.5,.2,'#8d8072',{life:1,max:1,r:.2,soft:1,grow:1.3})}if(ch)G.settle()}
  o.pw=clamp(Math.min((o.t-4)/1.5,(o.T-2-o.t)/3),0,1);if(o.pw>0){o.lit=1;
    if(Math.random()<ds*34*o.pw)bit(o.x+rnd(-.2,.2),o.y+rnd(-.2,.2),1.6,pick(FIRE),{vx:rnd(-2.2,2.2),vz:rnd(-2.2,2.2),vy:-rnd(5,9),vh:rnd(5,9.5),life:1.4,max:1.4,r:rnd(.1,.24),g:1});
    if(Math.random()<ds*9*o.pw)bit(o.x+rnd(-.3,.3),o.y+rnd(-.3,.3),2.6,pick(['#4c4743','#5d5753','#6d6762']),{vx:rnd(.2,.9),vz:rnd(-.3,.3),vy:-1.6,vh:rnd(1.4,2.4),life:3.2,max:3.2,r:.5,soft:1,grow:1.4,al:.75});
    if((o.q=(o.q||0)-ds)<=0){o.q=rnd(.35,.75);const a=rnd(0,6.283),q=rnd(4,11);shots.push({k:'lava',by:o.id,x0:o.x,y0:o.y,h0:2,x:o.x+Math.cos(a)*q,y:o.y+Math.sin(a)*q,h:0,t:0,T:1.35})}
    for(const m of o.arms)if((m.w-=ds)<=0&&m.r<9){m.w=.55+m.r*.09;m.r+=.75;m.a+=rnd(-.22,.22);const X=o.x+Math.cos(m.a)*m.r,Y=o.y+Math.sin(m.a)*m.r;if(!inb(X|0,Y|0))continue;const i=at(X,Y);if(G.ter[i]===WA){m.r=9;for(let k=0;k<12;k++)bit(X,Y,.1,'#eef6fb',{life:1.6,max:1.6,r:.25,soft:1,grow:1.4});continue}
        if(G.struct[i]===S_CENTER)continue;for(let q=0;q<9;q++){const X2=Math.floor(X)+q%3-1,Y2=(Y|0)+(q/3|0)-1;if(inb(X2,Y2)){smash(idx(X2,Y2),q===4?1:.6,o);scar(idx(X2,Y2),420)}}o.flow.push([+wx(X).toFixed(2),+Y.toFixed(2),0]);for(const p of near(X,Y,1.3))harm(p,45,o);ignite(X+rnd(-1,1),Y+rnd(-1,1),.5,o)}}
  for(const f of o.flow)f[2]+=ds;
  if(o.t>=o.T){o.gone=true;for(const f of o.flow){const i=at(f[0],f[1]);if(G.ter[i]===GR||G.ter[i]===FO||G.ter[i]===FA)if(!G.struct[i])G.reshape(i,RU)}
    for(let dy=-11;dy<=11;dy++)for(let dx=-11;dx<=11;dx++){const X=Math.floor(o.x+dx),Y=(o.y+dy)|0;if(!inb(X,Y)||hyp(dx,dy)>11)continue;const i=idx(X,Y);if(hyp(dx,dy)<rnd(5,11))scar(i,260);if(G.ter[i]===GR&&!G.bush[i]&&!G.struct[i]&&!G.plan[i]&&!G.road[i]&&Math.random()<.07){G.bush[i]=1;G.berry[i]=2.5;G.berrySt[i]=2;G.markTile(i)}if(G.ter[i]===FA){G.crop[i]=Math.max(G.crop[i],.7);G.markTile(i)}}
    G.settle();say('The volcano went quiet'+(toll(o)?', with '+toll(o):'')+'. Its ash is making the land around it rich','volcano',o.x,o.y)}}
// ---------- falling star ----------
function meteor(x,y,quiet){add({k:'meteor',x:wx(x),y:clamp(y,1,H-1),h:0,T:2.3,a:rnd(-.6,.6)+(Math.random()<.5?0:3.1416),quiet:quiet?1:0});if(!quiet)G.notify('A falling star!','meteor',at(x,y))}
function impact(o){o.gone=true;const x=o.x,y=o.y,x0=x|0,y0=y|0,t=G.nearestTown(x,y,16);S.shake=Math.max(S.shake,1.4);S.flash=Math.max(S.flash,.55);burst(x,y,70,[...FIRE,'#8c8c94','#6e6a64'],7);for(let k=0;k<14;k++)bit(x+rnd(-1,1),y+rnd(-1,1),.2,SMOKE,{vx:rnd(-2,2),vz:rnd(-2,2),vh:rnd(1,3),life:2.4,max:2.4,r:.4,soft:1,grow:1.5,al:.7});
  o.k='meteor';const big=o.quiet?.62:1,R=Math.ceil(11*big);let wet=false;
  for(let dy=-R;dy<=R;dy++)for(let dx=-R;dx<=R;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y))continue;const i=idx(X,Y),d=(hyp(dx,dy)+(G.hash(i)-.5)*.8)/big,b=G.ter[i];if(d>11||G.struct[i]===S_CENTER)continue;
    if(d<6)smash(i,1.1-d*.14,o);else if(Math.random()<(11-d)*.13)smash(i,.15,o); // the shock wave breaks walls and roofs further out
    if(b===WA||b===BR||b===TU)continue;
    if(d<1.3){if(!G.struct[i])G.reshape(i,RU)}else if(d<3&&!G.struct[i])G.reshape(i,RU);else if(d<4&&!G.struct[i])G.reshape(i,G.hash(i+3)<.65?HI:RU);
    else if(b===FO&&d<8){G.reshape(i,GR);scar(i,480)}else if((b===GR||b===FA)&&d<7.5)scar(i,d<5?620:380);
    if(d>3&&d<9&&flammable(i)&&!G.struct[i]&&Math.random()<.16)G.setFire(i,rnd(1.5,4))}
  hurt(x,y,7*big,150,o);G.settle();for(const p of near(x,y,14))p.scared=1;
  if(t){t.stone+=25;G.inspire(t,.3);G.log(t,'A falling star brought star iron')}say((o.quiet?'A falling star landed'+(t?' near '+t.name:' far from any village'):'The star hit the ground')+(toll(o)?', with '+toll(o):'')+(t&&t.pop>0?'. '+t.name+' gathered star iron from the crater':''),'meteor',x,y,o.quiet?'event':'power')}
// ---------- spring ----------
function bloom(x,y){add({k:'bloom',x,y,h:0,T:5,r:0,R:9.5});const t=G.nearestTown(x,y,12);say('Spring bursts out of the ground'+(t?' around '+t.name:''),'bloom',x,y,null);G.tl('You sent a wave of spring'+(t?' to '+t.name:''),'power')}
function grow(o,ds){const r0=o.r;o.r=o.R*(1-(1-Math.min(1,o.t/o.T))**1.7);let ch=false;const R=Math.ceil(o.r)+1;
  for(let dy=-R;dy<=R;dy++)for(let dx=-R;dx<=R;dx++){const d=hyp(dx,dy);if(d>o.r||(d<=r0&&o.t>ds*1.5))continue;const X=(o.x|0)+dx,Y=(o.y|0)+dy;if(!inb(X,Y))continue;const i=idx(X,Y);let b=G.ter[i];if(G.fire[i]>0)G.setFire(i,0);if(G.burn[i]>0){G.burn[i]=0;G.markTile(i)}
    if(b===RU&&!G.struct[i]&&!G.plan[i]&&!G.road[i]){G.reshape(i,GR);b=GR;ch=true}
    if(b===FO){G.woodA[i]=1;G.markTile(i)}else if(b===FA){G.hard.fresh(i);G.crop[i]=1.05;G.cropSt[i]=3;G.markTile(i)}else if(b===G.K.WA)G.fish[i]=3;else if(G.bush[i]){G.berry[i]=4;G.berrySt[i]=2;G.markTile(i)}
    else if(b===GR&&G.stump[i]&&!G.struct[i]&&!G.plan[i]&&!G.road[i]){G.stump[i]=0;G.reshape(i,FO);ch=true}
    else if(b===GR&&!G.struct[i]&&!G.plan[i]&&!G.road[i]&&!G.trailSt[i]){const t=G.nearestTown(X+.5,Y+.5,4),q=Math.random();if(!t&&q<.2){G.reshape(i,FO);G.woodA[i]=.9;ch=true}else if(q<.34){G.bush[i]=1;G.berry[i]=4;G.berrySt[i]=2;G.markTile(i)}}
    if(Math.random()<.5)bit(X+rnd(0,1),Y+rnd(0,1),.1,pick(['#ff9ec4','#fff3a6','#ffffff','#a6f08c','#c9a6ff']),{vx:rnd(-.4,.4),vz:rnd(-.4,.4),vy:-rnd(.5,1.4),vh:rnd(.6,1.6),life:rnd(1.2,2.4),max:2.4,r:rnd(.05,.1)})}
  for(const p of near(o.x,o.y,o.r))if(!(p.bl===o.id)){p.bl=o.id;p.health=Math.min(100,p.health+45);if(p.sick>0)G.doom.heal(p)}
  if(o.t<ds*1.5)G.doom.cure(o.x,o.y,o.R);
  if(ch)G.settle();if(o.t>=o.T){o.gone=true;const j=G.nearestPassable(at(o.x+4,o.y+3));if(j>=0)for(let k=0;k<4;k++)G.makeAnimal('deer',j).x+=rnd(-.5,.5)}}

// ---------- gifts to a country: only what is seen of them. gifts.js decides what they do ----------
function gift(o,ds){
  if(o.k==='gold'){if(o.t<o.T-1.2)for(let k=0;k<2;k++)if(Math.random()<ds*42){const a=rnd(0,6.283),q=5.5*Math.sqrt(Math.random());bit(o.x+Math.cos(a)*q,o.y+Math.sin(a)*q,rnd(4,7),pick(['#ffd34a','#ffe88a','#ffb92e','#fff6c8']),{vx:0,vy:rnd(3,4.5),vh:-rnd(2,4),vz:0,life:rnd(1.2,2),max:2,r:rnd(.07,.15),g:1,glow:.7})}}
  else if(o.k==='hero'){const p=G.people.find(q=>q.id===o.who);if(p){o.x=p.x;o.y=p.y}if(Math.random()<ds*26)bit(o.x+rnd(-.7,.7),o.y+rnd(-.7,.7),.1,pick(['#ffe27a','#fff6d0']),{vx:0,vy:-2,vh:rnd(1.5,3),vz:0,life:1,max:1,r:rnd(.05,.1),glow:.8})}
  else if(o.k==='fete'){o.w=(o.w||0)-ds;if(o.w<=0&&o.t<o.T-1.5){o.w=rnd(.35,.7);const x=o.x+rnd(-5,5),y=o.y+rnd(-5,5),h=rnd(4.5,8),col=pick(['#ff6b8a','#6bd0ff','#ffd34a','#9cff8a','#d79bff']);
      for(let k=0;k<32;k++){const a=k*2.4,u=1-2*(k+.5)/32,q=Math.sqrt(1-u*u)*3.1;bit(x,y,h,k%5?col:'#fff6d8',{vx:Math.cos(a)*q,vy:-u*2.6,vh:u*3.1+.6,vz:Math.sin(a)*q,life:rnd(.9,1.5),max:1.5,r:.2,soft:1,glow:.85})}}}
  else{if(o.a===undefined){o.a=rnd(0,6.283);o.hx=o.x;o.hy=o.y}const q=clamp(o.t/5.5,0,1),d=9*(1-q)+1.7,a=o.a+(q>=1?(o.t-5.5)*.35:0),x=wx(o.hx+Math.cos(a)*d),y=clamp(o.hy+Math.sin(a)*d,.3,H-.3);
    if(hyp(x-o.x,y-o.y)>1e-4&&o.go)o.yaw=Math.atan2(wd(x-o.x),y-o.y);o.go=1;o.x=x;o.y=y;o.up=o.t>o.T-2?(o.t-o.T+2)*2.2:0;if(Math.random()<ds*(q>=1?16:6))bit(o.x+rnd(-.5,.5),o.y+rnd(-.5,.5),.3+o.up,pick(['#cfe6ff','#ffffff','#a6c8ff']),{vx:rnd(-.3,.3),vy:-1,vh:rnd(.6,1.6),vz:rnd(-.3,.3),life:1.3,max:1.3,r:rnd(.05,.1),glow:.8})}
  if(o.t>=o.T)o.gone=true}
// ---------- the ones already on their way ----------
function shot(s,ds){s.t+=ds;const e=Math.min(1,s.t/s.T);
  if(s.k==='ray')return e>=1;
  if(s.k==='lava'){s.px=s.x0+wd(s.x-s.x0)*e;s.py=s.y0+(s.y-s.y0)*e;s.ph=s.h0*(1-e)+Math.sin(e*3.1416)*4.5;if(Math.random()<ds*20)bit(s.px,s.py,s.ph,pick(FIRE),{vx:0,vz:0,vh:0,vy:0,life:.5,max:.5,r:.12});if(e<1)return false;{const o=byId(s.by);ignite(s.x,s.y,1,o);for(let k=0;k<3;k++)ignite(s.x+rnd(-1.3,1.3),s.y+rnd(-1.3,1.3),.4,o);hurt(s.x,s.y,1.7,62,o)}burst(s.x,s.y,14,FIRE,3);return true}
  const o=byId(s.to);if(!o)return true;s.px=s.x0+wd(o.x-s.x0)*e;s.py=s.y0+(o.y-s.y0)*e;s.ph=s.h0+(o.h-s.h0)*e+Math.sin(e*3.1416)*.5;s.yaw=Math.atan2(wd(o.x-s.x0),o.y-s.y0);if(s.k==='rocket'&&Math.random()<ds*30)bit(s.px,s.py,s.ph,'#d8d2ca',{vx:0,vz:0,vh:0,vy:0,life:.6,max:.6,r:.1,soft:1,grow:1});if(e<1)return false;hit(o,s);return true}
function move(o,ds){o.t+=ds;if(o.hitT>0)o.hitT-=ds;
  if(o.k==='ufo'){UFO[o.st](o,ds);if(o.st!=='fall'&&o.st!=='home'&&!(o.wait>0)){if(o.mom)scare(o,3.4,ds);defend(o,ds)}}
  else if(o.k==='mother')MOTHER[o.st](o,ds);
  else if(o.k==='dragon'){DRAGON[o.st](o,ds);if(o.st!=='out'&&o.st!=='in'){scare(o,3.6,ds);defend(o,ds,5.4)}if(o.brT>0)o.brT-=ds}
  else if(o.k==='twister')spin(o,ds);else if(o.k==='volcano')erupt(o,ds);else if(o.k==='bloom')grow(o,ds);
  else if(o.k==='gold'||o.k==='sage'||o.k==='fete'||o.k==='hero')gift(o,ds);
  else if(o.k==='meteor'){const q=Math.max(0,1-o.t/o.T);o.px=o.x+Math.cos(o.a)*q*22;o.py=o.y+Math.sin(o.a)*q*9;o.h=q*24;for(let k=0;k<2;k++)if(Math.random()<ds*50)bit(o.px+rnd(-.2,.2),o.py+rnd(-.2,.2),o.h,k?pick(FIRE):SMOKE,{vx:0,vz:0,vh:.3,vy:0,life:k?.6:1.3,max:k?.6:1.3,r:k?.22:.26,soft:1,grow:1});if(o.t>=o.T)impact(o)}}
let landT=0; // a few seconds more for people still floating down
function tick(ds){
  if(!list.length&&!shots.length&&(landT-=ds)<0)return;ds=Math.min(ds,.25);
  for(const p of G.people)if(p.up>0&&!p.held)p.up=Math.max(0,p.up-ds*5);// set down gently by a beam
  while(ds>0){const d=Math.min(ds,.05);ds-=d;for(const o of list.slice())if(!o.gone){move(o,d);o.x=wx(o.x)}for(let k=shots.length-1;k>=0;k--)if(shot(shots[k],d))shots.splice(k,1);
    for(let k=list.length-1;k>=0;k--)if(list[k].gone){const o=list[k];list.splice(k,1);for(const p of G.people)if(p.held===o.id)letGo(p,o.x,clamp(o.y,0,H-1));for(const a of G.animals)if(a.held===o.id)letGo(a,o.x,clamp(o.y,0,H-1))}}
}

const BIG={ufo:invade,dragon,twister,volcano,meteor,bloom},LIMIT={ufo:3,dragon:5,twister:4,volcano:3,meteor:8,bloom:4};
return{
  teach:G.teach,inspire:G.inspire,grief:G.grief,has:k=>!!BIG[k],get list(){return list},get shots(){return shots},tick,
  cast(k,x,y){const same=k==='ufo'?'mother':k;if(list.filter(o=>o.k===same).length>=LIMIT[k]){G.notify('One at a time is plenty. Let this one play out first',k,at(x,y));return}BIG[k](x,y)},
  // time slows down while something big is happening, so the damage is not mended before it has been seen
  pace(v){return v>2&&list.some(o=>(o.k==='ufo'&&o.mom)||['mother','dragon','twister','volcano','meteor'].includes(o.k))?2:v},
  smash,scar,harm,toll,at,near,
  zap(i){const x=i%W+.5,y=((i/W)|0)+.5,o={k:'bolt'};ignite(x,y,1,o);for(const p of near(x,y,1.7))harm(p,rnd(45,115),o);burst(x,y,14,['#fff6c0','#ffd34a','#ff7a2e'],4);if(toll(o))say('Lightning struck: '+toll(o),'bolt',x,y)},
  // small surprises that come by themselves, when surprise events are on: one curious saucer that only takes deer, or a star falling far away
  show(o){if(list.filter(q=>q.k===o.k).length<4)add({h:0,...o})},
  visit(x,y){scout(x,y,null,0)},star(x,y){meteor(x,y,true)},
  clear(){list=[];shots=[]},
  save(){return list.filter(o=>!o.gone).map(o=>({...o,lk:undefined,fly:[]}))},
  load(a){shots=[];list=Array.isArray(a)?a.filter(o=>o&&(UFO[o.st]&&o.k==='ufo'||MOTHER[o.st]&&o.k==='mother'||DRAGON[o.st]&&o.st!=='fly'&&o.k==='dragon'||['twister','volcano','meteor','bloom','gold','sage','fete','hero'].includes(o.k))&&isFinite(o.x)&&isFinite(o.y)).map(o=>({...o,h:+o.h||0,t:+o.t||0,got:Array.isArray(o.got)?o.got:[],fly:[],flow:Array.isArray(o.flow)?o.flow:[],arms:Array.isArray(o.arms)?o.arms:[],st:o.st==='beam'?'seek':o.st})):[];
    for(const p of G.people)if(p.held){const o=byId(p.held);if(!(o&&p.up<0&&o.got.includes(p.id)))letGo(p,p.x,p.y)}else p.up=0;for(const a of G.animals)if(a.held)letGo(a,a.x,a.y)},
  draw2,
};

// ---------- drawing on the flat map ----------
function draw2(c,T){
  const E=(x,y,a,b,f)=>{c.fillStyle=f;c.beginPath();c.ellipse(x,y,a,b,0,0,7);c.fill()},U=.55;
  for(const o of list){
    if(o.k==='volcano'){for(const f of o.flow){const k=clamp(1.2-f[2]/16,.15,1);E(f[0],f[1],.62,.46,`rgba(60,34,26,${.8})`);E(f[0],f[1],.5,.36,`rgba(255,${(90+90*Math.sin(T*3+f[0]))|0},30,${k})`)}if(o.pw>0){E(o.x,o.y-.35,.8,.45,'#3a2a26');E(o.x,o.y-.35,.62,.32,'#ff7a2e')}}
    if(o.k==='gold'){const q=clamp(Math.min(o.t,o.T-o.t),0,1);E(o.x,o.y,5.5,4.4,`rgba(255,214,84,${.16*q})`)}
    if(o.k==='hero'){const q=clamp(Math.min(o.t*3,o.T-o.t),0,1),g=c.createLinearGradient(0,o.y-9,0,o.y+.3);g.addColorStop(0,'rgba(255,236,160,0)');g.addColorStop(1,`rgba(255,226,122,${.6*q})`);c.fillStyle=g;c.fillRect(o.x-.7,o.y-9,1.4,9.3);E(o.x,o.y+.3,.8,.35,`rgba(255,236,160,${.6*q})`)}
    if(o.k==='fete')for(let k=0;k<12;k++){const a=k/12*6.283,x=o.x+Math.cos(a)*3.6,y=o.y+Math.sin(a)*3-.8+Math.sin(T*2+k)*.08;E(x,y,.34,.34,'rgba(255,190,90,.3)');E(x,y,.14,.17,['#ff8a5b','#ffd34a','#ff6b8a'][k%3])}
    if(o.k==='sage'){const y=o.y-(o.up||0)*U,q=o.up?clamp(1-o.up/4,0,1):1;c.globalAlpha=q;E(o.x,o.y+.3,.25,.09,'rgba(0,0,0,.2)');E(o.x,y-.35,.75,.75,'rgba(190,220,255,.3)');c.fillStyle='#e9eef8';c.beginPath();c.moveTo(o.x-.26,y+.3);c.lineTo(o.x-.1,y-.42);c.lineTo(o.x+.1,y-.42);c.lineTo(o.x+.26,y+.3);c.fill();E(o.x,y-.55,.15,.15,'#e0ac7e');E(o.x,y-.44,.13,.14,'#f4f4f4');c.strokeStyle='#8a6a42';c.lineWidth=.06;c.beginPath();c.moveTo(o.x+.32,y+.3);c.lineTo(o.x+.32,y-.75);c.stroke();E(o.x+.32,y-.82,.1,.1,'#bfe0ff');c.globalAlpha=1}
    if(o.k==='bloom'){c.strokeStyle=`rgba(190,255,150,${.8*(1-o.t/o.T)})`;c.lineWidth=.35;c.beginPath();c.arc(o.x,o.y,Math.max(.1,o.r),0,7);c.stroke()}
    if(o.k==='meteor'){const q=o.t/o.T;E(o.x,o.y,.3+q*1.4,.2+q*.9,`rgba(0,0,0,${.1+.3*q})`);const x=o.px??o.x,y=(o.py??o.y)-o.h*U;E(x,y,.75,.75,'rgba(255,150,50,.45)');E(x,y,.5,.5,'#6b5648');E(x-.1,y-.1,.25,.25,'#ffb14a')}
    if(o.k==='twister'){E(o.x,o.y+.1,1.5*(o.pw||0),.7*(o.pw||0),'rgba(80,66,48,.35)');for(let k=0;k<14;k++){const q=k/13,r=(.25+q*q*1.9)*(o.pw||0),x=o.x+Math.sin(T*5-q*4)*.28*q,y=o.y-q*4.6;c.strokeStyle=`rgba(${150-k*2},${138-k*2},${122-k*2},.75)`;c.lineWidth=.3;c.beginPath();c.ellipse(x,y,Math.max(.05,r),Math.max(.03,r*.34),0,T*9+k,T*9+k+4.9);c.stroke()}}
    if(o.k==='ufo'||o.k==='mother'){const big=o.k==='mother',s=big?3.3:.95,x=o.x,y=o.y-o.h*U;if(o.wait>0)continue;E(o.x,o.y+.1,s*.8,s*.3,'rgba(0,0,0,.25)');
      if(o.st==='beam'||o.st==='give'){const g=c.createLinearGradient(0,y,0,o.y+.3);g.addColorStop(0,'rgba(180,255,215,.75)');g.addColorStop(1,'rgba(180,255,215,.18)');c.fillStyle=g;c.beginPath();c.moveTo(x-s*.25,y);c.lineTo(x+s*.25,y);c.lineTo(x+(big?2.4:.85),o.y+.3);c.lineTo(x-(big?2.4:.85),o.y+.3);c.fill()}
      E(x,y-s*.22,s*.45,s*.34,'#9fe9ff');E(x,y,s,s*.34,'#7f8fa3');E(x,y-s*.05,s*.92,s*.26,o.hitT>0?'#ffd0b0':'#b9c6d4');const n=big?10:6;for(let k=0;k<n;k++){const a=k/n*6.283+T*1.5;if(Math.sin(a)<-.2)continue;E(x+Math.cos(a)*s*.8,y+Math.sin(a)*s*.2,s*.07,s*.07,(k+((T*5)|0))%2?'#5cffb0':'#ffe16a')}}
    if(o.k==='dragon'){const x=o.x,y=o.y-o.h*U,sx=Math.sin(o.yaw),sy=Math.cos(o.yaw)*.8,f=Math.sin(T*8);E(o.x,o.y,1.2,.4,'rgba(0,0,0,.25)');
      c.fillStyle='#8f2f3a';for(const d of[-1,1]){const px=-sy*d,py=sx*d*.8;c.beginPath();c.moveTo(x+sx*.5,y+sy*.5);c.lineTo(x+px*2.1+sx*.2,y+py*2.1-f*.8);c.lineTo(x+px*1.3-sx*.7,y+py*1.3-sy*.7-f*.35);c.lineTo(x-sx*.6,y-sy*.6);c.fill()}
      c.strokeStyle='#b5443f';c.lineCap='round';c.lineWidth=.5;c.beginPath();c.moveTo(x+sx*.7,y+sy*.7);c.lineTo(x-sx*.7,y-sy*.7);c.stroke();c.lineWidth=.22;c.beginPath();c.moveTo(x-sx*.7,y-sy*.7);c.quadraticCurveTo(x-sx*1.5+f*.15,y-sy*1.5,x-sx*2.1-f*.2,y-sy*2.1);c.stroke();c.lineWidth=.3;c.beginPath();c.moveTo(x+sx*.7,y+sy*.7);c.lineTo(x+sx*1.35,y+sy*1.35-.2);c.stroke();E(x+sx*1.5,y+sy*1.5-.2,.26,.22,'#c9554a');c.lineCap='butt'}}
  for(const s of shots){if(s.k==='ray'){c.strokeStyle=`rgba(140,255,150,${1-s.t/s.T})`;c.lineWidth=s.big?1.3:.22;c.beginPath();c.moveTo(s.x0,s.y0-s.h0*U);c.lineTo(s.x,s.y);c.stroke();continue}if(s.px===undefined)continue;const y=s.py-s.ph*U;if(s.k==='lava')E(s.px,y,.2,.2,'#ff8a2e');else{c.strokeStyle=s.k==='rocket'?'#e5533d':'#e8dcc0';c.lineWidth=.09;c.beginPath();c.moveTo(s.px,y);c.lineTo(s.px-Math.sin(s.yaw)*.45,y+.35);c.stroke()}}
}
};
