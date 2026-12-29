// The kind powers that lift one country up: a gold rush, a wise traveler, a festival and a hero. What the country does with its new strength depends on
// how it feels about each neighbor and on whether its people are bold or gentle: it sends help, or it marches in. Help is passed on to the next neighbor.
// borders.js moves the people who go; this file decides who goes where and what comes of it.
'use strict';
globalThis.PVGifts=function(G){
const {geo:{wx,wd,hyp,idx,we,ea,midX},W,H,S,borders:B}=G,rnd=(a,b)=>a+Math.random()*(b-a),clamp=(v,a,b)=>v<a?a:v>b?b:v,pick=a=>a[(Math.random()*a.length)|0];
const DAYS=12,GIFTS=['gold','sage','fete','hero'],land=B.land,far=(i,j)=>hyp(i%W-j%W,((i/W)|0)-((j/W)|0));
const key=(a,b)=>a<b?a*64+b:b*64+a,other=(r,id)=>land(r.a===id?r.b:r.a),towns=L=>G.members(L).filter(t=>t.founded);
const list=()=>Array.isArray(S.boons)?S.boons:(S.boons=[]),boon=id=>list().find(b=>b.land===id&&b.until>S.day)||null;
const grown=p=>p.age>=14&&!p.dead&&!p.held,brave=p=>(p.traits||[]).includes('brave');
const cap1=s=>s[0].toUpperCase()+s.slice(1);

// ---------- what a country is like, and what it would do ----------
let natT=-1,nat=new Map();
function nature(L){ // from -15 (bold) to 15 (gentle): how many of its people are brave
  const h=S.day*24+Math.floor(S.time/3);if(h!==natT){natT=h;nat.clear()}let v=nat.get(L.id);if(v!==undefined)return v;
  let n=0,b=0;for(const p of G.people)if(p.town&&p.town.land===L.id&&p.age>=5){n++;if(brave(p))b++}
  v=n?Math.round(clamp((.18-b/n)*130,-15,15)):0;nat.set(L.id,v);return v}
const word=L=>{const v=nature(L);return v<=-5?'A bold people':v>=5?'A gentle people':''};
const wants=(L,r)=>r.st==='ally'?'help':r.st==='feud'?'raid':r.mood+nature(L)>=0?'help':'raid';
const tiesOf=L=>(S.ties||[]).filter(r=>(r.a===L.id||r.b===L.id)&&land(r.a)&&land(r.b)&&B.shares(r));

// ---------- giving ----------
function townAt(x,y){let best=null,bd=1e9;for(const t of G.towns){if(!t.founded)continue;const d=hyp(t.c%W+.5-x,((t.c/W)|0)+.5-y)-t.stage*3;if(d<bd){bd=d;best=t}}
  if(best&&bd<11)return best;const o=G.own[idx(Math.floor(wx(x)),clamp(y|0,0,H-1))],L=o&&land(o);return L?towns(L).sort((a,b)=>hyp(a.c%W-x,((a.c/W)|0)-y)-hyp(b.c%W-x,((b.c/W)|0)-y))[0]||null:null}
function bestHero(t){let b=null,bv=-1;for(const p of G.people){if(p.town!==t||!grown(p)||p.hero||p.trip||p.age>p.life-12)continue;const v=(brave(p)?3:0)+((p.traits||[]).includes('strong')?1:0)+p.health/100+(p.age>18&&p.age<45?1:0);if(v>bv){bv=v;b=p}}return b}
function give(t,k,part){ // what the place itself gets. part: 1 for the place you tapped, less for the rest of its country
  if(k==='gold'){t.food+=t.pop*8*part;t.wood+=70*part;t.stone+=60*part;G.hard().gold(t,part)}
  else if(k==='sage'){if(part===1){const x=G.teach(t);G.inspire(t,.3);return x}G.inspire(t,.35*part)}
  else if(k==='fete'){for(const p of G.people)if(p.town===t){p.health=Math.min(100,p.health+35);p.energy=100;p.sick=0}G.grief(t)}
  return ''}
function cast(k,x,y){
  const t=townAt(x,y),i=idx(Math.floor(wx(x)),clamp(y|0,0,H-1));
  if(!t){G.notify('Tap a village or a country to give it this',k,i);return}
  const tx=t.c%W+.5,ty=((t.c/W)|0)+.5,L=land(t.land);let what='',h=null;
  if(k==='hero'){h=bestHero(t);if(!h){G.notify('No one in '+t.name+' can be a hero right now','hero',t.c);return}
    h.hero=1;h.health=100;h.sick=0;h.life=Math.max(h.life,h.age+25);if(!brave(h))h.traits=[...(h.traits||[]).slice(0,1),'brave'];natT=-1;what=h.name+' of '+t.name+' is a hero now'}
  G.show({k,x:h?h.x:tx,y:h?h.y:ty,who:h?h.id:0,T:k==='sage'?15:k==='fete'?16:k==='gold'?6:5});
  const idea=give(t,k,1);t.tb=Math.max(t.tb||0,72);
  if(k==='gold')what='Gold was found near '+t.name;else if(k==='sage')what='A wise traveler came to '+t.name+(idea?' and taught '+idea.toLowerCase():' with new ideas');else if(k==='fete')what=t.name+' is holding a great festival';
  G.log(t,what);G.tl(what,'power');
  if(!L){G.notify(what+'. It has no country yet, so the luck stays here',k,t.c);return}
  for(const q of towns(L))if(q!==t){give(q,k,.45);q.tb=Math.max(q.tb||0,72)}
  if(k==='fete'){party(L,what,t);return}
  boost(L,t,k,0,0,what)}
// a festival isn't about strength: everyone nearby is invited, and old quarrels look smaller
function party(L,what,t){const R=tiesOf(L);G.notify(what+(R.length?'. The neighbors are invited':''),'fete',t.c);if(!R.length)return;
  let one=false;for(const r of R.sort((a,b)=>b.mood-a.mood)){r.mood=clamp(r.mood+(r.st==='feud'?40:26),-100,100);if(r.g)continue;if(r.st==='feud'){if(r.mood>-20){r.mood=Math.max(r.mood,-6);B.turn(r,true)}continue}
    if(!one&&B.gather(r,'fest','fete')){one=true;continue}B.turn(r,true)}
  G.tl('The festival of '+L.name+' brought its neighbors closer','land')}
function boost(L,t,k,hop,from,what){
  let b=boon(L.id);if(b){b.until=Math.max(b.until,S.day+(hop?6:DAYS));b.k=k;b.hop=Math.min(b.hop,hop);b.town=t.id}else{S.boons=list().filter(q=>q.land!==L.id);list().push(b={land:L.id,town:t.id,k,day:S.day,until:S.day+(hop?6:DAYS),hop,todo:[]})}
  const busy=new Set(b.todo.map(q=>q.t)),R=tiesOf(L).filter(r=>other(r,L.id).id!==from&&!busy.has(key(r.a,r.b))&&!(r.g&&r.g.from===L.id)),
    help=R.filter(r=>wants(L,r)==='help').sort((p,q)=>q.mood-p.mood).slice(0,2),bad=R.filter(r=>wants(L,r)==='raid').sort((p,q)=>p.mood-q.mood);
  for(const r of help)b.todo.push({t:key(r.a,r.b),w:'help',h:0});
  if(bad.length&&!b.todo.some(q=>q.w==='raid')){b.todo.push({t:key(bad[0].a,bad[0].b),w:'raid',h:0})}
  for(const r of bad.slice(1)){r.mood=clamp(r.mood-8,-100,100)}
  const hs=help.map(r=>other(r,L.id).name),foe=bad.length?other(bad[0],L.id).name:'',plan=[hs.length?'wants to share it with '+hs.join(' and '):'',foe?'is getting ready to invade '+foe:''].filter(Boolean).join(', and ');
  const msg=(what?what+'. ':'')+L.name+(plan?' '+plan:from?' is stronger now':' grows stronger, and has no neighbor to share it with yet');
  G.notify(msg,foe?'spear':k,t.c);if(plan)G.tl(L.name+' '+plan,'land');go(b)}

// ---------- setting out ----------
let wait=0;
function tick(dt){if(!S.boons||!S.boons.length)return;wait-=dt;if(wait>0)return;wait=.5;
  for(const b of S.boons.slice()){if(!land(b.land)){S.boons.splice(S.boons.indexOf(b),1);continue}if(b.todo.length)go(b,.5);else if(b.until<=S.day){S.boons.splice(S.boons.indexOf(b),1);if(!b.hop)G.notify('The good fortune of '+land(b.land).name+' has run its course',b.k,-1)}}}
function go(b,h=0){const L=land(b.land);for(const q of b.todo.slice()){const r=B.byKey(q.t);q.h+=h;if(!r||!L||q.h>30){b.todo.splice(b.todo.indexOf(q),1);continue}
    if(r.g)continue;if(q.w==='raid'&&r.st==='ally')q.w='help';
    if(q.w==='help'?aid(L,r,b):raid(L,r)){b.todo.splice(b.todo.indexOf(q),1);continue}
    if(q.h>=12){b.todo.splice(b.todo.indexOf(q),1);const o=other(r,L.id); // no way over there: they do what they can from afar
      if(q.w==='help'){r.mood=clamp(r.mood+12,-100,100);G.notify(L.name+' could not reach '+o.name+', but sent kind words',b.k,r.spot);B.turn(r,true)}else{r.mood=clamp(r.mood-25,-100,100);G.notify(L.name+' could not find a way into '+o.name,'spear',r.spot);B.turn(r,true)}}}}
// the way from the nearest place of L to a place of the other country, and a spot to meet just outside it
function wayIn(L,t,off){
  for(const a of towns(L).filter(q=>q.pop>=5).sort((p,q)=>far(p.c,t.c)-far(q.c,t.c)).slice(0,2)){const w=G.way(a.c,t.c,G.has(a,'boats'));if(!w||w.length>230)continue;
    for(let n=w.length-1,best=-1;n>=0;n--){const d=far(w[n],t.c);if(d<2)continue;if(G.ter[w[n]]!==G.K.WA&&!G.struct[w[n]]){best=w[n];if(d>=off)return{s:best,a}}if(d>off+7)return best>=0?{s:best,a}:null}}
  return null}
const GOODS={food:120,wood:50,stone:30};
function aid(L,r,b){
  const O=other(r,L.id),T=towns(O).filter(t=>t.pop>=3);let best=null,bv=-1e9;
  for(const t of T){const n=Math.min(...towns(L).map(q=>far(q.c,t.c)));const v=(b.k==='gold'?G.lack(t,'food')*30+G.lack(t,'wood')*12+G.lack(t,'stone')*8:-t.tech.length*2)-n*.6+Math.random()*4;if(v>bv){bv=v;best=t}}
  if(!best)return false;const w=wayIn(L,best,3.2);if(!w)return false;
  const e=L.id===r.a?0:1,A=B.crew(L,w.s,b.k==='gold'?6:4,.25,b.k==='hero'),C=B.crew(O,w.s,3,.3,false,best);if(!A.length||!C.length)return false;
  if(!B.send(r,'aid',w.s,e?[C,A]:[A,C],[e?best:w.a,e?w.a:best],{from:L.id,to:best.id,gift:b.k,hop:b.hop,why:''}))return false;
  if(b.k==='gold'){const g=Object.keys(GOODS).sort((p,q)=>G.lack(best,q)*GOODS[q]-G.lack(best,p)*GOODS[p]||GOODS[q]-GOODS[p]);A.forEach((p,m)=>{if(m<4&&!p.hero){const k=g[m%2],n=Math.round(GOODS[k]*.6);p.trip.good=k;p.trip.amt=n;const h=p.town;h[k]=Math.max(0,h[k]-n*.5)}})}
  G.notify('People of '+L.name+' are on their way to help '+best.name+' in '+O.name,'cart',w.a.c);return true}
function raid(L,r){
  if(G.war.at(r.a,r.b))return G.war.strike(L.id); // already at war: this is their next march
  const O=other(r,L.id),T=towns(O).filter(t=>t.pop>=1),many=T.length>1,q=T.map(t=>[Math.min(...towns(L).map(a=>far(a.c,t.c)))+t.stage*7+(many&&t.id===O.cap?45:0),t]).sort((a,b)=>a[0]-b[0]);
  for(const[,t]of q.slice(0,3)){const w=wayIn(L,t,3.5+t.stage);if(!w)continue;const e=L.id===r.a?0:1,A=B.crew(L,w.s,14,.35,true);let D=B.crew(O,w.s,14,.5,true,t);if(!D.length)D=B.crew(O,w.s,6,.4,true);
    if(A.length<3||!D.length)continue;
    // friends of the ones under attack come running
    const mates=[];for(const x of tiesOf(O)){if(x===r||x.st!=='ally')continue;const f=other(x,O.id);if(f.id===L.id)continue;const c=B.crew(f,w.s,5,.2,true);if(c.length){mates.push(...c);G.notify(f.name+' is sending help to '+t.name,'flag',t.c)}}
    if(!B.send(r,'raid',w.s,e?[D.concat(mates),A]:[A,D.concat(mates)],[e?t:w.a,e?w.a:t],{from:L.id,to:t.id,gift:'',hop:0,why:''}))continue;
    G.notify(A.length+' raiders from '+L.name+' are marching on '+t.name+' in '+O.name,'spear',w.a.c);G.tl(L.name+' sent raiders to '+t.name+' in '+O.name,'land');
    r.st='feud';r.since=S.day;r.last=S.day;r.mood=Math.min(r.mood,-45);r.over=t.name;return true}
  return false}

// ---------- what comes of it ----------
const strength=p=>{const t=p.town;return(1+(G.has(t,'spears')?.6:0)+(G.has(t,'blasting')?.5:0)+(brave(p)?.4:0)+(p.hero?5:0))*clamp(p.health/80,.4,1.1)};
function begin(r){const g=r.g,t=G.townById(g.to),L=land(g.from);if(!t||!L)return;
  if(g.k==='aid')G.notify('Help from '+L.name+' has reached '+t.name,g.gift==='gold'?'cart':g.gift,g.s);
  else{const n=[0,0];for(const p of B.goers(r))n[p.trip.s]++;const e=L.id===r.a?0:1;G.notify('Battle at '+t.name+': '+n[e]+' from '+L.name+' against '+n[1-e],'spear',g.s)}}
function finish(r,P,g){const L=land(g.from),t=G.townById(g.to),O=L&&other(r,L.id);if(!L||!O||!t||t.land!==O.id){r.last=S.day;return}
  if(!P){if(g.k==='raid')G.notify('The raiders from '+L.name+' lost their way and turned back','spear',g.s);r.last=S.day;return}
  (g.k==='aid'?helped:fought)(r,P,g,L,O,t);r.last=S.day}
function helped(r,P,g,L,O,t){
  const e=L.id===r.a?0:1,A=P.filter(p=>p.trip.s===e),h=A.find(p=>p.hero);let got={},what='';
  if(g.gift==='gold'){for(const p of A){const T=p.trip;if(T.amt>0){t[T.good]+=T.amt;got[T.good]=(got[T.good]||0)+T.amt;T.amt=0;T.good=''}}const n=Object.keys(got);what=n.length?'brought '+n.map(k=>got[k]+' '+k).join(' and ')+' to '+t.name:'lent '+t.name+' a hand';t.tb=Math.max(t.tb||0,48)}
  else if(g.gift==='sage'){const from=A[0]&&A[0].town,x=from&&G.share(from,t);what=x?'taught '+t.name+' '+x.toLowerCase():'shared its ideas with '+t.name;if(!x)G.inspire(t,.25)}
  else{for(const p of G.people)if(p.town===t){p.health=100;p.sick=0}G.grief(t);t.food+=40;what='healed the sick and helped the people of '+t.name;if(h)what=h.name+' from '+L.name+' '+what}
  r.mood=clamp(r.mood+24,-100,100);const msg=(h&&g.gift==='hero'?'':L.name+' ')+what;G.notify(msg,'cart',t.c);G.tl(msg,'land');G.log(t,'Got help from '+L.name);
  for(const x of tiesOf(L))if(x!==r)x.mood=clamp(x.mood+4,-100,100);
  // the luck moves on, a little smaller each time, and stops at a country that is already lifted
  if(g.hop<2){give(t,g.gift,.4);const more=tiesOf(O).some(x=>x!==r);if(more&&!boon(O.id))boost(O,t,g.gift,g.hop+1,L.id,'')}
  B.turn(r,true)}
function fought(r,P,g,L,O,t){
  const e=L.id===r.a?0:1,A=P.filter(p=>p.trip.s===e),D=P.filter(p=>p.trip.s!==e),lift=boon(L.id)?1.55:1.1,safe=1.25+(G.count(t,G.K.S_WALL)?.3:0)+(boon(O.id)?.35:0);
  const a=A.reduce((s,p)=>s+strength(p),0)*lift*rnd(.75,1.25),d=D.reduce((s,p)=>s+strength(p),0)*safe*rnd(.75,1.25),win=a>d,sx=g.s%W+.5,sy=((g.s/W)|0)+.5;
  const lost=[];const toll=(Q,k,max)=>{let n=0;for(const p of Q){p.health=Math.max(Math.min(p.health,18),p.health-rnd(10,34)*(k>.05?1:.5));if(n<max&&!p.hero&&Math.random()<k){n++;lost.push(p)}}};
  toll(A,win?.04:.12,win?1:3);toll(D,win?.1:.04,win?2:1);
  // someone always lives on: a small place never loses its last people to a battle
  for(const p of lost)if(p.town&&p.town.pop>8)G.die(p,'battle');
  const T=towns(O),cap=t.id===O.cap&&T.length>1,last=T.length<2;let msg;
  if(!win){msg=t.name+' drove the raiders of '+L.name+' away';t.tb=Math.max(t.tb||0,48);const b=boon(L.id);if(b)b.until=Math.min(b.until,S.day+2);r.shift=clamp((r.shift||0)+(e?1:-1)*1.5,-7,7)}
  else{
    let burnt=0;for(let k=0;k<60&&burnt<(t.stage?2:1);k++){const X=Math.floor(sx+rnd(-5,5)),Y=(sy+rnd(-5,5))|0;if(Y<0||Y>=H)continue;const i=idx(X,Y);if(G.struct[i]===G.K.S_HOUSE&&G.raze(i,'Raiders from '+L.name+' burned a house'))burnt++}
    if(!cap&&(!last||S.lands.length>2)&&G.members(L).length<14){t.land=L.id;G.dirty();t.planNow=true;G.log(t,'Taken by '+L.name);msg=L.name+' took '+t.name+' from '+O.name;if(last)msg+=', and '+O.name+' is no more'}
    else{const home=A[0]&&A[0].town||towns(L)[0];const n=[];for(const k of['food','wood','stone']){const v=Math.floor(t[k]*.4);if(v>5){t[k]-=v;home[k]+=v;n.push(v+' '+k)}}msg='Raiders from '+L.name+' beat '+t.name+(n.length?' and carried off '+n.join(', '):'')}
    r.shift=clamp((r.shift||0)+(e?-1:1)*4,-7,7);G.dirty()}
  G.notify(msg,win?'spear':'flag',t.c);G.tl(msg,'land');if(!win)G.log(t,'Drove off raiders from '+L.name);
  r.st='feud';r.since=S.day;r.mood=Math.min(r.mood,-50);r.over=t.name;
  // everyone who hears of it thinks less of the attacker, their friends most of all
  for(const x of tiesOf(L))if(x!==r){const o=other(x,L.id),z=(S.ties||[]).find(q=>(q.a===o.id&&q.b===O.id)||(q.b===o.id&&q.a===O.id));x.mood=clamp(x.mood-(z&&z.st==='ally'?26:10),-100,100)}}

// ---------- the Places sheet ----------
const NAME={gold:'a gold rush',sage:'a wise traveler',hero:'a hero'};
function landHtml(L,esc){const b=boon(L.id),n=word(L),out=[];if(b)out.push(`<div class="deal" style="color:#ffd166">Lifted by ${b.hop?'help from a neighbor':NAME[b.k]||'good luck'} until day ${b.until+1}</div>`);if(n&&S.lands.length>1)out.push(`<div class="deal">${n}</div>`);return out.join('')}
function tieHtml(r,esc){const[a,b]=[land(r.a),land(r.b)],x=wants(a,r),y=wants(b,r),D={help:'help',raid:'invade'},n=L=>`<b style="color:${L.col}">${esc(L.name)}</b>`;
  return `<div class="deal">With a gift from you, ${x===y?'either one would '+(x==='help'?'help the other':'invade the other'):n(a)+' would '+D[x]+' and '+n(b)+' would '+D[y]}</div>`}
function load(){const seen=new Set();S.boons=list().filter(b=>b&&land(b.land)&&!seen.has(b.land)&&seen.add(b.land)&&isFinite(b.until)&&GIFTS.includes(b.k));
  for(const b of S.boons){b.hop=+b.hop||0;b.todo=(Array.isArray(b.todo)?b.todo:[]).filter(q=>q&&(q.w==='help'||q.w==='raid')&&B.byKey(q.t)).map(q=>({t:q.t,w:q.w,h:+q.h||0}))}natT=-1}
return{has:k=>GIFTS.includes(k),cast,tick,begin,finish,load,boon,wants,nature,landHtml,tieHtml}};
