// hard.js: the troubles that slow people down, and the ideas that get them through.
// Fields: every harvest tires the soil and a tired field gives less, until people learn to let fields rest.
// Deer and fish: what is taken faster than it can grow back runs out, until people learn to leave enough behind.
// Trash: a growing town leaves rubbish all over its land, until people learn to bury it and later to use it again.
// Smoke: factories make a city smoggy and its people ill, until they learn to run them cleaner.
// Space: worn out satellites stay up as junk that hits rockets, until people learn to sweep it up.
// Water: the open sea is salty. Only rivers, lakes and wells are safe to drink from, until people learn to boil sea water.
// Trees: a tree that is cut down is gone. A stump stays, and with time a young tree comes up and slowly grows tall.
globalThis.PVHard=function(G){
const {W,H,S}=G,N=W*H,{G:GR,FO,FA,WA,BR,SA,S_FACT,S_POWER}=G.K;
const REST=48; // how long a stump stays, in quarter days: twelve days, half a year
const around=(i,f)=>{const x=i%W,y=(i/W)|0;for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){if(!dx&&!dy||y+dy<0||y+dy>=H)continue;if(f(G.geo.idx(x+dx,y+dy)))return true}return false};

// ---------- trees ----------
// how tall a tree looks for the wood in it
const tall=w=>w<.45?.42+w*1.3:1;
const GROW=.0022; // wood that comes back in an hour: a young tree needs most of a year
function treeHour(i,w){const v=w+GROW;if((v*5|0)!==(w*5|0))G.markTile(i);return v}
// the last of the wood on this spot was taken. People who plant leave a young tree behind
function fell(i,t){
  const plants=t&&G.has(t,'forestry');
  if(plants){G.woodA[i]=.06;G.markTile(i)}else{G.ter[i]=GR;G.woodA[i]=0;G.stump[i]=REST+(Math.random()*16|0);G.markTile(i);G.changed(i)}
  if(t)t.cut=(t.cut||0)+1;
}
function burnt(i){G.stump[i]=REST+12+(Math.random()*20|0)}
function sprout(i){
  if(G.trailSt[i]||around(i,j=>G.struct[j]>0||G.ter[j]===FA||G.road[j]===2)){G.markTile(i);return}
  G.ter[i]=FO;G.woodA[i]=.06;G.markTile(i);G.changed(i);
}
function stumps(){const s=G.stump,winter=G.season()===3;for(let i=0;i<N;i++)if(s[i]){
  if(G.ter[i]!==GR||G.struct[i]||G.plan[i]||G.road[i]){s[i]=0;G.markTile(i)}else if(!winter&&--s[i]===0)sprout(i)}}
// how far the woodcutters walk. A long way makes people think about planting
function walked(t,n){t.tw=t.tw===undefined?n:t.tw*.9+n*.1}
function noTrees(t){t.tw=Math.max(t.tw||0,40);if(!t.bare&&t.founded){t.bare=1;G.log(t,'No trees left within reach');said('bare',t.name+' cut down every tree within reach')}}

// ---------- salt water ----------
// The sea is any wide stretch of water, and it reaches a little way up the mouths of the rivers. Works out which water is
// salty when the water has changed, and tells which tiles are different now
const wet=i=>G.ter[i]===WA||G.ter[i]===BR,SEA=1200;let salt=new Uint8Array(N),sum=-1;
function salty(){
  const T=G.ter;let h=0;for(let i=0;i<N;i++)if(T[i]===WA||T[i]===BR)h=(h*31+i)|0;if(h===sum)return false;sum=h;
  const old=salt,row=new Uint8Array(N),core=new Uint8Array(N);salt=new Uint8Array(N);
  for(let y=0;y<H;y++){let run=0;for(let x=-2;x<W+2;x++){run=wet(y*W+(x+W)%W)?run+1:0;if(run>=5)row[y*W+(x-2+W)%W]=1}}
  for(let x=0;x<W;x++){let run=2;for(let y=0;y<H+2;y++){run=y>=H||row[y*W+x]?run+1:0;if(run>=5&&y>=2)core[(y-2)*W+x]=1}}
  const Q=new Int32Array(N);let edge=[];
  for(let s=0;s<N;s++)if(core[s]===1){let n=1;Q[0]=s;core[s]=2;for(let k=0;k<n;k++){const u=Q[k],x=u%W;for(const j of[G.geo.ea(u),G.geo.we(u),u-W,u+W])if(j>=0&&j<N&&core[j]===1){core[j]=2;Q[n++]=j}}
    if(n>=SEA)for(let k=0;k<n;k++){salt[Q[k]]=1;edge.push(Q[k])}}
  for(let d=0;d<3;d++){const nx=[];for(const u of edge){const x=u%W,y=(u/W)|0;for(let b=-1;b<=1;b++)for(let a=-1;a<=1;a++){const Y=y+b;if(Y<0||Y>=H)continue;const j=G.geo.idx(x+a,Y);if(!salt[j]&&wet(j)){salt[j]=1;nx.push(j)}}}edge=nx}
  for(let i=0;i<N;i++)if(old[i]!==salt[i])G.repaint(i);
  return true}
const near4=(i,f)=>{const x=i%W,y=(i/W)|0;for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++)if(y+dy>=0&&y+dy<H){const j=G.geo.idx(x+dx,y+dy);if(G.ter[j]===WA&&f(j))return true}return false};
const freshBy=i=>near4(i,j=>!salt[j]),seaBy=i=>near4(i,j=>salt[j]);
// does this place live by the sea, with no good water close by?
function seaside(t){let n=0;if(G.WF[t.c]>18){const x=t.c%W,y=(t.c/W)|0;for(let dy=-16;dy<=16;dy+=2)for(let dx=-16;dx<=16;dx+=2)if(y+dy>=0&&y+dy<H&&salt[G.geo.idx(x+dx,y+dy)])n++}t.sea=n>2?1:0}
// may the people of this place drink from the sea?
const sips=t=>!!t&&(G.has(t,'stills')||t.grace>S.day);
const anySips=()=>G.towns.some(t=>t.sea||sips(t));
// a cup of the sea. Boiled it is fine. Raw it helps for a moment and then makes people sick
function gulp(p,t){p.thirst=Math.min(100,p.thirst+45);if(!(p.sick>0)&&Math.random()<.5)p.sick=10+Math.random()*12;if(t){t.salts=(t.salts||0)+1;if(!t.saltSaid){t.saltSaid=1;G.log(t,'Sea water made people sick');said('sea','Sea water made people sick in '+t.name)}}}
function boil(t,cups){if(G.has(t,'stills')&&!G.lit(t))t.wood=Math.max(0,t.wood-cups*.08)}

// ---------- fields ----------
// tired: 0 is fresh soil and 100 is worn out. A field that people let rest has REST_BIT on top and grows clover instead of a crop
const REST_BIT=128,tiredOf=i=>G.tired[i]&127,resting=i=>G.tired[i]>=REST_BIT;
// some years the harvest fails in one part of the world and not in the next. A blessed place, or one with good fortune, is spared
const CX=80,CY=64,yearLuck=(i,y)=>{if(y<1)return 1;const v=Math.sin((((i%W)/CX)|0)*127.1+(((i/W)/CY)|0)*311.7+y*74.7+(S.fate||0))*43758.5453,h=v-Math.floor(v);return h<.24?.3:h<.42?.65:1.05};
const lucky=t=>t&&(t.blessed>0||t.rich>S.day),luckOf=(i,t)=>lucky(t)?1.1:yearLuck(i,(S.day/24)|0);
const yieldOf=(i,t)=>Math.max(.2,1-tiredOf(i)*.0075)*luckOf(i,t);
const pale=i=>Math.min(1,tiredOf(i)/100+(1-Math.min(1,yearLuck(i,(S.day/24)|0)))*.7);
function reaped(i,t){const v=Math.min(100,tiredOf(i)+(G.has(t,'rotation')?10:13));G.tired[i]=G.has(t,'rotation')&&v>=45?v|REST_BIT:v}
function soils(){const d=G.tired,winter=G.season()===3;for(let i=0;i<N;i++)if(d[i]){
  if(G.ter[i]!==FA){d[i]=d[i]&127;if(d[i])d[i]--}
  else if(d[i]>=REST_BIT){const v=Math.max(0,(d[i]&127)-3);if(v<=10){d[i]=v;G.markTile(i)}else d[i]=v|REST_BIT}
  else if(winter)d[i]--}}
// ---------- trash ----------
const HEAP=6,rnd=(a,b)=>a+Math.random()*(b-a),clean=(t,x)=>G.has(t,x);
const openTo=i=>(G.ter[i]===GR||G.ter[i]===SA||G.ter[i]===FO)&&!G.struct[i]&&!G.plan[i]&&!G.road[i];
function drop(t,n){ // rubbish ends up around the houses, mostly where there is some already
  const R=[5,8,12][t.stage]||5,x=t.c%W,y=(t.c/W)|0;let last=-1;
  for(let k=0;k<n;k++){let to=-1;if(last>=0&&G.junk[last]<HEAP&&Math.random()<.65)to=last;
    else for(let q=0;q<7;q++){const a=Math.random()*6.283,d=2+Math.random()*R,Y=Math.round(y+Math.sin(a)*d);if(Y<0||Y>=H)continue;const i=G.geo.idx(Math.round(x+Math.cos(a)*d),Y);if(!openTo(i)||G.junk[i]>=HEAP)continue;to=i;if(G.junk[i])break}
    if(to>=0){G.junk[to]++;G.markTile(to);last=to}}}
function litter(t){ // counts what lies about, lets a little of it rot away, and adds today's
  const x=t.c%W,y=(t.c/W)|0;let n=0;
  for(let dy=-16;dy<=16;dy++)for(let dx=-16;dx<=16;dx++){const Y=y+dy;if(Y<0||Y>=H)continue;const i=G.geo.idx(x+dx,Y),v=G.junk[i];if(!v)continue;
    if(G.struct[i]||G.ter[i]===FA||G.ter[i]===WA||Math.random()<.03*v){G.junk[i]=G.struct[i]||G.ter[i]===FA||G.ter[i]===WA?0:v-1;G.markTile(i)}n+=G.junk[i]}
  if(t.pop>=18){const m=t.pop*.13*(1+t.stage*.5)+G.count(t,S_FACT)*2;t.waste=(t.waste||0)+m*(clean(t,'recycling')?.4:1);const k=Math.min(40,t.waste|0);t.waste-=k;drop(t,k);n+=k}
  t.junkN=n;t.filth=Math.min(1,n/(t.pop*4+20));
  if(t.filth>.35&&!t.filthSaid&&!clean(t,'dumps')){t.filthSaid=1;G.log(t,'Trash is piling up in the streets');said('trash',t.name+' is drowning in its own trash')}}
const messy=t=>clean(t,'dumps')&&t.junkN>8+t.pop*.45;
function pickUp(i,p,t){const n=Math.min(3,G.junk[i]);if(!n)return;G.junk[i]-=n;t.junkN=Math.max(0,t.junkN-n);G.markTile(i);
  if(clean(t,'recycling')&&!p.carry&&Math.random()<.7)p.carry=Math.random()<.5?{type:'wood',amt:n,look:'log'}:{type:'stone',amt:n,look:'stone'}}
// ---------- factory smoke ----------
function smoke(t){
  const src=G.count(t,S_FACT)*.4+(G.has(t,'steam')&&t.stage===2?.35:0)+G.count(t,S_POWER)*.25,to=Math.min(1,src)*(clean(t,'cleanair')?.06:1);
  t.smog=(t.smog||0)+(to-(t.smog||0))*.22;if(t.smog<.02)t.smog=0;if(t.smog>.3)t.smoky=(t.smoky||0)+1;
  if(t.smog>.4&&!t.smogSaid&&!clean(t,'cleanair')){t.smogSaid=1;G.log(t,'Smoke hangs over the city');said('smog','Factory smoke hangs over '+t.name+' and makes people ill')}}
function ill(t,mem){const cases=t.pop*((t.filth||0)*.004+(t.smog||0)*.011);let k=(cases|0)+(Math.random()<cases%1?1:0);
  while(k-->0){const p=mem[(Math.random()*mem.length)|0];if(p&&!p.dead&&!p.trip&&!(p.sick>0)&&!(p.immune>0))p.sick=rnd(14,28)}}
// ---------- satellites ----------
// S.orbit: up = the ones that work, junk = pieces of the ones that don't, hits = how often something was struck
const MAXUP=14,WEAR=12,sky=()=>S.orbit||(S.orbit={up:[],junk:0,hits:0,id:1,flash:0});
const ownUp=t=>S.orbit&&t.land?S.orbit.up.filter(q=>q.land===t.land).length:0;
function struck(x){const O=sky();O.hits++;O.flash=S.day*24+S.time;O.junk=Math.min(90,O.junk+x)}
function orbit(){
  if(!G.towns.some(t=>G.has(t,'satellites'))&&!S.orbit)return;const O=sky();
  for(const L of S.lands||[]){const T=G.members(L).filter(t=>t.founded&&G.has(t,'satellites')&&t.stage===2);if(!T.length)continue;
    if(O.up.length<MAXUP&&O.up.filter(q=>q.land===L.id).length<4&&S.day-(L.lastSat||-9)>=3){const t=T[0];L.lastSat=S.day;O.up.push({id:O.id++,land:L.id,day:S.day,life:WEAR+Math.random()*8});O.junk+=.5;G.log(t,'Sent up a satellite');if(!O.first){O.first=1;G.tl(L.name+' put the first satellite in orbit','event')}}
    if(T.some(t=>G.has(t,'sweepers')))O.junk=Math.max(0,O.junk-1.6)}
  for(let k=O.up.length-1;k>=0;k--){const q=O.up[k];if(S.day-q.day>q.life){O.up.splice(k,1);O.junk+=1.5}else if(Math.random()<O.junk*.0012){O.up.splice(k,1);struck(4)}}
  O.junk=Math.min(90,O.junk*.992);if(O.junk>14&&!O.said){O.said=1;G.tl('Old satellites and their broken pieces crowd the sky','event')}}
// a rocket on its way up: does it get through?
function through(o){const O=S.orbit;if(!O||Math.random()>=Math.min(.5,O.junk*.014))return true;struck(1);said('hit','Space junk hit a rocket from '+o.from+', which came back for repairs');return false}

// one line in the History now and then, not one for every place it happens to
function said(k,txt){const d=S.hardSaid||(S.hardSaid={});if(d[k]!==undefined&&S.day-d[k]<10&&S.day>=d[k])return;d[k]=S.day;G.tl(txt,'event')}
// ---------- what each place is up against, looked at once a day ----------
function day(){
  for(let i=S.day%40;i<W*H;i+=40)if(G.junk[i]){G.junk[i]--;G.markTile(i)} // what nobody lives beside rots away in time
  for(const t of G.towns){if(!t.founded)continue;seaside(t);t.salts=(t.salts||0)*.8;
    const f=G.fields(t);let s=0;for(const i of f)s+=tiredOf(i);t.worn=f.length?s/f.length:0;
    if(t.worn>45&&!t.wornSaid&&!G.has(t,'rotation')){t.wornSaid=1;G.log(t,'The fields are worn out and give less');said('worn','The fields of '+t.name+' are worn out')}
    t.over=(t.over||0)*.9;t.got=(t.got||0)*.93;litter(t);smoke(t);if(t.filth>.05||t.smog>.05)ill(t,G.folk(t))}
  orbit();
  if(S.fate===undefined||S.fate===null)S.fate=Math.random()*100;
  if(S.day%24===8)for(const t of G.towns)if(t.founded&&!lucky(t)&&G.fields(t).length>3&&yearLuck(t.c,(S.day/24)|0)<.5){G.log(t,'The harvest failed this year');said('poor','The harvest failed around '+t.name)}
}
// ---------- deer and fish ----------
// over: how much a place feels that it took too many. It only grows where people really hunted or fished the wild empty
function took(t){t.got=(t.got||0)+1}
function noGame(t,what){const now=S.day*24+S.time;if(!((t.got||0)>=8)||t.overT>now)return;t.overT=now+3;t.over=Math.min(12,(t.over||0)+.6);const k=what==='fish'?'fishSaid':'deerSaid';if(t.over>4&&!t[k]){t[k]=1;G.log(t,what==='fish'?'The fish near the shore are gone':'The deer are gone');said(k,t.name+(what==='fish'?' has fished its waters empty':' has hunted the last deer around it'))}}
const fishMin=t=>G.has(t,'seasons')?2:1;
// with hunting seasons people leave the last few deer around their home alone
const spare=t=>{if(!G.has(t,'seasons'))return false;let n=0;for(const d of G.deer)if(!d.dead&&G.geo.hyp(d.x-t.c%W,d.y-((t.c/W)|0))<26&&++n>4)return false;return true};

// ---------- what is up there, as it looks from far away ----------
function spots(T){const O=S.orbit;if(!O)return[];const a=O.up.map(q=>[q.id*7.31,1]);for(let k=0;k<Math.min(70,O.junk*1.4);k++)a.push([k*3.77+900,0]);
  return a.map(([h,k])=>{const f=n=>{const v=Math.sin(h*12.9898+n*78.233)*43758.5453;return v-Math.floor(v)};return{k,a:f(1)*6.283+T*(k?.22:.1+.08*f(5)),tilt:.25+f(2)*1.1,roll:f(3)*6.283,r:1.09+f(4)*.13}})}
function flashOn(){const O=S.orbit;return O&&O.flash&&S.day*24+S.time-O.flash<3}
function dotAt(ctx,x,y,k,s){if(k){ctx.fillStyle='#7fb8ff';ctx.fillRect(x-6*s,y-1.4*s,4.2*s,2.8*s);ctx.fillRect(x+1.8*s,y-1.4*s,4.2*s,2.8*s);ctx.fillStyle='#fff';ctx.fillRect(x-1.7*s,y-1.7*s,3.4*s,3.4*s)}else{ctx.fillStyle='#c9b9a4';ctx.fillRect(x-1.2*s,y-1.2*s,2.4*s,2.4*s)}}
function orbitRound(ctx,cx,cy,R,al,T){if(!S.orbit)return;ctx.save();ctx.globalAlpha=al;let n=0;
  for(const q of spots(T)){const X=Math.cos(q.a)*q.r,Z=Math.sin(q.a)*q.r,y=Z*Math.sin(q.tilt),d=Z*Math.cos(q.tilt),c=Math.cos(q.roll),s=Math.sin(q.roll),px=X*c-y*s,py=X*s+y*c;if(d<0&&px*px+py*py<1.01)continue;dotAt(ctx,cx+px*R,cy+py*R,q.k,1);
    if(!n++&&flashOn()){ctx.fillStyle='rgba(255,190,90,.9)';ctx.beginPath();ctx.arc(cx+px*R,cy+py*R,6+3*Math.sin(T*20),0,7);ctx.fill()}}ctx.restore()}
function orbitFlat(ctx,scr,al,T,s){if(!S.orbit)return;ctx.save();ctx.globalAlpha=al;for(const q of spots(T)){const u=(q.a/6.283%1+1)%1,p=scr(u*W,H/2+Math.sin(q.a*2+q.roll)*q.tilt*85);dotAt(ctx,p[0],p[1],q.k,s)}ctx.restore()}

return{
  orbitRound,orbitFlat,
  tiredOf,resting,yieldOf,reaped,noGame,took,fishMin,spare,day,
  fishHour:f=>Math.min(3,f+.0008+f*.0024),pale,
  // what gold buys: a while without spoiled food, and people to cart the trash away
  gold(t,part){t.rich=Math.max(t.rich||0,S.day+(part===1?12:6));const x=t.c%W,y=(t.c/W)|0;for(let dy=-16;dy<=16;dy++)for(let dx=-16;dx<=16;dx++){const Y=y+dy;if(Y<0||Y>=H)continue;const i=G.geo.idx(x+dx,Y);if(G.junk[i]&&(part===1||Math.random()<part)){G.junk[i]=0;G.markTile(i)}}t.junkN=0;t.filth=0},
  bless(t){t.grace=Math.max(t.grace||0,S.day+6);t.salts=0},
  // a wise traveler sees what hurts most and starts there
  needs:t=>[[t.sea===1,'stills'],[(t.worn||0)>25,'rotation'],[(t.over||0)>4,'seasons'],[(t.filth||0)>.25,'dumps'],[(t.smog||0)>.3,'cleanair'],[(t.filth||0)>.25,'recycling'],[!!S.orbit&&S.orbit.hits>0,'sweepers']].filter(q=>q[0]).map(q=>q[1]),
  // Spring and rain on a field
  fresh(i){if(G.tired[i]){G.tired[i]=0;G.markTile(i)}},
  // more fields when there is too little to eat
  fieldShare:t=>t.food<t.pop*3?1.25:1,
  messy,pickUp,through,ownUp,
  // trash and smoke wear people down, satellites help them think
  brains:t=>(1-.35*(t.filth||0))*(1-.15*(t.smog||0))*(1+.03*Math.min(4,ownUp(t))),
  salty,freshBy,seaBy,sips,anySips,gulp,boil,seaside,isSalt:i=>salt[i]===1,get salt(){return salt},
  // a world from before the sea was salty: places that drank from it get a year to learn
  load(){for(const t of G.towns){for(const k of['filth','smog','junkN','waste','smoky','worn','over','got','salts','tw','cut'])if(t[k]!==undefined&&!Number.isFinite(t[k]))t[k]=0}
    const O=S.orbit;if(O&&typeof O==='object'){O.up=Array.isArray(O.up)?O.up.filter(q=>q&&Number.isFinite(q.day)).slice(0,MAXUP):[];for(const k of['junk','hits','flash'])if(!Number.isFinite(O[k]))O[k]=0;O.id=O.id>0?O.id:99}else S.orbit=null;
    if(S.salt)return;S.salt=1;let n=0;for(const t of G.towns)if(t.founded&&G.WF[t.c]>60){seaside(t);if(t.sea){t.grace=S.day+24;n++}}
    if(n)G.tl('The sea has turned salty. '+(n===1?'One place by the shore has':n+' places by the shore have')+' a year to learn how to clean it','event')},
  pace:x=>[.8,.6,.6,.9][x.age||0], // how fast ideas come
  plenty:(t,pop)=>lucky(t)?.7:Math.min(.6,Math.max(pop<24?.35:.1,(t.food/pop-2)/8)), // families wait with children when there is little to eat
  tall,treeHour,fell,burnt,walked,noTrees,
  stress(t,st){if(t.sea)st.water+=Math.min(1.5,(t.salts||0)*.2);if(t.grace>S.day&&!G.has(t,'stills'))st.water=Math.max(3,st.water);st.build+=Math.min(1.2,Math.max(0,((t.tw||0)-10)/20));st.build+=(t.filth||0)*1.2;st.spirit+=(t.smog||0)*1.5+(t.filth||0)*.8;if(S.orbit&&S.orbit.hits)st.travel+=.6;if(t.stage===2)st.travel+=Math.min(.15,(t.tw||0)*.025); // a city that sends far for its wood wants to get around faster
    st.food+=Math.min(1,(t.worn||0)/70)+Math.min(.8,(t.over||0)/12)},
  can:(t,x)=>(!x.sea||t.sea===1)&&(!x.trash||(t.junkN||0)>=x.trash)&&(!x.smoky||(t.smoky||0)>=x.smoky)&&(!x.hits||!!S.orbit&&S.orbit.hits>=x.hits)&&(!x.cut||(t.cut||0)>=x.cut)&&(!x.worn||(t.worn||0)>=x.worn)&&(!x.over||(t.over||0)>=x.over),
  hour(){if(Math.floor(S.time)%6===0){stumps();soils()}},
};
};
