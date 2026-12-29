// Ruins. When the last people leave a place its buildings stay behind, fall apart over the seasons and slowly disappear under young trees.
// Now and then settlers find an old place that still has water, mend what stands and use its old name again.
// A ruined building belongs to -1 minus the number of its ruin, so nothing treats it as part of a living village.
'use strict';
globalThis.PVRuins=function(G){
const {geo:{wx,wd,hyp,idx,we,ea,midX},W,H,S,K:{G:GR,WA,FO,MO,FA,RU,SA,S_HOUSE,S_WELL,S_GRAN,S_DOCK,S_WALL,S_TEMPLE,S_MARKET,S_HALL,S_PART,S_MILL,big:BIGS}}=G,N=W*H,MOST=40;
const rnd=(a,b)=>a+Math.random()*(b-a),luck=p=>Math.random()<p,cheb=(a,b)=>Math.max(Math.abs(wd(a%W-b%W)),Math.abs(((a/W)|0)-((b/W)|0)));
const hash=n=>{const s=Math.sin(n*91.7+13.1)*43758.5453;return s-Math.floor(s)};
const list=()=>Array.isArray(S.ruins)?S.ruins:(S.ruins=[]),by=new Map();
const index=()=>{by.clear();for(const r of list())by.set(-1-r.id,r)};
const solid=s=>s===S_HOUSE||s===S_GRAN||s===S_TEMPLE||s===S_MARKET||s===S_HALL||s>=S_MILL,big=s=>BIGS.has(s);
const alive=r=>r.back?G.townById(r.back):null,title=r=>r.name?'Ruins of '+r.name:'Old ruins';
function box(c,r,f){const x0=c%W,y0=(c/W)|0;for(let y=Math.max(0,y0-r);y<=Math.min(H-1,y0+r);y++)for(let x=x0-r;x<=x0+r;x++)f(idx(x,y))}

// how far gone a building is: 0 lived in, 1 dark and empty, 2 broken open, 3 low walls under moss
const of=i=>{const o=G.structTown[i];return o<-1?by.get(o)||null:null};
function look(i){const r=of(i);if(!r)return 0;const a=S.day-r.day+S.time/24,h=hash(i);return a<3+h*9?1:a<18+h*22?2:3}

// ---------- a place is left ----------
function fall(t){ // gives the buildings of an emptied village to its ruin. false when there is nothing worth keeping
  if(!t.founded)return false;let r=list().find(r=>r.back===t.id),n=0;const L=[];
  for(let i=0;i<N;i++)if(G.structTown[i]===t.id&&i!==t.c&&(G.struct[i]||G.ter[i]===FA)){L.push(i);if(solid(G.struct[i]))n++}
  if(!n&&!r)return false;
  if(!r){r={id:t.id};list().push(r)}
  Object.assign(r,{name:t.name,c:t.c,born:t.born||0,day:S.day,pk:Math.max(t.pk||0,r.pk||0),n,back:0,told:0});index();
  for(const i of L)G.structTown[i]=-1-r.id;
  if(list().length>MOST){const old=list().filter(q=>q!==r).sort((a,b)=>a.n-b.n||a.day-b.day)[0];drop(old,true)}
  return true}
function drop(r,clear){for(let i=0;i<N;i++)if(G.structTown[i]===-1-r.id){if(clear&&G.struct[i])gone(i,true);else G.structTown[i]=-1}
  S.ruins=list().filter(q=>q!==r);index()}
// one building disappears, and a tree may take its place
function gone(i,tree){
  const s=G.struct[i];for(const j of big(s)?[i,ea(i),i+W,ea(i)+W]:[i]){if(j!==i&&G.struct[j]!==S_PART)continue;G.struct[j]=0;G.structTown[j]=-1;G.houseLvl[j]=0;if(tree)sprout(j);else touch(j)}G.moved()}
function touch(i){G.markTile(i);G.redrawAround(i);G.changed(i)}
function sprout(i){const t=G.ter[i];if(t!==GR&&t!==RU&&t!==SA||G.bush[i])return touch(i);G.ter[i]=FO;G.woodA[i]=.1;G.trailSt[i]=0;touch(i)}

// ---------- once a day ----------
function day(){
  if(!list().length)return;const P=new Map(list().map(r=>[-1-r.id,{b:[],f:[]}]));
  for(let i=0;i<N;i++){const o=G.structTown[i];if(o>-2)continue;const p=P.get(o);if(!p)G.structTown[i]=-1;else if(G.struct[i])p.b.push(i);else if(G.ter[i]===FA)p.f.push(i);else G.structTown[i]=-1}
  for(const r of list().slice()){
    const p=P.get(-1-r.id),home=alive(r),a=S.day-r.day;if(r.back&&!home)r.back=0;
    if(!p.b.some(i=>G.struct[i]!==S_PART)){drop(r);continue}
    let near=null,nd=1e9;for(const t of G.towns)if(t.founded){const d=cheb(t.c,r.c);if(d<nd){nd=d;near=t}}
    for(const i of p.f)if(luck(.08)){G.ter[i]=GR;G.crop[i]=0;G.cropSt[i]=0;G.structTown[i]=-1;touch(i);G.moved()}
    let left=p.b.reduce((n,i)=>n+(solid(G.struct[i])?1:0),0);const keep=r.n>=3?3:0;
    for(const i of p.b){const s=G.struct[i];if(!s||s===S_PART)continue;
      // neighbors come for the stones and beams
      if(near&&nd<=12&&a>2&&s!==S_TEMPLE&&s!==S_WELL&&luck(home?.07:.06)){near.stone+=big(s)?6:1.5;near.wood+=s===S_HOUSE?2:.5;if(solid(s))left--;gone(i,false);continue}
      if(home||look(i)<3||s===S_TEMPLE||s===S_HALL||s===S_WELL)continue;
      if(solid(s)&&left<=keep||keep&&hash(i+.5)>(s===S_WALL?.5:.62))continue;
      if(luck(s===S_WALL?.03:.045)){if(solid(s))left--;gone(i,true)}}
    if(home||nd<=12)continue;
    // streets fade and the woods come in
    let grass=[],wood=0,all=0;
    box(r.c,12,i=>{const t=G.ter[i];if(t===WA||t===MO)return;all++;if(t===FO)wood++;
      if(G.road[i]&&!G.struct[i]&&G.wear[i]<14&&luck(.035)){G.road[i]=0;touch(i)}
      else if((t===GR||t===RU)&&i!==r.c&&!G.struct[i]&&!G.road[i]&&!G.plan[i]&&!G.bush[i]&&G.wear[i]<14)grass.push(i)});
    if(a>4&&wood<all*.45){let k=0;for(let m=grass.length-1;m>0;m--){const j=(Math.random()*(m+1))|0;[grass[m],grass[j]]=[grass[j],grass[m]]}
      for(const i of grass){if(k>=9)break;let n=0;box(i,1,j=>{if(G.ter[j]===FO||solid(G.struct[j]))n++});if(luck(.004+.012*Math.min(n,4))){sprout(i);k++}}}
    if(a>=15&&!r.told&&r.name){r.told=1;G.tl('The forest is growing over the ruins of '+r.name,'village');G.news('ruins','The forest is growing over the ruins of '+r.name,'flag',r.c)}
  }}

// ---------- coming back ----------
// an old place settlers would choose. The walk from where they are has just been measured
function site(max){
  const ok=list().filter(r=>!r.back&&S.day-r.day>=12&&G.walk(r.c)<max&&G.water(r.c)<40&&G.pass(r.c)&&!G.struct[r.c]&&!G.towns.some(t=>cheb(t.c,r.c)<14));
  return ok.length&&luck(.3)?ok.sort((a,b)=>G.walk(a.c)-G.walk(b.c))[0].c:-1}
const at=c=>list().find(r=>r.c===c&&!r.back)||null,named=n=>list().some(r=>r.name===n&&!r.back);
function settle(t){ // the band has arrived: they mend a few houses, and the rest goes on falling apart
  const r=list().find(r=>r.id===t.old&&!r.back);t.old=0;if(!r||cheb(r.c,t.c)>4)return null;r.back=t.id;const H=[];
  for(let i=0;i<N;i++)if(G.structTown[i]===-1-r.id){const s=G.struct[i];if(s===S_HOUSE)H.push(i);else if(s===S_WELL||s===S_TEMPLE||s===S_GRAN){G.structTown[i]=t.id;if(s===S_WELL)t.wellDone=true}else if(!s&&G.ter[i]===FA)G.structTown[i]=t.id}
  H.sort((a,b)=>look(a)-look(b)||cheb(a,t.c)-cheb(b,t.c));for(const i of H.slice(0,5)){G.structTown[i]=t.id;G.houseLvl[i]=Math.min(G.houseLvl[i],2);G.markTile(i)}
  t.stone+=8;G.moved();return r}

// ---------- opening a world. Places left empty before there were ruins become nameless old ones ----------
function load(){
  S.ruins=list().filter(r=>r&&Number.isInteger(r.id)&&r.c>=0&&r.c<N&&isFinite(r.day)).map(r=>({...r,name:typeof r.name==='string'?r.name.slice(0,40):'',born:+r.born||0,pk:+r.pk||0,n:+r.n||0,back:+r.back||0})).slice(0,MOST);
  index();const st=G.struct,ow=G.structTown,L=[];for(let i=0;i<N;i++){if(ow[i]<-1&&!by.has(ow[i]))ow[i]=-1;if(ow[i]===-1&&st[i]&&st[i]!==S_DOCK&&st[i]!==S_PART&&st[i]!==2)L.push(i)}
  const left=new Set(L);for(const s of L){if(!left.delete(s))continue;const g=[s];for(let k=0;k<g.length;k++)for(const j of left)if(cheb(g[k],j)<5){left.delete(j);g.push(j)}
    const n=g.filter(i=>solid(st[i])).length;if(n<3||list().length>=MOST)continue;
    const mx=midX(g.map(i=>i%W)),my=g.reduce((a,i)=>a+((i/W)|0),0)/g.length,m=idx(Math.round(mx),Math.round(my));let c=-1,cd=1e9;
    box(m,8,i=>{const d=hyp(i%W-mx,((i/W)|0)-my);if(d<cd&&!st[i]&&G.pass(i)&&G.ter[i]!==WA){cd=d;c=i}});if(c<0)continue;
    const r={id:S.nextTown=Math.max(S.nextTown||1,...G.towns.map(t=>t.id+1)),name:'',c,born:0,day:S.day-12,pk:0,n,back:0,told:1};S.nextTown++;list().push(r);
    for(const i of g){ow[i]=-1-r.id;if(big(st[i]))for(const j of[ea(i),i+W,ea(i)+W])if(st[j]===S_PART)ow[j]=-1-r.id}
    box(c,10,i=>{if(ow[i]===-1&&G.ter[i]===FA&&!st[i])ow[i]=-1-r.id})}
  index()}

// ---------- what you see of it ----------
const shown=()=>list().filter(r=>!alive(r));
const text=r=>title(r)+'. '+(r.name?'Empty since day '+(r.day+1)+(r.pk>1?', once home to '+r.pk+' people':''):'Nobody remembers who lived here');
const near=(x,y)=>{const i=idx(Math.floor(wx(x)),y|0),r=i>=0&&i<N?of(i):null;if(r&&!alive(r))return r;return shown().find(r=>hyp(r.c%W+.5-x,((r.c/W)|0)+.5-y)<2)||null};
function html(esc){const L=shown().sort((a,b)=>b.day-a.day);if(!L.length)return'';
  return '<h4>Ruins</h4>'+L.slice(0,12).map(r=>`<button class="place" data-go="${r.c}"><span class="dot" style="background:#7d8a6a"></span><b>${esc(r.name||'Old ruins')}</b><span>${r.name?'Empty since day '+(r.day+1):'Long forgotten'}</span></button>`).join('')}
return{day,fall,look,of,site,at,named,settle,load,index,html,text,title,near,shown,get list(){return list()}}};
