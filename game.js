// Pocket Valley. The web page and the Android app both run these same files.
(()=>{
'use strict';
// ---------- world constants ----------
// The world is a globe. Its map is W tiles around and H tiles from north to south: walk off the east side and you come in on the west.
// Past the top and bottom rows there is only ice.
const W=640,H=256,N=W*H,TS=16;
const LW=320,LH=224,LY=16; // a whole flat world from before the globe: it became the land on one side of it
const OW=112,OH=76,OX=104,OY=74; // the first maps were 112 by 76: their land sits here inside the bigger map
const PW=224,PH=160,PX=48,PY=32; // the maps after those were 224 by 160, and theirs sits here
const MAXP=1200,MAXT=54; // most people and most settlements in one world
const G=0,FO=1,HI=2,MO=3,WA=4,SA=5,TU=6,BR=7,RU=8,FA=9;
const BASE=[1,1.7,2.6,Infinity,Infinity,1.3,1.1,1,1.4,1.25];
const P_DIG=1,P_BRIDGE=2,P_PAVE=3,P_HOUSE=4,P_WELL=5,P_FARM=6,P_GRAN=7,P_DOCK=8,P_WALL=9,P_TEMPLE=10,P_MARKET=11,P_HALL=12,P_UP=13,P_CWALL=14,P_PALACE=15,P_MILL=16,P_KEEP=17,P_FACT=18,P_STATION=19,P_POWER=20,P_HOSP=21,P_AIR=22,P_PAD=23;
const S_HOUSE=1,S_CENTER=2,S_WELL=3,S_DRY=4,S_GRAN=5,S_DOCK=6,S_WALL=7,S_TEMPLE=8,S_MARKET=9,S_HALL=10,S_PART=11,S_MILL=12,S_KEEP=13,S_FACT=14,S_STATION=15,S_POWER=16,S_HOSP=17,S_AIR=18,S_PAD=19; // markets and halls cover two by two tiles: S_PART marks the other three
const TOWN_DAYS=30,CITY_DAYS=12,ROOM=[60,110,170]; // days as a town before it can be a city, as a city before it can lead a country, and the most people each will hold
const HCAP=[4,4,5,5,6,7,9]; // people per house: hut, wooden, stone, town house, city house, brick terrace, tower block
const RAIL=new Uint8Array(N); // tiles with a railway on them
const STAGE=['Village','Town','City'];
const DX=[1,-1,0,0,1,1,-1,-1],DY=[0,0,1,-1,1,-1,1,-1],DD=[1,1,1,1,1.4142,1.4142,1.4142,1.4142];
const HOURS_PER_DAY=24,DAYS_PER_SEASON=6,SEASONS=['Spring','Summer','Autumn','Winter'];
const SEASON_T=[14,27,12,-3];
const SPD=9; // tiles per hour on grass
const clamp=(v,a,b)=>v<a?a:v>b?b:v;
const rnd=(a,b)=>a+Math.random()*(b-a);
const ri=(a,b)=>Math.floor(rnd(a,b+1));
const pick=a=>a[Math.floor(Math.random()*a.length)];
const wx=x=>x<0?x+W:x>=W?x-W:x;                  // a column, or a place, brought back onto the map
const wd=d=>d>W/2?d-W:d<-W/2?d+W:d;              // how far east (or west, below 0) the short way round
const hyp=(dx,dy)=>{dx=wd(dx);return Math.sqrt(dx*dx+dy*dy)}; // how far apart, the short way round
const idx=(x,y)=>y*W+wx(x);
const we=i=>i%W?i-1:i+W-1,ea=i=>(i+1)%W?i+1:i+1-W; // the tiles to the west and to the east
const midX=a=>{let s=0;for(const x of a)s+=wd(x-a[0]);return wx(a[0]+s/a.length)}; // the middle of some columns that lie close together
const inb=(x,y)=>y>=0&&y<H;                      // there is no edge to the east or west

const geo={wx,wd,hyp,idx,we,ea,midX}; // for the other files

// ---------- world state ----------
let ter,wear,road,trailSt,bush,berry,woodA,fish,fire,burn,plan,planTown,struct,structTown,crop,cropSt,prog,houseLvl,berrySt;
let floodT=new Float32Array(1),floodOrig=new Uint8Array(1),stump=new Uint8Array(1),tired=new Uint8Array(1),junk=new Uint8Array(1);
function alloc(){
  ter=new Uint8Array(N);wear=new Float32Array(N);road=new Uint8Array(N);trailSt=new Uint8Array(N);
  bush=new Uint8Array(N);berry=new Float32Array(N);berrySt=new Uint8Array(N);woodA=new Float32Array(N);fish=new Float32Array(N);
  fire=new Float32Array(N);burn=new Float32Array(N);plan=new Uint8Array(N);planTown=new Int32Array(N).fill(-1);
  struct=new Uint8Array(N);structTown=new Int32Array(N).fill(-1);crop=new Float32Array(N);cropSt=new Uint8Array(N);
  prog=new Float32Array(N);houseLvl=new Uint8Array(N);floodT=new Float32Array(N);floodOrig=new Uint8Array(N);stump=new Uint8Array(N);tired=new Uint8Array(N);junk=new Uint8Array(N);
}
alloc();
const S={time:6,day:0,speed:1,paused:false,weather:'clear',wxMode:'auto',tempOff:0,deerAmt:1,wolves:true,
  showRoutes:true,showPlans:true,nextId:1,shake:0,flash:0,scenario:'wall'};
let people=[],animals=[],towns=[],particles=[],graves=[],strikes=[],clouds=[];
let WF=new Float32Array(N); // distance to fresh water
let WS=new Float32Array(N).fill(Infinity),wsOk=false,wsLate=false; // the same with the sea counted in, for people who may drink from it. Worked out only when somebody needs it
let fieldsDirty=true,dirtyTimer=0,wfSlow=0,wfNow=true;
const dirtyTiles=new Set();
const CM=new Float32Array(N); // walking cost of every tile, kept up to date by markTile and setFire
const burning=new Set();      // tiles on fire
let siDirty=true;             // the per-village list of buildings needs a recount
function cost(i){
  let c=BASE[ter[i]];
  if(c===Infinity)return c;
  if(road[i]===2)c*=0.5;else if(trailSt[i])c*=trailSt[i]===2?0.65:0.8;
  if(fire[i]>0)c+=10;
  return c;
}
function markTile(i){dirtyTiles.add(i);CM[i]=cost(i)}
function setFire(i,v){fire[i]=v;if(v>0)burning.add(i);else burning.delete(i);CM[i]=cost(i)}
function allCosts(){burning.clear();for(let i=0;i<N;i++){CM[i]=cost(i);if(fire[i]>0)burning.add(i)}siDirty=true}
// Something about the land changed at tile i. Changes that only make a walk a little faster or slower (slow) can wait;
// ones that open or close a way are worked out at once, but only for the villages near enough to care.
const REACH=60;
function terrainChanged(i=-1,slow=false){
  const x=i%W,y=(i/W)|0;
  for(const t of towns){if(i>=0&&t.founded&&(Math.abs(wd(t.c%W-x))>REACH||Math.abs(((t.c/W)|0)-y)>REACH))continue;if(slow)t.fd=Math.max(t.fd||0,1);else t.fd=2}
  if(slow){wfSlow=wfSlow||1;return}
  wfNow=true;siDirty=true;if(!fieldsDirty){fieldsDirty=true;dirtyTimer=0.25}
}
const pass=i=>BASE[ter[i]]!==Infinity;

// ---------- binary heap + dijkstra ----------
const HK=new Float64Array(N*9+16),HV=new Int32Array(N*9+16);let hn=0,hTop=0;
function hpush(k,v){let i=hn++;while(i>0){const p=(i-1)>>1;if(HK[p]<=k)break;HK[i]=HK[p];HV[i]=HV[p];i=p}HK[i]=k;HV[i]=v}
function hpop(){const top=HV[0];hTop=HK[0];const n=--hn;if(n>0){const k=HK[n],v=HV[n];let i=0;for(;;){let c=2*i+1;if(c>=n)break;if(c+1<n&&HK[c+1]<HK[c])c++;if(HK[c]>=k)break;HK[i]=HK[c];HV[i]=HV[c];i=c}HK[i]=k;HV[i]=v}return top}
// Generic dijkstra over CM. Returns the tile where stop() was true, or -1.
// opt.mo and opt.wa let it plan through rock or over water at that cost. Only the tiles it reached are cleared the next time round.
const TOUCH=new Map(),TL=new Int32Array(N);let tn=0;
function dijkstra(srcs,dist,par,opt={}){
  const old=TOUCH.get(dist);
  if(old)for(let k=0;k<old.length;k++)dist[old[k]]=Infinity;else dist.fill(Infinity);
  hn=0;tn=0;const mo=opt.mo||Infinity,wa=opt.wa||Infinity,off=opt.off;
  for(let k=0;k<srcs.length;k++){const s=srcs[k],v=off?off[k]:0;if(v<dist[s]){if(dist[s]===Infinity)TL[tn++]=s;dist[s]=v;if(par)par[s]=-1;hpush(v,s)}}
  const four=opt.four,stop=opt.stop,price=opt.price,maxN=opt.maxN||1e9,maxD=opt.maxD||Infinity;let cnt=0,res=-1;
  const nd8=four?4:8,cc=price||(j=>{const c=CM[j];if(c!==Infinity)return c;const b=ter[j];return b===MO?mo:b===WA?wa:Infinity}),plain=!price&&mo===Infinity&&wa===Infinity;
  while(hn){
    const u=hpop(),du=hTop;if(du>dist[u])continue;
    if(stop&&stop(u)){res=u;break}
    if(++cnt>maxN||du>maxD)break;
    const ux=u%W,uy=(u/W)|0;
    for(let d=0;d<nd8;d++){
      const y=uy+DY[d];if(y<0||y>=H)continue;const x=wx(ux+DX[d]);
      const j=y*W+x,c=plain?CM[j]:cc(j);if(c===Infinity)continue;
      if(d>=4&&(plain?CM[uy*W+x]===Infinity||CM[y*W+ux]===Infinity:cc(uy*W+x)===Infinity||cc(y*W+ux)===Infinity))continue;
      const nd=Math.fround(du+c*DD[d]),o=dist[j];if(nd<o){if(o===Infinity)TL[tn++]=j;dist[j]=nd;if(par)par[j]=u;hpush(nd,j)}
    }
  }
  TOUCH.set(dist,TL.slice(0,tn));
  return res;
}
const SD=new Float32Array(N).fill(Infinity),SP=new Int32Array(N),AD=new Float32Array(N),AP=new Int32Array(N);
function pathTo(par,u,start){const p=[];let g=0;while(u!==start&&u>=0&&g++<N){p.push(u);u=par[u]}p.reverse();return p}
// the way from one tile to another, looking toward the goal first
const RD=new Float32Array(N).fill(Infinity),RP=new Int32Array(N),RL=new Int32Array(N);let rn=0;
function route(from,to,maxN=2500){
  if(from===to)return [];if(CM[to]===Infinity)return null;
  for(let k=0;k<rn;k++)RD[RL[k]]=Infinity;rn=0;hn=0;
  const tx=to%W,ty=(to/W)|0,h=(x,y)=>{const a=Math.abs(wd(x-tx)),b=Math.abs(y-ty);return (a>b?a+b*.4142:b+a*.4142)*.9};
  RD[from]=0;RL[rn++]=from;hpush(h(from%W,(from/W)|0),from);let cnt=0;
  while(hn){
    const u=hpop();if(u===to)return pathTo(RP,to,from);if(++cnt>maxN)return null;
    const ux=u%W,uy=(u/W)|0,du=RD[u];
    for(let d=0;d<8;d++){
      const y=uy+DY[d];if(y<0||y>=H)continue;const x=wx(ux+DX[d]);
      const j=y*W+x,c=CM[j];if(c===Infinity)continue;
      if(d>=4&&(CM[uy*W+x]===Infinity||CM[y*W+ux]===Infinity))continue;
      const nd=du+c*DD[d];if(nd<RD[j]-1e-5){if(RD[j]===Infinity)RL[rn++]=j;RD[j]=nd;RP[j]=u;hpush(nd+h(x,y),j)}
    }
  }
  return null;
}
// the same for a long journey, over water too when they have boats
function journey(from,to,wa){
  for(let k=0;k<rn;k++)RD[RL[k]]=Infinity;rn=0;hn=0;if(from===to)return [];
  const tx=to%W,ty=(to/W)|0,h=(x,y)=>{const a=Math.abs(wd(x-tx)),b=Math.abs(y-ty);return (a>b?a+b*.4142:b+a*.4142)*.7},cc=j=>{const c=CM[j];return c!==Infinity?c:ter[j]===WA?wa:Infinity};
  RD[from]=0;RL[rn++]=from;hpush(h(from%W,(from/W)|0),from);
  while(hn){
    const u=hpop();if(u===to)return pathTo(RP,to,from);
    const ux=u%W,uy=(u/W)|0,du=RD[u];if(hTop>du+h(ux,uy)+1e-3)continue;
    for(let d=0;d<8;d++){
      const y=uy+DY[d];if(y<0||y>=H)continue;const x=wx(ux+DX[d]),j=y*W+x,c=cc(j);if(c===Infinity)continue;
      if(d>=4&&(cc(uy*W+x)===Infinity||cc(y*W+ux)===Infinity))continue;
      const nd=du+c*DD[d];if(nd<RD[j]-1e-4){if(RD[j]===Infinity)RL[rn++]=j;RD[j]=nd;RP[j]=u;hpush(nd+h(x,y),j)}
    }
  }
  return null;
}
// nearest reachable tile satisfying pred from start; returns path (array of tiles) or null
const SL=new Int32Array(N);let sn=0;
function seek(start,pred,maxN=2500){
  for(let k=0;k<sn;k++)SD[SL[k]]=Infinity;sn=1;SL[0]=start;SD[start]=0;SP[start]=-1;hn=0;hpush(0,start);let cnt=0;
  while(hn){
    const u=hpop(),du=hTop;if(du>SD[u])continue;
    if(pred(u))return pathTo(SP,u,start);
    if(++cnt>maxN)return null;
    const ux=u%W,l=ux>0?u-1:u+W-1,r=ux<W-1?u+1:u-W+1,p=u>=W,q=u<N-W,cl=CM[l],cr=CM[r],cp=p?CM[u-W]:Infinity,cq=q?CM[u+W]:Infinity;
    if(cr!==Infinity)seekTo(r,du+cr,u);if(cl!==Infinity)seekTo(l,du+cl,u);if(cq!==Infinity)seekTo(u+W,du+cq,u);if(cp!==Infinity)seekTo(u-W,du+cp,u);
    if(cr!==Infinity){if(cq!==Infinity)seekTo(r+W,du+CM[r+W]*Math.SQRT2,u);if(cp!==Infinity)seekTo(r-W,du+CM[r-W]*Math.SQRT2,u)}
    if(cl!==Infinity){if(cq!==Infinity)seekTo(l+W,du+CM[l+W]*Math.SQRT2,u);if(cp!==Infinity)seekTo(l-W,du+CM[l-W]*Math.SQRT2,u)}
  }
  return null;
}
function seekTo(j,d,u){const nd=Math.fround(d),o=SD[j];if(nd<o){if(o===Infinity)SL[sn++]=j;SD[j]=nd;SP[j]=u;hpush(nd,j)}}
function waterAdj(i){const x=i%W,y=(i/W)|0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&ter[idx(X,Y)]===WA)return true}return false}
function waterAdj4(i){const x=i%W,y=(i/W)|0;for(let d=0;d<4;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&ter[idx(X,Y)]===WA)return idx(X,Y)}return -1}
function waterField(){
  hard.salty();
  const src=[];
  for(let i=0;i<N;i++){if(CM[i]===Infinity)continue;if(struct[i]===S_WELL||hard.freshBy(i))src.push(i)}
  dijkstra(src,WF,null);wfNow=false;wfSlow=0;wsLate=true;
}
function seaField(){const src=[];for(let i=0;i<N;i++)if(CM[i]!==Infinity&&(struct[i]===S_WELL||waterAdj(i)))src.push(i);dijkstra(src,WS,null);wsOk=true;wsLate=false}
const WSF=()=>{if(!wsOk)seaField();return WS};
const wf=t=>hard.sips(t)?WSF():WF; // the water this village can use
// how far every tile near a village is from its centre. A band still looking for its home maps a much wider area.
function townField(t){
  if(!t.hf)t.hf=new Float32Array(N);
  dijkstra(CM[t.c]<Infinity?[t.c]:[],t.hf,null,{maxD:t.founded?REACH:170});t.fd=0;
}
// everything that is waiting to be worked out, at once
function computeFields(){
  if(wfNow||wfSlow)waterField();
  for(const t of towns)if(t.fd!==0||!t.hf)townField(t);
  fieldsDirty=false;
}
function allFields(){allCosts();TOUCH.delete(WF);TOUCH.delete(WS);WS.fill(Infinity);wsOk=false;wfNow=true;for(const t of towns)t.fd=2;computeFields()}
// called every frame: the urgent work first, and never more than a few milliseconds of it in one go
let slowT=0;
function fieldsTick(rdt){
  if(fieldsDirty){dirtyTimer-=rdt;if(dirtyTimer>0)return;
    const t0=performance.now();if(wfNow){waterField();if(performance.now()-t0>5)return}
    for(const t of towns)if(t.fd===2||!t.hf){townField(t);if(performance.now()-t0>5)return}
    fieldsDirty=false;return}
  slowT-=rdt;if(slowT>0)return;slowT=.35;
  let s=null;for(const t of towns)if(t.fd===1&&(!s||(t.ft||0)<(s.ft||0)))s=t;
  if(wfSlow&&(!s||++wfSlow>5))waterField();else if(wsLate&&wsOk){wsLate=false;if(hard.anySips())seaField();else wsOk=false}else if(s){townField(s);s.ft=S.day*24+S.time}
}
// move one step down a field gradient from tile i (returns next tile or -1 at minimum)
function downhill(F,i){
  const x=i%W,y=(i/W)|0;let best=-1,bv=F[i];
  for(let d=0;d<8;d++){
    const X=wx(x+DX[d]),Y=y+DY[d];if(!inb(X,Y))continue;const j=Y*W+X;
    if(F[j]<bv-1e-6){
      if(d>=4&&(!pass(y*W+X)||!pass(Y*W+x)))continue;
      if(!pass(j))continue;
      bv=F[j];best=j;
    }
  }
  return best;
}
function nearestPassable(i){
  if(pass(i))return i;
  const x0=i%W,y0=(i/W)|0;
  for(let r=1;r<20;r++)for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){
    if(Math.max(Math.abs(dx),Math.abs(dy))!==r)continue;const X=x0+dx,Y=y0+dy;if(inb(X,Y)&&pass(idx(X,Y)))return idx(X,Y)}
  return -1;
}

// ---------- names ----------
const TA=['Oak','Fern','Mill','Brook','Stone','Ash','Willow','Clover','Bramble','Hazel','Pine','Moss','Thistle','Barley','Copper','Elder','Rush','Wren','Maple','Heather','Alder','Otter','Raven','Sorrel','Larch','Fox','Juniper','Amber','Granite','Sage'];
const TB=['vale','ford','stead','hollow','field','wick','dell','combe','mere','bury','haven','croft','bridge','gate','moor','cliff','ham','burn'];
const FN=['Ada','Bo','Cy','Dot','Eli','Fay','Gus','Hal','Ivy','Jo','Kit','Lu','Mo','Ned','Ola','Pip','Quin','Rue','Sid','Tam','Uma','Vic','Wes','Xia','Yen','Zed','Ari','Bea','Cal','Dee','Ezra','Fin','Gil','Hana','Isa','Jem','Kai','Lin','Mae','Nia','Odo','Pia','Ren','Sol','Tia','Ulf','Vera','Wim'];
const FAM=['Millward','Thorne','Ashby','Reed','Fletcher','Hale','Brook','Carver','Dale','Finch','Holt','Marsh','Pike','Rowe','Stone','Tanner','Wells','Woods','Yarrow','Cobb','Larkin','Moss'];
const TRAITS={brave:['Brave','Hunts more and stands up to wolves'],lazy:['Lazy','Works slowly and naps more'],hard:['Hard-working','Works faster'],curious:['Curious','Helps the village think up new ideas'],
  quick:['Quick','Walks faster'],hardy:['Hardy','Gets thirsty, hungry, cold and sick more slowly'],strong:['Strong','Carries more wood'],green:['Green thumb','Brings home more food']};
const TKEYS=Object.keys(TRAITS);
function rollTraits(from){
  const out=[];for(const k of from||[])if(Math.random()<.5&&!out.includes(k))out.push(k);
  const n=Math.random()<.45?2:1;let g=0;while(out.length<n&&g++<20){const k=pick(TKEYS);if(out.includes(k)||(k==='lazy'&&out.includes('hard'))||(k==='hard'&&out.includes('lazy')))continue;out.push(k)}
  return out.slice(0,2);
}
const hasTrait=(p,k)=>!!(p&&p.traits&&p.traits.includes(k));
const workRate=p=>(hasTrait(p,'lazy')?.7:1)*(hasTrait(p,'hard')?1.3:1)*ages.work(p.town);
const fullName=p=>p.fam?p.name+' '+p.fam:p.name;
const PM=new Map();const byId=id=>id==null?null:PM.get(id)||null;
const SHIRTS=['#e5533d','#3f7fe0','#f2c23a','#8a5bd6','#3cb38a','#f07fb0','#ef8a2e','#2fb7c9','#d9d9d9','#7d9c3a'];
const SKIN=['#f1c9a5','#e0ac7e','#c68a5a','#8d5a3b','#f7d9bd','#a8714a'];
const HAIR=['#3b2a1e','#1e1a17','#7a4a24','#c9a24a','#a33b20','#d8d2c4','#5a3a24'];
const TCOL=['#ff7a3d','#4f8df0','#f4d03f','#b46ce0','#34c38f','#f0629b','#1fc2d0','#e8e8e8'];
function townName(){let n,g=0;do{n=pick(TA)+pick(TB);if(++g>300)n='New '+n}while(towns.some(t=>t.name===n)||ruins.named(n));return n}
// the color fewest others are using yet
function pickCol(list,used){let best=list[0],bn=1e9;for(const c of list){const n=used.filter(u=>u===c).length;if(n<bn){bn=n;best=c}}return best}

// ---------- tech ----------
const TECH=[
  {id:'pottery',name:'Clay jugs',dom:['water'],cost:70,req:[],what:'Carry water home and keep a store'},
  {id:'mining',name:'Picks and tunnels',dom:['water','travel'],cost:170,req:['pottery'],what:'Dig tunnels through mountains'},
  {id:'stills',name:'Clean sea water',dom:['water'],cost:130,req:['pottery'],sea:1,what:'Boil sea water over a fire until it is safe to drink'},
  {id:'wells',name:'Wells',dom:['water'],cost:200,req:['mining'],what:'Dig down for water, if there is any'},
  {id:'blasting',name:'Blasting powder',dom:['water','travel'],cost:260,req:['mining'],dug:8,what:'Blow open rock in moments'},
  {id:'spears',name:'Spears',dom:['food'],cost:60,req:[],what:'Better hunting, fight off wolves'},
  {id:'fishing',name:'Fishing',dom:['food'],cost:100,req:[],what:'Catch fish from the shore'},
  {id:'farming',name:'Farming',dom:['food'],cost:190,req:[],what:'Plant fields near the village'},
  {id:'roads',name:'Paved roads',dom:['travel'],cost:140,req:[],what:'Turn busy trails into fast roads'},
  {id:'carpentry',name:'Carpentry',dom:['build','travel'],cost:90,req:[],what:'Sturdier houses, bridge timbers'},
  {id:'bridges',name:'Bridges',dom:['travel','food'],cost:170,req:['carpentry'],what:'Build bridges over water'},
  {id:'forestry',name:'Tree planting',dom:['build'],cost:170,req:['carpentry'],cut:40,what:'Leave a young tree wherever one is cut down'},
  {id:'masonry',name:'Stone houses',dom:['build'],cost:220,req:['mining'],what:'Bigger, warmer stone homes'},
  {id:'clothing',name:'Warm clothes',dom:['cold'],cost:90,req:[],what:'Lose warmth more slowly'},
  {id:'rotation',name:'Resting the fields',dom:['food'],cost:200,req:['farming'],worn:30,what:'Let tired fields rest under clover until they are good again'},
  {id:'seasons',name:'Hunting seasons',dom:['food'],cost:150,req:['spears'],over:5,what:'Leave enough deer and fish for the next year'},
  {id:'dumps',name:'Rubbish pits',dom:['build','spirit'],cost:260,req:['carpentry'],trash:60,what:'Pick up the trash and bury it'},
  {id:'granary',name:'Granaries',dom:['food'],cost:150,req:['pottery'],what:'Store food so it stops spoiling'},
  {id:'boats',name:'Boats',dom:['food','travel'],cost:200,req:['fishing','carpentry'],what:'Fish from a dock and a boat, for bigger catches'},
  {id:'walls',name:'Palisades',dom:['safety'],cost:120,req:['carpentry'],what:'Fence the village to keep wolves out'},
  {id:'temple',name:'Temples',dom:['spirit'],cost:260,req:['masonry'],what:'A holy place: faster ideas, quicker healing'},
  // the iron age: a town that builds in stone can start it
  {id:'iron',age:1,name:'Iron tools',dom:['build','food','safety'],cost:420,req:['masonry'],what:'Metal tools: everything gets done faster'},
  {id:'armor',age:1,name:'Iron armor',dom:['safety'],cost:200,req:['iron','spears'],what:'Swords and armor for the army'},
  {id:'mills',age:1,name:'Windmills',dom:['food'],cost:300,req:['iron','farming'],what:'Grind the harvest, so a field feeds more people'},
  {id:'castles',age:1,name:'Castles',dom:['safety','build'],cost:320,req:['iron','walls'],what:'A stone keep that is hard to take'},
  // the steam age: only a city gets this going
  {id:'steam',age:2,name:'Steam engines',dom:['build','travel','food'],cost:1100,req:['iron','mills'],what:'Boilers and engines do the heavy work'},
  {id:'factories',age:2,name:'Factories',dom:['build'],cost:700,req:['steam'],what:'Goods, tools and brick houses made by machine'},
  {id:'recycling',age:2,name:'Recycling',dom:['build'],cost:600,req:['factories','dumps'],trash:30,what:'Less trash, and wood and stone out of what is left'},
  {id:'railways',age:2,name:'Railways',dom:['travel'],cost:600,req:['steam','roads'],what:'Trains between the cities of a country'},
  {id:'steamships',age:2,name:'Steamships',dom:['travel','food'],cost:500,req:['steam','boats'],what:'Ships that cross the sea twice as fast'},
  // the electric age
  {id:'electricity',age:3,name:'Electric light',dom:['build','cold','safety'],cost:1700,req:['factories'],what:'A power station lights the streets at night'},
  {id:'cleanair',age:3,name:'Cleaner power',dom:['spirit','build'],cost:900,req:['electricity'],smoky:6,what:'Factories without smoke, so the sky over the cities clears'},
  {id:'medicine',age:3,name:'Modern medicine',dom:['spirit'],cost:700,req:['electricity','temple'],what:'Hospitals that beat most sickness, even plague'},
  {id:'cars',age:3,name:'Cars',dom:['travel'],cost:900,req:['electricity','roads'],what:'Cars on the paved roads, trucks for the traders'},
  {id:'planes',age:3,name:'Planes',dom:['travel','safety'],cost:1100,req:['cars'],what:'An airfield, and planes to far countries'},
  {id:'satellites',age:3,name:'Satellites',dom:['travel','spirit'],cost:500,req:['planes'],what:'Eyes in the sky that bring new ideas. They wear out and stay up there as junk'},
  {id:'rockets',age:3,name:'Rockets',dom:['travel'],cost:1300,req:['satellites'],what:'A launch pad, and rockets that take people to the Moon'},
  {id:'sweepers',age:3,name:'Space sweepers',dom:['travel'],cost:1000,req:['satellites'],hits:1,what:'Machines that catch old satellites and clear the way for rockets'},
  {id:'starships',age:3,name:'Starships',dom:['travel'],cost:1800,req:['rockets'],what:'A great ship, built on the Moon, that can reach another planet'},
];
const DOMS=['water','food','travel','build','cold','safety','spirit'];
const TECHBY=Object.fromEntries(TECH.map(t=>[t.id,t]));
const has=(t,id)=>t&&t.tech.includes(id);

// ---------- noise ----------
function mulberry(a){return()=>{a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function makeNoise(seed){
  const R=mulberry(seed),g=new Float32Array(64*64);for(let i=0;i<g.length;i++)g[i]=R();
  const sm=t=>t*t*(3-2*t);
  const v=(x,y)=>{const xi=Math.floor(x),yi=Math.floor(y),xf=sm(x-xi),yf=sm(y-yi);
    const a=g[(yi&63)*64+(xi&63)],b=g[(yi&63)*64+((xi+1)&63)],c=g[((yi+1)&63)*64+(xi&63)],d=g[((yi+1)&63)*64+((xi+1)&63)];
    return a+(b-a)*xf+(c-a)*yf+(a-b-c+d)*xf*yf};
  return (x,y,oct=4)=>{let s=0,amp=1,f=1,tot=0;for(let o=0;o<oct;o++){s+=v(x*f,y*f)*amp;tot+=amp;amp*=.5;f*=2}return s/tot};
}
const hash=i=>{let h=i*374761393;h=(h^(h>>>13))*1274126177;return((h^(h>>>16))>>>0)/4294967296};

// ---------- time & weather ----------
const season=()=>Math.floor(S.day/DAYS_PER_SEASON)%4;
const isNight=()=>S.time<6||S.time>=20.5;
const raining=()=>S.weather==='rain'||S.weather==='storm';
function temp(){
  let T=SEASON_T[season()]+S.tempOff+3*Math.sin((S.time-9)/24*2*Math.PI);
  if(S.weather==='drought')T+=7;if(raining())T-=2;if(S.weather==='snow')T=Math.min(T,-1);if(S.coldSnap>0)T-=9;
  return T;
}
let NT=14; // the temperature this moment, worked out once a step
const isCold=()=>NT<8;
function rollWeather(){
  if(S.wxMode!=='auto'){S.weather=S.wxMode;return}
  const s=season(),r=Math.random();let w='clear';
  if(s===0||s===2)w=r<.5?'clear':r<.85?'rain':'storm';
  else if(s===1)w=r<.5?'clear':r<.65?'rain':r<.78?'storm':'drought';
  else w=r<.45?'clear':'snow';
  S.weather=w;
}

// ---------- entities ----------
const TM=new Map();const townById=id=>TM.get(id)||null;
// every villager, animal, task and settlement keeps the same set of fields from the start, which browsers run much faster
const asPerson=o=>({id:o.id??0,name:o.name??'',x:o.x??0,y:o.y??0,ti:o.ti??0,town:o.town??null,age:o.age??0,life:o.life??70,thirst:o.thirst??80,hunger:o.hunger??80,energy:o.energy??80,warmth:o.warmth??100,health:o.health??100,task:o.task??null,think:o.think??0,carry:o.carry??null,shirt:o.shirt??'#4a7fb0',skin:o.skin??'#e0ac7e',hair:o.hair??'#4a3020',ox:o.ox??0,oy:o.oy??0,walk:o.walk??0,act:o.act??'',home:o.home??-1,face:o.face??1,path:o.path??null,pi:o.pi??0,nx:o.nx??-1,fam:o.fam??'',traits:o.traits??null,partner:o.partner??null,parents:o.parents??null,kids:o.kids??null,sick:o.sick??0,pl:o.pl??0,immune:o.immune??0,inHouse:o.inHouse??false,scared:o.scared??0,sp:o.sp??0,far:o.far??0,farT:o.farT??0,trip:o.trip?asTrip(o.trip):null,dead:o.dead??false,held:o.held??0,up:o.up??0,bl:o.bl??0,hero:o.hero??0});
const asAnimal=o=>({id:o.id??0,kind:o.kind??'deer',x:o.x??0,y:o.y??0,ti:o.ti??0,tx:o.tx??-1,ty:o.ty??-1,t:o.t??0,fed:o.fed??0,flee:o.flee??0,fx:o.fx??0,fy:o.fy??0,al:o.al??0,face:o.face??1,walk:o.walk??0,target:o.target??null,dead:o.dead??false,held:o.held??0,up:o.up??0});
const newTask=k=>({k,st:0,t:0,e:0,job:null}),newJob=type=>({type,st:0,t:0,tile:-1,k:0,n:0,re:0,left:0,more:0,deer:null});
function makeTown(c,founded,inherit){
  const t={id:S.nextTown=Math.max(S.nextTown||1,...towns.map(q=>q.id+1)),name:townName(),col:pickCol(TCOL,towns.map(q=>q.col)),c,founded,food:founded?40:12,wood:founded?24:4,stone:0,water:0,
    tech:inherit?inherit.tech.slice():[],prog:{},log:[],dug:0,failedWell:false,wellDone:false,wd:Infinity,crisis:0,bulb:0,
    hf:new Float32Array(N).fill(Infinity),stress:{},pc:{},fire:true,pop:0,cap:0,route:null,blockedFood:false,born:S.day};
  {const r=ruins.at(c);if(r){t.old=r.id;if(r.name)t.name=r.name}}
  S.nextTown++;t.stage=0;t.land=0;t.fd=2;t.mem=[];towns.push(t);TM.set(t.id,t);fieldsDirty=true;
  if(founded){struct[c]=S_CENTER;structTown[c]=t.id;siDirty=true;markTile(c)}
  return t;
}
function makePerson(ti,town,age){
  const p=asPerson({id:S.nextId++,name:pick(FN),x:ti%W+.5,y:((ti/W)|0)+.5,ti,town,age:age??rnd(6,22),life:rnd(55,80),
    thirst:rnd(70,95),hunger:rnd(70,95),energy:rnd(70,100),warmth:100,health:100,task:null,think:Math.random(),carry:null,
    shirt:pick(SHIRTS),skin:pick(SKIN),hair:pick(HAIR),ox:rnd(-.22,.22),oy:rnd(-.18,.18),walk:0,act:'',home:-1,face:1,path:null,pi:0,nx:-1,
    fam:pick(FAM),traits:rollTraits(),partner:null,parents:[],kids:[],sick:0,immune:0});
  people.push(p);PM.set(p.id,p);return p;
}
function makeAnimal(kind,ti){
  const a=asAnimal({id:S.nextId++,kind,x:ti%W+.5,y:((ti/W)|0)+.5,ti,tx:-1,ty:-1,t:0,fed:rnd(0,20),flee:0,face:1,walk:0,target:null});
  animals.push(a);return a;
}
function histInit(){if(!S.hist||!Array.isArray(S.hist.pop))S.hist={pop:[],vil:[],born:0,died:0,every:1};if(!Array.isArray(S.tl))S.tl=[]}
function tl(txt,k){if(hush)return;histInit();S.tl.push({d:S.day+1,h:Math.floor(S.time),txt,k:k||'event'});if(S.tl.length>400){
    // births and deaths make room first, so the big moments stay
    const small=S.tl.findIndex(e=>e.k==='birth'||e.k==='death'||e.k==='family');S.tl.splice(small>=0&&small<330?small:0,1)}}
function histDay(){histInit();const H=S.hist;if(S.day%H.every!==0)return;H.pop.push(people.length);H.vil.push(towns.filter(t=>t.founded).length);
  if(H.pop.length>240){H.pop=H.pop.filter((_,k)=>k%2===0);H.vil=H.vil.filter((_,k)=>k%2===0);H.every*=2}}
// a toast for the first time something happens in this world. After that it only goes in the village's own notes
function news(key,msg,icon,tile){S.seen=S.seen||{};if(S.seen[key])return;S.seen[key]=1;notify(msg,icon,tile)}
function log(t,msg){t.log.unshift('Day '+(S.day+1)+': '+msg);if(t.log.length>6)t.log.pop()}

// ---------- countries ----------
// a city with a hall and settlements around it founds a country. own holds which country each tile belongs to
const own=new Uint8Array(N);let ownVer=1,landDirty=true;
const LCOL=['#e8483f','#3b7ff0','#f5c02e','#9b5be0','#1fae7a','#f07a22','#e458a8','#22b8cf','#8f6a3c','#5a6be8','#9ccc3c','#d9d9e2'];
const landOf=t=>t&&t.land?(S.lands||[]).find(L=>L.id===t.land)||null:null;
const members=L=>towns.filter(t=>t.land===L.id);
const flagCol=t=>{const L=landOf(t);return L?L.col:t.col};
const isCapital=t=>{const L=landOf(t);return !!L&&L.cap===t.id};
const LSUF=['mark','gard','land','realm','moor','shire','ia','heim'];
function landName(t){
  const root=(TA.find(a=>t.name.startsWith(a))||t.name).replace(/([aeiourn])e$|e$/,'$1'),used=n=>S.lands.some(L=>L.name===n)||towns.some(q=>q.name===n);
  const ends=LSUF.map(s=>root+s).filter(n=>!used(n)),good=ends.filter(n=>!/rr|ll|[bcdfghkpt]l[bcdfghklmnprst]|e[aeiou]{2}|([a-z])\1\1/.test(n));
  return good.length?pick(good):ends.length?pick(ends):'New '+t.name;
}
const townDist=(a,b)=>hyp(a.c%W-b.c%W,((a.c/W)|0)-((b.c/W)|0));
// close enough to be ruled from there, and there is a way to get there on foot or by boat
const inReach=(a,b)=>townDist(a,b)<=48&&(a.hf[b.c]<Infinity||b.hf[a.c]<Infinity||(has(a,'boats')&&has(b,'boats')));
const nameList=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+' and '+a[a.length-1];
function joinLand(t,L,quiet){t.land=L.id;landDirty=true;log(t,'Joined '+L.name);if(!quiet){notify(t.name+' joined '+L.name,'flag',t.c);tl(t.name+' joined '+L.name,'land')}}
function foundLand(t,near){
  let id=1;while(S.lands.some(L=>L.id===id))id++;
  const L={id,name:landName(t),col:pickCol(LCOL,S.lands.map(q=>q.col)),cap:t.id,born:S.day};S.lands.push(L);
  t.land=id;for(const q of near)joinLand(q,L,true);landDirty=true;t.planNow=true;
  const msg=L.name+' is founded: '+nameList([t,...near].map(q=>q.name))+' are now one country, ruled from '+t.name;
  notify(msg,'crown',t.c);log(t,'Founded the country of '+L.name);tl(msg,'land');return L;
}
const LANDMAX=9;
function landsDay(){
  S.lands=S.lands||[];
  for(const L of S.lands.slice()){
    const M=members(L);
    if(!M.length){S.lands.splice(S.lands.indexOf(L),1);S.trade=(S.trade||[]).filter(r=>r.a!==L.id&&r.b!==L.id);S.ties=(S.ties||[]).filter(r=>r.a!==L.id&&r.b!==L.id);landDirty=true;notify(L.name+' is no more','flag',-1);tl(L.name+' is no more','land');continue}
    if(!M.some(t=>t.id===L.cap)){const b=M.slice().sort((a,b)=>(b.stage-a.stage)||(b.pop-a.pop))[0];L.cap=b.id;b.planNow=true;notify(b.name+' is the new capital of '+L.name,'crown',b.c);tl(b.name+' became the capital of '+L.name,'land')}
  }
  const free=towns.filter(t=>t.founded&&!t.land);
  for(const t of free)if(t.stage===2&&!t.land&&countStruct(t,S_HALL)&&S.day-(t.cityDay??(t.cityDay=S.day))>=CITY_DAYS&&S.lands.length<12){
    const near=towns.filter(q=>q!==t&&q.founded&&!q.land&&inReach(t,q)).sort((a,b)=>townDist(t,a)-townDist(t,b)).slice(0,2);
    if(near.length)foundLand(t,near)}
  for(const t of free)if(!t.land&&Math.random()<.3){
    let best=null,bd=1e9;for(const L of S.lands){const c=TM.get(L.cap);if(!c||!inReach(c,t)||members(L).length>=LANDMAX)continue;const d=townDist(c,t);if(d<bd){bd=d;best=L}}
    if(best)joinLand(t,best)}
}
// which land belongs to whom: every settlement holds the ground around it, farther the bigger it is
const OD=new Float32Array(N),OP=new Int32Array(N),OL=new Uint8Array(N);
function claimLands(){
  landDirty=false;const any=S.lands&&S.lands.length;
  if(any){
    const src=[],off=[],T=towns.filter(t=>t.founded&&CM[t.c]<Infinity);for(const t of T){src.push(t.c);off.push(t.land?[9,4.5,0][t.stage]:10)}
    TOUCH.delete(OD);dijkstra(src,OD,OP,{off,maxD:20,mo:2.6,wa:1.7});OL.fill(255);for(const t of T)OL[t.c]=t.land;
    const hit=TOUCH.get(OD),st=[];
    for(let k=0;k<hit.length;k++){let i=hit[k];if(OD[i]>20){continue}st.length=0;while(OL[i]===255&&OP[i]>=0){st.push(i);i=OP[i]}const v=OL[i]===255?0:OL[i];for(const j of st)OL[j]=v}
    for(let i=0;i<N;i++)own[i]=OL[i]===255?0:OL[i];
    // round off the ragged edges
    for(let pass2=0;pass2<3;pass2++){OL.set(own);for(let y=1;y<H-1;y++)for(let x=0;x<W;x++){const i=y*W+x,me=OL[i],l=x?-1:W-1,r=x<W-1?1:1-W;let same=0;
      if(OL[i+l]===me)same++;if(OL[i+r]===me)same++;if(OL[i-W]===me)same++;if(OL[i+W]===me)same++;if(OL[i+l-W]===me)same++;if(OL[i+l+W]===me)same++;if(OL[i+r-W]===me)same++;if(OL[i+r+W]===me)same++;
      if(same<4){const at=d=>OL[i+(DX[d]<0?l:DX[d]>0?r:0)+DY[d]*W];let b=me,bn=same;for(let d=0;d<8;d++){const v=at(d);if(v===b)continue;let n=0;for(let e=0;e<8;e++)if(at(e)===v)n++;if(n>bn){bn=n;b=v}}own[i]=b}}}
    borders.tug();
    // a hill or lake with one country all the way round belongs to it
    OL.fill(0);const st2=[];for(let i=0;i<N;i++){if(own[i]||OL[i])continue;st2.length=0;st2.push(i);OL[i]=1;let who=-1,edge=false;
      for(let q=0;q<st2.length;q++){const j=st2[q],x=j%W,y=(j/W)|0;if(!y||y===H-1){edge=true}
        for(let d=0;d<4;d++){const nx=wx(x+DX[d]),ny=y+DY[d];if(ny<0||ny>=H)continue;const k=ny*W+nx;if(own[k]){if(who<0)who=own[k];else if(who!==own[k])edge=true}else if(!OL[k]){OL[k]=1;st2.push(k)}}}
      if(!edge&&who>0&&st2.length<400)for(const j of st2)own[j]=who}
  }else own.fill(0);
  ownVer++;
}

// ---------- trade between countries ----------
// Cities send a villager with a cart to a place in another country that is short of something, and bring something back.
// Where there is no road they go by boat, if their city knows how to build one. What they carry comes out of one store and goes into the other.
const GOODS=['food','wood','stone','water'],LOADS={food:120,wood:50,stone:30,water:120},GWT={food:2.2,wood:1.1,stone:1,water:3},TRADERS=40;
const asTrip=o=>({from:o.from??0,to:o.to??0,st:o.st??'go',good:o.good??'',amt:o.amt??0,t:o.t??0,miss:o.miss??0,re:o.re??0,sold:o.sold??'',k:o.k??'',tie:o.tie??0,g:o.g??0,x:o.x??-1,s:o.s??0,n:o.n??0});
const nearWater=t=>t.wd<=8&&has(t,'pottery');
// how well stocked a place is: below 1 it runs short, and 2 is comfortable
function stock(t,g){
  if(g==='food')return t.food/(t.pop*8+1);if(g==='wood')return t.wood/(60+t.stage*50);if(g==='stone')return t.stone/(20+t.stage*20);
  return t.wd<=20?3:t.water/(t.pop*3+1);
}
const lack=(t,g)=>Math.max(0,1-stock(t,g));
// what it can give away and still have enough. A place by the river can fill as many jugs as it likes
function spare(t,g){return g==='food'?t.food-t.pop*20:g==='wood'?t.wood-(90+t.stage*50):g==='stone'?t.stone-(12+t.stage*8):nearWater(t)?LOADS.water:0}
function pickGood(from,to,not){
  let best='',bv=.12;for(const g of GOODS){if(g===not||spare(from,g)<LOADS[g]*.5)continue;const s=stock(to,g);if(g==='water'&&s>=1)continue;if(stock(from,g)<s*1.4)continue;if((g==='stone'||g==='wood')&&s>2.5)continue;
    const v=Math.max(0,1-s)*GWT[g]+.6/(1+(g==='food'?Math.min(s,3):s));if(v>bv){bv=v;best=g}}
  return best;
}
function load(t,g){const n=Math.floor(Math.min(LOADS[g],spare(t,g)));if(g!=='water')t[g]-=n;return n}
// ways between places, kept for a few days: over land, or across the water by boat
const TD=new Float32Array(N),TP=new Int32Array(N),WAYS=new Map();
function way(a,b,boat){
  const k=a*N+b;let w=WAYS.get(k);if(w&&S.day-w.d<(w.p?5:1)&&w.d<=S.day&&w.b===boat)return w.p;
  w={p:journey(a,b,boat?.75:Infinity),d:S.day,b:boat};if(WAYS.size>200)WAYS.clear();WAYS.set(k,w);return w.p;
}
const wayTo=(a,b,boat)=>{const w=WAYS.get(b*N+a);if(w&&w.p&&w.b===boat&&S.day-w.d<5&&w.d<=S.day&&TM.size)return w.p.slice(0,-1).reverse().concat(b);const p=way(a,b,boat);return p&&p.slice()};
function tradeLink(x,y){
  const a=Math.min(x,y),b=Math.max(x,y);S.trade=S.trade||[];let r=S.trade.find(q=>q.a===a&&q.b===b);if(r)return r;
  r={a,b,day:S.day,n:0,ab:{},ba:{}};S.trade.push(r);const A=S.lands.find(L=>L.id===x),B=S.lands.find(L=>L.id===y);
  if(A&&B){notify(A.name+' and '+B.name+' have started trading','cart',-1);tl(A.name+' and '+B.name+' started trading','trade')}
  return r;
}
function tradeOut(t,mem){
  if(!t.land||!t.stage||t.pop<15||!S.lands||S.lands.length<2||!countStruct(t,S_MARKET)||war.scarred(t)&&Math.random()<.6)return;
  let out=0,all=0;const to={};for(const p of people)if(p.trip&&!p.trip.k){all++;if(p.town===t)out++;if(p.trip.st==='go')to[p.trip.to]=(to[p.trip.to]||0)+1}
  if(out>=(isCapital(t)?3:t.stage)||all>=TRADERS)return;
  const c=[];for(const q of towns){if(!q.founded||!q.land||q.land===t.land||q.pop<5||borders.isFeud(t.land,q.land))continue;const d=townDist(t,q);if(d>150)continue;
    const g=pickGood(t,q,''),need=g?lack(q,g)*GWT[g]:0;let want=0;for(const x of GOODS)if(x!==g&&spare(q,x)>=LOADS[x]*.5)want=Math.max(want,lack(t,x)*GWT[x]);
    if(!g&&want<.3)continue;if(!q.stage&&need<.2)continue;
    c.push([(need*2+want*2+.25)*(borders.isAlly(t.land,q.land)?1.7:1)*(.8+Math.random()*.4)/((45+d)*(1+(to[q.id]||0)*.7)),q,g])}
  c.sort((a,b)=>b[0]-a[0]);const boat=has(t,'boats');
  for(const [,q,g] of c.slice(0,2)){
    const w=way(t.c,q.c,boat);if(!w||!w.length||w.length>260)continue;
    let a=null,bd=16;for(const p of mem){if(p.trip||p.carry||p.age<8||p.age>p.life-4||p.sick>0||p.health<70||p.dead)continue;const d=dist2(p,t.c);if(d<bd){bd=d;a=p}}
    if(!a)return;
    endTask(a);a.inHouse=false;a.scared=0;a.trip=asTrip({from:t.id,to:q.id,good:g,amt:g?load(t,g):0});
    if(!g)log(t,a.name+' set out for '+q.name+' to ask for help');
    news('trader',a.name+' set off from '+t.name+(g?' with '+g+' for ':' to trade with ')+q.name,'cart',t.c);return;
  }
}
// goods arrive: they go into the store, and the traders talk about how things are done at home
function goodsIn(a,t,from){
  const T=a.trip,g=T.good;if(!g||!T.amt)return;
  const short=lack(t,g);t[g]+=T.amt;t.tb=72;if(!from||!from.land||!t.land||from.land===t.land){T.good='';T.amt=0;return}
  const r=tradeLink(from.land,t.land),side=from.land===r.a?r.ab:r.ba;side[g]=(side[g]||0)+T.amt;r.n++;r.last=S.day;
  log(t,'Got '+T.amt+' '+g+' from '+from.name);
  if(short>.4&&g!=='stone'&&!(S.day-t.aidDay<5)){t.aidDay=S.day;const L=landOf(from);tl((g==='water'?'Jugs of water':g[0].toUpperCase()+g.slice(1))+' from '+from.name+(L?' in '+L.name:'')+' reached '+t.name+', which was running short','trade');news('aid',t.name+' was short of '+g+', and a trader from '+from.name+' brought some','cart',t.c)}
  T.good='';T.amt=0;
}
function swapIdeas(from,to){
  const x=DOMS.map(d=>nextTech(to,d)).filter(x=>x&&has(from,x.id)).sort((a,b)=>a.cost-b.cost)[0];if(!x)return;
  to.prog[x.id]=(to.prog[x.id]||0)+x.cost*(!x.age?.3:borders.isAlly(from.land,to.land)?.16:.06);log(to,'Traders from '+from.name+' explained '+x.name.toLowerCase());if(to.prog[x.id]>=x.cost)learn(to,x);
}
function endTrip(a){a.trip=null;a.act='';if(!pass(a.ti)){const j=nearestPassable(a.ti);if(j>=0){a.ti=j;a.x=j%W+.5;a.y=((j/W)|0)+.5}}endTask(a)}
function sail(a,j,dt){ // one step across the water, or on and off the boat
  const x=j%W+.5,y=((j/W)|0)+.5,dx=wd(x-a.x),dy=y-a.y,d=hyp(dx,dy),sp=SPD*.8*dt;if(Math.abs(dx)>.01)a.face=dx<0?-1:1;a.walk+=dt*.2;
  if(d<=sp){a.x=x;a.y=y;a.ti=j;return true}a.x=wx(a.x+dx/d*sp);a.y+=dy/d*sp;return false;
}
function runTrip(a,dt){
  const T=a.trip,home=TM.get(T.from),q=TM.get(T.to);
  // food, water and blankets for the road are packed on the cart
  a.thirst=Math.max(a.thirst,60);a.hunger=Math.max(a.hunger,60);a.energy=Math.max(a.energy,45);a.warmth=Math.max(a.warmth,50);
  if(!home||a.town!==home){endTrip(a);return}
  T.t+=dt;if(T.k){(T.k==='ship'?sea.walk:T.k==='war'?war.march:borders.march)(a,dt);return}
  if(T.st==='sell'){a.act='trade';if(T.t<1.4)return;a.act='';
    if(q){const ok=q.land&&home.land&&q.land!==home.land;T.sold=T.good;goodsIn(a,q,home);if(ok){swapIdeas(home,q);const g=pickGood(q,home,T.sold);if(g){T.good=g;T.amt=load(q,g)}}}
    T.st='back';T.t=0;a.path=null;return}
  if(T.st==='go'&&(!q||!q.founded||!q.land||q.land===home.land||borders.isFeud(q.land,home.land))){T.st='back';a.path=null}
  const goal=T.st==='go'?q.c:home.c,boat=has(home,'boats');
  if(!a.path){
    if(a.ti===goal)a.path=[];else{if(T.t<T.re)return;const p=wayTo(a.ti,goal,boat);if(!p){T.re=T.t+4;if(++T.miss>4){if(T.st==='go'){T.st='back';T.miss=0}else{log(home,'The trader '+a.name+' could not find the way home');endTrip(a)}}return}a.path=p}
    a.pi=0;a.nx=-1}
  // a few steps ahead of time when the clock runs fast
  if(a.pi<a.path.length){
    const j=a.path[a.pi],w=ter[j]===WA||ter[a.ti]===WA;let r;
    if(ter[j]===WA&&!boat)r='blocked';else if(w&&ter[j]!==MO)r=sail(a,j,dt);else{r=moveTo(a,j,dt,.85);if(r===true)wear[j]=Math.min(wear[j]+4,250)}
    if(r==='blocked'){WAYS.clear();a.path=null;T.re=0;return}
    if(r)a.pi++;if(a.pi<a.path.length)return}
  a.path=null;
  if(T.st==='go'){T.st='sell';T.t=0;return}
  const had=T.good;goodsIn(a,home,q);if(q&&had)swapIdeas(q,home);endTrip(a);
}
const tradersOf=L=>people.filter(p=>p.trip&&!p.trip.k&&p.town&&p.town.land===L.id);
function tripText(p){
  if(p.trip.k)return (p.trip.k==='ship'?sea:p.trip.k==='war'?war:borders).text(p);
  const T=p.trip,q=TM.get(T.to),to=q?q.name:'afar',L=landOf(q),load=T.amt?T.amt+' '+(T.good==='water'?'jugs of water':T.good):'';
  if(T.st==='sell')return 'Trading in '+to;
  if(T.st==='go')return (load?'Taking '+load+' to ':'Going to ask for help in ')+to+(L?' in '+L.name:'');
  return load?'Bringing '+load+' home from '+to:'On the way home from '+to;
}
// "sends wood and stone, gets food"
function dealText(L,r){
  const o=S.lands.find(q=>q.id===(r.a===L.id?r.b:r.a));if(!o)return '';const S1=r.a===L.id?r.ab:r.ba,S2=r.a===L.id?r.ba:r.ab,net=g=>((S1[g]||0)-(S2[g]||0))/LOADS[g],by=GOODS.filter(g=>S1[g]||S2[g]).sort((x,y)=>net(y)-net(x)),out=by.filter(g=>net(g)>0).slice(0,2),inn=by.filter(g=>net(g)<=0).reverse().slice(0,2);
  return `<b style="color:${o.col}">${esc(o.name)}</b>`+(out.length?': sends '+nameList(out)+(inn.length?', gets '+nameList(inn):''):inn.length?': gets '+nameList(inn):'');
}
function tradeHtml(L){
  if(S.lands.length<2)return '';const R=(S.trade||[]).filter(r=>r.a===L.id||r.b===L.id).sort((a,b)=>b.n-a.n).map(r=>dealText(L,r)).filter(Boolean),n=tradersOf(L).length;
  return (R.length?`<div class="deal">Trades with ${R.join('<br>Trades with ')}</div>`:'<div class="deal">No trade with other countries yet</div>')+(n?`<button class="deals" data-trader="${L.id}">Follow a trader (${n} out now)</button>`:'');
}
function townTrade(t){
  if(!t.founded||!t.land||S.lands.length<2)return '';
  const out=people.filter(p=>p.trip&&!p.trip.k&&p.town===t),short=GOODS.filter(g=>lack(t,g)>.4&&(g!=='stone'||t.stage));
  return (short.length?`<div class="stats"><span>Short of <b>${nameList(short)}</b></span></div>`:'')+(t.tb>0?`<div class="stats"><span>${gifts.boon(t.land)?'Good times':'Trade is going well'}: building and new ideas come faster</span></div>`:'')+
    (out.length?`<div class="stats"><span>Traders out</span></div>${out.map(p=>`<button class="place" data-tp="${p.id}"><b>${esc(p.name)}</b><span>${esc(tripText(p))}</span></button>`).join('')}`:t.stage&&!countStruct(t,S_MARKET)?'<div class="stats"><span>Needs a market before it can send traders</span></div>':'');
}

// ---------- movement ----------
function moveTo(a,j,dt,mult=1){
  const tx=j%W+.5,ty=((j/W)|0)+.5,dx=wd(tx-a.x),dy=ty-a.y,d=hyp(dx,dy);
  const c=cost(j);if(c===Infinity)return 'blocked';
  const ci=pass(a.ti)?cost(a.ti):1;
  if(road[j]===2&&a.town&&a.town.cars&&road[a.ti]===2)mult*=ages.wheels(a);
  const sp=SPD*mult*(a.traits&&a.traits.includes('quick')?1.15:1)/((ci+c)/2)*dt;a.walk+=dt;
  if(Math.abs(dx)>.01)a.face=dx<0?-1:1;
  if(d<=sp){a.x=tx;a.y=ty;if(a.ti!==j){a.ti=j;if(a.town!==undefined)wear[j]=Math.min(wear[j]+1,250)}return true}
  a.x=wx(a.x+dx/d*sp);a.y+=dy/d*sp;return false;
}
function followPath(a,dt){
  if(!a.path||a.pi>=a.path.length)return 'done';
  const r=moveTo(a,a.path[a.pi],dt);
  if(r==='blocked'){a.path=null;return 'blocked'}
  if(r)a.pi++;
  return a.pi>=a.path.length?'done':'moving';
}
function setPath(a,p){a.path=p;a.pi=0;a.nx=-1}
function followField(a,F,dt,goal=0){
  if(F[a.ti]===Infinity)return 'stuck';
  if(F[a.ti]<=goal&&a.nx<0)return 'done';
  if(a.nx<0||a.nx===a.ti){a.nx=downhill(F,a.ti);if(a.nx<0)return 'done'}
  const r=moveTo(a,a.nx,dt);
  if(r==='blocked'){a.nx=-1;return 'moving'}
  if(r){a.nx=-1;if(F[a.ti]<=goal)return 'done'}
  return 'moving';
}
// walk home: by the village's own map of its surroundings, or by looking for a way when it is farther off than that
function homeward(a,t,dt,goal){
  if(t.hf[a.ti]<Infinity){if(a.far){a.far=0;a.path=null}return followField(a,t.hf,dt,goal)}
  if(!a.far||!a.path||a.pi>=a.path.length){const now=S.day*24+S.time;if(a.farT>now)return 'stuck';a.farT=now+1.5;const p=route(a.ti,t.c,12000);if(!p){a.far=0;return 'stuck'}setPath(a,p);a.far=1}
  followPath(a,dt);return 'moving';
}
const dist2=(a,i)=>{const x=i%W+.5,y=((i/W)|0)+.5;return hyp(a.x-x,a.y-y)};

// ---------- people AI ----------
const needScore=(v,w)=>{const u=(100-v)/100;return u*u*w};
function scores(a){
  const night=isNight(),cold=isCold();
  const s={drink:needScore(a.thirst,2.3),eat:needScore(a.hunger,1.7),
    sleep:night?.36+(100-a.energy)/100*.9:(a.energy<18?.9:0),
    // in a long cold spell people still leave the fire to drink and eat before it is too late
    warm:cold&&a.warmth<85?needScore(a.warmth,2.1)*(a.warmth>8&&(a.thirst<20||a.hunger<12)?.25:1):0};
  const t=a.town;
  if(wf(t)[a.ti]===Infinity&&!(t&&t.sea)&&!raining()&&!(t&&t.water>=1)){s.drink*=.12;if(a.age>=5)s.work=.5}
  if(fire[a.ti]>0||a.scared>0)s.flee=6;
  if(a.age<5)s.play=.3;else if(!s.work)s.work=.33;
  return s;
}
function decide(a){
  const s=scores(a);let best='work',bv=-1;
  for(const k in s)if(s[k]>bv){bv=s[k];best=k}
  const cur=a.task?a.task.k:null;
  if(best===cur)return;
  if(cur==='work'||cur==='play'){if(bv<.37&&best!=='flee')return}
  else if(cur&&cur!=='idle'){const cv=s[cur]||0;if(cv>.06&&bv<cv*1.4+.12&&best!=='flee')return}
  startTask(a,best);
}
function startTask(a,k){a.task=newTask(k);a.path=null;a.nx=-1;a.act='';if(k==='work')assignJob(a)}
function endTask(a){a.task=null;a.act='';a.path=null;a.nx=-1;a.think=0}
function atCenter(a,t){return t&&t.founded&&dist2(a,t.c)<1.8}
function deposit(a){
  const t=a.town;if(!a.carry||!t)return;
  const c=a.carry;if(c.type==='food')t.food+=c.amt*(c.look==='grain'&&war.scarred(t)?.7:1);else if(c.type==='wood')t.wood+=c.amt;else if(c.type==='water')t.water+=c.amt;else if(c.type==='stone')t.stone+=c.amt;
  a.carry=null;
}
function townMembers(t){return people.filter(p=>p.town===t)}

function updPerson(a,dt){
  if(a.held)return; // up in a beam or a twister: powers.js moves them
  const t=a.town,T=NT,cold=T<8,outside=!(a.act==='sleep'&&a.inHouse);
  let tr=3.2;if(S.weather==='drought')tr*=1.7;if(T>28)tr*=1.25;if(raining()&&outside)tr*=.35;if(a.age<5)tr*=.85;
  const hk=hasTrait(a,'hardy')?.85:1;
  a.thirst-=tr*dt*hk;a.hunger-=1.7*dt*(a.age<5?.85:1)*hk;
  if(a.act!=='sleep')a.energy-=4.2*dt*(hasTrait(a,'lazy')?1.2:hasTrait(a,'hard')?1.08:1);
  const nearFire=t&&t.founded&&t.fire&&dist2(a,t.c)<2.6;
  if(cold&&!nearFire&&!(a.act==='sleep'&&a.inHouse))a.warmth-=(8-T)*.42*(has(t,'clothing')?.5:1)*hk*dt;else a.warmth+=12*dt;
  if(nearFire)a.warmth+=18*dt;
  let hd=0;if(a.thirst<=0)hd+=2.5;if(a.hunger<=0)hd+=2;if(a.warmth<=0)hd+=3;
  if(a.immune>0)a.immune-=dt;
  if(a.sick>0){const hosp=t&&countStruct2(t,S_TEMPLE);if(a.pl&&t&&t.blessed>0)a.pl=1;if(a.pl!==2)a.sick-=dt*(t&&t.hx?3:hosp?1.6:1)*(t&&t.blessed>0?3:1);hd+=a.pl?doom.toll(a):1.25*(hasTrait(a,'hardy')?.6:1)*(a.age<5||a.age>a.life*.85?1.5:1);a.energy-=1.5*dt;
    a.sp=(a.sp||0)+dt;if(a.sp>1){a.sp=0;if(a.pl)doom.spread(a,nearPeople);else for(const q of nearPeople(a.x,a.y,1.6))if(q!==a&&!(q.sick>0)&&!(q.immune>0)&&Math.random()<(hasTrait(q,'hardy')?.06:.13))q.sick=rnd(18,34)}
    if(a.sick<=0){a.sick=0;a.immune=a.pl?960:150;a.pl=0}}
  if(t&&t.blessed>0)a.health=Math.min(100,a.health+3*dt);
  a.health+=hd?-hd*dt:1.5*dt;
  a.thirst=clamp(a.thirst,0,100);a.hunger=clamp(a.hunger,0,100);a.energy=clamp(a.energy,0,100);a.warmth=clamp(a.warmth,0,100);a.health=Math.min(100,a.health);
  a.age+=dt/24;if(a.scared>0)a.scared-=dt;
  if(a.health<=0||a.age>a.life){die(a,a.health<=0?(a.thirst<=0?'thirst':a.hunger<=0?'hunger':a.warmth<=0?'cold':a.pl?'the plague':a.sick>0?'sickness':'injuries'):'age');return}
  if(a.trip){runTrip(a,dt);return}
  if(t&&a.carry&&atCenter(a,t))deposit(a);
  a.think-=dt;if(a.think<=0||!a.task){a.think=.4+Math.random()*.5;decide(a)}
  if(a.task)runTask(a,dt);
}
function die(a,why){
  a.dead=true;graves.push({x:a.x,y:a.y,t:why==='age'?30:240});if(graves.length>420)graves.shift();
  const pl=why==='the plague';if(pl)doom.gone(a);
  people.splice(people.indexOf(a),1);PM.delete(a.id);
  if(sel===a)selectPerson(null);
  const t=a.town;if(t&&a.trip)log(t,(a.trip.k?'':'The trader ')+a.name+' never came home');if(t&&why!=='age')log(t,a.name+(why==='battle'?' fell in battle':' died of '+why));
  if(t)t.grief=(t.grief||0)+1;histInit();S.hist.died++;const hw=S.hist.why||(S.hist.why={});hw[why]=(hw[why]||0)+1;
  if(!pl)tl(fullName(a)+(why==='age'?' died of old age at '+Math.floor(a.age):why==='battle'?' fell in battle':' died of '+why)+(t&&t.founded?' in '+t.name:''),'death');
}

function runTask(a,dt){
  const k=a.task.k,T=a.task,t=a.town;T.t+=dt;
  if(k==='drink'){
    if(T.st===0){
      const F=wf(t),ws=F[a.ti],ss=(t&&t.founded&&t.water>=1)?t.hf[a.ti]:Infinity;
      if(ss<ws*.9&&ss<Infinity)T.st='store';
      else if(a.thirst<14&&ws>9&&t&&t.sea&&!hard.sips(t)&&WSF()[a.ti]<ws*.7)T.st='sea'; // too thirsty to care: the sea is right there
      else if(ws<Infinity)T.st='water';else if(raining())T.st='rain';else{T.st='none';T.t=0}
    }
    if(T.st==='water'){const r=followField(a,wf(t),dt,0);if(r==='done'){T.st='sip';T.sea=WF[a.ti]>0;if(T.sea)hard.boil(t,3)}else if(r==='stuck')T.st=0}
    else if(T.st==='sea'){const r=followField(a,WSF(),dt,0);if(r==='done'){a.act='drink';hard.gulp(a,t);endTask(a)}else if(r==='stuck')T.st=0}
    else if(T.st==='sip'){a.act='drink';if(T.sea&&Math.random()<dt*5)puff(a.x+.3,a.y,'#e6ebee',1);a.thirst+=(T.sea?45:75)*dt;if(a.thirst>=99)endTask(a)}
    else if(T.st==='store'){const r=homeward(a,t,dt,1.5);if(r==='done'||r==='stuck'){if(t.water>=1){t.water-=1;a.thirst=Math.min(100,a.thirst+45);a.act='drink';if(a.thirst>94)endTask(a)}else T.st=0}}
    else if(T.st==='rain'){a.act='rain';if(raining())a.thirst+=12*dt;if(a.thirst>90||!raining())endTask(a)}
    else{a.act='thirsty';wanderNear(a,dt,t?t.c:a.ti,3);if(T.t>2)endTask(a)}
    return;
  }
  if(k==='eat'){
    if(T.st===0){if(t&&t.founded&&t.food>=1&&t.hf[a.ti]<REACH)T.st='store';else{const p=seek(a.ti,i=>bush[i]&&berry[i]>=1,1800);if(p){setPath(a,p);T.st='bush'}else{T.st='none';T.t=0}}}
    if(T.st==='store'){const r=homeward(a,t,dt,1.5);if(r==='done'||r==='stuck'){if(t.food>=1){T.e=(T.e||0)+dt;a.act='eat';if(T.e>.25){T.e=0;t.food-=1;a.hunger=Math.min(100,a.hunger+35);if(a.hunger>92)endTask(a)}}else T.st=0}}
    else if(T.st==='bush'){const r=followPath(a,dt);if(r==='done'){if(berry[a.ti]>=1){a.act='eat';T.e=(T.e||0)+dt;if(T.e>.3){T.e=0;berry[a.ti]-=1;a.hunger=Math.min(100,a.hunger+28);if(a.hunger>90)endTask(a)}}else T.st=0}else if(r==='blocked')T.st=0}
    else{a.act='hungry';wanderNear(a,dt,t?t.c:a.ti,4);if(T.t>2)endTask(a)}
    return;
  }
  if(k==='sleep'){
    if(T.st===0){
      if(a.home>=0&&struct[a.home]===S_HOUSE){const h=a.home;const p=route(a.ti,h,2500);if(p){setPath(a,p);T.st='home'}else T.st='camp'}
      else T.st='camp';
    }
    if(T.st==='home'){const r=followPath(a,dt);if(r!=='moving'){T.st='zz';a.inHouse=r==='done'}}
    else if(T.st==='camp'){if(t&&t.founded){const r=homeward(a,t,dt,2);if(r!=='moving'){T.st='zz';a.inHouse=false}}else{T.st='zz';a.inHouse=false}}
    else{a.act='sleep';a.energy+=(a.inHouse?16:11)*dt;if(a.inHouse)a.warmth+=14*dt;if((a.energy>=98&&(!isNight()||a.thirst<30||a.hunger<30||a.warmth<30))||(!isNight()&&a.energy>65)){a.inHouse=false;endTask(a)}else if(a.energy>100)a.energy=100}
    return;
  }
  if(k==='warm'){
    if(t&&t.founded&&t.fire){const r=homeward(a,t,dt,dist2(a,t.c)<2.4?2.2:.6);if(r!=='moving'){a.act='warm';if(a.warmth>95)endTask(a)}}
    else{a.act='cold';if(T.t>1.5)endTask(a)}
    return;
  }
  if(k==='flee'){
    if(T.st===0){const p=seek(a.ti,i=>fire[i]<=0&&dist2(a,i)>3.5,600);if(p)setPath(a,p);T.st=1}
    const r=followPath(a,dt);if(r!=='moving'||T.t>2){a.scared=0;endTask(a)}
    return;
  }
  if(k==='play'){
    if(T.st===0){const par=byId(a.parents&&a.parents[0])||byId(a.parents&&a.parents[1]);const near=par&&par.town===t&&hyp(par.x-a.x,par.y-a.y)<14;
      const c=near?par.ti:t&&t.founded?t.c:a.ti;const tg=randNear(c,near?2:4);const p=tg>=0?route(a.ti,tg,250):null;if(p)setPath(a,p);T.st=1}
    if(T.st===1){if(followPath(a,dt)!=='moving'){T.st=2;T.t=0}}
    else{a.act='play';if(T.t>rnd(.5,1.5))endTask(a)}
    return;
  }
  if(k==='work'){runJob(a,dt);return}
  endTask(a);
}
function randNear(c,r){const x0=c%W,y0=(c/W)|0;for(let k=0;k<12;k++){const x=x0+ri(-r,r),y=y0+ri(-r,r);if(inb(x,y)&&pass(idx(x,y)))return idx(x,y)}return -1}
function wanderNear(a,dt,c,r){
  if(!a.path||a.pi>=a.path.length){if(Math.random()<dt*2){const tg=randNear(c,r);if(tg>=0){const p=route(a.ti,tg,200);if(p)setPath(a,p)}}return}
  followPath(a,dt);
}

// ---------- jobs ----------
function hasPlan(t,type){return (t.pc[type]||0)>0}
function assignJob(a){
  const t=a.town,T=a.task;
  if(!t){T.job=newJob('roam');return}
  if(!t.founded){T.job=newJob('travel');return}
  const mem=t.mem&&t.mem.length?t.mem:townMembers(t),pop=mem.length,cnt={},big=(pop/20)|0,st=t.stage||0;
  for(const p of mem)if(!p.dead&&p.task&&p.task.job&&p!==a)cnt[p.task.job.type]=(cnt[p.task.job.type]||0)+1;
  const c=[],now=S.day*24+S.time,jf=t.jobFail||{};const add=(type,w,cap=99)=>{if(w>0&&(cnt[type]||0)<cap&&!(jf[type]>now))c.push([type,w/(1+(cnt[type]||0)*.6)])};
  add('food',t.food<pop*6?.6+2.6*(1-t.food/(pop*6)):t.food<pop*9?.15:.03);if(hard.messy(t))add('clean',.8,2+big);add('rest',.4);
  add('wood',(t.wood<20+st*20?1.2:t.wood<60+st*50?.35:.03)+((hasPlan(t,P_BRIDGE)&&t.wood<6)?1:0));
  if(has(t,'pottery')&&t.wd>3&&t.wd<Infinity)add('haul',t.water<pop*4?(.4+2.4*(1-t.water/(pop*4)))*clamp(t.wd/20,.3,2):.03);
  if(st&&has(t,'mining')&&t.stone<60+st*50&&!(t.noRock>now))add('quarry',.5,1+(big>>1));
  if(hasPlan(t,P_DIG))add('dig',t.wd===Infinity?6:2.6,has(t,'blasting')?2:5);
  if(hasPlan(t,P_BRIDGE)&&t.wood>=3)add('bridge',1.6,3);
  if(hasPlan(t,P_PAVE))add('pave',.5,2+big);
  if(hasPlan(t,P_HOUSE))add('house',1.5,3+big);
  if(hasPlan(t,P_WELL))add('well',2,3);
  if(hasPlan(t,P_FARM))add('farm',1.2,2+big);
  if(hasPlan(t,P_GRAN))add('granary',1.3,2);
  if(hasPlan(t,P_DOCK))add('dock',1.3,2);
  if(hasPlan(t,P_WALL))add('wall',.9,4);
  if(hasPlan(t,P_TEMPLE))add('temple',1,4);
  if(hasPlan(t,P_MARKET))add('market',1.2,4);
  if(hasPlan(t,P_HALL)||hasPlan(t,P_PALACE))add('hall',1.2,6);
  if(hasPlan(t,P_UP))add('up',.9,2+big);
  if(hasPlan(t,P_CWALL))add('cwall',.8,4+big);
  if(st||has(t,'iron'))for(const[p,k]of ages.LIST)if(hasPlan(t,p))add(k,1.3,5);
  let sum=0;for(const x of c)sum+=x[1];let r=Math.random()*sum,type='food';
  for(const x of c){r-=x[1];if(r<=0){type=x[0];break}}
  T.job=newJob(type);
}
function goHome(a,dt,t){const r=homeward(a,t,dt,1.2);if(r!=='moving'){deposit(a);return true}return false}
function runJob(a,dt){
  const J=a.task.job,t=a.town;J.t+=dt;
  if(!J){endTask(a);return}
  if(J.type==='travel'){const r=homeward(a,t,dt,.9);if(t.hf[a.ti]<=1.6)foundTown(t);if(r!=='moving'){a.act='';if(J.t>1)endTask(a)}return}
  if(J.type==='rest'){if(t)wanderNear(a,dt,t.c,4);if(J.t>1.5||!t)endTask(a);return} // everything is done: time to stroll around home
  if(J.type==='roam'){wanderNear(a,dt,a.ti,5);if(J.t>2)endTask(a);return}
  if(J.st==='home'){if(goHome(a,dt,t))endTask(a);return}
  switch(J.type){
    case 'food':return jobFood(a,J,t,dt);
    case 'wood':{
      if(J.st===0){const p=seek(a.ti,i=>ter[i]===FO&&woodA[i]>.38,2200);if(!p){jobFailed(t,'wood');hard.noTrees(t);return endTask(a)}hard.walked(t,p.length);setPath(a,p);J.st=1}
      if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.st=2;J.t=0}else if(r==='blocked')J.st=0;return}
      a.act='chop';if(J.t>1.2/workRate(a)){if(ter[a.ti]===FO){woodA[a.ti]-=.34;if(woodA[a.ti]<=.38)hard.fell(a.ti,t);else markTile(a.ti)}a.carry={type:'wood',amt:hasTrait(a,'strong')?5:3,look:'log'};a.act='';J.st='home'}
      return;
    }
    case 'haul':{
      if(J.st===0){const r=followField(a,wf(t),dt,0);if(r==='done'){J.st=1;J.t=0;J.sea=WF[a.ti]>0;if(J.sea)hard.boil(t,6)}else if(r==='stuck')endTask(a);return}
      a.act='fill';if(J.sea&&Math.random()<dt*6)puff(a.x+.3,a.y,'#e6ebee',1);if(J.t>(J.sea?1.1:.4)){a.carry={type:'water',amt:6,look:'jug'};a.act='';J.st='home'}
      return;
    }
    case 'dig':return jobDig(a,J,t,dt);
    case 'clean':{ // rubbish is buried where it lies, or sorted and carried home
      if(J.st===0){const p=seek(a.ti,i=>junk[i]>0,1200);if(!p){t.junkN=0;return endTask(a)}setPath(a,p);J.st=1}
      if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.st=2;J.t=0}else if(r==='blocked')J.st=0;return}
      a.act='dig';if(J.t>.8/workRate(a)){hard.pickUp(a.ti,a,t);a.act='';if(a.carry)J.st='home';else endTask(a)}
      return;
    }
    case 'quarry':{
      if(J.st===0){const p=seek(a.ti,i=>rockAdj(i)>=0,700);if(!p){t.noRock=S.day*24+S.time+30;return endTask(a)}setPath(a,p);J.st=1}
      if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.tile=rockAdj(a.ti);if(J.tile<0){J.st=0;return}J.st=2;J.t=0}else if(r==='blocked')J.st=0;return}
      a.act='dig';if(Math.random()<dt*2)puff(J.tile%W+.5,((J.tile/W)|0)+.5,'#a9a49b',1);
      if(J.t>1.6/workRate(a)){a.carry={type:'stone',amt:hasTrait(a,'strong')?6:4,look:'stone'};a.act='';J.st='home'}
      return;
    }
    case 'bridge':{
      if(J.st===0){if(!a.carry||a.carry.look!=='log'){if(!goHomeNoDep(a,dt,t))return;if(t.wood<3)return endTask(a);t.wood-=3;a.carry={type:'wood',amt:3,look:'log'}}J.st=1}
      if(J.st===1){const p=seek(a.ti,i=>pass(i)&&adjPlan(i,P_BRIDGE,t)>=0,3000);if(!p){deposit2(a,t);return endTask(a)}setPath(a,p);J.st=2}
      if(J.st===2){const r=followPath(a,dt);if(r==='done'){J.tile=adjPlan(a.ti,P_BRIDGE,t);if(J.tile<0){J.st=1;return}J.st=3;J.t=0}else if(r==='blocked')J.st=1;return}
      a.act='build';if(plan[J.tile]!==P_BRIDGE){J.st=1;return}
      prog[J.tile]+=dt;if(prog[J.tile]>=1.6){ter[J.tile]=BR;plan[J.tile]=0;prog[J.tile]=0;planTown[J.tile]=-1;t.pc[P_BRIDGE]--;a.carry=null;markTile(J.tile);redrawAround(J.tile);terrainChanged(J.tile);
        if(!hasPlan(t,P_BRIDGE)){news('bridge',t.name+' finished a bridge','bridge',J.tile);log(t,'Finished a bridge')}endTask(a)}
      return;
    }
    case 'pave':case 'house':case 'well':case 'farm':case 'granary':case 'dock':case 'wall':case 'temple':case 'market':case 'hall':case 'up':case 'cwall':return jobBuild(a,J,t,dt);
    default:if(ages.BY[J.type])return jobBuild(a,J,t,dt);
  }
  endTask(a);
}
const rockAdj=i=>{const x=i%W,y=(i/W)|0;for(let d=0;d<4;d++){const X=wx(x+DX[d*2]),Y=y+DY[d*2];if(inb(X,Y)&&ter[Y*W+X]===MO)return Y*W+X}return -1};
function goHomeNoDep(a,dt,t){return homeward(a,t,dt,1.2)!=='moving'}
function deposit2(a,t){if(a.carry&&a.carry.look==='log'){t.wood+=a.carry.amt;a.carry=null}}
function adjPlan(i,type,t){const x=i%W,y=(i/W)|0;for(let d=0;d<4;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(plan[j]===type&&planTown[j]===t.id)return j}return -1}
function redrawAround(i){const x=i%W,y=(i/W)|0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y))markTile(idx(X,Y))}}

function jobFood(a,J,t,dt){
  if(J.st===0){
    const opts=[];
    const now=S.day*24+S.time,ripe=(t.noRipe>now)?null:nearestOf(a,townIdx(t).f,i=>ter[i]===FA&&structTown[i]===t.id&&crop[i]>=1&&!(taken[i]>now));if(ripe&&ripe.length)taken[ripe[ripe.length-1]]=now+2;if(!ripe&&!(t.noRipe>now))t.noRipe=now+.25;
    if(ripe){setPath(a,ripe);J.st='harvest';return}
    let deer=null,bd=16;for(const an of deerL)if(!an.dead){const d=hyp(an.x-a.x,an.y-a.y);if(d<bd){bd=d;deer=an}}
    // hunters leave the last few deer so the herd can grow back
    if(deer&&hard.spare(t))deer=null;else if(!deer)hard.noGame(t,'deer');
    if(deer&&Math.random()<(hasTrait(a,'brave')?.85:.6))opts.push('hunt');
    if(has(t,'fishing')&&!(t.noFish>now))opts.push('fish');
    if(!(t.noBerry>now))opts.push('berry');if(deer)opts.push('hunt');
    for(const o of opts){
      if(o==='hunt'){J.deer=deer;J.st='hunt';J.re=0;return}
      if(o==='fish'){const p=seek(a.ti,i=>{const w=waterAdj4(i);return w>=0&&fish[w]>=hard.fishMin(t)},2200);if(p){setPath(a,p);J.st='fish';return}t.noFish=now+1.2;hard.noGame(t,'fish')}
      if(o==='berry'){const p=seek(a.ti,i=>bush[i]&&berry[i]>=1.5,2200);if(p){setPath(a,p);J.st='berry';return}t.noBerry=now+1.2}
    }
    J.st='none';J.t=0;return;
  }
  if(J.st==='none'){a.act='';wanderNear(a,dt,t.c,5);if(J.t>1.5)endTask(a);return}
  if(J.st==='harvest'){const r=followPath(a,dt);if(r==='done'){J.st='harvest2';J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st==='harvest2'){a.act='farm';if(J.t>1){if(ter[a.ti]===FA&&crop[a.ti]>=1){crop[a.ti]=0;cropSt[a.ti]=0;markTile(a.ti);a.carry={type:'food',amt:Math.round((hasTrait(a,'green')?5.5:4)*ages.harvest(t)*hard.yieldOf(a.ti,t)),look:'grain'};hard.reaped(a.ti,t)}a.act='';J.st='home'}return}
  if(J.st==='berry'){const r=followPath(a,dt);if(r==='done'){J.st='berry2';J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st==='berry2'){a.act='pick';if(J.t>.5){const g=Math.min(3,Math.floor(berry[a.ti]));if(g>0){berry[a.ti]-=g;a.carry={type:'food',amt:g+(hasTrait(a,'green')?1:0),look:'berry'};J.st='home'}else J.st=0;a.act=''}return}
  if(J.st==='fish'){const r=followPath(a,dt);if(r==='done'){J.st='fish2';J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st==='fish2'){a.act='fish';const w=waterAdj4(a.ti);if(w<0){J.st=0;return}if(J.t>1){if(Math.random()<.65&&fish[w]>=1){fish[w]-=1;hard.took(t);a.carry={type:'food',amt:(countDock(t)?5:3)+(hasTrait(a,'green')?1:0),look:'fish'};a.act='';J.st='home'}else J.t=.4}return}
  if(J.st==='hunt'){
    const d=J.deer;if(!d||d.dead||hyp(d.x-a.x,d.y-a.y)>18||J.t>6){endTask(a);return}
    const dd=hyp(d.x-a.x,d.y-a.y);
    if(dd<1.15){a.act='hunt';J.k=(J.k||0)+dt;if(J.k>.25){J.k=0;if(Math.random()<(has(t,'spears')?.75:.4)){killAnimal(d);hard.took(t);a.carry={type:'food',amt:(has(t,'spears')?10:8)+(hasTrait(a,'green')?2:0),look:'meat'};a.act='';J.st='home'}else{d.flee=1.5;d.fx=wd(d.x-a.x);d.fy=d.y-a.y}}return}
    a.act='';J.re-=dt;
    if(!a.path||J.re<=0||a.pi>=a.path.length){J.re=.4;const p=route(a.ti,d.ti,800);if(!p){endTask(a);return}setPath(a,p)}
    if(moveSpeedBoost(a,dt)==='blocked')J.re=0;
    return;
  }
}
// the nearest tile of a list that passes the test, as a path to it
const taken={};
function nearestOf(a,list,ok){
  const c=[];for(const i of list)if(ok(i))c.push([hyp(i%W+.5-a.x,((i/W)|0)+.5-a.y),i]);
  if(!c.length)return null;
  for(let k=0;k<3&&c.length;k++){let b=0;for(let q=1;q<c.length;q++)if(c[q][0]<c[b][0])b=q;const p=route(a.ti,c[b][1],2200);if(p)return p;c.splice(b,1)}
  return null;
}
function moveSpeedBoost(a,dt){if(!a.path||a.pi>=a.path.length)return 'done';const r=moveTo(a,a.path[a.pi],dt,1.25);if(r==='blocked'){a.path=null;return 'blocked'}if(r)a.pi++;return 'moving'}

function jobDig(a,J,t,dt){
  const blast=has(t,'blasting');
  if(blast&&J.st===0&&!(a.carry&&a.carry.look==='charge')){J.st='fetch'}
  if(J.st==='fetch'){if(goHomeNoDep(a,dt,t)){J.st='prep';J.t=0}return}
  if(J.st==='prep'){a.act='build';if(J.t>.5){a.carry={type:'x',amt:0,look:'charge'};a.act='';J.st=0}return}
  if(J.st===0){const p=seek(a.ti,i=>pass(i)&&adjPlan(i,P_DIG,t)>=0,3500);if(!p){if(a.carry&&a.carry.look==='charge')a.carry=null;endTask(a);return}setPath(a,p);J.st=1;return}
  if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.tile=adjPlan(a.ti,P_DIG,t);if(J.tile<0){J.st=0;return}J.st=2;J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st===2){
    if(plan[J.tile]!==P_DIG){J.st=0;J.n=(J.n||0)+1;if(J.n>3)endTask(a);return}
    if(blast){a.act='build';if(J.t>.3){bombs.push({i:J.tile,fuse:.55,town:t});a.carry=null;a.act='';J.st='run';const at=J.tile;const p=seek(a.ti,i=>dist2(a,i)>=3.5&&hyp(i%W-at%W,((i/W)|0)-((at/W)|0))>=4,500);if(p)setPath(a,p)}return}
    a.act='dig';prog[J.tile]+=dt;
    if(Math.random()<dt*3)puff(J.tile%W+.5,((J.tile/W)|0)+.5,'#a9a49b',2);
    if(prog[J.tile]>=4.2){digOut(J.tile,t,TU);J.n=(J.n||0)+1;J.st=J.n>=3?'home':0;if(J.st==='home')a.carry={type:'stone',amt:2,look:'stone'}}
    return;
  }
  if(J.st==='run'){if(followPath(a,dt)!=='moving'){a.act='';endTask(a)}return}
}
let bombs=[];
function digOut(i,t,to){
  ter[i]=to;plan[i]=0;prog[i]=0;planTown[i]=-1;if(t){t.pc[P_DIG]=Math.max(0,(t.pc[P_DIG]||1)-1);t.dug++;t.stone+=1}
  markTile(i);redrawAround(i);terrainChanged(i);
  if(t&&!hasPlan(t,P_DIG)){notify(t.name+' broke through the mountain!','pick',i);log(t,'Finished a tunnel')}
}
function explode(b){
  const x0=b.i%W,y0=(b.i/W)|0,t=b.town;let n=0;
  for(let dy=-2;dy<=2;dy++)for(let dx=-2;dx<=2;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y)||dx*dx+dy*dy>5)continue;const j=idx(X,Y);
    if(plan[j]===P_DIG&&planTown[j]===t.id&&n<7){n++;ter[j]=RU;plan[j]=0;prog[j]=0;planTown[j]=-1;t.pc[P_DIG]=Math.max(0,(t.pc[P_DIG]||1)-1);t.dug++;t.stone+=1;markTile(j);redrawAround(j)}}
  terrainChanged(b.i);S.shake=.6;S.flash=Math.max(S.flash,.5);
  for(let k=0;k<36;k++)particles.push({x:x0+.5,y:y0+.5,vx:rnd(-5,5),vy:rnd(-6,3),life:rnd(.6,1.4),max:1.4,col:pick(['#ffcf4a','#ff7a2e','#8c8c94','#6e6a64','#fff2b0']),r:rnd(.08,.2),g:1});
  if(!t.blasted){t.blasted=true;notify('BOOM! '+t.name+' used blasting powder','boom',b.i)}
  if(t&&!hasPlan(t,P_DIG)){notify(t.name+' blasted a way through!','pick',b.i);log(t,'Blasted a passage through')}
}
const NEED={[P_PAVE]:.7,[P_HOUSE]:4,[P_WELL]:7,[P_FARM]:1,[P_GRAN]:5,[P_DOCK]:4,[P_WALL]:.6,[P_TEMPLE]:12,[P_MARKET]:8,[P_HALL]:18,[P_UP]:5,[P_CWALL]:.5,[P_PALACE]:26,[P_MILL]:9,[P_KEEP]:26,[P_FACT]:22,[P_STATION]:10,[P_POWER]:24,[P_HOSP]:14,[P_AIR]:18,[P_PAD]:24};
const STONY={[P_UP]:1,[P_CWALL]:1,[P_HALL]:1,[P_PALACE]:1,[P_TEMPLE]:1,[P_MARKET]:1,[P_MILL]:1,[P_KEEP]:1,[P_FACT]:1,[P_STATION]:1,[P_POWER]:1,[P_HOSP]:1,[P_AIR]:1,[P_PAD]:1};
// a job nobody can reach is skipped for a while; after three misses in a row, plans out of reach are dropped
function jobFailed(t,job,ptype){
  const now=S.day*24+S.time;t.jobFail=t.jobFail||{};t.failN=t.failN||{};t.jobFail[job]=now+1.5;t.failN[job]=(t.failN[job]||0)+1;
  if(ptype&&t.failN[job]>=3&&t.hf){let n=0;for(let i=0;i<N;i++)if(plan[i]===ptype&&planTown[i]===t.id&&!(t.hf[i]<60)){plan[i]=0;planTown[i]=-1;prog[i]=0;markTile(i);n++}
    if(n){t.pc[ptype]=Math.max(0,(t.pc[ptype]||0)-n);t.failN[job]=0}}
}
function jobBuild(a,J,t,dt){
  const type={pave:P_PAVE,house:P_HOUSE,well:P_WELL,farm:P_FARM,granary:P_GRAN,dock:P_DOCK,wall:P_WALL,temple:P_TEMPLE,market:P_MARKET,hall:hasPlan(t,P_PALACE)?P_PALACE:P_HALL,up:P_UP,cwall:P_CWALL}[J.type]||ages.BY[J.type];
  if(J.st===0){const p=nearestOf(a,planTiles(t),i=>plan[i]===type&&planTown[i]===t.id);if(!p){jobFailed(t,J.type,type);return endTask(a)}if(t.failN)t.failN[J.type]=0;setPath(a,p);J.st=1}
  if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.tile=a.ti;J.st=2}else if(r==='blocked')J.st=0;return}
  const i=J.tile;if(plan[i]!==type){J.st=0;J.n=(J.n||0)+1;if(J.n>2)endTask(a);return}
  a.act=type===P_FARM?'farm':type===P_PAVE?'dig':'build';{let k=t.tb>0?1.2:1;if(STONY[type]&&t.stone>=1){k*=1.6;t.stone=Math.max(0,t.stone-dt)}prog[i]+=dt*workRate(a)*k}
  const need=NEED[type];if(type===P_CWALL&&J.n===undefined)J.left=5;
  if(prog[i]>=need){
    plan[i]=0;prog[i]=0;planTown[i]=-1;t.pc[type]=Math.max(0,(t.pc[type]||1)-1);
    siDirty=true;if(type!==P_PAVE&&type!==P_FARM&&type!==P_UP&&type!==P_PALACE)clearLot(i);
    if(type===P_PAVE){if(t.stage&&cheb(t.c,i)<11)clearLot(i);road[i]=2;terrainChanged(i,true)}
    else if(type===P_HOUSE){struct[i]=S_HOUSE;structTown[i]=t.id;houseLvl[i]=wantLvl(t,i)}
    else if(type===P_FARM){ter[i]=FA;crop[i]=0;cropSt[i]=0;structTown[i]=t.id;terrainChanged(i,true)}
    else if(type===P_GRAN){struct[i]=S_GRAN;structTown[i]=t.id;if(countStruct(t,S_GRAN)===1){news('gran',t.name+' built a granary: its food keeps now','farm',i);log(t,'Built a granary')}}
    else if(type===P_DOCK){struct[i]=S_DOCK;structTown[i]=t.id;news('dock',t.name+' launched a fishing boat','bridge',i);log(t,'Built a dock and a boat')}
    else if(type===P_WALL){struct[i]=S_WALL;structTown[i]=t.id;houseLvl[i]=0}
    else if(type===P_CWALL){struct[i]=S_WALL;structTown[i]=t.id;houseLvl[i]=1}
    else if(type===P_UP){if(struct[i]===S_HOUSE)houseLvl[i]=Math.max(houseLvl[i],wantLvl(t,i))}
    else if(type===P_MARKET){struct[i]=S_MARKET;structTown[i]=t.id;news('market',t.name+' opened a market','people',i);log(t,'Opened a market')}
    else if(type===P_HALL){struct[i]=S_HALL;structTown[i]=t.id;houseLvl[i]=0;news('hall',t.name+' finished its city hall','town',i);log(t,'Built a city hall');tl(t.name+' built a city hall','build')}
    else if(type===P_PALACE){if(struct[i]===S_HALL)houseLvl[i]=1;const L=landOf(t);notify(t.name+' finished a palace'+(L?' for '+L.name:''),'flag',i);log(t,'Built a palace');tl(t.name+' built a palace','build')}
    else if(type===P_TEMPLE){struct[i]=S_TEMPLE;structTown[i]=t.id;news('temple',t.name+' finished its temple','bulb',i);log(t,'Built a temple');tl(t.name+' built a temple','build')}
    else if(type>=P_MILL){struct[i]=ages.built(t,type,i);structTown[i]=t.id;houseLvl[i]=0}
    else if(type===P_WELL){
      let gw=99;const x0=i%W,y0=(i/W)|0;for(let dy=-16;dy<=16;dy++)for(let dx=-16;dx<=16;dx++){const X=x0+dx,Y=y0+dy;if(inb(X,Y)&&ter[idx(X,Y)]===WA)gw=Math.min(gw,hyp(dx,dy))}
      if(gw<=15){struct[i]=S_WELL;structTown[i]=t.id;t.wellDone=true;terrainChanged(i);notify(t.name+' struck water with a well!','well',i);log(t,'Dug a well and found water')}
      else{struct[i]=S_DRY;structTown[i]=t.id;t.failedWell=true;notify(t.name+' dug a well, but it came up dry','dry',i);log(t,'Dug a well: dry, no water underground here')}
    }
    markTile(i);
    // wall posts and paving go quicker when a worker moves straight on to the next one
    if((type===P_PAVE||type===P_CWALL||type===P_WALL)&&hasPlan(t,type)&&(J.more=(J.more||0)+1)<5){J.st=0;return}
    endTask(a);
  }
}
function foundTown(t){
  if(t.founded)return;let old=null;if(t.old){old=ruins.settle(t);if(!old)t.name=townName();else clearLot(t.c)}
  t.founded=true;struct[t.c]=S_CENTER;structTown[t.c]=t.id;siDirty=true;t.fd=Math.max(t.fd||0,1);markTile(t.c);if(t.land)landDirty=true;
  if(old){const m=old.name?t.name+' is lived in again: settlers moved into its ruins':'Settlers moved into the old ruins and named the place '+t.name;notify(m,'flag',t.c);tl(m,'village');log(t,'Settled the old ruins');return}
  notify('A new village: '+t.name,'flag',t.c);log(t,'Founded the village');tl('A new village was founded: '+t.name,'village');
}

// ---------- towns ----------
const NOIDX={n:new Uint16Array(32),h:[],f:[],w:[],a:[]};
function structIndex(){
  siDirty=false;for(const t of towns)t.si={n:new Uint16Array(32),h:[],f:[],w:[],a:[]};
  for(let i=0;i<N;i++){const id=structTown[i];if(id<0)continue;const t=TM.get(id);if(!t)continue;const s=struct[i];
    if(s){t.si.n[s]++;if(s===S_HOUSE)t.si.h.push(i);else if(s===S_WALL)t.si.w.push(i);else if(s>=S_MILL)t.si.a.push(i)}else if(ter[i]===FA)t.si.f.push(i)}
}
// a village's buildings: how many of each, and where its houses, fields and wall posts stand
function townIdx(t){if(siDirty||!t.si)structIndex();return t.si||NOIDX}
const countStruct=(t,s)=>townIdx(t).n[s],countStruct2=countStruct,countDock=t=>countStruct(t,S_DOCK);
let plDirty=true;
function planTiles(t){
  if(plDirty){plDirty=false;for(const q of towns)q.pl=[];for(let i=0;i<N;i++)if(plan[i]){const q=TM.get(planTown[i]);if(q)q.pl.push(i)}}
  return t.pl||[];
}
function townCap(t){let c=0;for(const i of townIdx(t).h)if(!war.broken(i))c+=HCAP[houseLvl[i]];return c}
function nextTech(t,dom){return TECH.find(x=>x.dom.includes(dom)&&!has(t,x.id)&&x.req.every(r=>has(t,r))&&(!x.dug||t.dug>=x.dug)&&(!x.age||ages.can(t,x))&&hard.can(t,x))}
function learn(t,x){
  t.tech.push(x.id);t.bulb=4;t.planNow=true;log(t,'Invented '+x.name);if(ages.learned(t,x)){S.seen=S.seen||{};S.seen['idea:'+x.id]=1;return}if(!(S.seen&&S.seen['idea:'+x.id]))tl(t.name+' invented '+x.name,'idea');
  news('idea:'+x.id,t.name+' invented '+x.name+'! '+x.what,'bulb',t.c);
}
function townHour(t){
  const mem=townMembers(t);t.pop=mem.length;if(t.pop>(t.pk||0))t.pk=t.pop;
  if(!t.pop){killTown(t);return}
  if(!t.founded){unstickBand(t,mem);return}
  if(t.bulb>0)t.bulb--;if(t.blessed>0)t.blessed--;if(t.tb>0)t.tb--;
  t.wd=wf(t)[t.c];
  if((isCold()||isNight())&&t.wood>0){t.wood=Math.max(0,t.wood-.1*(isCold()?1.6:.5)*(ages.lit(t)?.2:1))}
  t.fire=t.wood>0;
  if(raining()&&has(t,'pottery'))t.water=Math.min(t.water+.6,t.pop*6);
  // research
  const pop=t.pop,wd=t.wd;
  const fr=f=>mem.filter(f).length/pop;
  let sw=wd===Infinity?4.5:clamp((wd-10)/25,0,2)+fr(p=>p.thirst<40)*2;if(has(t,'pottery')&&t.water>pop*2)sw*=.5;
  const homeless=Math.max(0,pop-t.cap)/pop;
  const st={water:sw,food:fr(p=>p.hunger<40)*2+(t.food<pop*2?.6:0),travel:(wd===Infinity?1.2:clamp((wd-15)/30,0,1.5))+(t.blockedFood?.8:0),
    cold:isCold()?fr(p=>p.warmth<45)*2+.3:0,build:homeless*1.5+(t.wood>40?.2:0),
    safety:Math.min(2,(t.wolfHits||0)*.5)+(war.busy(t)?1.2:0),spirit:pop>=12?.2+Math.min(1.2,(t.grief||0)*.25)+(t.wood>120?.3:0):0};
  if(t.spoiled>2)st.food+=.8;hard.stress(t,st);
  t.stress=st;let brains=Math.sqrt(pop)*.3+mem.filter(p=>p.age>=5&&hasTrait(p,'curious')).length*.06;
  if(countStruct(t,S_TEMPLE))brains*=1.3;brains*=ages.brains(t)*hard.brains(t);if(t.blessed>0)brains*=1.5;if(t.tb>0)brains*=1.2;
  for(const dom in st){const x=nextTech(t,dom);if(!x)continue;t.prog[x.id]=(t.prog[x.id]||0)+(.1+st[dom])*brains*hard.pace(x);if(t.prog[x.id]>=x.cost)learn(t,x)}
  const h=Math.floor(S.time);
  if(h%6===0||t.planNow){t.planNow=false;townPlan(t,mem)}
  if(h===7)townDay(t,mem);
  if(h>5&&h<18&&Math.random()<.4)tradeOut(t,mem);
}
function unstickBand(t,mem){
  t.wait=(t.wait||0)+1;if(fieldsDirty)return;
  const lead=mem[0];if(!lead)return;
  const bad=!pass(t.c)||(struct[t.c]&&struct[t.c]!==S_CENTER)||t.hf[lead.ti]===Infinity;
  if(!bad&&t.wait<=40)return;
  let s=-1;
  if(bad&&t.wait<=40)s=chooseSite(lead.ti,10,false);
  if(s<0){s=freeLand(lead.ti)?lead.ti:ringFind(lead.ti,1,5,freeLand)}
  if(s<0)return;
  t.c=s;t.fd=2;if(!fieldsDirty){fieldsDirty=true;dirtyTimer=0}
  if(t.wait>40||!bad){foundTown(t);return}
  log(t,'Picked a new place to settle');
}
function killTown(t){
  towns.splice(towns.indexOf(t),1);TM.delete(t.id);TOUCH.delete(t.hf);siDirty=true;if(t.land)landDirty=true;
  if(struct[t.c]===S_CENTER){struct[t.c]=0;markTile(t.c)}
  ruins.fall(t);
  for(let i=0;i<N;i++){if(planTown[i]===t.id){plan[i]=0;planTown[i]=-1;prog[i]=0}if(structTown[i]===t.id)structTown[i]=-1}
  if(t.founded){notify(t.name+' is now empty','flag',t.c);tl(t.name+' is now empty','village')}
}
function countPlans(t){const l=[...new Set(planTiles(t))].filter(i=>plan[i]&&planTown[i]===t.id);t.pl=l;t.pc={};for(const i of l)t.pc[plan[i]]=(t.pc[plan[i]]||0)+1}
function setPlan(t,i,type){plan[i]=type;planTown[i]=t.id;planTiles(t).push(i);t.pc[type]=(t.pc[type]||0)+1}
function ringFind(c,r0,r1,ok){
  const x0=c%W,y0=(c/W)|0,out=[];
  for(let r=r0;r<=r1&&out.length<6;r++)for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){if(Math.max(Math.abs(dx),Math.abs(dy))!==r)continue;const X=x0+dx,Y=y0+dy;if(inb(X,Y)&&ok(idx(X,Y)))out.push(idx(X,Y))}
  return out.length?pick(out):-1;
}
const freeLand=i=>(!S.world||S.world.c!==i)&&(ter[i]===G||ter[i]===SA)&&!struct[i]&&!plan[i]&&!bush[i]&&!road[i]&&!RAIL[i]&&junk[i]<3&&fire[i]<=0;
// ---------- how a settlement is laid out ----------
const cheb=(a,b)=>Math.max(Math.abs(wd(a%W-b%W)),Math.abs(((a/W)|0)-((b/W)|0)));
// from town size on, every third row and column from the middle is a street and the rest are building lots
const onStreet=(t,i)=>Math.abs(wd(i%W-t.c%W))%3===0||Math.abs(((i/W)|0)-((t.c/W)|0))%3===0;
const homeR=t=>[7,8,t.cwR?t.cwR-1:10][t.stage];
const clearable=(t,i)=>(ter[i]===G||ter[i]===SA||ter[i]===FO||ter[i]===RU||(ter[i]===FA&&structTown[i]===t.id))&&!struct[i]&&!plan[i]&&!road[i]&&!RAIL[i]&&fire[i]<=0;
function clearLot(i){if(ter[i]===FO||ter[i]===FA||ter[i]===RU){ter[i]=G;woodA[i]=0;crop[i]=0;cropSt[i]=0;redrawAround(i);siDirty=true}bush[i]=0;berry[i]=0;markTile(i)}
function findLot(t,r0,r1){
  if(!t.stage)return ringFind(t.c,r0,r1,freeLand);
  const i=ringFind(t.c,1,r1,j=>!onStreet(t,j)&&freeLand(j));if(i>=0&&cheb(t.c,i)<=r1-2)return i;
  const k=ringFind(t.c,1,r1,j=>!onStreet(t,j)&&clearable(t,j));return k>=0?k:i;
}
// huts, wooden and stone houses in villages, town houses in the middle of a town, tall houses in the middle of a city
function wantLvl(t,i){
  const m=has(t,'masonry'),d=cheb(t.c,i);
  if(m&&has(t,'factories')){if(t.stage===2&&ages.lit(t)&&d<=(t.pop>=80?5:4))return 6;if(d<=(t.stage===2?8:t.stage?4:0))return 5}
  if(t.stage===2&&m)return d<=(t.pop>=90?7:5)?4:3;
  if(t.stage===1&&m&&d<=5)return 3;
  return m?2:has(t,'carpentry')?1:0;
}
// two by two tiles between the streets for a market or a hall, as near the middle as possible
function findBlock(t){
  let best=null,bs=1e9;const x0=t.c%W,y0=(t.c/W)|0;
  for(const oy of [1,-2,4,-5,7,-8])for(const ox of [1,-2,4,-5,7,-8]){let s=Math.abs(ox+.5)+Math.abs(oy+.5),ok=true;const q=[];
    for(let k=0;k<4&&ok;k++){const X=x0+ox+(k&1),Y=y0+oy+(k>>1);if(!inb(X,Y)){ok=false;break}const j=idx(X,Y);q.push(j);
      if(struct[j]===S_HOUSE&&structTown[j]===t.id&&!plan[j])s+=5;else if(struct[j]===S_WALL&&structTown[j]===t.id&&!houseLvl[j])s+=2;else if((ter[j]===HI&&!struct[j]&&!plan[j])||road[j]&&!struct[j]&&!plan[j])s+=1;else if(!clearable(t,j))ok=false}
    if(ok&&s<bs){bs=s;best=q}}
  return best;
}
function planBlock(t,type,wood,q=findBlock(t)){
  if(!q)return -1;
  for(let k=0;k<4;k++){const j=q[k];if(struct[j]===S_HOUSE)for(const p of people)if(p.home===j)p.home=-1;
    if(ter[j]===HI)ter[j]=G;road[j]=0;struct[j]=k?S_PART:0;structTown[j]=t.id;clearLot(j);redrawAround(j)}
  siDirty=true;setPlan(t,q[0],type);t.wood-=wood;return q[0];
}
const BIGS=new Set([S_MARKET,S_HALL,S_KEEP,S_FACT,S_POWER,S_AIR,S_PAD]),BIGP=new Set([P_MARKET,P_HALL,P_KEEP,P_FACT,P_POWER,P_AIR,P_PAD]);
const isBig=i=>BIGS.has(struct[i])||BIGP.has(plan[i]);
const partOf=i=>{for(const j of [we(i),i-W,we(i)-W])if(j>=0&&isBig(j))return j;return -1};
function townStage(t){
  const p=t.pop;
  if(t.stage===0&&p>=20&&t.tech.length>=5){t.stage=1;t.townDay=S.day;news('town1',t.name+' has grown into a town, with streets and bigger houses','town',t.c);if(!t.wasTown){t.wasTown=1;tl(t.name+' grew into a town','village');log(t,'Grew into a town')}}
  else if(t.stage===1&&p>=45&&S.day-(t.townDay??(t.townDay=S.day))>=TOWN_DAYS&&has(t,'masonry')&&countStruct(t,S_MARKET)){t.stage=2;t.cityDay=S.day;if(!t.wasCity){t.wasCity=1;notify(t.name+' has grown into a city!','town',t.c);tl(t.name+' grew into a city','village');log(t,'Grew into a city')}}
  else if(t.stage===2&&p<28){t.stage=1;log(t,'Shrank back to a town')}
  else if(t.stage===1&&p<12){t.stage=0;log(t,'Shrank back to a village')}
  else return;
  landDirty=true;t.planNow=true;
}
function townPlan(t,mem){
  countPlans(t);t.cap=townCap(t);
  // homes
  const houses=townIdx(t).h;
  const occ={};for(const p of mem)if(p.home>=0&&struct[p.home]===S_HOUSE&&structTown[p.home]===t.id)occ[p.home]=(occ[p.home]||0)+1;else p.home=-1;
  let hi=0;for(const p of mem)if(p.home<0){while(hi<houses.length&&(occ[houses[hi]]||0)>=HCAP[houseLvl[houses[hi]]])hi++;if(hi>=houses.length)break;const h=houses[hi];p.home=h;occ[h]=(occ[h]||0)+1}
  const wd=t.wd,big=(t.pop/20)|0,st=t.stage,x0=t.c%W,y0=(t.c/W)|0;
  if(has(t,'mining')&&!hasPlan(t,P_DIG)&&(wd===Infinity||wd>26)&&!(t.tunT>S.day)){t.tunT=S.day+1;planTunnel(t,wd)}
  if(has(t,'wells')&&!t.failedWell&&!t.wellDone&&wd>16&&!hasPlan(t,P_WELL)){const i=ringFind(t.c,1,3,freeLand);if(i>=0){setPlan(t,i,P_WELL);news('well',t.name+' is digging a well to look for water','well',i)}}
  planBridge(t);
  if((has(t,'roads')||st)&&(t.pc[P_PAVE]||0)<8+big*2){let n=0;const max=10+big*2;
    if(st){const R=st===2?9:6;for(let k=0;k<=R&&n<max;k++)for(const [dx,dy] of [[k,0],[-k,0],[0,k],[0,-k]])n+=paveAt(t,x0+dx,y0+dy);
      for(const h of houses){if(n>=max)break;const hx=h%W,hy=(h/W)|0;if(cheb(t.c,h)>R)continue;for(let d=0;d<8&&n<max;d++)n+=paveAt(t,hx+DX[d],hy+DY[d],true)}}
    if(has(t,'roads'))for(let y=Math.max(0,y0-30);y<=Math.min(H-1,y0+30)&&n<max;y++)for(let x=x0-30;x<=x0+30&&n<max;x++){const i=idx(x,y);
      if(trailSt[i]===2&&!road[i]&&!plan[i]&&!struct[i]&&(ter[i]===G||ter[i]===SA||ter[i]===HI||ter[i]===FO)&&hyp(x-x0,y-y0)<30){setPlan(t,i,P_PAVE);n++}}
    if(n&&!t.roadsMsg){t.roadsMsg=true;news('roads',t.name+' is paving its busiest trails','road',t.c)}}
  // towns and cities build a little ahead, so there is room for families moving in
  const want=st?Math.ceil(t.pop*1.2)+4:t.pop+1;
  for(let k=0;k<1+big;k++)if(want>t.cap+(t.pc[P_HOUSE]||0)*(st?5:4)&&t.wood>=8&&(t.pc[P_HOUSE]||0)<2+big){const i=findLot(t,2,homeR(t));if(i<0)break;setPlan(t,i,P_HOUSE);t.wood-=8}
  if(has(t,'farming')){const farms=townIdx(t).f.length,R=[[3,8],[7,12],[t.cwR?t.cwR+1:9,16]][st];
    for(let k=0;k<1+big;k++)if(farms+(t.pc[P_FARM]||0)<Math.ceil(t.pop*(st?.38:.32)*hard.fieldShare(t))&&(t.pc[P_FARM]||0)<2+big){const i=ringFind(t.c,R[0],R[1],j=>freeLand(j)&&ter[j]===G&&!(st&&(j%W===x0||((j/W)|0)===y0)));if(i<0)break;setPlan(t,i,P_FARM);if(!t.farmMsg){t.farmMsg=true;news('farms',t.name+' is planting its first fields','farm',i)}}}
  // better houses, from the middle outward
  if(has(t,'masonry')&&t.wood>=25+st*10&&(t.pc[P_UP]||0)<1+big){
    const up=houses.filter(i=>!plan[i]&&houseLvl[i]<wantLvl(t,i)).sort((a,b)=>cheb(t.c,a)-cheb(t.c,b)).slice(0,1+big-(t.pc[P_UP]||0));for(const i of up){setPlan(t,i,P_UP);t.wood-=4}}
  planBigBuilds(t);
}
function paveAt(t,X,Y,street){
  if(!inb(X,Y))return 0;const i=idx(X,Y);if(road[i]===2||plan[i]||struct[i]||!(ter[i]===G||ter[i]===SA||ter[i]===FO||ter[i]===RU||ter[i]===HI))return 0;
  if(street&&!onStreet(t,i))return 0;setPlan(t,i,P_PAVE);return 1;
}
function planOne(t,type,i,wood,msg,icon){setPlan(t,i,type);t.wood-=wood;if(msg)news('plan'+type,msg,icon,i)}
function planBigBuilds(t){
  if(has(t,'granary')&&t.pop>=6&&!hasPlan(t,P_GRAN)&&t.wood>=20&&countStruct(t,S_GRAN)<Math.ceil(t.pop/25)){
    const i=findLot(t,1,t.stage?homeR(t):4);if(i>=0)planOne(t,P_GRAN,i,20,countStruct(t,S_GRAN)?'':t.name+' is building a granary','farm')}
  if(has(t,'boats')&&!hasPlan(t,P_DOCK)&&t.wood>=15&&!countStruct(t,S_DOCK)){
    const i=ringFind(t.c,1,12,j=>freeLand(j)&&waterAdj4(j)>=0);if(i>=0)planOne(t,P_DOCK,i,15,t.name+' is building a dock and a boat','bridge')}
  if(t.stage>=1&&t.wood>=45&&!countStruct(t,S_MARKET)&&!hasPlan(t,P_MARKET)){const i=planBlock(t,P_MARKET,40);if(i>=0)news('marketPlan',t.name+' is laying out a market','people',i)}
  if(t.stage===2&&t.wood>=60&&!countStruct(t,S_HALL)&&!hasPlan(t,P_HALL)&&countStruct(t,S_MARKET)){const i=planBlock(t,P_HALL,55);if(i>=0){news('hallPlan',t.name+' is building a city hall','town',i)}}
  if(isCapital(t)&&t.wood>=90&&!hasPlan(t,P_PALACE))for(let y=-10;y<=10;y++)for(let x=-10;x<=10;x++){const X=t.c%W+x,Y=((t.c/W)|0)+y;if(!inb(X,Y))continue;const i=idx(X,Y);if(struct[i]===S_HALL&&structTown[i]===t.id&&!houseLvl[i]&&!plan[i]&&!hasPlan(t,P_PALACE)){setPlan(t,i,P_PALACE);t.wood-=80;news('palPlan',t.name+' is raising a palace','crown',i)}}
  // a city replaces its palisade with a stone wall, open where the streets and trails go through
  if(t.stage===2&&has(t,'walls')&&!t.cwR&&t.wood>=70&&countStruct(t,S_HALL)){
    const R=clamp(Math.round(6+Math.sqrt(t.pop)*.42),9,11),x0=t.c%W,y0=(t.c/W)|0;let n=0;
    for(let dy=-R;dy<=R;dy++)for(let dx=-R;dx<=R;dx++){const d=hyp(dx,dy);if(d<R-.5||d>=R+.5||Math.abs(dx)<1||Math.abs(dy)<1)continue;const X=x0+dx,Y=y0+dy;if(!inb(X,Y))continue;const j=idx(X,Y);
      if(clearable(t,j)&&!trailSt[j]){setPlan(t,j,P_CWALL);n++}}
    if(n){t.cwR=R;t.wood-=50;news('cwall',t.name+' is building a city wall of stone','town',t.c);log(t,'Started a city wall')}}
  if(has(t,'walls')&&!t.wallR&&t.stage<2&&t.wood>=30){
    const R=clamp(Math.round(3+Math.sqrt(t.pop)),5,8),x0=t.c%W,y0=(t.c/W)|0;let n=0;
    for(let dy=-R;dy<=R;dy++)for(let dx=-R;dx<=R;dx++){const d=hyp(dx,dy);if(d<R-.5||d>=R+.5)continue;const X=x0+dx,Y=y0+dy;if(!inb(X,Y))continue;const j=idx(X,Y);
      if(freeLand(j)&&!trailSt[j]){setPlan(t,j,P_WALL);n++}}
    if(n){t.wallR=R;t.wood-=Math.min(t.wood,n);news('wall',t.name+' is putting up a palisade against wolves','flag',t.c);log(t,'Started a palisade')}}
  ages.plans(t);
  if(has(t,'temple')&&t.pop>=12&&!hasPlan(t,P_TEMPLE)&&t.wood>=60&&!countStruct(t,S_TEMPLE)){
    const i=findLot(t,2,t.stage?homeR(t):5);if(i>=0){planOne(t,P_TEMPLE,i,60,t.name+' is building a temple','bulb')}}
}
const walledAt=(x,y)=>{for(const t of towns)if(t.wallUp&&hyp(t.c%W+.5-x,((t.c/W)|0)+.5-y)<t.wallR+.3)return t;return null};
function planTunnel(t,wd){
  const mc=has(t,'blasting')?2.2:3.5;
  const r=dijkstra([t.c],AD,AP,{four:true,maxN:9000,mo:mc,stop:i=>waterAdj4(i)>=0});
  if(r<0)return;
  const alt=AD[r],path=pathTo(AP,r,t.c),digs=path.filter(i=>ter[i]===MO);
  if(!digs.length||digs.length>60)return;
  if(wd!==Infinity&&!(wd-alt>14&&alt<wd*.75))return;
  for(const i of digs){plan[i]=P_DIG;planTown[i]=t.id}plDirty=true;
  t.pc[P_DIG]=digs.length;t.route=path;
  notify(t.name+(wd===Infinity?' is desperate: digging a tunnel to water':' plans a shortcut tunnel to water'),'pick',digs[0]);
  log(t,'Planned a '+digs.length+'-tile tunnel to reach water faster');
}
function planBridge(t){
  if(hasPlan(t,P_BRIDGE))return;
  if(t.brT>S.day)return;t.brT=S.day+1; // looked at once a day
  dijkstra([t.c],AD,AP,{four:true,maxD:48,wa:3});const near=TOUCH.get(AD);
  let best=-1,bs=8;
  for(let k=0;k<260;k++){const i=near[ri(0,near.length-1)];if(AD[i]>=48||!pass(i))continue;if(!(bush[i]||ter[i]===FO||struct[i]===S_CENTER))continue;
    const h=t.hf[i],save=h===Infinity?60:h-AD[i]*1.5-10;if(save>bs){bs=save;best=i}}
  t.blockedFood=best>=0;
  if(best<0||!has(t,'bridges'))return;
  const path=pathTo(AP,best,t.c),br=path.filter(i=>ter[i]===WA);
  if(!br.length||br.length>10)return;
  for(const i of br){plan[i]=P_BRIDGE;planTown[i]=t.id}t.pc[P_BRIDGE]=br.length;plDirty=true;
  news('bridgePlan',t.name+' plans a bridge to reach new land','bridge',br[0]);log(t,'Planned a bridge across the water');
}
function townDay(t,mem){
  const pop=mem.length,adults=mem.filter(p=>p.age>=5&&!p.trip);
  // food spoils and spare wood rots unless there is somewhere to keep it
  const gr=countStruct(t,S_GRAN),rich=t.rich>S.day,safe=pop*3+Math.min(gr*65,pop*2.8);
  if(t.food>safe&&!rich){const lose=(t.food-safe)*(gr?.4:.5);t.food-=lose;t.spoiled=lose}else t.spoiled=0;
  const wsafe=150+pop*4;if(t.wood>wsafe)t.wood-=(t.wood-wsafe)*.1;
  if(t.stage)t.stone=Math.max(0,t.stone-pop*.12); // walls and tall houses are kept in repair
  t.wolfHits=(t.wolfHits||0)*.7;t.grief=(t.grief||0)*.8;
  if(t.wallR&&!t.wallUp&&!hasPlan(t,P_WALL)){t.wallUp=true;news('wallUp',t.name+' finished its palisade','flag',t.c);log(t,'Finished a palisade: wolves stay out')}
  if(t.cwR&&!t.cwUp&&!hasPlan(t,P_CWALL)){t.cwUp=t.wallUp=true;t.wallR=t.cwR;for(const i of townIdx(t).w)if(!houseLvl[i]){struct[i]=0;structTown[i]=-1;markTile(i)}siDirty=true;news('cwallUp',t.name+' finished its city wall','town',t.c);log(t,'Finished a stone wall around the city');tl(t.name+' finished its city wall','build')}
  for(let i=0;i<41*41;i++){const X=t.c%W-20+i%41,Y=((t.c/W)|0)-20+((i/41)|0);if(!inb(X,Y))continue;const j=idx(X,Y);if(struct[j]===S_PART&&structTown[j]===t.id&&partOf(j)<0){struct[j]=0;structTown[j]=-1;markTile(j)}}
  townStage(t);
  // births
  pairUp(t,adults);
  const couples=coupleList(adults);
  // as the world fills up the big cities slow down first, so there are still children in the small villages
  const full=clamp((people.length/MAXP-.8)/.15,0,1),fair=Math.max(45,MAXP*1.1/Math.max(1,towns.length))*(t.stage===2?1.25:t.stage?1:.8),room=ROOM[t.stage]+(Math.min(ROOM[t.stage],fair)-ROOM[t.stage])*full;
  if(couples.length&&pop<t.cap&&people.length<MAXP+(pop<30?90:0)&&pop<room&&t.food>pop*3&&Math.random()<hard.plenty(t,pop)&&(t.wd<60||t.water>pop)&&!(war.scarred(t)&&Math.random()<.55)){
    const n=1+(pop>8&&Math.random()<.4?1:0)+(Math.random()<pop/90?1:0);for(let k=0;k<n&&pop+k<t.cap;k++){const c=pickCouple(couples);if(c)bornTo(t,c)}
  }
  // crisis: no water at all
  if(t.wd===Infinity)t.crisis++;else t.crisis=0;
  if(t.crisis>=2&&!hasPlan(t,P_DIG)&&adults.length>=4&&Math.random()<.6){
    const site=chooseSite(t.c,10,true);if(site>=0)migrate(t,withFamilies(t,adults.slice(0,Math.ceil(adults.length/3)),Math.ceil(pop*.6)),site,'Thirsty families left '+t.name+' to find water');
  }
  // split when crowded
  else if(pop>=16&&adults.length>=10&&towns.length<MAXT&&!S.plg&&!(t.scar>S.day)&&people.length<MAXP*.86&&S.day-(t.lastSplit??t.born??0)>=5+towns.length*.3&&(pop-t.cap>=2||pop>=22)&&Math.random()<(t.stage?.22:.45)){
    const site=oldOrNew(t.c,20,95);
    if(site>=0){t.lastSplit=S.day;const grp=withFamilies(t,adults.slice().sort(()=>Math.random()-.5).slice(0,Math.min(4,Math.floor(adults.length/4))),Math.floor(pop/2));migrate(t,grp,site,'Settlers left '+t.name+' to start a new village')}
  }
  // families from small villages nearby move to a town that has room for them
  if(t.stage&&t.cap-pop>=3&&pop<ROOM[t.stage]-5&&t.food>pop*1.5&&Math.random()<.4){
    const v=pick(towns.filter(q=>q!==t&&q.founded&&!q.stage&&q.pop>=18&&t.hf[q.c]<REACH));
    if(v){const cs=coupleList(people.filter(p=>p.town===v&&p.age>=5&&p.age<45&&!p.trip));if(cs.length){const g=withFamilies(v,pick(cs).slice(),5);for(const p of g){p.town=t;p.home=-1;endTask(p)}log(t,'A family moved in from '+v.name);log(v,'A family moved away to '+t.name)}}}
}
function pairUp(t,adults){
  const single=adults.filter(p=>p.age>=8&&!(byId(p.partner)&&byId(p.partner).town===t)).sort(()=>Math.random()-.5);
  for(let k=0;k+1<single.length;k+=2){const a=single[k],b=single[k+1];
    if((a.parents||[]).some(x=>(b.parents||[]).includes(x)))continue;
    if(Math.random()<.35){a.partner=b.id;b.partner=a.id;tl(fullName(a)+' and '+fullName(b)+' became partners in '+t.name,'family')}}
}
function coupleList(adults){const out=[];for(const p of adults){const q=byId(p.partner);if(q&&q.town===p.town&&p.id<q.id&&q.age>=5)out.push([p,q])}return out}
// couples with fewer children are likelier to have the next one, and births stop past middle age
function pickCouple(cs){let sum=0;const w=cs.map(([a,b])=>{const k=Math.max((a.kids||[]).filter(x=>byId(x)).length,(b.kids||[]).filter(x=>byId(x)).length);const v=Math.min(a.age,b.age)>40?0:1/(1+k*k*.6);sum+=v;return v});
  if(sum<=0)return null;let r=Math.random()*sum;for(let k=0;k<cs.length;k++){r-=w[k];if(r<=0)return cs[k]}return cs[cs.length-1]}
function bornTo(t,c){
  const [a,b]=c,b0=makePerson(t.c,t,0);b0.thirst=b0.hunger=90;
  b0.fam=Math.random()<.5?a.fam:b.fam;b0.parents=[a.id,b.id];b0.traits=rollTraits([...(a.traits||[]),...(b.traits||[])]);
  b0.hair=Math.random()<.5?a.hair:b.hair;b0.skin=Math.random()<.5?a.skin:b.skin;
  for(const p of c){p.kids=p.kids||[];p.kids.push(b0.id);if(p.kids.length>12)p.kids.shift()}
  S.hist.born++;tl(fullName(b0)+' was born to '+a.name+' and '+b.name+' in '+t.name,'birth');return b0;
}
function withFamilies(t,grp,max){
  const out=new Set(grp);
  for(const p of grp){const q=byId(p.partner);if(q&&q.town===t&&!q.trip)out.add(q)}
  for(const p of [...out])for(const id of p.kids||[]){const k=byId(id);if(k&&k.town===t&&k.age<5)out.add(k)}
  return [...out].slice(0,max);
}
function migrate(t,group,site,msg){
  const nt=makeTown(site,false,t);nt.food=Math.min(12,t.food);t.food-=nt.food;nt.wood=Math.min(12,t.wood);t.wood-=nt.wood;nt.lastSplit=S.day;
  for(const p of group){p.town=nt;p.home=-1;endTask(p)}
  news(msg.startsWith('Thirsty')?'thirsty':'settlers',msg,'flag',site);log(t,msg);const cap=t.land&&TM.get((landOf(t)||{}).cap);nt.land=cap&&townDist(cap,nt)>48?0:t.land;townField(nt); // too far off to be ruled from the capital, so free to join another country or found one
}
// new land, or now and then the ruins of an old village not too far away
function oldOrNew(from,minD,max){const s=chooseSite(from,minD,false),r=ruins.site(max);return r>=0?r:s}
function chooseSite(from,minD,needWater){
  dijkstra([from],AD,null,{maxD:95});const near=TOUCH.get(AD);
  let best=-1,bs=-1e9;
  for(let k=ri(0,3);k<near.length;k+=4){const i=near[k];
    if(AD[i]>=95||!(ter[i]===G||ter[i]===SA)||struct[i]||plan[i])continue;
    const x=i%W,y=(i/W)|0;let md=1e9;for(const t of towns){const d=hyp(t.c%W-x,((t.c/W)|0)-y);if(d<md)md=d}
    if(md<minD)continue;
    if(needWater&&WF[i]===Infinity)continue;
    let f=0,b=0,m=0;for(let dy=-3;dy<=3;dy++)for(let dx=-3;dx<=3;dx++){const X=x+dx,Y=y+dy;if(!inb(X,Y))continue;const j=idx(X,Y);if(ter[j]===FO)f++;if(bush[j])b++;if(ter[j]===MO||ter[j]===WA)m++}
    const s=(WF[i]<Infinity?30-Math.min(WF[i],40)*1.1:-45)+f*.8+b*1.5-m*.6-AD[i]*.12+Math.random()*3;
    if(s>bs){bs=s;best=i}
  }
  return best;
}
function newBand(ti,n){
  // join a nearby village or start a wandering band that chooses a home
  ti=nearestPassable(ti);if(ti<0)return;
  let near=null,nd=13;for(const t of towns){const d=hyp(t.c%W-ti%W,((t.c/W)|0)-((ti/W)|0));if(d<nd){nd=d;near=t}}
  if(fieldsDirty)computeFields();
  let t=near;
  if(!t){const site=oldOrNew(ti,14,45);t=makeTown(site>=0?site:ti,false);t.food=10;computeFields();notify('A band of '+n+' is looking for a place to live','flag',ti)}
  for(let k=0;k<n;k++){const p=makePerson(ti,t);p.x+=rnd(-.3,.3);p.y+=rnd(-.3,.3)}
}

// ---------- animals ----------
let pgrid=[];const GC=8,GW=Math.ceil(W/GC),GH=Math.ceil(H/GC);
let deerL=[],wolfL=[],gridT=0,gridN=-1,gridA=-1;
for(let k=0;k<GW*GH;k++)pgrid.push([]);
function buildGrid(){
  for(const c of pgrid)c.length=0;for(const t of towns)if(t.mem)t.mem.length=0;else t.mem=[];
  for(const p of people){if(!p.held)pgrid[((p.y/GC)|0)*GW+((p.x/GC)|0)]?.push(p);if(p.town)p.town.mem.push(p)}
  deerL.length=wolfL.length=0;for(const a of animals)(a.kind==='deer'?deerL:wolfL).push(a);
}
function nearPeople(x,y,r){const out=[];const gx0=Math.floor((x-r)/GC),gx1=Math.min(gx0+GW-1,Math.floor((x+r)/GC)),gy0=Math.max(0,((y-r)/GC)|0),gy1=Math.min(GH-1,((y+r)/GC)|0);
  for(let gy=gy0;gy<=gy1;gy++)for(let gx=gx0;gx<=gx1;gx++)for(const p of pgrid[gy*GW+(gx+GW)%GW])if(hyp(p.x-x,p.y-y)<r)out.push(p);return out}
function killAnimal(a){a.dead=true;const k=animals.indexOf(a);if(k>=0)animals.splice(k,1);puff(a.x,a.y,'#d8c7a0',5)}
function animalStep(a,dt,sp,dx,dy){
  dx=wd(dx);const d=hyp(dx,dy)||1,nx=wx(a.x+dx/d*sp*dt),ny=a.y+dy/d*sp*dt;
  if(ny<0||ny>=H)return false;const j=idx(nx|0,ny|0);if(!pass(j))return false;
  if(a.kind==='wolf'&&walledAt(nx,ny)&&!walledAt(a.x,a.y))return false;
  a.x=nx;a.y=ny;a.ti=j;a.walk+=dt;if(Math.abs(dx)>.01)a.face=dx<0?-1:1;return true;
}
function updAnimal(a,dt){
  if(a.held)return;
  a.fed-=dt;
  if(fire[a.ti]>0){a.flee=1;a.fx=rnd(-1,1);a.fy=rnd(-1,1)}
  if(a.kind==='deer'){
    if(a.flee<=0&&(a.al=(a.al||0)-dt)<=0){a.al=.06+Math.random()*.05;const ps=nearPeople(a.x,a.y,2.6);if(ps.length){a.flee=1;a.fx=wd(a.x-ps[0].x);a.fy=a.y-ps[0].y}
      else for(const w of wolfL)if(!w.dead&&hyp(w.x-a.x,w.y-a.y)<5){a.flee=1.2;a.fx=wd(a.x-w.x);a.fy=a.y-w.y;break}}
    if(a.flee>0){a.flee-=dt;if(!animalStep(a,dt,9,a.fx,a.fy)){a.fx=rnd(-1,1);a.fy=rnd(-1,1)}return}
    wander(a,dt,2.2);return;
  }
  // wolf
  if(a.fed<0){
    if(!a.target&&(a.al=(a.al||0)-dt)>0);
    else if(!a.target||a.target.dead||hyp(a.target.x-a.x,a.target.y-a.y)>22){
      a.target=null;a.al=.08;let bd=a.fed<-20?20:12;for(const d of deerL)if(!d.dead){const q=hyp(d.x-a.x,d.y-a.y);if(q<bd){bd=q;a.target=d}}
      if(!a.target&&isNight()&&a.fed<-8){const ps=nearPeople(a.x,a.y,7).filter(q=>!walledAt(q.x,q.y));if(ps.length)a.target=ps[0]}
    }
    const tg=a.target;
    if(tg&&tg.held)a.target=null;
    else if(tg){const d=hyp(tg.x-a.x,tg.y-a.y);
      if(d<.6){
        if(tg.kind==='deer'){killAnimal(tg);a.fed=30;a.target=null}
        else{tg.health-=28;tg.scared=1.5;a.fed=14;a.target=null;if(tg.town)tg.town.wolfHits=(tg.town.wolfHits||0)+1;
          if(Math.random()<(has(tg.town,'spears')?.55:0)+(hasTrait(tg,'brave')?.3:0)){killAnimal(a);if(tg.town)log(tg.town,tg.name+' fought off a wolf')}
          else{a.flee=1;a.fx=wd(a.x-tg.x);a.fy=a.y-tg.y}}
        return;
      }
      if(!animalStep(a,dt,8,tg.x-a.x,tg.y-a.y)){a.target=null;a.tx=-1}return;
    }
  }
  if(a.flee>0){a.flee-=dt;animalStep(a,dt,8,a.fx,a.fy);return}
  if(a.fed<-60){killAnimal(a);return}
  wander(a,dt,2.6);
}
function wander(a,dt,sp){
  if(a.tx<0||hyp(a.tx-a.x,a.ty-a.y)<.3){a.t-=dt;if(a.t>0)return;a.t=rnd(.3,1.5);
    for(let k=0;k<6;k++){const x=wx(a.x+rnd(-4,4)),y=a.y+rnd(-4,4);if(y>=0&&y<H&&pass(idx(x|0,y|0))){a.tx=x;a.ty=y;break}}return}
  if(!animalStep(a,dt,sp,a.tx-a.x,a.ty-a.y))a.tx=-1;
}
function wildSpot(ok){
  // a quiet tile away from villages, for animals wandering in from elsewhere
  for(let k=0;k<500;k++){const i=ri(0,N-1);if(!pass(i)||!ok(i))continue;const x=i%W,y=(i/W)|0;
    if(towns.every(t=>hyp(t.c%W-x,((t.c/W)|0)-y)>14))return i}
  return -1;
}
function animalLeaves(a){a.dead=true;const k=animals.indexOf(a);if(k>=0)animals.splice(k,1)}
function animalsDay(){
  let land=0;for(let i=0;i<N;i++)if(ter[i]===G||ter[i]===FO)land++;
  const deer=animals.filter(a=>a.kind==='deer'),wolves=animals.filter(a=>a.kind==='wolf');
  const cap=S.deerAmt<=0?0:Math.max(4,Math.min(80,land/330)*S.deerAmt);
  if(deer.length>=2&&deer.length<cap&&season()!==3){const n=Math.ceil(deer.length*.09);for(let k=0;k<n;k++){const p=pick(deer);makeAnimal('deer',p.ti)}}
  // herds wander back in when the valley has few deer left
  if(cap>0&&deer.length<cap*.35&&Math.random()<.15){const i=wildSpot(j=>ter[j]===G||ter[j]===FO);if(i>=0){const n=ri(2,3);for(let k=0;k<n;k++)makeAnimal('deer',i).x+=rnd(-.4,.4);if(deer.length<2)notify('A small herd of deer wandered into the valley','deer',i)}}
  // too many for the slider: some move on
  if(deer.length>cap*1.3+1){let n=Math.ceil((deer.length-cap)*.25);for(const d of deer.slice().sort(()=>Math.random()-.5)){if(n--<=0)break;animalLeaves(d)}}
  if(S.wolves&&wolves.length>=2&&wolves.length<Math.max(2,deer.length/7)&&Math.random()<.4)makeAnimal('wolf',pick(wolves).ti);
  // a lone wolf or a pair comes back once there are deer to hunt
  if(S.wolves&&wolves.length<2&&deer.length>=Math.min(10,Math.max(6,cap*.5))&&Math.random()<.3){const i=wildSpot(j=>ter[j]===FO||ter[j]===G);if(i>=0){makeAnimal('wolf',i);if(!wolves.length)makeAnimal('wolf',i)}}
  if(!S.wolves)for(const w of wolves)killAnimal(w);
}
// ---------- world ticks ----------
// ---------- surprise events ----------
function farSpot(t,d0,d1){const cx=t.c%W,cy=(t.c/W)|0;for(let k=0;k<400;k++){const X=cx+ri(-d1,d1),Y=cy+ri(-d1,d1);if(!inb(X,Y))continue;const i=idx(X,Y);const h=t.hf[i];if(h>=d0&&h<=d1&&pass(i)&&ter[i]!==WA)return i}return -1}
function eventsDay(){
  if(S.events===false||S.day<4)return;
  const live=towns.filter(t=>t.founded&&t.pop>0);if(!live.length)return;
  if(S.day-(S.lastEvent||0)<3||Math.random()>.32)return;
  const t=pick(live),c=t.c,opts=[];
  const farms=()=>townIdx(t).f.length;
  opts.push(['harvest',3],['berries',2],['deer',2],['wanderers',2]);
  if(t.pop>=8)opts.push(['sickness',countStruct(t,S_TEMPLE)?1:2]);
  if(S.wolves)opts.push(['wolves',t.wallUp?1:2]);
  if(S.wxMode==='auto')opts.push(['storm',1.5]);
  if(season()>=2)opts.push(['cold',1.5]);
  if(S.day>=20&&!sky.list.length)opts.push(['saucer',.6],['star',.8]);
  let sum=0;for(const o of opts)sum+=o[1];let r=Math.random()*sum,k=opts[0][0];for(const o of opts){r-=o[1];if(r<=0){k=o[0];break}}
  S.lastEvent=S.day;
  const say=(msg,icon,tile)=>{notify(msg,icon,tile);tl(msg,'event');log(t,msg)};
  if(k==='harvest'){const n=farms();for(let i=0;i<N;i++)if(ter[i]===FA&&structTown[i]===t.id){crop[i]=1.05;cropSt[i]=3;markTile(i)}t.food+=t.pop*3;say(n?'A good harvest in '+t.name+': every field is ripe':'A good year for gathering in '+t.name+': extra food came in','farm',c)}
  else if(k==='berries'){for(let i=0;i<N;i++)if(bush[i]){berry[i]=4;if(berrySt[i]!==2){berrySt[i]=2;markTile(i)}}notify('Berry bushes all over the valley are heavy with fruit','farm',-1);tl('Berry bushes all over the valley were heavy with fruit','event')}
  else if(k==='deer'){const i=wildSpot(j=>ter[j]===G||ter[j]===FO);if(i>=0){for(let n=0;n<6;n++)makeAnimal('deer',i).x+=rnd(-.5,.5);notify('A big herd of deer moved into the valley','deer',i);tl('A big herd of deer moved into the valley','event')}}
  else if(k==='wanderers'){const i=people.length<MAXP-10?farSpot(t,16,45):-1;if(i<0)return;const n=ri(2,4),fam=pick(FAM);
    const ma=makePerson(i,t,rnd(10,22)),pa=makePerson(i,t,rnd(10,22));ma.partner=pa.id;pa.partner=ma.id;
    for(const p of [ma,pa]){p.fam=fam;p.x+=rnd(-.4,.4)}
    for(let q=2;q<n;q++){const k=makePerson(i,t,rnd(1,4));k.fam=fam;k.parents=[ma.id,pa.id];ma.kids.push(k.id);pa.kids.push(k.id)}
    say('A family of '+n+' wanderers is walking to '+t.name+' to join it','people',i)}
  else if(k==='sickness'){const mem=people.filter(p=>p.town===t&&!(p.immune>0));for(let q=0;q<Math.min(3,mem.length);q++)pick(mem).sick=rnd(20,36);say('A sickness is spreading in '+t.name,'plague',c)}
  else if(k==='wolves'){const i=farSpot(t,14,26);if(i<0)return;for(let q=0;q<ri(3,5);q++){const w=makeAnimal('wolf',i);w.x+=rnd(-.5,.5);w.fed=-25}say('A wolf pack is prowling near '+t.name,'wolf',i)}
  else if(k==='storm'){S.weather='storm';notify('A big storm is rolling in','bolt',-1);tl('A big storm rolled in','event')}
  else if(k==='saucer'){const i=wildSpot(j=>ter[j]===G||ter[j]===FO);if(i<0)return;sky.visit(i%W+.5,((i/W)|0)+.5);notify('A strange light is moving over the hills','ufo',i);tl('A strange light moved over the hills','event')}
  else if(k==='star'){const i=wildSpot(j=>ter[j]===G&&!nearestTown(j%W,(j/W)|0,14)&&!struct[j]);if(i>=0)sky.star(i%W+.5,((i/W)|0)+.5)}
  else if(k==='cold'){S.coldSnap=36;notify('A cold snap: two days of bitter cold','drop',-1);tl('A cold snap brought two days of bitter cold','event')}
}
function hourly(){
  const s=season(),wx=S.weather;
  if(Math.floor(S.time)%8===0)rollWeather();
  const bg=s===3?0:(wx==='rain'||wx==='storm'?.16:wx==='drought'?.03:.09)*(s===1?1.1:1);
  const cg=s===3?0:(1/44)*(raining()?1.5:wx==='drought'?.4:1);
  for(let i=0;i<N;i++){
    const b=ter[i];
    if(bush[i]){berry[i]=Math.min(4,berry[i]+bg);const st=berry[i]<1?0:berry[i]<2.5?1:2;if(st!==berrySt[i]){berrySt[i]=st;markTile(i)}}
    if(b===WA){if(fish[i]<3)fish[i]=hard.fishHour(fish[i])}
    else if(b===FO&&woodA[i]<1)woodA[i]=hard.treeHour(i,woodA[i]);
    else if(b===FA&&tired[i]<128){crop[i]=Math.min(1.05,crop[i]+cg);const st=crop[i]<.33?0:crop[i]<.66?1:crop[i]<1?2:3;if(st!==cropSt[i]){cropSt[i]=st;markTile(i)}}
    if(wear[i]>0){wear[i]*=.992;const ts=wear[i]>55?2:wear[i]>14?1:0;if(ts!==trailSt[i]&&pass(i)&&b!==WA){trailSt[i]=ts;markTile(i);terrainChanged(i,true)}}
    if(burn[i]>0){burn[i]-=1;if(burn[i]<=0)markTile(i)}
  }
  if(S.coldSnap>0)S.coldSnap--;
  if(S.floods>0){let left=0,changed=false;for(let i=0;i<N;i++){if(floodT[i]<=0)continue;floodT[i]-=1;
      if(floodT[i]<=0){floodT[i]=0;if(ter[i]===WA&&floodOrig[i]){ter[i]=floodOrig[i]-1;if(ter[i]===FA){crop[i]=0;cropSt[i]=0}if(ter[i]===FO)woodA[i]=Math.max(woodA[i],.4);if(bush[i])berry[i]=Math.max(berry[i],2.5);markTile(i);redrawAround(i);changed=true}floodOrig[i]=0}else left++}
    S.floods=left;if(changed){terrainChanged();painted=true;afterPaint();if(!left)notify('The flood waters went down','drop',-1)}}
  if(wx==='storm'&&Math.random()<.45){const i=ri(0,N-1);strike(i,true)}
  if(wx==='drought'&&Math.random()<.05){const i=ri(0,N-1);if(ter[i]===FO)setFire(i,rnd(3,6))}
  for(const t of towns.slice())townHour(t);
  if(landDirty)claimLands();
}
function strike(i,natural){
  strikes.push({x:i%W+.5,y:((i/W)|0)+.5,t:.35});if(!natural)sky.zap(i);S.flash=Math.max(S.flash,natural?.35:.5);
  if((ter[i]===FO||ter[i]===G)&&(!natural||Math.random()<(raining()?.35:.8)))setFire(i,rnd(3,7));
  for(const a of animals.slice())if(hyp(a.x-(i%W+.5),a.y-(((i/W)|0)+.5))<1.2)killAnimal(a);
  for(const p of people)if(hyp(p.x-(i%W+.5),p.y-(((i/W)|0)+.5))<2)p.scared=1;
}
function fireTick(dt){
  const rainK=raining()?4:1,dry=S.weather==='drought'?2.2:1;
  if(burning.size)for(const i of [...burning]){
    if(fire[i]<=0){burning.delete(i);CM[i]=cost(i);continue}
    fire[i]-=dt*rainK;
    if(Math.random()<dt*.35*dry/rainK){const x=i%W,y=(i/W)|0,d=ri(0,7),X=x+DX[d],Y=y+DY[d];if(inb(X,Y)){const j=idx(X,Y);if(fire[j]<=0&&burn[j]<=0&&(ter[j]===FO||(ter[j]===G&&Math.random()<.25)||(ter[j]===FA)))setFire(j,rnd(2,5))}}
    if(fire[i]<=0){setFire(i,0);if(ter[i]===FO||ter[i]===FA){if(ter[i]===FO)hard.burnt(i);ter[i]=G;woodA[i]=0;siDirty=true}bush[i]=0;burn[i]=Math.max(burn[i],120);markTile(i);terrainChanged(i,true)}
  }
}
function step(dt){
  S.time+=dt;S.hacc=(S.hacc||0)+dt;NT=temp();
  if(S.time>=24){S.time-=24;S.day++;animalsDay();histDay();eventsDay();landsDay();if(landDirty)claimLands();borders.day();war.day();sea.day();ruins.day();ages.day();moon.day();hard.day()}
  while(S.hacc>=1){S.hacc-=1;hourly();hard.hour();doom.hour();ages.hour();moon.ready();planet.ready()}
  if(--gridT<0||gridN!==people.length||gridA!==animals.length){buildGrid();gridT=2;gridN=people.length;gridA=animals.length}
  for(const p of people.slice())if(!p.dead)updPerson(p,dt);
  for(const a of animals.slice())if(!a.dead)updAnimal(a,dt);
  for(let k=graves.length-1;k>=0;k--){graves[k].t-=dt;if(graves[k].t<=0)graves.splice(k,1)}
  if(clouds.length)cloudsTick(dt);
  for(const b of bombs.slice()){b.fuse-=dt;if(b.fuse<=0){bombs.splice(bombs.indexOf(b),1);explode(b)}}
  borders.tick(dt);gifts.tick(dt);war.tick(dt);sea.tick(dt);ages.tick(dt);moon.tick(dt);planet.tick(dt);
  fireTick(dt);
}

// ---------- world generation ----------
function resetWorld(){
  home();alloc();TOUCH.clear();PM.clear();TM.clear();burning.clear();CM.fill(1);siDirty=plDirty=true;own.fill(0);ownVer++;people=[];animals=[];towns=[];particles=[];graves=[];strikes=[];bombs=[];S.dmg=[];S.pl=[];S.plg=null;S.melt=undefined;UNDO.length=0;stroke=null;
  Object.assign(S,{time:7,day:0,hacc:0,weather:'clear',nextId:1,nextTown:1,shake:0,flash:0,hist:null,tl:null,lastEvent:0,coldSnap:0,floods:0,lands:[],trade:[],ties:[],boons:[],ships:[],lastShip:0,ruins:[],wars:[],wlog:[],dmg:[],lastWar:0,salt:1,oneDay:-99,seen:{},rails:[],noRail:null,moon:null,orbit:null,hardSaid:null,fate:null,world:null});war.load();RAIL.fill(0);ruins.index();sky.clear();WAYS.clear();histInit();clouds=[];
  if(S.wxMode!=='auto')S.weather=S.wxMode;
  sel=null;
}
function finishWorld(){
  for(let i=0;i<N;i++){if(ter[i]===WA)fish[i]=3;if(ter[i]===FO)woodA[i]=rnd(.6,1);if(bush[i]){berry[i]=rnd(1.5,4);berrySt[i]=berry[i]<2.5?1:2}}
  allFields();redrawAll();
}
function sprinkle(n,kind,ok){for(let k=0,tries=0;k<n&&tries<5000;tries++){const i=ri(0,N-1);if(pass(i)&&ok(i)){makeAnimal(kind,i);k++}}}
function placeVillage(x,y,n,huts){
  for(let dy=-4;dy<=4;dy++)for(let dx=-4;dx<=4;dx++){const X=x+dx,Y=y+dy;if(inb(X,Y)&&dx*dx+dy*dy<=18){const i=idx(X,Y);ter[i]=G;bush[i]=0}}
  const t=makeTown(idx(x,y),true);
  const spots=[[2,-1],[-2,1],[1,2],[-1,-2]];
  for(let k=0;k<huts;k++){const i=idx(x+spots[k][0],y+spots[k][1]);struct[i]=S_HOUSE;structTown[i]=t.id;houseLvl[i]=0}
  for(let k=0;k<n;k++){const p=makePerson(idx(x+ri(-1,1),y+ri(-1,1)),t);p.x+=rnd(-.3,.3)}
  t.cap=huts*4;
  return t;
}
// The worlds below are made as a flat land LW by LH, in the place on the globe where the older flat worlds sit too: these count its columns and rows.
const lx=i=>i%W,ly=i=>((i/W)|0)-LY,gi=(x,y)=>(y+LY)*W+x,gin=(x,y)=>x>=0&&y>=0&&x<LW&&y<LH,onLand=i=>lx(i)<LW;
// The shape of the land a world starts on: below 0 is land, above 0 is sea. A world made today gets a wild outline. An older flat world only loses
// a ragged strip along its edges and gains some land outside them, so what its people know stays where it was.
function outline(seed,old){
  const nz=makeNoise(seed+77),nz2=makeNoise(seed+78),p=old?4.5:2.5,A=old===2?.16:old?.3:.95,T=old===2?.94:old?.97:.86;
  return(x,y)=>{const u=Math.abs(x-LW/2)/(LW/2),v=Math.abs(y-LH/2)/(LH/2)*(old?1:.93);return Math.pow(Math.pow(u,p)+Math.pow(v,p),1/p)+(nz(x/38+50,y/38+50,3)-.5)*A+(nz2(x/9+50,y/9+50,4)-.5)*.16-T}}
// The flat land that starts at column x0 gets its coast, but never where somebody has built something.
function coast(x0,seed,old=0){
  const sea=outline(seed,old),safe=new Uint8Array(N),keep=i=>struct[i]||road[i]||plan[i]||structTown[i]>=0||ter[i]===FA||ter[i]===BR||ter[i]===TU;
  for(let y=0;y<LH;y++)for(let x=0;x<LW;x++){if(!keep(idx(x0+x,y+LY)))continue;for(let dy=-5;dy<=5;dy++)for(let dx=-5;dx<=5;dx++)if(inb(0,y+LY+dy)&&dx*dx+dy*dy<28)safe[idx(x0+x+dx,y+LY+dy)]=1}
  for(let y=0;y<LH;y++)for(let x=0;x<LW;x++){const i=idx(x0+x,y+LY),v=sea(x,y);if(safe[i]||v<-.02||ter[i]===WA)continue;
    ter[i]=v>0?WA:SA;bush[i]=0;crop[i]=0;woodA[i]=0;if(ter[i]===WA){fish[i]=3;wear[i]=0;trailSt[i]=0}}
}
// Everything outside the flat land that starts at column 0: open sea, and unless another old land goes there, continents nobody has set foot on yet.
function globe(seed,wild=true,old=0){
  for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(x>=LW||y<LY||y>=LY+LH){const i=y*W+x;ter[i]=WA;bush[i]=0;fish[i]=3}
  coast(0,seed,wild?old:2);if(!wild)return;
  const sea=outline(seed,old),nz=makeNoise(seed+21),nz2=makeNoise(seed+22),nz3=makeNoise(seed+23),up=Math.random()<.5?1:-1;
  const E=[[LW+rnd(104,120),H/2+up*rnd(4,20),rnd(76,92),rnd(80,98)],[LW+rnd(232,246),H/2-up*rnd(44,60),rnd(50,62),rnd(46,58)],[LW+rnd(226,248),H/2+up*rnd(52,68),rnd(40,54),rnd(34,48)]];
  for(let y=5;y<H-5;y++)for(let x=0;x<W;x++){if(x<LW&&y>=LY&&y<LY+LH)continue;
    const v=sea(x<LW+LW/2?x:x-W,y-LY),pole=Math.max(0,1-Math.min(y,H-1-y)/18);
    let e=9;for(const[cx,cy,rx,ry]of E)e=Math.min(e,hyp(x-cx,y-cy)/Math.hypot(rx,ry)*1.41);
    const b=nz(x/30,y/30,5),far=b+.15-e*e*e*.36-pole*.3-(nz3(x/14,y/14)<.3?.07:0)-(e>1.45?.1:0)-Math.max(0,.2-v),h=v<0?Math.max(far,.522-v-pole*.3):far;if(h<=.52)continue;
    const i=y*W+x,t=h<.545?SA:b>.7?MO:b>.64?HI:nz2(x/9,y/9)>.52?FO:G;ter[i]=t;fish[i]=0;if(t===G&&Math.random()<.04){bush[i]=1;berry[i]=rnd(1.5,4);berrySt[i]=berry[i]<2.5?1:2}if(t===FO)woodA[i]=rnd(.6,1)}
  if(S.deerAmt>0)sprinkle(Math.round(40*S.deerAmt),'deer',i=>!onLand(i)&&(ter[i]===G||ter[i]===FO));if(S.wolves)sprinkle(5,'wolf',i=>!onLand(i)&&ter[i]===FO);
}
function genWall(seed){
  resetWorld();const W=LW,H=LH,idx=gi,inb=gin;const nz=makeNoise(seed),nz2=makeNoise(seed+7),nz3=makeNoise(seed+13);
  ter.fill(G);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=idx(x,y),f=nz(x/9,y/9),far=nz3(x/26,y/26,5);
    if(f>.6)ter[i]=FO;else if(nz2(x/7,y/7)>.72)ter[i]=HI;else if(Math.random()<.028)bush[i]=1;
    // more hills, peaks and lakes away from the first village
    const away=x>OX+92||y<OY-14||y>OY+OH+14||x<OX-14;
    if(away&&far>.69){ter[i]=MO;bush[i]=0}else if(away&&far>.63){ter[i]=HI;bush[i]=0}else if(far<.27&&x>OX+92){ter[i]=WA;bush[i]=0}}
  const y1=OY+OH-4;
  for(let y=0;y<H;y++){
    if(y>=y1&&y<y1+4)continue; // the one way through
    const cx=OX+53+2*Math.sin(y/7)+4*Math.sin(y/31)*Math.min(1,Math.abs(y-H/2)/40)+(nz(y/5,3)-.5)*3,w=4+(nz(y/4,9)>.5?1:0);
    for(let x=Math.round(cx-w/2);x<=Math.round(cx+w/2);x++)if(inb(x,y)){ter[idx(x,y)]=MO;bush[idx(x,y)]=0}
    for(const e of[Math.round(cx-w/2)-1,Math.round(cx+w/2)+1])if(inb(e,y)&&Math.random()<.6){ter[idx(e,y)]=HI;bush[idx(e,y)]=0}
  }
  for(let y=y1-1;y<y1+5;y++)for(let x=OX+44;x<OX+62;x++)if(ter[idx(x,y)]===MO&&y>=y1&&y<y1+4)ter[idx(x,y)]=G;
  const lake=(lx,ly,rx,ry)=>{for(let y=0;y<H;y++)for(let x=0;x<W;x++){const dx=(x-lx)/rx,dy=(y-ly)/ry,q=dx*dx+dy*dy+(nz2(x/4,y/4)-.5)*.5;const i=idx(x,y);if(q<1){ter[i]=WA;bush[i]=0}}};
  lake(OX+76,OY+30,8.5,11.5);lake(OX+132,OY+82,11,8);lake(OX-42,OY-26,13,9);lake(OX-40,OY+103,14,10);lake(24,H/2-6,12,17);lake(W-40,34,16,11);lake(OX+30,H-16,17,9);lake(OX+96,20,12,8);
  for(let y=0;y<H;y++){const cx=OX+142+Math.sin(y/13)*7+(nz(y/6,5)-.5)*6;for(let x=Math.round(cx);x<cx+2.5;x++)if(inb(x,y))ter[idx(x,y)]=WA,bush[idx(x,y)]=0}
  for(let i=0;i<N;i++)if(gin(lx(i),ly(i))&&ter[i]!==WA&&ter[i]!==MO&&waterAdj(i)&&Math.random()<.7){ter[i]=SA;bush[i]=0}
  globe(seed);placeVillage(OX+38,OY+38+LY,10,3);
  sprinkle(22,'deer',i=>lx(i)<OX+48);sprinkle(30,'deer',i=>lx(i)>OX+60&&onLand(i));sprinkle(5,'wolf',i=>lx(i)>OX+62&&onLand(i)&&ly(i)>OY+45);
  S.scenario='wall';finishWorld();
}
function genValley(seed,river=true){
  resetWorld();const W=LW,H=LH,idx=gi,inb=gin;const nz=makeNoise(seed),nz2=makeNoise(seed+3),nz3=makeNoise(seed+11);
  const rx0=W*(.4+Math.random()*.2),rx1=rx0<W*.5?rx0+W*.33:rx0-W*.33;
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){
    const i=idx(x,y),h=nz(x/24,y/24,5);let t=G;
    if(h>.7)t=MO;else if(h>.62)t=HI;else if(h<.3)t=WA;
    if(t===G){if(nz2(x/8,y/8)>.6)t=FO;else if(nz3(x/30,y/30)>.68)t=SA}
    ter[i]=t;
  }
  if(river)for(const [r0,n0,k0] of [[rx0,2,11],[rx1,9,14]])for(let y=0;y<H;y++){const cx=r0+Math.sin(y/k0+n0)*8+(nz3(y/6,n0)-.5)*6;const w=y%9<5?2:3;for(let x=Math.round(cx);x<Math.round(cx)+w;x++)if(inb(x,y)&&ter[idx(x,y)]!==MO)ter[idx(x,y)]=WA}
  globe(seed);
  for(let i=0;i<N;i++)if(onLand(i)){if(ter[i]===G&&waterAdj(i)&&Math.random()<.45)ter[i]=SA;if(ter[i]===G&&Math.random()<.03)bush[i]=1}
  allFields();
  // start somewhere with room to grow, not in a corner
  let st=-1;for(let k=0;k<6000;k++){const i=ri(0,N-1),x=lx(i),y=ly(i);if(ter[i]===G&&WF[i]<40&&WF[i]>8&&Math.abs(x-W/2)<W*.3&&Math.abs(y-H/2)<H*.3){dijkstra([i],AD,null,{maxN:5000});if(tn<4900)continue;st=i;break}}
  if(st<0)st=nearestPassable(idx(W>>1,H>>1));
  sprinkle(56,'deer',i=>onLand(i)&&(ter[i]===G||ter[i]===FO));sprinkle(8,'wolf',i=>onLand(i)&&ter[i]===FO&&hyp(lx(i)-lx(st),ly(i)-ly(st))>25);
  S.scenario='valley';finishWorld();newBand(st,8);computeFields();
}
const seaH=(nz,x,y)=>{const e=Math.hypot((x-LW/2)/(LW/2),(y-LH/2)/(LH/2));return nz(x/18,y/18,5)-e*e*.24+.045};
function genIslands(seed){
  resetWorld();const W=LW,H=LH,idx=gi,inb=gin;const nz=makeNoise(seed),nz2=makeNoise(seed+5);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=idx(x,y),h=seaH(nz,x,y);let t=WA;
    if(h>.72)t=MO;else if(h>.655)t=HI;else if(h>.49)t=nz2(x/7,y/7)>.58?FO:G;else if(h>.46)t=SA;ter[i]=t;if(t===G&&Math.random()<.035)bush[i]=1}
  globe(seed);allFields();let st=-1,bd=-1;
  for(let k=0,g=0;k<30&&g<8000;g++){const i=ri(0,N-1);if(!onLand(i)||ter[i]!==G||WF[i]>25)continue;k++;dijkstra([i],AD,null,{maxN:6000});if(tn>bd){bd=tn;st=i}}
  if(st<0)st=nearestPassable(idx(W>>1,H>>1));
  sprinkle(28,'deer',i=>onLand(i)&&(ter[i]===G||ter[i]===FO));sprinkle(4,'wolf',i=>onLand(i)&&ter[i]===FO);
  S.scenario='islands';finishWorld();newBand(st,8);computeFields();
}
function genMeadow(seed){
  resetWorld();const W=LW,H=LH,idx=gi,inb=gin;const nz=makeNoise(seed);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=idx(x,y);ter[i]=nz(x/10,y/10)>.66?FO:G;if(ter[i]===G&&Math.random()<.03)bush[i]=1}
  globe(seed);sprinkle(24,'deer',onLand);
  S.scenario='meadow';finishWorld();newBand(idx(W>>1,H>>1),8);computeFields();
}

// ---------- new land around an older, smaller world ----------
// The old land sits untouched in the middle. Rivers and ridges that ran off its edge carry on, everything else fades into country of the same kind.
function growLand(ow,oh,OX,OY,seed){
  const W=LW,H=LH,idx=gi,inb=gin;
  const nz=makeNoise(seed),nz2=makeNoise(seed+3),nz3=makeNoise(seed+11),k=S.scenario;
  const inOld=(x,y)=>x>=OX&&y>=OY&&x<OX+ow&&y<OY+oh;
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){
    if(inOld(x,y))continue;const i=idx(x,y),h=nz(x/24,y/24,5);let t=G;
    if(k==='islands'){const s=seaH(nz,x,y)+.03;t=s>.72?MO:s>.655?HI:s>.49?(nz2(x/7,y/7)>.58?FO:G):s>.46?SA:WA}
    else if(k==='meadow')t=nz(x/10,y/10)>.66?FO:G;
    else{if(h>.7)t=MO;else if(h>.62)t=HI;else if(h<.3)t=WA;
      if(k==='wall'&&t===WA&&x<OX+60&&x>OX-32&&y<OY+oh+30)t=G; // the ridge is still what stands between that village and water
      if(t===G){if(nz2(x/8,y/8)>.6)t=FO;else if(k!=='wall'&&nz3(x/30,y/30)>.68)t=SA}}
    const ex=clamp(x,OX,OX+ow-1),ey=clamp(y,OY,OY+oh-1),d=Math.hypot(x-ex,y-ey);
    if(d<1.5+9*nz2(x/4,y/4)){const e=ter[idx(ex,ey)];t=e===BR||e===RU||e===TU||e===FA?G:e}
    ter[i]=t;
  }
  // what ran off the edge: walk each narrow run on to the end of the new map
  const run=(horiz,at,dir)=>{
    const len=horiz?ow:oh,get=a=>ter[horiz?idx(OX+a,at):idx(at,OY+a)];
    for(let a=0;a<len;a++){const b=get(a);if(b!==WA&&b!==MO)continue;let e=a;while(e+1<len&&get(e+1)===b)e++;
      const w=e-a+1;if(w<=(b===WA?6:9)&&!(k==='islands'))strip(horiz,at,dir,(horiz?OX:OY)+(a+e)/2,w,b);a=e}
  };
  const strip=(horiz,at,dir,mid,w,b)=>{let m=mid,v=0;const end=horiz?H:W,lim=horiz?W:H;
    for(let p=at+dir;p>=0&&p<end;p+=dir){v=clamp(v+rnd(-.22,.22),-.6,.6)*.96;m+=v;for(let q=Math.round(m-w/2+.25);q<Math.round(m-w/2+.25)+w;q++)if(q>=0&&q<lim){const j=horiz?idx(q,p):idx(p,q);if(!(b===WA&&ter[j]===MO))ter[j]=b}}};
  run(true,OY,-1);run(true,OY+oh-1,1);run(false,OX,-1);run(false,OX+ow-1,1);
  // in the mountain wall world the ridge goes on past the gap, so the gap stays the one way through
  if(k==='wall'&&ow===OW){let last=-1;for(let y=OY+oh-1;y>OY&&last<0;y--){let a=0,n=0;for(let x=OX;x<OX+ow;x++)if(ter[idx(x,y)]===MO){a+=x;n++}if(n>=3&&n<=9)last=a/n}
    if(last>0&&ter[idx(Math.round(last),OY+oh-1)]!==MO)strip(true,OY+oh-1,1,last,5,MO)}
  for(let i=0;i<N;i++){const x=lx(i),y=ly(i);if(!inb(x,y)||inOld(x,y))continue;const t=ter[i];
    if(t===G&&waterAdj(i)&&Math.random()<.45)ter[i]=SA;else if(t===G&&Math.random()<.03){bush[i]=1;berry[i]=rnd(1.5,4);berrySt[i]=berry[i]<2.5?1:2}
    if(ter[i]===WA)fish[i]=3;if(ter[i]===FO)woodA[i]=rnd(.6,1)}
  const out=i=>onLand(i)&&!inOld(lx(i),ly(i));
  if(S.deerAmt>0)sprinkle(Math.round((ow===OW?34:22)*Math.min(1.5,S.deerAmt)),'deer',i=>out(i)&&(ter[i]===G||ter[i]===FO));
  if(S.wolves)sprinkle(4,'wolf',i=>out(i)&&ter[i]===FO);
}

// ---------- terrain canvas ----------
// The flat map is painted in pieces, the ones in view first and a little each frame. One plain color a tile stands in until a piece is ready.
const PC=32,PW2=Math.ceil(W/PC),pieces=new Map(),plain=document.createElement('canvas'),pctx=plain.getContext('2d');let tc=null,plainT=true,pTick=0;
const PLAIN={[G]:'#69a84a',[FO]:'#56923f',[HI]:'#8fae5a',[SA]:'#e0cf97',[WA]:'#3f8fc4',[MO]:'#8b8f8d'};
function flatAll(){for(const q of pieces.values())q.at=0;plainT=true}
function onPiece(q,i){tc=q.x;tc.setTransform(1,0,0,1,-q.cx*PC*TS,-q.cy*PC*TS);drawTile(i)}
function freshTiles(){for(const i of dirtyTiles){const x=i%W,y=(i/W)|0,q=pieces.get(((y/PC)|0)*PW2+((x/PC)|0));plainT=true;if(q&&(y-q.cy*PC)*PC+x-q.cx*PC<q.at)onPiece(q,i)}dirtyTiles.clear()}
function drawPieces(x0,y0,x1,y1){
  if(plainT){plainT=false;if(plain.width!==W){plain.width=W;plain.height=H}for(let y=0;y<H;y++)for(let x=0;x<W;){const t=ter[y*W+x];let e=x+1;while(e<W&&ter[y*W+e]===t)e++;pctx.fillStyle=PLAIN[t];pctx.fillRect(x,y,e-x,1);x=e}}
  ctx.drawImage(plain,x0,y0,x1-x0,y1-y0,x0,y0,x1-x0,y1-y0);const t0=performance.now(),want=[];pTick++;
  for(let cy=(y0/PC)|0;cy*PC<y1;cy++)for(let cx=(x0/PC)|0;cx*PC<x1;cx++)want.push([hyp((cx+.5)*PC-cam.x,(cy+.5)*PC-cam.y),cx,cy]);
  want.sort((a,b)=>a[0]-b[0]);
  for(const[,cx,cy]of want.slice(0,48)){const k=cy*PW2+cx,all=PC*PC;let q=pieces.get(k);
    if(!q){if(performance.now()-t0>12)continue;let old=null;if(pieces.size>=48)for(const[n,o]of pieces)if(o.used<pTick-1&&(!old||o.used<old[1].used))old=[n,o];if(pieces.size>=48&&!old)continue;if(old){pieces.delete(old[0]);q=old[1];q.x.setTransform(1,0,0,1,0,0);q.x.clearRect(0,0,PC*TS,PC*TS)}else{const c=document.createElement('canvas');c.width=c.height=PC*TS;q={c,x:c.getContext('2d')}}q.cx=cx;q.cy=cy;q.at=0;pieces.set(k,q)}
    q.used=pTick;while(q.at<all&&performance.now()-t0<12)for(let n=0;n<16;n++,q.at++){const x=cx*PC+q.at%PC,y=cy*PC+((q.at/PC)|0);if(x<W&&y<H)onPiece(q,y*W+x)}
    ctx.drawImage(q.c,cx*PC,cy*PC,PC,PC)}
}
const hsl=(h,s,l)=>`hsl(${h},${s}%,${l}%)`;
const lookNow=()=>PVLooks[S.world?S.world.look|0:0]||PVLooks[0];let LK=PVLooks[0]; // what this planet looks like
function redrawAll(){LK=lookNow();if(V){V.look(LK);V.all()}if(!in3())flatAll();dirtyTiles.clear()}
function nb(i,f){const x=i%W,y=(i/W)|0;let c=0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&f(idx(X,Y)))c++}return c}
function drawTile(i){
  const x=(i%W)*TS,y=((i/W)|0)*TS,t=ter[i],h=hash(i),h2=hash(i+N);
  const g=tc;g.save();g.beginPath();g.rect(x,y,TS,TS);g.clip();
  const grass=()=>{g.fillStyle=hsl(LK.hue[0],44,46+h*6);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(LK.hue[0]+4,45,38);for(let k=0;k<3;k++){const a=hash(i*3+k);g.fillRect(x+a*14,y+hash(i*5+k)*14,1,2)}};
  if(t===G||t===FO||t===HI||t===SA){
    if(t===SA){g.fillStyle=hsl(45,52,70+h*5);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(40,40,62);g.fillRect(x+h*12,y+h2*12,2,1)}
    else if(t===HI){g.fillStyle=hsl(LK.hue[2],32,50+h*5);g.fillRect(x,y,TS,TS);g.strokeStyle=hsl(LK.hue[2]-8,30,38);g.lineWidth=1.4;g.beginPath();g.arc(x+8,y+12,6,Math.PI*1.1,Math.PI*1.9);g.stroke();g.beginPath();g.arc(x+4+h*6,y+6,3,Math.PI*1.1,Math.PI*1.9);g.stroke()}
    else grass();
  }
  if(t===MO){
    const inner=nb(i,j=>ter[j]===MO)>=7;
    g.fillStyle=hsl(225,6,44+h*5);g.fillRect(x,y,TS,TS);
    g.fillStyle=hsl(225,6,60+h*4);g.beginPath();g.moveTo(x-1,y+TS);g.lineTo(x+TS*.45+h*2,y+1+h2*3);g.lineTo(x+TS*.55,y+TS);g.fill();
    g.fillStyle=hsl(225,7,34);g.beginPath();g.moveTo(x+TS*.55,y+TS);g.lineTo(x+TS*.45+h*2,y+1+h2*3);g.lineTo(x+TS+1,y+TS);g.fill();
    if(inner){g.fillStyle='#f4f6f8';g.beginPath();g.moveTo(x+TS*.45+h*2-3,y+5+h2*3);g.lineTo(x+TS*.45+h*2,y+1+h2*3);g.lineTo(x+TS*.45+h*2+3,y+5+h2*3);g.fill()}
  }
  if(t===WA||t===BR){
    const shore=nb(i,j=>ter[j]!==WA&&ter[j]!==BR)>0,fresh=!hard.isSalt(i);
    g.fillStyle=fresh?hsl(LK.hue[3]-16,62,(shore?64:58)+h*3):shore?hsl(LK.hue[3]-8,58,54):hsl(LK.hue[3],60,42+h*3);g.fillRect(x,y,TS,TS);
    g.fillStyle='rgba(255,255,255,.18)';g.fillRect(x+h*10,y+h2*12,4,1);
    if(t===BR){g.fillStyle='#8a5a32';g.fillRect(x,y+3,TS,10);g.fillStyle='#a8723f';for(let k=0;k<4;k++)g.fillRect(x+k*4,y+3,3,10);g.fillStyle='#5a3a20';g.fillRect(x,y+2,TS,1.5);g.fillRect(x,y+12.5,TS,1.5)}
  }
  if(t===TU){g.fillStyle=hsl(225,6,40);g.fillRect(x,y,TS,TS);g.fillStyle='#4a3d33';g.fillRect(x+2,y+2,TS-4,TS-4);g.fillStyle='#5d4d40';g.fillRect(x+4,y+4,TS-8,TS-8);g.fillStyle='rgba(0,0,0,.25)';g.fillRect(x+2,y+2,TS-4,2)}
  if(t===RU){g.fillStyle=hsl(30,10,52+h*5);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(225,6,40);for(let k=0;k<5;k++)g.fillRect(x+hash(i*7+k)*13,y+hash(i*11+k)*13,3,2)}
  if(t===FA){
    const w=hard.pale(i);g.fillStyle=hsl(28+w*10,42-w*18,34+w*17);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(28+w*10,40-w*18,26+w*17);for(let r=0;r<4;r++)g.fillRect(x,y+2+r*4,TS,1);
    const st=cropSt[i],col=st===3?'#e9c548':st===2?'#6db33f':'#8ed35a';
    if(hard.resting(i)){for(let k=0;k<14;k++){g.fillStyle=k%3?'#6aa84a':k%2?'#f3d9ea':'#8cc45e';g.fillRect(x+1+hash(i*3+k)*13,y+1+hash(i*5+k)*13,2,2)}}
    else if(st>0||crop[i]>.05){g.fillStyle=col;for(let r=0;r<4;r++)for(let c=0;c<4;c++){if(hash(i*7+r*4+c)<w*.55)continue;const hh=st===0?1.5:st===1?3:4;g.fillRect(x+1.5+c*4,y+1+r*4+(4-hh),2,hh)}}
  }
  // trails / roads
  if(road[i]===2||trailSt[i]){
    const paved=road[i]===2,col=paved?'#cdbf9c':trailSt[i]===2?'rgba(214,190,140,.85)':'rgba(214,190,140,.5)',w=paved?9:trailSt[i]===2?6:4;
    g.strokeStyle=col;g.fillStyle=col;g.lineWidth=w;g.lineCap='round';
    const cx=x+8,cy=y+8,xx=i%W,yy=(i/W)|0;let any=false;
    for(let d=0;d<8;d++){const X=xx+DX[d],Y=yy+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(road[j]===2||trailSt[j]||ter[j]===BR||ter[j]===TU||struct[j]===S_CENTER){any=true;g.beginPath();g.moveTo(cx,cy);g.lineTo(cx+DX[d]*9,cy+DY[d]*9);g.stroke()}}
    g.beginPath();g.arc(cx,cy,w/2,0,7);g.fill();
    if(paved){g.fillStyle='rgba(120,100,70,.35)';for(let k=0;k<3;k++)g.fillRect(cx-4+hash(i*13+k)*8,cy-3+hash(i*17+k)*6,2,2)}
  }
  if(junk[i]&&!struct[i]&&t!==WA&&t!==FA)for(let k=0;k<junk[i]*2+1;k++){const tx=x+2+hash(i*13+k)*11,ty=y+3+hash(i*17+k)*10;g.fillStyle=['#7a6650','#f1ece0','#d4583f','#4f7fb5','#efc94c'][(hash(i*19+k)*5)|0];g.fillRect(tx,ty,2+hash(i+k*7)*2,1.6+hash(i+k*5)*1.6)}
  if(t===G&&stump[i])for(let k=0;k<2;k++){const tx=x+4+hash(i*3+k)*8,ty=y+6+hash(i*7+k)*7;g.fillStyle='#5a3a22';g.fillRect(tx-1.8,ty,3.6,2.4);g.fillStyle='#d9b27c';g.beginPath();g.ellipse(tx,ty,1.9,1.1,0,0,7);g.fill()}
  if(t===FO){
    const n=1+Math.round(woodA[i]*2);
    for(let k=0;k<n;k++){const tx=x+3+hash(i*3+k)*10,ty=y+5+hash(i*7+k)*8,r=(3.2+hash(i+k)*1.6)*hard.tall(woodA[i]);
      g.fillStyle='#5a3a22';g.fillRect(tx-.7,ty,1.6,3);g.fillStyle=hsl(LK.hue[1],38,24+hash(i*9+k)*8);g.beginPath();g.arc(tx,ty-1,r,0,7);g.fill();
      g.fillStyle='rgba(255,255,255,.12)';g.beginPath();g.arc(tx-1,ty-2,r*.45,0,7);g.fill()}
  }
  if(bush[i]&&(t===G||t===FO||t===HI||t===SA)){
    const bx=x+10,by=y+10;g.fillStyle=hsl(LK.hue[1]+8,35,30);g.beginPath();g.arc(bx,by,4,0,7);g.arc(bx-3,by+1,3,0,7);g.fill();
    const st=berrySt[i];if(st){g.fillStyle='#e8344a';const n=st===1?2:5;for(let k=0;k<n;k++)g.fillRect(bx-5+hash(i*19+k)*8,by-3+hash(i*23+k)*5,1.8,1.8)}
  }
  if(burn[i]>0){g.fillStyle='rgba(45,32,22,.55)';g.fillRect(x,y,TS,TS)}
  g.restore();
}

// ---------- main canvas & camera ----------
const cv=document.getElementById('c'),ctx=cv.getContext('2d');
let dpr=1,CW=300,CH=300;const cam={x:38,y:38,z:18,yaw:undefined,pitch:undefined};
// The 3D view lives in view3d.js. V stays null when the device can't draw 3D, and the flat map below is used instead.
let V=null,was3=null,brushAt=null;const in3=()=>!!V&&!S.flat&&!V.lost;
function resize(){dpr=Math.min(2,globalThis.devicePixelRatio||1);CW=cv.clientWidth||300;CH=cv.clientHeight||300;const w=Math.round(CW*dpr),h=Math.round(CH*dpr);if(cv.width!==w||cv.height!==h){cv.width=w;cv.height=h}}
function clampCam(){if(in3()){V.clampCam();return}cam.z=clamp(cam.z,Math.max(3,Math.min(CW/W,CH/H)*.9),48);cam.x=(cam.x%W+W)%W;cam.y=clamp(cam.y,0,H)}
const toScreen=(x,y)=>[wd(x-cam.x)*cam.z+CW/2,(y-cam.y)*cam.z+CH/2];
const toWorld=(sx,sy)=>[(sx-CW/2)/cam.z+cam.x,(sy-CH/2)/cam.z+cam.y];
let sel=null,follow=false,chase=0,RT=0;
const drops=[];for(let k=0;k<240;k++)drops.push({x:Math.random(),y:Math.random(),s:rnd(.6,1.2)});
function nightAlpha(){const h=S.time;if(h>=7&&h<=18.5)return 0;if(h>18.5&&h<21)return (h-18.5)/2.5*.55;if(h>=5&&h<7)return (7-h)/2*.55;return .55}
function puff(x,y,col,n){for(let k=0;k<n;k++)particles.push({x:wx(x),y,vx:rnd(-.8,.8),vy:rnd(-1.4,-.2),life:rnd(.4,.9),max:.9,col,r:rnd(.05,.11),g:0})}

function render(rdt){
  RT+=rdt;resize();const now3=in3();
  if(now3!==was3){was3=now3;if(!now3)home();$('g').style.display=$('orbit').style.display=$('bGlobe').style.display=now3?'':'none';if(now3)V.all();else{flatAll();dirtyTiles.clear()}}
  clampCam();if(landed&&(!V||!V.trip)){const f=landed;landed=null;f()}
  if(follow==='ship'){const s=(S.ships||[]).find(s=>s.id===chase)||ages.at(chase);if(s){const k=Math.min(1,rdt*2);cam.x=wx(cam.x+wd(s.x-cam.x)*k);cam.y+=(s.y-cam.y)*k}else follow=false}
  if(follow&&sel&&!sel.dead){cam.x=wx(cam.x+wd(sel.x-cam.x)*Math.min(1,rdt*4));cam.y+=(sel.y-cam.y)*Math.min(1,rdt*4)}
  if(now3){V.frame(rdt,nightAlpha());drawSize(rdt);$('needle').style.transform=`rotate(${(cam.yaw*57.3).toFixed(1)}deg)`;return}
  freshTiles();
  const z=cam.z;let sx=0,sy=0;if(S.shake>0){S.shake-=rdt;sx=rnd(-1,1)*S.shake*.4;sy=rnd(-1,1)*S.shake*.4}
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.fillStyle='#1b3b33';ctx.fillRect(0,0,CW,CH);
  const ox=CW/2-(cam.x+sx)*z,oy=CH/2-(cam.y+sy)*z;
  ctx.setTransform(dpr*z,0,0,dpr*z,dpr*ox,dpr*oy);
  const v0=Math.floor(cam.x-Math.min(CW/2/z+1,W/2)),v1=Math.ceil(cam.x+Math.min(CW/2/z+1,W/2)),y0=Math.max(0,Math.floor(cam.y-CH/2/z-1)),y1=Math.min(H,Math.ceil(cam.y+CH/2/z+1));
  // where the view crosses the line the map wraps around on, it is drawn in two parts, side by side
  const rd=rdt;for(let k=Math.floor(v0/W);k*W<v1;k++){const x0=Math.max(0,v0-k*W),x1=Math.min(W,v1-k*W);
  ctx.setTransform(dpr*z,0,0,dpr*z,dpr*(ox+k*W*z),dpr*oy);
  ctx.imageSmoothingEnabled=z<TS;
  if(x1>x0&&y1>y0)drawPieces(x0,y0,x1,y1);
  ctx.lineWidth=.06;
  // water sparkle + fish rings
  for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y);if(ter[i]!==WA)continue;const h=hash(i);const ph=(RT*.7+h*10)%4;
    if(h<.12&&ph<1){ctx.strokeStyle=`rgba(255,255,255,${.5*(1-ph)})`;ctx.lineWidth=.05;ctx.beginPath();ctx.moveTo(x+.2+h*3,y+.5);ctx.lineTo(x+.5+h*3,y+.5);ctx.stroke()}
    else if(fish[i]>=2&&h>.93&&ph<1.2){ctx.strokeStyle=`rgba(230,245,255,${.6*(1.2-ph)})`;ctx.lineWidth=.04;ctx.beginPath();ctx.arc(x+.5,y+.5,.1+ph*.25,0,7);ctx.stroke()}}
  if(S.weather==='snow'){ctx.fillStyle='rgba(245,248,255,.32)';ctx.fillRect(x0,y0,x1-x0,y1-y0)}
  if(S.weather==='drought'){ctx.fillStyle='rgba(255,170,60,.12)';ctx.fillRect(x0,y0,x1-x0,y1-y0)}
  // countries: a light wash of color and a line along the border
  if(S.lands&&S.lands.length&&S.showLands!==false)for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y),o=own[i];if(!o)continue;const L=S.lands.find(q=>q.id===o);if(!L)continue;
    ctx.globalAlpha=z<9?.22:.1;ctx.fillStyle=L.col;ctx.fillRect(x,y,1,1);ctx.globalAlpha=.9;const b=Math.max(.16,1.6/z);
    if(own[we(i)]!==o)ctx.fillRect(x,y,b,1);if(own[ea(i)]!==o)ctx.fillRect(x+1-b,y,b,1);if(y>0&&own[i-W]!==o)ctx.fillRect(x,y,1,b);if(y<H-1&&own[i+W]!==o)ctx.fillRect(x,y+1-b,1,b)}
  ctx.globalAlpha=1;
  // plans
  if(S.showPlans){
    ctx.lineWidth=.07;ctx.setLineDash([.18,.12]);
    for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y),p=plan[i];if(!p)continue;
      const col=p===P_DIG?'#ffb547':p===P_BRIDGE?'#e0a060':p===P_PAVE?'rgba(255,240,200,.7)':p===P_FARM?'#a6e36a':'#ffffff';
      ctx.strokeStyle=col;ctx.strokeRect(x+.08,y+.08,.84,.84);
      if(p===P_HOUSE){ctx.globalAlpha=.35;drawHouse(x,y,0);ctx.globalAlpha=1}
      if(p===P_WELL){ctx.beginPath();ctx.arc(x+.5,y+.5,.25,0,7);ctx.stroke()}
      if(prog[i]>0){const need=p===1?4.2:p===2?1.6:NEED[p];ctx.setLineDash([]);ctx.fillStyle='rgba(0,0,0,.5)';ctx.fillRect(x+.1,y-.08,.8,.12);ctx.fillStyle='#ffd166';ctx.fillRect(x+.1,y-.08,.8*Math.min(1,prog[i]/need),.12);ctx.setLineDash([.18,.12])}}
    ctx.setLineDash([]);
  }
  // water routes
  if(S.showRoutes)for(const t of towns){if(!t.founded||wf(t)[t.c]===Infinity)continue;const F=wf(t);
    ctx.beginPath();let i=t.c;ctx.moveTo(i%W+.5,((i/W)|0)+.5);let g=0,end=i;
    while(g++<500){const j=downhill(F,i);if(j<0)break;i=j;ctx.lineTo(i%W+.5,((i/W)|0)+.5);end=i}
    ctx.setLineDash([.25,.2]);ctx.lineDashOffset=-RT*.8;ctx.strokeStyle='rgba(255,255,255,.75)';ctx.lineWidth=.16;ctx.stroke();ctx.strokeStyle=t.col;ctx.lineWidth=.08;ctx.stroke();ctx.setLineDash([]);
    drawDrop(end%W+.5,((end/W)|0)+.2,.22,'#3fa9f5');
  }
  // structures
  for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y),s=struct[i];if(!s)continue;
    const gone=structTown[i]<-1?ruins.look(i):0;if(gone&&drawRuin(x,y,i,s,gone))continue;
    if(!gone&&war.broken(i)&&drawRuin(x,y,i,s,s===S_WALL?3:2,true))continue;
    if(s===S_HOUSE)drawHouse(x,y,houseLvl[i]);else if(s===S_CENTER)drawCenter(x,y,townById(structTown[i]));else if(s===S_GRAN)drawGranary(x,y);else if(s===S_DOCK)drawDock(x,y,i);else if(s===S_WALL)houseLvl[i]?drawStone(x,y):drawPost(x,y,i);else if(s===S_TEMPLE)drawTemple(x,y);else if(s===S_MARKET)drawMarket(x,y);else if(s===S_HALL)drawHall(x,y,houseLvl[i],flagCol(townById(structTown[i])||{}));else if(s>=S_MILL)drawModern(x,y,i,s);else if(s!==S_PART)drawWell(x,y,s===S_WELL)}
  drawRails(x0,x1,y0,y1);
  for(const t of towns)if(!t.founded){const x=t.c%W,y=(t.c/W)|0;ctx.globalAlpha=.6+.3*Math.sin(RT*3);drawFlag(x+.5,y+.9,t.col);ctx.globalAlpha=1}
  for(const g of graves){if(g.x<x0-1||g.x>x1+1||g.y<y0-1||g.y>y1+1)continue;ctx.globalAlpha=Math.min(1,g.t/6);ctx.fillStyle='#8f8a82';ctx.beginPath();ctx.arc(g.x,g.y-.12,.13,Math.PI,0);ctx.lineTo(g.x+.13,g.y+.08);ctx.lineTo(g.x-.13,g.y+.08);ctx.fill();ctx.globalAlpha=1}
  // fire
  for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y);if(fire[i]<=0)continue;flame(x+.5,y+.75,.55,i)}
  drawBorders(z,x0,y0,x1,y1);
  // creatures sorted by y
  const ents=[];for(const p of people)if(p.up>=0&&p.x>x0-1&&p.x<x1+1&&p.y>y0-1&&p.y<y1+1)ents.push(p);for(const a of animals)if(a.x>x0-1&&a.x<x1+1&&a.y>y0-1&&a.y<y1+1)ents.push(a);
  ents.sort((a,b)=>a.y-b.y);
  for(const e of ents){if(e.kind)drawAnimal(e,z);else{if(e.trip&&!e.held)e.trip.k&&!e.trip.amt?drawMarcher(e,z):drawCart(e,z);drawPerson(e,z)}}
  for(const s of S.ships||[])if(!s.land&&s.x>x0-3&&s.x<x1+3&&s.y>y0-3&&s.y<y1+3)drawShip(s);
  for(const o of ages.planes){const x=cam.x+wd(o.x-cam.x),y=o.y-o.h*.3;ctx.fillStyle='rgba(0,0,0,.18)';ctx.fillRect(x-.3,o.y+.2,.6,.1);ctx.save();ctx.translate(x,y);ctx.rotate(Math.atan2(Math.cos(o.yaw),Math.sin(o.yaw)));ctx.fillStyle='#f4f5f3';ctx.fillRect(-.5,-.08,1,.16);ctx.fillRect(-.1,-.62,.24,1.24);ctx.fillStyle='#c23b2e';ctx.fillRect(-.5,-.24,.16,.48);ctx.restore()}
  sky.draw2(ctx,RT);doom.draw2(ctx,RT);
  for(const b of bombs){const x=b.i%W+.5,y=((b.i/W)|0)+.6;ctx.fillStyle='#c0392b';ctx.fillRect(x-.12,y-.15,.24,.22);ctx.fillStyle=Math.sin(RT*30)>0?'#ffe16a':'#ff8a2e';ctx.beginPath();ctx.arc(x+.12,y-.22,.07,0,7);ctx.fill()}
  // particles
  for(let k=particles.length-1;k>=0;k--){const p=particles[k];p.life-=rdt;if(p.life<=0){particles.splice(k,1);continue}
    p.x+=p.vx*rdt;p.y+=p.vy*rdt;p.vy+=(p.g?9:0)*rdt;ctx.globalAlpha=Math.min(1,p.life/p.max*1.5);ctx.fillStyle=p.col;ctx.beginPath();ctx.arc(p.x,p.y,p.r,0,7);ctx.fill()}
  ctx.globalAlpha=1;
  // night
  const na=nightAlpha();
  if(na>0){
    ctx.fillStyle=`rgba(12,20,58,${na})`;ctx.fillRect(x0,y0,x1-x0,y1-y0);
    ctx.globalCompositeOperation='lighter';
    for(const t of towns)if(t.founded&&t.fire){const x=t.c%W+.5,y=((t.c/W)|0)+.6;const r=2.6+Math.sin(RT*9)*.08;const gr=ctx.createRadialGradient(x,y,0,x,y,r);gr.addColorStop(0,`rgba(255,160,60,${na*.9})`);gr.addColorStop(1,'rgba(255,120,40,0)');ctx.fillStyle=gr;ctx.fillRect(x-r,y-r,r*2,r*2)}
    for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y);
      if(fire[i]>0){const gr=ctx.createRadialGradient(x+.5,y+.5,0,x+.5,y+.5,1.6);gr.addColorStop(0,`rgba(255,140,40,${na})`);gr.addColorStop(1,'rgba(255,100,20,0)');ctx.fillStyle=gr;ctx.fillRect(x-1.1,y-1.1,3.2,3.2)}
      if(struct[i]===S_HOUSE){ctx.fillStyle=`rgba(255,210,120,${na*1.3})`;ctx.fillRect(x+.56,y+.6,.14,.14)}
      else if(struct[i]===S_TEMPLE){const gr=ctx.createRadialGradient(x+.5,y+.4,0,x+.5,y+.4,1.4);gr.addColorStop(0,`rgba(255,230,150,${na*.8})`);gr.addColorStop(1,'rgba(255,220,120,0)');ctx.fillStyle=gr;ctx.fillRect(x-1,y-1,3,3)}}
    ctx.globalCompositeOperation='source-over';
  }
  // smoke over the factory towns
  for(const t of towns)if(t.smog>.05&&t.founded){const x=t.c%W+.5,y=((t.c/W)|0)+.5,R=5+t.stage*3;for(let k=0;k<3;k++){const X=x+Math.sin(RT*.12+k*2.1+t.id)*R*.35,Y=y+Math.cos(RT*.09+k*2.4)*R*.25,gr=ctx.createRadialGradient(X,Y,0,X,Y,R*.8);gr.addColorStop(0,`rgba(92,82,70,${.34*t.smog})`);gr.addColorStop(1,'rgba(92,82,70,0)');ctx.fillStyle=gr;ctx.fillRect(X-R,Y-R,R*2,R*2)}}
  // god rain clouds
  for(const c of clouds){const a=Math.min(1,c.t/1.5,(10-c.t+.3)/1.5);ctx.globalAlpha=a*.85;
    ctx.strokeStyle='rgba(190,215,255,.55)';ctx.lineWidth=.05;ctx.beginPath();for(let k=0;k<26;k++){const h=hash(k*31+((c.x*3)|0)),px=c.x+(h-.5)*c.r*1.7,py=c.y-1+((RT*2.2+h*5)%1)*(c.r*.9+1);ctx.moveTo(px,py);ctx.lineTo(px-.12,py+.45)}ctx.stroke();
    ctx.fillStyle='rgba(120,130,150,.9)';for(let k=0;k<6;k++){const h=hash(k+7);ctx.beginPath();ctx.ellipse(c.x+(k-2.5)*c.r*.28,c.y-1.6+Math.sin(k*2)*.35,c.r*.32+h*.6,c.r*.18+h*.3,0,0,7);ctx.fill()}
    ctx.globalAlpha=1}
  for(const t of towns)if(t.blessed>0&&t.founded){const x=t.c%W+.5,y=((t.c/W)|0)+.5,r=3.2+Math.sin(RT*2)*.2;ctx.strokeStyle='rgba(255,226,122,.55)';ctx.lineWidth=.12;ctx.beginPath();ctx.arc(x,y,r,0,7);ctx.stroke();
    if(Math.random()<.15)particles.push({x:x+rnd(-r,r),y:y+rnd(-r,r)*.6,vx:0,vy:-.5,life:1,max:1,col:'#ffe27a',r:.07,g:0})}
  // lightning
  for(let k=strikes.length-1;k>=0;k--){const s=strikes[k];s.t-=rdt;if(s.t<=0){strikes.splice(k,1);continue}
    ctx.strokeStyle=`rgba(255,255,210,${s.t/.35})`;ctx.lineWidth=.14;ctx.beginPath();let yy=s.y-14,xx=s.x+rnd(-2,2);ctx.moveTo(xx,yy);while(yy<s.y){yy+=rnd(.8,1.8);xx+=rnd(-.7,.7)+(s.x-xx)*.25;ctx.lineTo(xx,Math.min(yy,s.y))}ctx.stroke()}
  rdt=0}rdt=rd;
  // screen space: labels & weather
  ctx.setTransform(dpr,0,0,dpr,0,0);
  if(z<5&&S.orbit)hard.orbitFlat(ctx,toScreen,clamp((5-z)/2,0,.9),RT,z<2?1.2:1.4);
  if(z>=7)for(const t of towns){if(!t.founded)continue;const[px,py]=toScreen(t.c%W+.5,((t.c/W)|0));
    if(z<14&&!t.stage&&towns.length>8)continue;
    ctx.font=(t.stage===2?'600 16px':'600 14px')+' Fredoka, system-ui, sans-serif';ctx.textAlign='center';const w=ctx.measureText(t.name).width+14;
    ctx.fillStyle='rgba(22,48,43,.8)';rr(ctx,px-w/2,py-z*1.1-22,w,20,8);ctx.fill();ctx.fillStyle='#fff';ctx.fillText(t.name,px,py-z*1.1-7);
    if(wf(t)[t.c]===Infinity){const s=Math.max(14,z*.7);drawDropScreen(px+w/2+10,py-z*1.1-12,s/2,'#ff6b5b',true)}
    if(t.bulb>0)drawBulb(px-w/2-12,py-z*1.1-12,9)}
  if(z>=11&&!doom.boom)for(const r of ruins.shown()){const[px,py]=toScreen(r.c%W+.5,((r.c/W)|0));ctx.font='500 13px Fredoka, system-ui, sans-serif';ctx.textAlign='center';ctx.lineWidth=3;ctx.strokeStyle='rgba(20,32,26,.6)';ctx.strokeText(ruins.title(r),px,py-z*.9);ctx.fillStyle='rgba(226,230,212,.85)';ctx.fillText(ruins.title(r),px,py-z*.9)}
  if(z<11)for(const L of S.lands||[]){const M=members(L);if(!M.length)continue;const[px,py]=toScreen(midX(M.map(t=>t.c%W))+.5,M.reduce((a,t)=>a+((t.c/W)|0),0)/M.length+.5);
    ctx.font='600 20px Fredoka, system-ui, sans-serif';ctx.textAlign='center';ctx.lineWidth=4;ctx.strokeStyle='rgba(10,24,21,.75)';ctx.strokeText(L.name,px,py+22);ctx.fillStyle=L.col;ctx.fillText(L.name,px,py+22)}
  if(S.showLands!==false)for(const r of borders.spots()){const[px,py]=toScreen(r.spot%W+.5,((r.spot/W)|0)+.5);drawTieMark(px,py-z*1.4-14,r.g&&r.g.k==='meet'?'':r.st,z<7?.85:1)}
  if(raining()){const n=S.weather==='storm'?240:130;ctx.strokeStyle='rgba(200,220,255,.45)';ctx.lineWidth=1.2;ctx.beginPath();
    for(let k=0;k<n;k++){const d=drops[k];d.y+=rdt*1.6*d.s;d.x+=rdt*.25*d.s;if(d.y>1){d.y-=1;d.x=Math.random()}if(d.x>1)d.x-=1;const X=d.x*CW,Y=d.y*CH;ctx.moveTo(X,Y);ctx.lineTo(X-3,Y-11*d.s)}ctx.stroke();
    ctx.fillStyle=S.weather==='storm'?'rgba(20,25,45,.22)':'rgba(40,50,80,.12)';ctx.fillRect(0,0,CW,CH)}
  if(S.weather==='snow'){ctx.fillStyle='rgba(255,255,255,.85)';for(let k=0;k<150;k++){const d=drops[k];d.y+=rdt*.12*d.s;d.x+=Math.sin(RT+k)*rdt*.02;if(d.y>1){d.y-=1;d.x=Math.random()}const X=((d.x%1)+1)%1*CW,Y=d.y*CH;ctx.fillRect(X,Y,2.2*d.s,2.2*d.s)}}
  if(S.flash>0){ctx.fillStyle=`rgba(255,255,240,${S.flash})`;ctx.fillRect(0,0,CW,CH);S.flash=Math.max(0,S.flash-rdt*2.2)}
  drawSize(rdt);
}
function rr(c,x,y,w,h,r){c.beginPath();c.moveTo(x+r,y);c.arcTo(x+w,y,x+w,y+h,r);c.arcTo(x+w,y+h,x,y+h,r);c.arcTo(x,y+h,x,y,r);c.arcTo(x,y,x+w,y,r);c.closePath()}
function drawDrop(x,y,s,col){ctx.fillStyle=col;ctx.beginPath();ctx.moveTo(x,y-s);ctx.bezierCurveTo(x+s*.9,y-s*.1,x+s*.7,y+s*.7,x,y+s*.7);ctx.bezierCurveTo(x-s*.7,y+s*.7,x-s*.9,y-s*.1,x,y-s);ctx.fill();ctx.strokeStyle='#fff';ctx.lineWidth=s*.18;ctx.stroke()}
function drawDropScreen(x,y,s,col,cross){drawDrop(x,y,s,col);if(cross){ctx.strokeStyle='#fff';ctx.lineWidth=2;ctx.beginPath();ctx.moveTo(x-s*.8,y-s*.9);ctx.lineTo(x+s*.8,y+s*.9);ctx.stroke()}}
function drawBulb(x,y,r){const a=.6+.4*Math.sin(RT*6);ctx.fillStyle=`rgba(255,220,80,${a*.35})`;ctx.beginPath();ctx.arc(x,y,r*1.8,0,7);ctx.fill();ctx.fillStyle='#ffd84a';ctx.beginPath();ctx.arc(x,y-1,r*.75,0,7);ctx.fill();ctx.fillStyle='#bfb8a8';ctx.fillRect(x-r*.35,y+r*.5,r*.7,r*.45)}
function drawStone(x,y){ctx.fillStyle='#8f8b84';ctx.fillRect(x,y+.2,1,.75);ctx.fillStyle='#b5b0a6';for(let k=0;k<3;k++)ctx.fillRect(x+.04+k*.34,y+.05,.24,.3);ctx.fillStyle='rgba(0,0,0,.18)';ctx.fillRect(x,y+.8,1,.15)}
function drawMarket(x,y){ctx.fillStyle='#cdbf9c';ctx.fillRect(x+.05,y+.05,1.9,1.9);const c=['#e5533d','#3f7fe0','#f2c23a','#3cb38a'];
  for(let k=0;k<4;k++){const a=x+.15+(k&1)*.95,b=y+.2+(k>>1)*.95;ctx.fillStyle='#8a5a32';ctx.fillRect(a+.04,b+.4,.68,.22);for(let q=0;q<5;q++){ctx.fillStyle=q&1?'#fff':c[k];ctx.fillRect(a+q*.15,b,.16,.3)}}}
function drawHall(x,y,lvl,col){const w=lvl?'#e6dcc4':'#c9c1b2',ro=lvl?'#4a6fa8':'#a5483a';ctx.fillStyle='rgba(0,0,0,.2)';ctx.fillRect(x+.05,y+1.82,1.95,.12);
  ctx.fillStyle=w;ctx.fillRect(x+.15,y+.75,1.7,1.1);ctx.fillStyle=ro;ctx.beginPath();ctx.moveTo(x+.02,y+.8);ctx.lineTo(x+1,y+.2);ctx.lineTo(x+1.98,y+.8);ctx.fill();
  if(lvl)for(const a of [.05,1.55]){ctx.fillStyle=w;ctx.fillRect(x+a,y+.3,.4,1.55);ctx.fillStyle=ro;ctx.beginPath();ctx.moveTo(x+a-.06,y+.32);ctx.lineTo(x+a+.2,y-.3);ctx.lineTo(x+a+.46,y+.32);ctx.fill()}
  ctx.fillStyle='#4a3020';ctx.fillRect(x+.84,y+1.35,.32,.5);ctx.fillStyle='#7fa6c9';for(let k=0;k<4;k++)ctx.fillRect(x+.55+k*.27-(k>1?0:.02),y+1,.12,.2);drawFlag(x+1,y+.3,col||'#e5533d')}
// what is left of a building: 1 dark and empty, 2 broken open, 3 low walls under moss. false when it still looks as it did
function drawRuin(x,y,i,s,k,war){
  const h=j=>{const v=Math.sin(i*12.9+j*78.2)*43758.5;return v-Math.floor(v)},moss=war?'#4a4037':'#5f7d45',stone=s===S_HALL||s===S_TEMPLE||s===S_MARKET||s>=S_MILL||houseLvl[i]>1,col=stone?'#8f8a80':'#6e5236';
  if(s===S_PART)return true;if(s===S_WELL||s===S_DRY||s===S_DOCK)return false;
  if(s===S_WALL){const id=structTown[i];if(k>1&&h(1)<(k>2?.5:.25)){ctx.fillStyle='#8f8a80';ctx.fillRect(x+.3,y+.6,.2,.14);ctx.fillRect(x+.55,y+.7,.16,.12)}else{houseLvl[i]?drawStone(x,y):(ctx.fillStyle='#6e5236',ctx.fillRect(x+.42,y+.2+.3*h(2),.16,.64-.3*h(2)));ctx.fillStyle=moss;ctx.fillRect(x+.36,y+.72,.3,.12)}return true}
  if(k===1){if(s===S_HOUSE)drawHouse(x,y,houseLvl[i]);else if(s===S_HALL)drawHall(x,y,houseLvl[i],'#8a8478');else if(s===S_TEMPLE)drawTemple(x,y);else if(s===S_MARKET)drawMarket(x,y);else if(s>=S_MILL)drawModern(x,y,i,s);else drawGranary(x,y);
    const w=BIGS.has(s)?2:1;ctx.fillStyle='rgba(40,52,38,.34)';ctx.fillRect(x+.1*w,y+.3*w,.8*w,.62*w);return true}
  const w=BIGS.has(s)?2:1,q=k===2?1:.45;ctx.save();ctx.translate(x,y);ctx.scale(w,w);
  ctx.fillStyle='rgba(0,0,0,.2)';ctx.fillRect(.12,.86,.78,.07);ctx.fillStyle=war?'#3f362d':'#4f5a3c';ctx.fillRect(.18,.62,.64,.26);
  ctx.fillStyle=col;ctx.fillRect(.14,.9-.62*q,.13,.62*q);ctx.fillRect(.73,.9-.4*q,.13,.4*q);ctx.fillRect(.14,.9-.26*q,.72,.1*q+.05);ctx.fillRect(.27,.9-.45*q,.14,.45*q);
  if(k===2&&!stone){ctx.strokeStyle='#4d3522';ctx.lineWidth=.07;ctx.beginPath();ctx.moveTo(.2,.34);ctx.lineTo(.82,.8);ctx.stroke()}
  ctx.fillStyle=moss;ctx.fillRect(.14,.88-.62*q,.13,.08);ctx.fillRect(.73,.88-.4*q,.13,.07);ctx.beginPath();ctx.arc(.56,.82,.11,0,7);ctx.arc(.7,.86,.08,0,7);ctx.fill();ctx.restore();return true}
// the machine ages on the flat map
function drawModern(x,y,i,s){
  const R=(c,a,b,w,h)=>{ctx.fillStyle=c;ctx.fillRect(x+a,y+b,w,h)},T=(c,...p)=>{ctx.fillStyle=c;ctx.beginPath();for(let k=0;k<p.length;k+=2)ctx.lineTo(x+p[k],y+p[k+1]);ctx.fill()};
  if(s===S_MILL){T('#ece2cc',.24,.94,.34,.3,.66,.3,.76,.94);T('#8a4a2e',.28,.32,.5,.05,.72,.32);R('#4a3020',.42,.68,.16,.26);ctx.strokeStyle='#fbf4e4';ctx.lineWidth=.1;for(let k=0;k<4;k++){const a=RT*1.1+k*1.571;ctx.beginPath();ctx.moveTo(x+.5,y+.3);ctx.lineTo(x+.5+Math.cos(a)*.55,y+.3+Math.sin(a)*.55);ctx.stroke()}}
  else if(s===S_KEEP){R('#a49c8d',.2,.9,1.6,.95);R('#cbc4b6',.6,.2,.8,1.4);for(const a of[.1,1.5])for(const b of[.4,1.1]){R('#bdb6a8',a,b,.4,.75);T('#4e6484',a-.05,b,a+.2,b-.4,a+.45,b)}R('#3c2a1c',.85,1.4,.3,.45);drawFlag(x+1,y+.3,flagCol(townById(structTown[i])||{}))}
  else if(s===S_FACT){R('#a85a44',.35,.05,.22,.9);R('#a85a44',1.3,.05,.22,.9);R('#9c4b38',.1,.95,1.8,.9);for(let k=0;k<4;k++){T('#5f666e',.1+k*.45,.95,.1+k*.45,.6,.55+k*.45,.95);R('#ffd98a',.2+k*.45,1.2,.22,.3)}}
  else if(s===S_POWER){for(const a of[.15,1.05])T('#dcddda',a,1.2,a+.15,.5,a+.05,.1,a+.75,.1,a+.65,.5,a+.8,1.2);R('#8b9299',.15,1.1,1.7,.75);for(let k=0;k<5;k++)R('#ffe9a8',.25+k*.32,1.35,.2,.25)}
  else if(s===S_HOSP){R('#f3f4f2',.08,.2,.84,.72);R('#c9ced1',.05,.14,.9,.1);R('#e02f3a',.43,.32,.14,.42);R('#e02f3a',.29,.46,.42,.14)}
  else if(s===S_PAD){R('#8f9498',.05,.05,1.9,1.9);R('#777d82',.55,.55,1.25,1.25);R('#c0473a',.15,.1,.3,1.3);const o=moon.shots.find(o=>o.i===i&&o.st==='prep'&&o.q>moon.READY);if(o){R('#f4f3ee',1.05,.35,.3,1);T(o.col,1.05,.35,1.2,.02,1.35,.35);T(o.col,.9,1.4,1.05,1,1.05,1.35);T(o.col,1.5,1.4,1.35,1,1.35,1.35)}}
  else if(s===S_AIR){R('#5b6066',.05,1.15,1.9,.7);for(let k=0;k<6;k++)R('#f4f4ee',.15+k*.3,1.47,.17,.06);R('#aab2b8',.15,.45,.85,.6);T('#7f8a94',.1,.5,.57,.15,1.05,.5);R('#e4e2da',1.4,.3,.24,.8);R('#7fa6c9',1.32,.15,.4,.25)}
  else{R('#b7b0a3',.05,.2,.9,.7);R('#a8553f',.08,.3,.3,.5);R('#4f7a68',.05,.08,.9,.26)}
}
function drawRails(x0,x1,y0,y1){
  for(const r of ages.lines){let px=null,py;const pts=[];for(let k=0;k<r.n;k++){const j=r.p[k];let X=j%W+.5;const Y=((j/W)|0)+.5;X=px===null?cam.x+wd(X-cam.x):px+wd(X-px);pts.push(X,Y);px=X;py=Y}
    if(pts.length<4)continue;for(const[c,w,d]of[['#8d857a',.42,[]],['#6b4a30',.32,[.08,.17]],['#c3c9ce',.06,[]]]){ctx.strokeStyle=c;ctx.lineWidth=w;ctx.setLineDash(d);ctx.beginPath();for(let k=0;k<pts.length;k+=2)ctx.lineTo(pts[k],pts[k+1]);ctx.stroke()}ctx.setLineDash([]);
    if(ages.running(r))for(let q=0;q<4;q++){const u=Math.max(0,Math.min(r.n-1,r.x-r.d*q*.8)),a=Math.min(r.n-1,u|0),b=Math.min(r.n-1,a+1),f=u-a,X=pts[a*2]+(pts[b*2]-pts[a*2])*f,Y=pts[a*2+1]+(pts[b*2+1]-pts[a*2+1])*f;ctx.fillStyle=q?'#f1efe8':'#c23b2e';ctx.fillRect(X-.3,Y-.32,.6,.44);ctx.fillStyle='#2b2f35';ctx.fillRect(X-.3,Y+.1,.6,.08)}}
}
function drawHouse(x,y,lvl){
  if(lvl>4){const h=lvl>5?1.5:.55,wl=lvl>5?'#cfd4d8':'#a8553f';ctx.fillStyle='rgba(0,0,0,.2)';ctx.fillRect(x+.1,y+.88,.84,.08);ctx.fillStyle=wl;ctx.fillRect(x+.14,y+.9-h-.25,.72,h+.25);ctx.fillStyle=lvl>5?'#7d838b':'#6f3a2c';ctx.fillRect(x+.1,y+.6-h,.8,.12);ctx.fillStyle='#ffe2a0';for(let v=y+.8-h;v<y+.7;v+=.26)for(const u of[.22,.44,.66])ctx.fillRect(x+u,v,.13,.13);return}
  if(lvl>2){const wl=lvl>3?'#d8cdb8':'#c9a77e',ro=lvl>3?'#6f4a63':'#a8483a',top=lvl>3?-.35:-.1;ctx.fillStyle='rgba(0,0,0,.2)';ctx.fillRect(x+.1,y+.88,.84,.08);ctx.fillStyle=wl;ctx.fillRect(x+.12,y+top+.4,.76,.5-top);
    ctx.fillStyle=ro;ctx.beginPath();ctx.moveTo(x+.02,y+top+.44);ctx.lineTo(x+.5,y+top);ctx.lineTo(x+.98,y+top+.44);ctx.fill();ctx.fillStyle='#4a3020';ctx.fillRect(x+.42,y+.66,.16,.24);ctx.fillStyle='#7fa6c9';for(let v=top+.5;v<.6;v+=.24){ctx.fillRect(x+.2,y+v,.14,.12);ctx.fillRect(x+.66,y+v,.14,.12)}return}
  const wall=lvl===2?'#c2bbb0':lvl===1?'#a8703f':'#b9874f',roof=lvl===2?'#c9503d':lvl===1?'#7f4128':'#e2bf5a';
  ctx.fillStyle='rgba(0,0,0,.2)';ctx.fillRect(x+.16,y+.86,.74,.08);
  ctx.fillStyle=wall;ctx.fillRect(x+.18,y+.45,.64,.44);
  ctx.fillStyle='#4a3020';ctx.fillRect(x+.42,y+.62,.17,.27);
  ctx.fillStyle=roof;ctx.beginPath();ctx.moveTo(x+.06,y+.5);ctx.lineTo(x+.5,y+.08);ctx.lineTo(x+.94,y+.5);ctx.closePath();ctx.fill();
  ctx.strokeStyle='rgba(0,0,0,.25)';ctx.lineWidth=.04;ctx.stroke();
  if(lvl===2){ctx.fillStyle='#9c958a';for(let k=0;k<3;k++)ctx.fillRect(x+.2+k*.2,y+.52,.12,.05)}
}
function drawFlag(x,y,col){ctx.strokeStyle='#5a4030';ctx.lineWidth=.06;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x,y-.9);ctx.stroke();const w=Math.sin(RT*4)*.05;ctx.fillStyle=col;ctx.beginPath();ctx.moveTo(x,y-.9);ctx.lineTo(x+.45,y-.8+w);ctx.lineTo(x,y-.62);ctx.fill()}
function drawCenter(x,y,t){
  if(!t)return;
  // stockpiles
  if(t.food>0){ctx.fillStyle='#a8703f';ctx.fillRect(x-.25,y+.55,.32,.28);ctx.fillStyle='#e8344a';ctx.beginPath();ctx.arc(x-.14,y+.55,.07,0,7);ctx.arc(x-.02,y+.53,.06,0,7);ctx.fill()}
  if(t.wood>0){ctx.fillStyle='#7a4a26';for(let k=0;k<Math.min(3,Math.ceil(t.wood/15));k++){ctx.fillRect(x+.95,y+.78-k*.1,.38,.09)}}
  if(t.water>0){ctx.fillStyle='#c46a3a';ctx.beginPath();ctx.arc(x-.15,y+.2,.11,0,7);ctx.fill();ctx.fillStyle='#3fa9f5';ctx.fillRect(x-.2,y+.1,.1,.04)}
  if(t.stone>0){ctx.fillStyle='#9a958c';ctx.beginPath();ctx.arc(x+1.1,y+.25,.12,0,7);ctx.arc(x+1.25,y+.32,.09,0,7);ctx.fill()}
  // campfire
  const cx=x+.5,cy=y+.65;ctx.fillStyle='#8c8178';for(let k=0;k<7;k++){const a=k/7*Math.PI*2;ctx.beginPath();ctx.arc(cx+Math.cos(a)*.24,cy+Math.sin(a)*.12,.06,0,7);ctx.fill()}
  ctx.strokeStyle='#5a3a22';ctx.lineWidth=.08;ctx.beginPath();ctx.moveTo(cx-.15,cy+.05);ctx.lineTo(cx+.15,cy-.05);ctx.moveTo(cx-.15,cy-.05);ctx.lineTo(cx+.15,cy+.05);ctx.stroke();
  if(t.fire)flame(cx,cy,.45,t.c);
  drawFlag(x+.92,y+.85,flagCol(t));
}
function drawGranary(x,y){ctx.fillStyle='rgba(0,0,0,.2)';ctx.fillRect(x+.2,y+.86,.62,.08);ctx.fillStyle='#c99a55';ctx.fillRect(x+.24,y+.4,.52,.48);ctx.strokeStyle='#8a5f2c';ctx.lineWidth=.04;for(let k=1;k<4;k++){ctx.beginPath();ctx.moveTo(x+.24,y+.4+k*.12);ctx.lineTo(x+.76,y+.4+k*.12);ctx.stroke()}
  ctx.fillStyle='#d9b24a';ctx.beginPath();ctx.ellipse(x+.5,y+.4,.3,.24,0,Math.PI,0);ctx.fill();ctx.fillStyle='#4a3020';ctx.fillRect(x+.44,y+.66,.12,.22)}
function drawDock(x,y,i){const w=waterAdj4(i);ctx.fillStyle='#8a5a32';
  if(w>=0){const dx=wd(w%W-x),dy=((w/W)|0)-y,wx=x+dx,wy=y+dy;ctx.fillRect(Math.min(x,wx)+(dx?0:.35),Math.min(y,wy)+(dy?0:.35),dx?1.6:.3,dy?1.6:.3);
    const bob=Math.sin(RT*2+i)*.04,bx=wx+.5+dy*.45,by=wy+.55+dx*.4+bob;ctx.fillStyle='#6b4226';ctx.beginPath();ctx.moveTo(bx-.32,by-.06);ctx.lineTo(bx+.32,by-.06);ctx.lineTo(bx+.2,by+.1);ctx.lineTo(bx-.2,by+.1);ctx.closePath();ctx.fill();
    ctx.strokeStyle='#5a3a22';ctx.lineWidth=.03;ctx.beginPath();ctx.moveTo(bx,by-.06);ctx.lineTo(bx,by-.5);ctx.stroke();ctx.fillStyle='#f2efe6';ctx.beginPath();ctx.moveTo(bx+.02,by-.48);ctx.lineTo(bx+.26,by-.12);ctx.lineTo(bx+.02,by-.12);ctx.fill()}
  ctx.fillStyle='#a8723f';ctx.fillRect(x+.3,y+.3,.4,.4)}
function drawPost(x,y,i){const id=structTown[i],xx=i%W,yy=(i/W)|0;ctx.strokeStyle='#7a5230';ctx.lineWidth=.07;
  for(const d of [0,2,4,6]){const X=xx+DX[d],Y=yy+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(struct[j]===S_WALL&&structTown[j]===id){ctx.beginPath();ctx.moveTo(x+.5,y+.55);ctx.lineTo(x+.5+DX[d],y+.55+DY[d]);ctx.stroke();ctx.beginPath();ctx.moveTo(x+.5,y+.35);ctx.lineTo(x+.5+DX[d],y+.35+DY[d]);ctx.stroke()}}
  ctx.fillStyle='#8a5a32';ctx.fillRect(x+.42,y+.12,.16,.72);ctx.fillStyle='#6b4226';ctx.beginPath();ctx.moveTo(x+.42,y+.12);ctx.lineTo(x+.5,y);ctx.lineTo(x+.58,y+.12);ctx.fill()}
function drawTemple(x,y){ctx.fillStyle='rgba(0,0,0,.22)';ctx.fillRect(x+.04,y+.9,.92,.08);ctx.fillStyle='#d9d3c6';ctx.fillRect(x+.1,y+.82,.8,.1);ctx.fillRect(x+.16,y+.42,.68,.42);
  ctx.fillStyle='#b8b0a2';for(let k=0;k<4;k++)ctx.fillRect(x+.2+k*.17,y+.44,.07,.38);ctx.fillStyle='#4a3020';ctx.fillRect(x+.43,y+.6,.14,.24);
  ctx.fillStyle='#e2bf5a';ctx.beginPath();ctx.moveTo(x+.08,y+.44);ctx.lineTo(x+.5,y+.12);ctx.lineTo(x+.92,y+.44);ctx.closePath();ctx.fill();
  ctx.fillStyle='#ffe27a';ctx.beginPath();ctx.arc(x+.5,y+.02,.07+.015*Math.sin(RT*3),0,7);ctx.fill()}
function drawWell(x,y,ok){ctx.fillStyle='#9a958c';ctx.beginPath();ctx.arc(x+.5,y+.6,.3,0,7);ctx.fill();ctx.fillStyle=ok?'#2f7fd0':'#6b5640';ctx.beginPath();ctx.arc(x+.5,y+.6,.19,0,7);ctx.fill();
  ctx.strokeStyle='#6a4a2a';ctx.lineWidth=.06;ctx.beginPath();ctx.moveTo(x+.2,y+.6);ctx.lineTo(x+.2,y+.15);ctx.lineTo(x+.8,y+.15);ctx.lineTo(x+.8,y+.6);ctx.stroke();
  if(!ok){ctx.strokeStyle='#3a2a1a';ctx.lineWidth=.04;ctx.beginPath();ctx.moveTo(x+.4,y+.52);ctx.lineTo(x+.5,y+.62);ctx.lineTo(x+.6,y+.55);ctx.stroke()}}
function flame(x,y,s,seed){const f=Math.sin(RT*14+seed)*.08,f2=Math.sin(RT*11+seed*2)*.06;
  ctx.fillStyle='#ff7a1e';ctx.beginPath();ctx.moveTo(x-s*.35,y);ctx.quadraticCurveTo(x-s*.3,y-s*.6,x+f,y-s*(1+f2));ctx.quadraticCurveTo(x+s*.3,y-s*.6,x+s*.35,y);ctx.fill();
  ctx.fillStyle='#ffd34a';ctx.beginPath();ctx.moveTo(x-s*.18,y);ctx.quadraticCurveTo(x-s*.15,y-s*.35,x+f*.6,y-s*(.6+f2));ctx.quadraticCurveTo(x+s*.15,y-s*.35,x+s*.18,y);ctx.fill()}
function drawPerson(p,z){
  const x=p.x+p.ox,y=p.y+p.oy+.3-p.up*.55,kid=p.age<5,s=(kid?.7:1)*1.2;
  if(p.act==='sleep'&&p.inHouse)return;
  if(p.hero){ctx.fillStyle='rgba(255,214,90,.35)';ctx.beginPath();ctx.arc(x,y-.35,.5,0,7);ctx.fill();if(z>=7){ctx.strokeStyle='#ffe07a';ctx.lineWidth=.06;ctx.beginPath();ctx.ellipse(x,y-.98*s,.15,.06,0,0,7);ctx.stroke()}}
  if(sel===p){ctx.strokeStyle='#ffd166';ctx.lineWidth=.07;ctx.beginPath();ctx.ellipse(x,y,.36,.16,0,0,7);ctx.stroke()}
  if(p.sick>0){ctx.fillStyle=`rgba(143,209,79,${.55+.35*Math.sin(RT*4+p.id)})`;ctx.beginPath();ctx.arc(x+.18,y-1.05*s,.07,0,7);ctx.arc(x-.1,y-1.15*s,.05,0,7);ctx.fill()}
  if(z<7){ctx.fillStyle=p.shirt;ctx.beginPath();ctx.arc(x,y-.3,.36*s,0,7);ctx.fill();ctx.fillStyle=p.skin;ctx.beginPath();ctx.arc(x,y-.62*s,.17*s,0,7);ctx.fill();return}
  ctx.save();ctx.translate(x,y);ctx.scale(s*p.face,s);
  ctx.fillStyle='rgba(0,0,0,.2)';ctx.beginPath();ctx.ellipse(0,0,.18,.06,0,0,7);ctx.fill();
  if(p.act==='sleep'){
    ctx.fillStyle=p.shirt;rr(ctx,-.28,-.14,.42,.14,.06);ctx.fill();ctx.fillStyle=p.skin;ctx.beginPath();ctx.arc(.2,-.08,.09,0,7);ctx.fill();ctx.fillStyle=p.hair;ctx.beginPath();ctx.arc(.24,-.08,.08,-1.5,1.5);ctx.fill();
    ctx.restore();if(z>=9){ctx.fillStyle='rgba(255,255,255,.85)';ctx.font=`600 ${Math.round(.32)}px sans-serif`;const k=(RT*.8+p.id%3*.3)%1;ctx.globalAlpha=1-k;ctx.save();ctx.translate(x+.15,y-.4-k*.4);ctx.scale(.025,.025);ctx.font='600 14px Fredoka, sans-serif';ctx.fillText('z',0,0);ctx.restore();ctx.globalAlpha=1}return}
  let hop=0;if(p.act==='play')hop=-Math.abs(Math.sin(RT*7+p.id))*.12;
  ctx.translate(0,hop);
  const moving=p.path&&p.pi<p.path.length||p.nx>=0,ph=moving?Math.sin(p.walk*16):0;
  ctx.strokeStyle='#3b3d4a';ctx.lineWidth=.075;ctx.lineCap='round';
  ctx.beginPath();ctx.moveTo(-.05,-.2);ctx.lineTo(-.05+ph*.08,-.01);ctx.moveTo(.05,-.2);ctx.lineTo(.05-ph*.08,-.01);ctx.stroke();
  ctx.fillStyle=p.shirt;rr(ctx,-.105,-.44,.21,.26,.07);ctx.fill();
  // arms + tools
  const act=p.act,sw=Math.sin(RT*9+p.id);
  ctx.strokeStyle=p.skin;ctx.lineWidth=.06;ctx.beginPath();
  if(act==='rain'||act==='warm'){ctx.moveTo(-.1,-.38);ctx.lineTo(-.18,act==='rain'?-.58:-.3);ctx.moveTo(.1,-.38);ctx.lineTo(.2,act==='rain'?-.58:-.3)}
  else if(act==='dig'||act==='chop'||act==='build'||act==='farm'){const a=-.6+sw*.9;ctx.moveTo(.08,-.38);ctx.lineTo(.08+Math.cos(a)*.16,-.38+Math.sin(a)*.16);ctx.stroke();
    ctx.save();ctx.translate(.08+Math.cos(a)*.16,-.38+Math.sin(a)*.16);ctx.rotate(a);ctx.strokeStyle='#7a5230';ctx.lineWidth=.04;ctx.beginPath();ctx.moveTo(0,0);ctx.lineTo(.2,0);ctx.stroke();
    ctx.strokeStyle=act==='chop'?'#c7ccd4':act==='build'?'#555':'#9aa0a8';ctx.lineWidth=.05;ctx.beginPath();if(act==='dig'){ctx.moveTo(.2,-.08);ctx.quadraticCurveTo(.24,0,.2,.08)}else if(act==='farm'){ctx.moveTo(.2,0);ctx.lineTo(.2,.08)}else{ctx.moveTo(.2,-.05);ctx.lineTo(.2,.05)}ctx.stroke();ctx.restore();
    ctx.strokeStyle=p.skin;ctx.lineWidth=.06;ctx.beginPath();ctx.moveTo(-.1,-.38);ctx.lineTo(-.14,-.24)}
  else if(act==='fish'){ctx.moveTo(.1,-.36);ctx.lineTo(.2,-.32);ctx.stroke();ctx.strokeStyle='#7a5230';ctx.lineWidth=.025;ctx.beginPath();ctx.moveTo(.2,-.32);ctx.lineTo(.5,-.65);ctx.stroke();ctx.strokeStyle='rgba(255,255,255,.7)';ctx.lineWidth=.015;ctx.beginPath();ctx.moveTo(.5,-.65);ctx.lineTo(.55,-.1+sw*.02);ctx.stroke();ctx.beginPath()}
  else{const as=moving?ph*.06:0;ctx.moveTo(-.1,-.38);ctx.lineTo(-.13-as,-.24);ctx.moveTo(.1,-.38);ctx.lineTo(.13+as,-.24)}
  ctx.stroke();
  ctx.fillStyle=p.skin;ctx.beginPath();ctx.arc(0,-.54,.1,0,7);ctx.fill();
  ctx.fillStyle=p.hair;ctx.beginPath();ctx.arc(0,-.56,.1,Math.PI*1.05,Math.PI*1.95);ctx.fill();ctx.fillRect(-.1,-.58,.05,.08);
  ctx.fillStyle='#222';ctx.fillRect(.035,-.55,.025,.03);
  if(act==='drink'||act==='fill'){ctx.fillStyle='#7cc8ff';ctx.beginPath();ctx.arc(.16,-.2+((RT*3)%1)*.15,.03,0,7);ctx.fill()}
  // carried item
  const c=p.carry;if(c){ctx.save();ctx.translate(0,-.74);const L=c.look;
    if(L==='jug'){ctx.fillStyle='#c46a3a';ctx.beginPath();ctx.arc(0,0,.09,0,7);ctx.fill();ctx.fillRect(-.03,-.13,.06,.06);ctx.fillStyle='#7cc8ff';ctx.fillRect(-.025,-.13,.05,.02)}
    else if(L==='log'){ctx.fillStyle='#7a4a26';ctx.fillRect(-.16,-.05,.32,.1);ctx.fillStyle='#c9925a';ctx.beginPath();ctx.arc(.16,0,.05,0,7);ctx.fill()}
    else if(L==='meat'){ctx.fillStyle='#b5523b';ctx.beginPath();ctx.ellipse(0,0,.11,.07,0,0,7);ctx.fill();ctx.fillStyle='#f3e3c8';ctx.fillRect(.08,-.02,.07,.04)}
    else if(L==='berry'){ctx.fillStyle='#e8344a';for(let k=0;k<4;k++){ctx.beginPath();ctx.arc(-.06+k*.04,(k%2)*.04,.035,0,7);ctx.fill()}}
    else if(L==='fish'){ctx.fillStyle='#a9c4d6';ctx.beginPath();ctx.ellipse(0,0,.11,.05,0,0,7);ctx.fill();ctx.beginPath();ctx.moveTo(-.1,0);ctx.lineTo(-.17,-.05);ctx.lineTo(-.17,.05);ctx.fill()}
    else if(L==='grain'){ctx.fillStyle='#e9c548';ctx.fillRect(-.06,-.1,.12,.2);ctx.fillStyle='#b88a2a';ctx.fillRect(-.07,.02,.14,.03)}
    else if(L==='stone'){ctx.fillStyle='#9a958c';ctx.beginPath();ctx.arc(0,0,.09,0,7);ctx.fill()}
    else if(L==='charge'){ctx.fillStyle='#c0392b';ctx.fillRect(-.07,-.07,.14,.14);ctx.fillStyle=Math.sin(RT*20)>0?'#ffe16a':'#ff8a2e';ctx.beginPath();ctx.arc(.08,-.1,.035,0,7);ctx.fill()}
    ctx.restore()}
  ctx.restore();
  // thought bubble
  if(z>=10){let ic=null;if(p.act==='thirsty'||p.thirst<28)ic='drop';else if(p.act==='hungry'||p.hunger<28)ic='food';else if(p.warmth<30)ic='cold';
    if(ic){const bx=x+.22,by=y-.95*s;ctx.fillStyle='rgba(255,255,255,.92)';ctx.beginPath();ctx.arc(bx,by,.15,0,7);ctx.fill();ctx.beginPath();ctx.arc(bx-.12,by+.14,.04,0,7);ctx.fill();
      if(ic==='drop')drawDrop(bx,by+.01,.09,'#2f8fe0');else if(ic==='food'){ctx.fillStyle='#b5523b';ctx.beginPath();ctx.ellipse(bx,by,.08,.05,.5,0,7);ctx.fill()}else{ctx.strokeStyle='#5bb7ff';ctx.lineWidth=.03;ctx.beginPath();for(let k=0;k<3;k++){const a=k*Math.PI/3;ctx.moveTo(bx-Math.cos(a)*.08,by-Math.sin(a)*.08);ctx.lineTo(bx+Math.cos(a)*.08,by+Math.sin(a)*.08)}ctx.stroke()}}}
}
function drawLoad(g,x,y){if(g==='food'){ctx.fillStyle='#e9c548';ctx.fillRect(x-.16,y-.15,.13,.17);ctx.fillRect(x,y-.17,.13,.19);ctx.fillStyle='#e8344a';ctx.beginPath();ctx.arc(x+.17,y-.03,.06,0,7);ctx.fill()}
  else if(g==='wood'){ctx.fillStyle='#7a4a26';for(let k=0;k<3;k++)ctx.fillRect(x-.2,y-.05-k*.08,.4,.07)}else if(g==='stone'){ctx.fillStyle='#a8a29a';for(const k of[-.12,.02,.13]){ctx.beginPath();ctx.arc(x+k,y-.05,.09,0,7);ctx.fill()}}
  else if(g==='water'){ctx.fillStyle='#c46a3a';for(const k of[-.13,.02,.16]){ctx.beginPath();ctx.arc(x+k,y-.06,.08,0,7);ctx.fill()}}}
function drawMarcher(p,z){const c=flagCol(p.town||0);if(p.trip.n%3===0){const x=p.x+p.ox-p.face*.2,y=p.y+p.oy+.3;drawFlag(x,y-.1,c)}}
// border flags, camps and the mark over a place where two countries are friends or at odds
function drawBorders(z,x0,y0,x1,y1){
  if(!S.lands||S.lands.length<2||S.showLands===false)return;
  if(z>=9)for(const p of borders.posts()){const x=p.i%W,y=(p.i/W)|0;if(x<x0||y<y0||x>=x1||y>=y1)continue;const L=S.lands.find(q=>q.id===p.l);if(L)drawFlag(x+.4,y+.95,L.col)}
  for(const r of borders.spots())if(r.g||r.st==='feud'){const x=r.spot%W+.5,y=((r.spot/W)|0)+.5;ctx.fillStyle='#6a4a34';ctx.fillRect(x-.3,y-.02,.6,.1);ctx.fillStyle=Math.sin(RT*9)>0?'#ffb03a':'#ff7a2e';ctx.beginPath();ctx.moveTo(x-.2,y);ctx.lineTo(x,y-.55-.08*Math.sin(RT*13));ctx.lineTo(x+.2,y);ctx.fill()}
}
function drawTieMark(px,py,st,k=1){ // two joined rings for allies, crossed spears for a quarrel
  ctx.save();ctx.translate(px,py);ctx.scale(k,k);ctx.fillStyle='rgba(22,48,43,.88)';ctx.beginPath();ctx.arc(0,0,14,0,7);ctx.fill();ctx.lineWidth=2.4;ctx.lineCap='round';
  if(st==='war'){ctx.fillStyle='#d8342a';ctx.beginPath();ctx.arc(0,0,13,0,7);ctx.fill()}
  if(st==='feud'||st==='war'){ctx.strokeStyle=st==='war'?'#fff':'#ff6b5b';ctx.beginPath();for(const s of[-1,1]){ctx.moveTo(-6*s,7);ctx.lineTo(6*s,-6);ctx.moveTo(6*s,-6);ctx.lineTo(1.5*s,-5.4);ctx.moveTo(6*s,-6);ctx.lineTo(5.6*s,-1.5)}ctx.stroke()}
  else{ctx.strokeStyle=st==='ally'?'#ffd166':'#cfe3dc';ctx.beginPath();ctx.arc(-3.4,0,5.2,0,7);ctx.stroke();ctx.beginPath();ctx.arc(3.4,0,5.2,0,7);ctx.stroke()}
  ctx.restore()}
function drawCart(p,z){
  const x=p.x+p.ox,y=p.y+p.oy+.3,f=p.face,T=p.trip,c=p.town?flagCol(p.town):'#fff';ctx.save();
  if(ter[p.ti]===WA){const b=Math.sin(RT*2+p.id)*.03;ctx.translate(x,y+b);ctx.scale(f,1);ctx.fillStyle='#6b4226';ctx.beginPath();ctx.moveTo(-.65,-.14);ctx.lineTo(.65,-.14);ctx.lineTo(.42,.14);ctx.lineTo(-.45,.14);ctx.closePath();ctx.fill();
    ctx.strokeStyle='#5a3a22';ctx.lineWidth=.05;ctx.beginPath();ctx.moveTo(-.18,-.14);ctx.lineTo(-.18,-1.15);ctx.stroke();ctx.fillStyle=c;ctx.beginPath();ctx.moveTo(-.14,-1.1);ctx.lineTo(.42,-.35);ctx.lineTo(-.14,-.35);ctx.fill();ctx.translate(-.4,-.16);if(T.amt)drawLoad(T.good,0,0)}
  else{ctx.translate(x-f*.75,y);ctx.scale(f,1);ctx.strokeStyle='#7a5230';ctx.lineWidth=.05;ctx.beginPath();ctx.moveTo(.3,-.2);ctx.lineTo(.68,-.26);ctx.stroke();ctx.fillStyle='#a8703f';ctx.fillRect(-.34,-.3,.68,.14);if(T.amt)drawLoad(T.good,0,-.3);
    ctx.fillStyle='#4a3020';for(const k of[-.2,.2]){ctx.beginPath();ctx.arc(k,-.1,.12,0,7);ctx.fill()}ctx.fillStyle='#c9925a';for(const k of[-.2,.2]){ctx.beginPath();ctx.arc(k,-.1,.05,0,7);ctx.fill()}drawFlag(-.32,-.25,c)}
  ctx.restore();
}
function drawShip(s){
  const f=Math.sin(s.yaw)<0?-1:1;ctx.save();ctx.translate(s.x,s.y+.3+Math.sin(RT*1.6)*.05);ctx.scale(f*1.5,1.5);
  ctx.fillStyle='rgba(255,255,255,.3)';ctx.beginPath();ctx.ellipse(0,.12,1.25,.17,0,0,7);ctx.fill();
  ctx.fillStyle='#6b4226';ctx.beginPath();ctx.moveTo(-1.05,-.42);ctx.lineTo(-.8,-.26);ctx.lineTo(.75,-.26);ctx.lineTo(1.2,-.45);ctx.lineTo(.75,.14);ctx.lineTo(-.8,.14);ctx.closePath();ctx.fill();ctx.fillStyle='#a8764a';ctx.fillRect(-.82,-.24,1.6,.07);
  for(let k=0;k<Math.min(6,s.ppl.length);k++){const p=s.ppl[k];ctx.fillStyle=p.shirt;ctx.fillRect(-.72+k*.25,-.42,.11,.17);ctx.fillStyle=p.skin;ctx.beginPath();ctx.arc(-.665+k*.25,-.47,.065,0,7);ctx.fill()}
  ctx.strokeStyle='#5a3a22';ctx.lineWidth=.07;ctx.beginPath();ctx.moveTo(-.4,-.25);ctx.lineTo(-.4,-1.7);ctx.moveTo(.38,-.25);ctx.lineTo(.38,-2);ctx.stroke();
  const sail=(x,y,w,h,c)=>{ctx.fillStyle=c;ctx.beginPath();ctx.moveTo(x-w/2,y);ctx.lineTo(x+w/2,y);ctx.quadraticCurveTo(x+w/2+.22,y+h/2,x+w/2,y+h);ctx.lineTo(x-w/2,y+h);ctx.quadraticCurveTo(x-w/2+.22,y+h/2,x-w/2,y);ctx.fill()};
  sail(-.4,-1.6,.6,.95,'#f3ead2');sail(.38,-1.9,.72,1.2,'#f3ead2');sail(.38,-1.55,.72,.35,s.col||'#e8483f');ctx.restore();
}
function drawAnimal(a,z){
  const x=a.x,y=a.y+.3-a.up*.55,deer=a.kind==='deer';
  if(z<7){ctx.fillStyle=deer?'#a8743f':'#6f7378';ctx.beginPath();ctx.ellipse(x,y-.15,.25,.14,0,0,7);ctx.fill();return}
  ctx.save();ctx.translate(x,y);ctx.scale(a.face,1);
  const ph=Math.sin(a.walk*22);
  ctx.fillStyle='rgba(0,0,0,.18)';ctx.beginPath();ctx.ellipse(0,0,.26,.06,0,0,7);ctx.fill();
  const body=deer?'#a8743f':'#71767d',dark=deer?'#7c522b':'#4f5359';
  ctx.strokeStyle=dark;ctx.lineWidth=.05;ctx.beginPath();for(const lx of[-.17,-.08,.09,.18]){const o=(lx<0?ph:-ph)*.05;ctx.moveTo(lx,-.2);ctx.lineTo(lx+o,0)}ctx.stroke();
  ctx.fillStyle=body;ctx.beginPath();ctx.ellipse(0,-.25,.25,.11,0,0,7);ctx.fill();
  if(deer){ctx.fillStyle='#f1e6d2';ctx.beginPath();ctx.ellipse(-.24,-.29,.04,.05,0,0,7);ctx.fill();
    ctx.fillStyle=body;ctx.beginPath();ctx.moveTo(.15,-.3);ctx.lineTo(.26,-.46);ctx.lineTo(.33,-.42);ctx.lineTo(.22,-.26);ctx.fill();ctx.beginPath();ctx.ellipse(.32,-.47,.08,.055,.3,0,7);ctx.fill();
    ctx.strokeStyle='#e3d3b0';ctx.lineWidth=.025;ctx.beginPath();ctx.moveTo(.3,-.52);ctx.lineTo(.26,-.64);ctx.lineTo(.21,-.68);ctx.moveTo(.26,-.64);ctx.lineTo(.31,-.69);ctx.stroke()}
  else{ctx.beginPath();ctx.ellipse(.27,-.33,.1,.08,0,0,7);ctx.fill();ctx.beginPath();ctx.moveTo(.33,-.32);ctx.lineTo(.42,-.28);ctx.lineTo(.33,-.26);ctx.fill();
    ctx.beginPath();ctx.moveTo(.21,-.39);ctx.lineTo(.24,-.48);ctx.lineTo(.28,-.4);ctx.fill();ctx.strokeStyle=body;ctx.lineWidth=.07;ctx.beginPath();ctx.moveTo(-.24,-.27);ctx.quadraticCurveTo(-.36,-.3,-.38,-.18);ctx.stroke();
    ctx.fillStyle='#ffe26a';ctx.fillRect(.29,-.35,.025,.025)}
  ctx.restore();
}

// ---------- icons ----------
const ICONS={
  moon:'<path d="M20 14.500A8.500 8.500 0 1 1 9.500 4a7 7 0 0 0 10.500 10.500z"/>',rocket:'<path d="M12 2.500c3 2.200 4.300 5.500 4.300 9L14.500 16h-5l-1.800-4.500c0-3.500 1.300-6.800 4.300-9z"/><circle cx="12" cy="9.500" r="1.600"/><path d="M7.800 12.500 5 15.500V19l4.500-3M16.200 12.500 19 15.500V19l-4.500-3M12 18.500V22"/>',
  play:'<path d="M8 5v14l11-7z" fill="currentColor" stroke="none"/>',
  pause:'<rect x="6" y="5" width="4" height="14" rx="1" fill="currentColor" stroke="none"/><rect x="14" y="5" width="4" height="14" rx="1" fill="currentColor" stroke="none"/>',
  minus:'<path d="M5 12h14"/>',plus:'<path d="M5 12h14M12 5v14"/>',
  planet:'<circle cx="12" cy="12" r="5.5"/><path d="M7.300 14.900C4.200 16.800 2 18.400 2.600 19.400c1 1.600 6-.800 11.200-4.200S22.600 6.700 21.400 5c-.7-1-3.200-.1-6.300 1.600"/>',
  world:'<circle cx="12" cy="12" r="9"/><path d="M3 12h18M12 3c3 3.5 3 14.5 0 18M12 3c-3 3.5-3 14.5 0 18"/>',
  town:'<path d="M3 11l9-7 9 7"/><path d="M5 10v10h14V10"/><path d="M10 20v-6h4v6"/>',
  close:'<path d="M6 6l12 12M18 6L6 18"/>',
  look:'<path d="M2 12s4-7 10-7 10 7 10 7-4 7-10 7S2 12 2 12z"/><circle cx="12" cy="12" r="3"/>',
  mountain:'<path d="M2 20l7-13 4 7 2-3 7 9z"/><path d="M7.5 10l1.5 1.5 1.5-1.5"/>',
  hill:'<path d="M2 19c3-7 8-9 11-9s7 3 9 9"/><path d="M2 19h20"/>',
  water:'<path d="M2 9c2.5-2 4.5-2 7 0s4.5 2 7 0 4.5-2 6 0M2 15c2.5-2 4.5-2 7 0s4.5 2 7 0 4.5-2 6 0"/>',
  forest:'<path d="M12 3l6 9h-4l4 6H6l4-6H6z"/><path d="M12 18v3"/>',
  grass:'<path d="M3 19h18M6 19v-4M9 19v-6M12 19v-3M15 19v-5M18 19v-3"/>',
  sand:'<circle cx="6" cy="16" r="1"/><circle cx="11" cy="13" r="1"/><circle cx="16" cy="17" r="1"/><circle cx="18" cy="11" r="1"/><circle cx="8" cy="9" r="1"/><path d="M3 20h18"/>',
  berry:'<circle cx="8" cy="15" r="3.5"/><circle cx="15.5" cy="15" r="3.5"/><circle cx="12" cy="9" r="3"/><path d="M12 6V3"/>',
  people:'<circle cx="9" cy="7" r="3"/><path d="M3 20c0-4 3-7 6-7s6 3 6 7"/><circle cx="17" cy="8" r="2.5"/><path d="M16 13c3 0 5 3 5 6"/>',
  deer:'<path d="M8 3v4l-3 1M8 7l3 2M16 3v4l3 1M16 7l-3 2"/><path d="M9 10h6l-1 7-2 3-2-3z"/>',
  wolf:'<path d="M5 3l3 6h8l3-6v9l-3 6-4 3-4-3-3-6z"/><circle cx="9.5" cy="12" r=".8" fill="currentColor"/><circle cx="14.5" cy="12" r=".8" fill="currentColor"/>',
  bolt:'<path d="M13 2L4 14h7l-2 8 9-12h-7z"/>',
  ...Object.fromEntries([[1,2],[2,4],[4,6.5],[8,9.5]].map(([b,r])=>['brush'+b,`<circle cx="12" cy="12" r="10.5" stroke-width="1.5" opacity=".55"/><circle cx="12" cy="12" r="${r}" fill="currentColor" stroke="none"/>`])),
  bulb:'<path d="M9 18h6M10 21h4"/><path d="M12 3a6 6 0 00-3.5 10.9c.6.5 1 1.3 1 2.1h5c0-.8.4-1.6 1-2.1A6 6 0 0012 3z"/>',
  pick:'<path d="M4 9c4-5 12-5 16 0"/><path d="M12 7L6 21"/>',
  age1:'<path d="M3 7h12a5 5 0 0 0 5 3v2h-6v3l3 4H7l3-4v-3a7 7 0 0 1-7-5z"/>',
  age2:'<circle cx="12" cy="12" r="3.2"/><path d="M12 3v3M12 18v3M3 12h3M18 12h3M5.6 5.6l2.2 2.2M16.2 16.2l2.2 2.2M5.6 18.4l2.2-2.2M16.2 7.8l2.2-2.2"/><circle cx="12" cy="12" r="6.6"/>',
  age3:'<path d="M13 2L5 13h6l-1 9 8-12h-6z"/>',
  train:'<path d="M3 16V8h6v3h8a3 3 0 0 1 3 3v2zM15 11V6h3M9 8H2M2 21h20"/><circle cx="7" cy="17.5" r="1.8"/><circle cx="16" cy="17.5" r="1.8"/>',
  plane:'<path d="M12 2c1.2 0 1.8 1.5 1.8 3.5V10l8 4.5V17l-8-2.3V19l2.4 1.8V22L12 21l-4.2 1v-1.2L10.200 19v-4.300L2.200 17v-2.500l8-4.500V5.500C10.200 3.500 10.800 2 12 2z"/>',
  bridge:'<path d="M2 10h20M2 10v8M22 10v8M2 18c3-4 6-5 10-5s7 1 10 5M7 10v4M12 10v3M17 10v4"/>',
  well:'<path d="M5 12h14v8H5zM5 12l7-7 7 7M12 5v5"/>',dry:'<path d="M5 12h14v8H5zM5 12l7-7 7 7M9 15l3 3 3-3"/>',
  ship:'<path d="M3 16h18l-3 5H6zM12 16V3M12 4l6 8h-6M10 7l-5 5h5"/>',flag:'<path d="M5 21V3M5 4h12l-3 4 3 4H5"/>',farm:'<path d="M12 21V9M12 13c-3 0-5-2-5-5 3 0 5 2 5 5zM12 11c3 0 5-2 5-5-3 0-5 2-5 5zM4 21h16"/>',
  road:'<path d="M8 3L4 21M16 3l4 18M12 4v3M12 11v3M12 18v3"/>',boom:'<path d="M12 2l2 6 6-3-3 6 6 2-6 2 3 6-6-3-2 6-2-6-6 3 3-6-6-2 6-2-3-6 6 3z"/>',
  drop:'<path d="M12 3c4 5 6 8 6 11a6 6 0 01-12 0c0-3 2-6 6-11z"/>',
  undo:'<path d="M9 14L4 9l5-5"/><path d="M4 9h10a6 6 0 010 12h-3"/>',
  rain:'<path d="M7 15a4 4 0 010-8 5 5 0 019.6-1A4 4 0 0117 15z"/><path d="M8 18l-1 3M12 18l-1 3M16 18l-1 3"/>',
  bless:'<path d="M12 3l1.8 5.4L19 10l-5.2 1.6L12 17l-1.8-5.4L5 10l5.2-1.6z"/><path d="M19 17l.7 2 2 .7-2 .7-.7 2-.7-2-2-.7 2-.7z"/>',
  nuke:'<circle cx="12" cy="12" r="1.8" fill="currentColor"/><path d="M10.2 8.9L7.3 3.8a9.4 9.4 0 0 1 9.4 0l-2.9 5.1a3.6 3.6 0 0 0-3.6 0zM8.4 12H2.6a9.4 9.4 0 0 0 4.7 8.2l2.9-5.1A3.6 3.6 0 0 1 8.4 12zM15.6 12h5.8a9.4 9.4 0 0 1-4.7 8.2l-2.9-5.1a3.6 3.6 0 0 0 1.8-3.1z" fill="currentColor" stroke="none"/>',
  plague:'<circle cx="12" cy="12" r="5"/><path d="M12 3v4M12 17v4M3 12h4M17 12h4M5.6 5.6l2.9 2.9M15.5 15.5l2.9 2.9M5.6 18.4l2.9-2.9M15.5 8.5l2.9-2.9"/>',
  flood:'<path d="M2 9c2.5 0 2.5-2 5-2s2.5 2 5 2 2.5-2 5-2 2.5 2 5 2M2 14c2.5 0 2.5-2 5-2s2.5 2 5 2 2.5-2 5-2 2.5 2 5 2M2 19c2.5 0 2.5-2 5-2s2.5 2 5 2 2.5-2 5-2 2.5 2 5 2"/>',
  meteor:'<circle cx="8" cy="16" r="5"/><path d="M12 12l9-9M8 9l6-6M15 16l6-6"/>',
  twister:'<path d="M3 4h18M5 8h14M8 12h9M10 16h5M12 20h2"/>',
  volcano:'<path d="M2 21l6-10h8l6 10zM9 11l2 3 2-2 2 2 1-3M12 8V3M8 7L6 4M16 7l2-3"/>',
  dragon:'<path d="M3 13c3-7 7-8 9-3 2-5 6-4 9 3-3-2-5-2-6 0-1 3-2 5-3 7-1-2-2-4-3-7-1-2-3-2-6 0z"/>',
  ufo:'<path d="M7 11a5 5 0 0 1 10 0"/><ellipse cx="12" cy="13" rx="10" ry="3.4"/><path d="M8 18l-2 4M12 18v4M16 18l2 4"/>',
  bloom:'<circle cx="12" cy="9" r="2.2"/><path d="M12 6.8a2.6 2.6 0 1 1 2 1.2 2.6 2.6 0 1 1-1.2 3.4M12 6.8a2.6 2.6 0 1 0-2 1.2 2.6 2.6 0 1 0 1.2 3.4M12 12v10M12 19c3 0 5-1 6-4M12 19c-3 0-5-1-6-4"/>',
  gift:'<path d="M4 11h16v10H4zM3 7h18v4H3zM12 7v14"/><path d="M12 7c-2-5-7-5-7-2 0 2 4 2 7 2zM12 7c2-5 7-5 7-2 0 2-4 2-7 2z"/>',
  gold:'<ellipse cx="12" cy="7" rx="7" ry="3"/><path d="M5 7v5c0 1.7 3.1 3 7 3s7-1.3 7-3V7M5 12v5c0 1.7 3.1 3 7 3s7-1.3 7-3v-5"/>',
  sage:'<circle cx="10" cy="6" r="3"/><path d="M10 9c-3 0-4 4-5 12h10c-1-8-2-12-5-12zM19 4v17M17 4a2 2 0 1 1 4 0"/>',
  fete:'<path d="M3 5c5 4 13 4 18 0M7 8v3M12 9v3M17 8v3"/><path d="M5.5 11h3v5h-3zM10.5 12h3v5h-3zM15.5 11h3v5h-3zM7 16v2M12 17v2M17 16v2"/>',
  hero:'<path d="M12 2l2.6 6 6.4.5-4.9 4.2 1.6 6.3L12 15.6 6.3 19l1.6-6.3L3 8.5 9.4 8z"/>',
  spear:'<path d="M4 20L17 7M20 4l-5 1 4 4z"/>',
  quake:'<path d="M2 12h4l2-5 3 10 3-12 3 9 2-2h3"/>',
  cart:'<path d="M2 5h3l2 10h11l3-7H6.5"/><circle cx="9" cy="19" r="2"/><circle cx="17" cy="19" r="2"/>',crown:'<path d="M4 18h16M4 18L3 7l5 4 4-7 4 7 5-4-1 11z"/>',map:'<path d="M3 6l6-2 6 2 6-2v14l-6 2-6-2-6 2zM9 4v14M15 6v14"/>',
};
const ic=(n,s)=>`<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"${s?` style="width:${s}px;height:${s}px"`:''}>${ICONS[n]||''}</svg>`;
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

// ---------- toasts ----------
const recent=new Map();
let hush=false;
function notify(msg,icon,tile){
  if(hush)return;  const now=performance.now();if(recent.get(msg)>now-8000)return;recent.set(msg,now);
  const box=$('toasts');if(!box)return;
  const el=document.createElement('div');el.className='toast';el.innerHTML=ic(icon||'bulb')+'<span></span>';el.querySelector('span').textContent=msg;
  if(typeof tile==='function')el.onclick=()=>{el.remove();tile()};else if(tile>=0)el.onclick=()=>{home();cam.x=tile%W+.5;cam.y=((tile/W)|0)+.5;cam.z=Math.max(cam.z,16);follow=false};
  box.prepend(el);while(box.children.length>3)box.lastChild.remove();
  setTimeout(()=>el.remove(),6000);
}

// ---------- tools ----------
// tool bar: Look, three groups that open a row of tools above the bar, brush size and undo
const CATS={
  land:{name:'Land',icon:'mountain',tools:[['mountain','Mountain'],['hill','Hills'],['water','Water'],['forest','Forest'],['grass','Plains'],['sand','Sand'],['berry','Berries']]},
  life:{name:'Life',icon:'people',tools:[['people','People'],['deer','Deer'],['wolf','Wolves']]},
  gifts:{name:'Gifts',icon:'gift',tools:[['rain','Rain'],['bless','Bless'],['bloom','Spring'],['gold','Gold'],['sage','Sage'],['fete','Festival'],['hero','Hero']]},
  powers:{name:'Powers',icon:'bolt',tools:[['bolt','Lightning'],['plague','Plague'],['flood','Flood'],['quake','Quake'],['meteor','Meteor'],['twister','Twister'],['volcano','Volcano'],['dragon','Dragon'],['ufo','Aliens'],['nuke','Nuke']]},
};
let tool='look',openCat=null;S.brush=2;
const catOf=t=>{for(const k in CATS)if(CATS[k].tools.some(x=>x[0]===t))return k;return null};
const toolName=t=>{for(const k in CATS){const x=CATS[k].tools.find(x=>x[0]===t);if(x)return x[1]}return 'Look'};
function buildTools(){
  const cur=catOf(tool);
  const btn=(attr,icon,label,cls)=>`<button ${attr} class="${cls||''}" aria-label="${esc(label)}">${ic(icon)}<span>${esc(label)}</span></button>`;
  let h=btn('data-k="look"','look','Look',tool==='look'?'on':'');
  for(const k in CATS){const c=CATS[k],mine=cur===k;h+=btn(`data-cat="${k}"`,mine?tool:c.icon,mine?toolName(tool):c.name,(mine?'on ':'')+(openCat===k?'open':''))}
  h+=btn('data-k="size"','brush'+S.brush,'Size '+S.brush,'');
  h+=btn('data-k="undo"','undo','Undo',UNDO.length?'':'off');
  $('tools').innerHTML=h;
  const tr=$('tray');
  if(openCat){tr.classList.add('open');tr.classList.toggle('two',CATS[openCat].tools.length>7);tr.innerHTML=CATS[openCat].tools.map(t=>btn(`data-tool="${t[0]}"`,t[0],t[1],tool===t[0]?'on':'')).join('')}
  else{tr.classList.remove('open');tr.innerHTML=''}
  for(const b of $('tools').querySelectorAll('button'))b.onclick=()=>{
    const k=b.dataset.k,c=b.dataset.cat;sizeT=k==='size'?2.2:0;
    if(k==='look'){tool='look';openCat=null}
    else if(k==='size'){S.brush=S.brush===1?2:S.brush===2?4:S.brush===4?8:1}
    else if(k==='undo'){undo();return}
    else if(c){openCat=openCat===c?null:c}
    buildTools()};
  for(const b of tr.querySelectorAll('button'))b.onclick=()=>{tool=b.dataset.tool;buildTools()};
}
const TMAP={mountain:MO,hill:HI,water:WA,forest:FO,grass:G,sand:SA};
const paints=t=>TMAP[t]!==undefined||t==='berry';
// how far from the finger the Size button reaches, in squares
const reach=()=>tool==='flood'?S.brush*2+3:S.brush===1?.75:S.brush;
// ---------- brush size preview: tapping Size shows the brush on the map for a moment ----------
let sizeT=0; // seconds of it left
function drawReach(x,y,r,fill){ // a circle lying on the land; gives back its top and sides on the screen
  let top=1e9,left=1e9,right=-1e9;ctx.beginPath();
  for(let k=0;k<64;k++){const q=k/64*2*Math.PI,X=x+Math.cos(q)*r,Y=y+Math.sin(q)*r,m=in3()?V.project(X,V.heightAt([wx(X),clamp(Y,0,H),0,true])+.1,Y):toScreen(X,Y);if(!m)continue;ctx.lineTo(m[0],m[1]);top=Math.min(top,m[1]);left=Math.min(left,m[0]);right=Math.max(right,m[0])}
  ctx.closePath();if(fill){ctx.fillStyle='rgba(255,242,178,.28)';ctx.fill()}
  ctx.lineJoin='round';ctx.lineWidth=5;ctx.strokeStyle='rgba(12,26,22,.55)';ctx.stroke();ctx.lineWidth=2.5;ctx.strokeStyle='#fff2b2';ctx.stroke();
  return{top,left,right};
}
function drawSize(rdt){
  ctx.setTransform(dpr,0,0,dpr,0,0);
  if(!in3()&&brushAt)drawReach(brushAt[0],brushAt[1],brushAt[2],false);
  if(!(sizeT>0))return;sizeT-=rdt;if(sizeT<=0)return;
  // the middle of the map that shows above any open card
  let low=CH;for(const e of[$('info'),$('sheet')])if(e.offsetHeight)low=Math.min(low,e.offsetTop);
  let w=groundAt(CW/2,low/2);if(!onMap(w))w=[cam.x,cam.y];
  ctx.save();ctx.globalAlpha=calm?1:Math.min(1,sizeT/.35);
  const b=drawReach(Math.floor(wx(w[0]))+.5,Math.floor(clamp(w[1],0,H-1))+.5,reach(),true);
  const T=['Size '+S.brush];if(b.left<0&&b.right>CW)T.push('Wider than the screen, zoom out to see it');if(!paints(tool)&&tool!=='flood')T.push('Pick Land to paint this big');
  ctx.textAlign='center';ctx.textBaseline='middle';const F=k=>ctx.font=(k?'400 14px':'600 17px')+' Fredoka, system-ui, sans-serif';
  let tw=0;T.forEach((t,k)=>{F(k);tw=Math.max(tw,ctx.measureText(t).width)});
  const h=12+T.length*20,y=clamp(b.top-h-10,8,Math.max(8,low-h-8));ctx.fillStyle='rgba(22,48,43,.92)';rr(ctx,CW/2-tw/2-14,y,tw+28,h,12);ctx.fill();
  ctx.fillStyle='#f3f1e6';T.forEach((t,k)=>{F(k);ctx.fillText(t,CW/2,y+17+k*20)});ctx.restore();
}
let painted=false;
// ---------- undo (painting only) ----------
const UNDO=[];let stroke=null;
const UF=()=>[ter,bush,berry,berrySt,road,trailSt,wear,struct,structTown,crop,cropSt,fire,plan,planTown,prog,woodA,fish,houseLvl,stump,tired,junk];
function strokeStart(){stroke=new Map()}
function remember(i){if(!stroke||stroke.has(i))return;stroke.set(i,UF().map(a=>a[i]))}
function strokeEnd(){if(stroke&&stroke.size){UNDO.push(stroke);if(UNDO.length>15)UNDO.shift();buildTools()}stroke=null}
function undo(){
  const st=UNDO.pop();if(!st){buildTools();return}
  const A=UF();
  for(const[i,v]of st){for(let k=0;k<A.length;k++)A[k][i]=v[k];
    if(plan[i]&&!towns.some(t=>t.id===planTown[i])){plan[i]=0;planTown[i]=-1;prog[i]=0}
    if(struct[i]&&struct[i]!==S_CENTER&&structTown[i]>=0&&!towns.some(t=>t.id===structTown[i]))structTown[i]=ruins.list.some(r=>r.id===structTown[i])?-1-structTown[i]:-1;
    setFire(i,fire[i]);markTile(i);redrawAround(i)}
  siDirty=plDirty=true;for(const t of towns)countPlans(t);
  painted=true;afterPaint();terrainChanged();buildTools();
}
function applyTile(i){
  if(struct[i]===S_CENTER)return;
  if(tool==='berry'){if(pass(i)&&ter[i]!==FA&&ter[i]!==TU&&ter[i]!==BR&&!struct[i]&&!bush[i]){remember(i);bush[i]=1;berry[i]=Math.max(berry[i],2);berrySt[i]=1;markTile(i)}return}
  const to=TMAP[tool];if(to===undefined)return;
  if(ter[i]===to&&!(to===G&&(road[i]||bush[i]||trailSt[i])))return;
  remember(i);ter[i]=to;if(floodT[i]>0){floodT[i]=0;floodOrig[i]=0}
  if(to===FO)woodA[i]=1;
  if(to===WA)fish[i]=3;
  if(to===MO||to===WA||to===G){bush[i]=0;road[i]=0;trailSt[i]=0;wear[i]=0}
  if((to===MO||to===WA)&&struct[i]){struct[i]=0;structTown[i]=-1}
  crop[i]=0;cropSt[i]=0;setFire(i,0);siDirty=true;
  if(plan[i]){const t=townById(planTown[i]);if(t)t.pc[plan[i]]=Math.max(0,(t.pc[plan[i]]||1)-1);plan[i]=0;planTown[i]=-1;prog[i]=0}
  markTile(i);redrawAround(i);terrainChanged(i);painted=true;
}
function paintAt(px,py){
  const r=S.brush,cx=Math.floor(wx(px)),cy=Math.floor(py),R=r-.5;
  for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){if(dx*dx+dy*dy>R*R+.3)continue;const X=cx+dx,Y=cy+dy;if(inb(X,Y))applyTile(idx(X,Y))}
}
function afterPaint(){
  if(!painted)return;painted=false;
  if(fieldsDirty)dirtyTimer=Math.min(dirtyTimer,.15);
  for(const p of people){if(p.trip)p.path=null;if(!pass(p.ti)&&!(p.trip&&ter[p.ti]===WA&&has(p.town,'boats'))){const j=nearestPassable(p.ti);if(j>=0){p.ti=j;p.x=j%W+.5;p.y=((j/W)|0)+.5;endTask(p)}}}
  WAYS.clear();
  for(const a of animals.slice())if(!pass(a.ti)){const j=nearestPassable(a.ti);if(j>=0){a.ti=j;a.x=j%W+.5;a.y=((j/W)|0)+.5;a.tx=-1}else killAnimal(a)}
  for(const p of people)if(p.task&&p.path)p.path=null;
}
const POWERS=['bolt','rain','bless','bloom','gold','sage','fete','hero','plague','flood','quake','meteor','twister','volcano','dragon','ufo','nuke'];
function nearestTown(x,y,r){let best=null,bd=r;for(const t of towns){if(!t.founded)continue;const d=hyp(t.c%W+.5-x,((t.c/W)|0)+.5-y);if(d<bd){bd=d;best=t}}return best}
function sparkle(x,y,col,n){for(let k=0;k<n;k++)particles.push({x:x+rnd(-1.5,1.5),y:y+rnd(-1,1),vx:rnd(-.3,.3),vy:rnd(-1.2,-.4),life:rnd(.8,1.6),max:1.6,col,r:rnd(.06,.12),g:0})}
function godPower(k,px,py){
  const x=wx(px),y=clamp(py,0,H-.01),i=idx(x|0,y|0);
  if(sky.has(k)){sky.cast(k,x,y);if(k==='ufo'||k==='dragon')borders.ordeal(k==='ufo'?'the aliens':'the dragon');if(S.paused)notify('Press play to watch',k,i);return}
  if(gifts.has(k)){gifts.cast(k,x,y);if(S.paused)notify('Press play to watch',k,i);return}
  if(k==='bolt'){strike(i,false);return}
  if(k==='rain'){clouds.push({x,y,t:10,vx:rnd(-.25,.25),vy:rnd(-.12,.12),r:5});notify('A rain cloud gathers','rain',i);tl('You sent a rain cloud','power');return}
  if(k==='bless'){
    const t=nearestTown(x,y,9);
    if(t){const hasT=countStruct(t,S_TEMPLE);t.blessed=(hasT?108:72);t.food+=Math.max(20,t.pop*3);hard.bless(t);for(const p of people)if(p.town===t){p.health=100;if(p.sick>0)doom.heal(p)}doom.cure(t.c%W+.5,((t.c/W)|0)+.5,6);
      sparkle(t.c%W+.5,((t.c/W)|0)+.5,'#ffe27a',40);notify(t.name+' is blessed: health, food and bright ideas for a few days','bless',t.c);log(t,'Was blessed');tl('You blessed '+t.name,'power')}
    else{const x0=x|0,y0=y|0;for(let dy=-5;dy<=5;dy++)for(let dx=-5;dx<=5;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y)||dx*dx+dy*dy>25)continue;const j=idx(X,Y);
        if(bush[j]){berry[j]=4;berrySt[j]=2;markTile(j)}if(ter[j]===FA){crop[j]=1.05;cropSt[j]=3;markTile(j)}if(ter[j]===FO)woodA[j]=1}
      sparkle(x,y,'#ffe27a',30);notify('The land here is blessed: bushes and fields are full','bless',i);tl('You blessed the land','power')}
    return}
  if(k==='plague'){doom.plague(x,y);sparkle(x,y,'#8fd14f',40);return}
  if(k==='nuke'){askNuke(x,y);return}
  if(k==='flood'){floodAt(i,S.brush*2+3);return}
  if(k==='quake'){quakeAt(i,8);return}
}
function floodAt(c,r){
  const x0=c%W,y0=(c/W)|0,fo={k:'flood'};let n=0;for(const p of sky.near(x0+.5,y0+.5,r))if(ter[p.ti]!==MO)sky.harm(p,rnd(18,112),fo);
  for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y))continue;const d=hyp(dx,dy);if(d>r+hash(idx(X,Y))*1.2-.6)continue;const j=idx(X,Y),b=ter[j];
    if(b!==MO&&struct[j]&&Math.random()<.5)sky.smash(j,.45,fo);if(b===MO||b===WA||b===TU||b===BR||struct[j])continue;
    floodOrig[j]=b+1;floodT[j]=rnd(60,90);ter[j]=WA;fish[j]=Math.max(fish[j],1);setFire(j,0);siDirty=true;berry[j]=0;road[j]=road[j];
    if(plan[j]){const t=townById(planTown[j]);if(t)t.pc[plan[j]]=Math.max(0,(t.pc[plan[j]]||1)-1);plan[j]=0;planTown[j]=-1;prog[j]=0}
    markTile(j);redrawAround(j);n++}
  if(!n&&!fo.fell){notify('The flood found nowhere to go here','drop',c);return}
  S.floods=(S.floods||0)+n;painted=true;afterPaint();terrainChanged(c);
  const t=nearestTown(x0+.5,y0+.5,r+8);notify(t?'A flood swept into '+t.name+(sky.toll(fo)?': '+sky.toll(fo):'')+'. It goes down in three days':'A flood covered the land. It goes down in three days','drop',c);tl('You sent a flood'+(t?' near '+t.name:''),'power');
}
// a building comes down and leaves rubble. Village centres always stand.
function raze(j,why){
  if(!struct[j]||struct[j]===S_CENTER)return false;const T=townById(structTown[j]);struct[j]=0;structTown[j]=-1;if(ter[j]!==WA)ter[j]=RU;markTile(j);siDirty=true;
  for(const p of people)if(p.home===j){p.home=-1;if(p.act==='sleep')endTask(p)}
  puff(j%W+.5,((j/W)|0)+.5,'#b9a88a',6);if(T){T.cap=townCap(T);if(why)log(T,why)}return true;
}
// the land itself changes, by a power rather than a brush
function reshape(i,to){
  if(struct[i]===S_CENTER||ter[i]===to)return false;if(floodT[i]>0){floodT[i]=0;floodOrig[i]=0}
  if(struct[i]){if(struct[i]===S_HOUSE)raze(i,'');else{struct[i]=0;structTown[i]=-1}}
  if(plan[i]){const t=townById(planTown[i]);if(t)t.pc[plan[i]]=Math.max(0,(t.pc[plan[i]]||1)-1);plan[i]=0;planTown[i]=-1;prog[i]=0}
  ter[i]=to;bush[i]=0;road[i]=0;trailSt[i]=0;wear[i]=0;crop[i]=0;cropSt[i]=0;woodA[i]=to===FO?1:0;setFire(i,0);siDirty=true;markTile(i);redrawAround(i);terrainChanged(i,true);return true;
}
const sky=globalThis.PVPowers({geo,W,H,S,K:{G,FO,HI,MO,WA,SA,RU,FA,TU,BR,S_HOUSE,S_CENTER,S_GRAN,S_WALL,S_TEMPLE,S_MARKET,S_MILL},get war(){return war},get doom(){return doom},get structTown(){return structTown},notify,tl,log,has,hash,nearestTown,nearestPassable,townById,endTask,setFire,markTile,killAnimal,makeAnimal,raze,reshape,in3:()=>in3(),
  ground:(x,y)=>in3()?V.floor(x,y):0,settle(){painted=true;afterPaint();terrainChanged()},
  // the wreck of a saucer, or star iron: a village works out something it didn't know
  teach(t){const O=TECH.filter(x=>open4(t,x)),n=hard.needs(t).find(id=>O.some(x=>x.id===id)),x=n?O.find(x=>x.id===n):pick(O);if(!x)return'';if(x.age>1){t.prog[x.id]=(t.prog[x.id]||0)+x.cost*.4;if(t.prog[x.id]<x.cost)return''}learn(t,x);return x.name},
  inspire(t,k){for(const x of TECH)if(open4(t,x))t.prog[x.id]=Math.min(x.cost*.98,(t.prog[x.id]||0)+x.cost*k*(x.age?.4:1))},
  grief(t){t.grief=0;t.wolfHits=0},
  depart(p){p.dead=true;p.held=0;people.splice(people.indexOf(p),1);PM.delete(p.id);if(sel===p)selectPerson(null);if(p.town)log(p.town,p.name+' went to see the stars');for(const q of people)if(q.partner===p.id)q.partner=null},
  get ter(){return ter},get struct(){return struct},get fire(){return fire},get woodA(){return woodA},get stump(){return stump},hard:{fresh:i=>hard.fresh(i)},get bush(){return bush},get berry(){return berry},get berrySt(){return berrySt},get crop(){return crop},get cropSt(){return cropSt},get burn(){return burn},get plan(){return plan},get road(){return road},get trailSt(){return trailSt},
  get people(){return people},get animals(){return animals},get particles(){return particles}});
const open4=(t,x)=>!has(t,x.id)&&x.req.every(r=>has(t,r))&&(!x.age||ages.can(t,x)); // could work this out now
function shareIdea(from,to){const x=TECH.filter(x=>has(from,x.id)&&open4(to,x)).sort((a,b)=>b.cost-a.cost)[0];if(!x)return'';if(x.age>1){to.prog[x.id]=(to.prog[x.id]||0)+x.cost*.3;if(to.prog[x.id]<x.cost)return''}learn(to,x);return x.name}
function stepOn(a,j,dt,boat){const w=ter[j]===WA||ter[a.ti]===WA;if(ter[j]===WA&&!boat)return 'blocked';return w&&ter[j]!==MO?sail(a,j,dt):moveTo(a,j,dt,1.1)}
// ---------- plague and nuke ----------
let afterNuke=null;
const doom=globalThis.PVDoom({geo,W,H,S,K:{G,FO,HI,MO,WA,SA,RU,FA,TU,BR,S_CENTER},notify,tl,log,hash,nearestTown,setFire,killAnimal,killTown,temple:t=>countStruct2(t,S_TEMPLE)>0,care:t=>ages.care(t),quiet(v){hush=v},keep:()=>JSON.stringify(serialize(),tidy),
  start(b){home();selectPerson(null);closeSheet();sky.clear();clouds=[];strikes=[];bombs=[];S.paused=false;follow=false;const t=$('toasts');if(t)t.textContent='';afterNuke=null;nukeView=null;updTop()},
  wipe(i){if(!struct[i])structTown[i]=-1;plan[i]=0;planTown[i]=-1;prog[i]=0;bush[i]=0;berry[i]=0;berrySt[i]=0;road[i]=0;trailSt[i]=0;wear[i]=0;crop[i]=0;cropSt[i]=0;woodA[i]=0;junk[i]=stump[i]=tired[i]=0;fire[i]=0;burning.delete(i);if(floodT[i]>0){floodT[i]=0;floodOrig[i]=0;if(ter[i]===WA)ter[i]=G}CM[i]=1;markTile(i)},
  vanish(p){p.dead=true;p.held=0;people.splice(people.indexOf(p),1);PM.delete(p.id);histInit();S.hist.died++},
  over(o){S.lands=[];S.trade=[];S.ties=[];S.boons=[];S.ships=[];S.wars=[];S.dmg=[];S.pl=[];S.plg=null;S.rails=[];graves=[];sky.clear();if(S.world)S.world.c=-1;if(S.moon)S.moon.shots=S.moon.shots.filter(q=>q.st!=='prep');war.load();RAIL.fill(0);siDirty=plDirty=true;landDirty=true;painted=true;afterPaint();terrainChanged();allFields();claimLands();
    tl('A nuke ended this world'+(o.people?': '+o.people+(o.people===1?' person':' people')+' gone':''),'power');save();if(o.then){const k=o.then;leaveBy(()=>startScenario(k))}else{afterNuke=o;nukeOver(o)}},
  get ter(){return ter},get struct(){return struct},get burn(){return burn},get people(){return people},get animals(){return animals},get towns(){return towns}});
const ask=(h)=>{const a=$('ask');a.innerHTML=h;a.classList.toggle('on',!!h)};
const stays=()=>planet.other?' '+esc(planet.other.name)+' is safe.':'';
const leaveBy=f=>{const off=veil('On to the next world');setTimeout(()=>{f();setTimeout(off,250)},500)};
function askNuke(x,y,then){ // two presses on purpose, so nobody ends a world by accident
  const n=people.length,m=towns.filter(t=>t.founded).length;ask(`<h3>${ic('nuke')} End this world?</h3><p>${n?n+(n===1?' person':' people'):'Nobody'}${m?' in '+m+(m===1?' place':' places'):''} will be gone, and everything they built.${then?' Then '+esc(SCEN.find(s=>s[0]===then)[1])+' starts.':''}${stays()}</p><div class="row"><button id="nkGo" class="danger">Launch the nuke</button><button id="nkNo">Keep this world</button></div>`);
  $('nkNo').onclick=()=>ask('');$('nkGo').onclick=()=>{ask('');tool='look';openCat=null;buildTools();doom.launch(x,y,then)}}
function nukeOver(o){const d=S.day+1;ask(`<h3>${ic('nuke')} This world is over</h3><p>It lasted ${d} ${d===1?'day':'days'}${o.people?' and had '+o.people+(o.people===1?' person':' people')+(o.places>1?' in '+o.places+' places':'')+' at the end':''}.${moon.all()?' On the Moon, '+(moon.all()===1?'1 person':moon.all()+' people')+' saw it happen.':''}</p>${planet.other?`<div class="row"><button id="nkFar" class="on">${ic('planet')} Go to ${esc(planet.other.name)}</button></div>${moon.all()?'<p>The people on the Moon come along.</p>':''}<h4>Or start a new world here</h4>`:'<h4>Next world</h4>'}<div class="grid">${SCEN.map(s=>`<button data-next="${s[0]}">${s[1]}</button>`).join('')}</div><div class="row"><button id="nkStay">Look around</button><button id="nkBack">Undo the nuke</button></div>`);
  for(const b of $('ask').querySelectorAll('[data-next]'))b.onclick=()=>{ask('');afterNuke=null;leaveBy(()=>startScenario(b.dataset.next))};
  if($('nkFar'))$('nkFar').onclick=()=>{ask('');afterNuke=null;planet.go(true).then(ok=>{if(!ok)nukeOver(o)})};
  $('nkStay').onclick=()=>{ask('');notify(planet.other?'Tap the yellow button to go to '+planet.other.name+', or pick New world in the World menu':'Pick New world in the World menu when you are ready to move on','world',()=>openSheet('world'))};
  $('nkBack').onclick=()=>{ask('');afterNuke=null;UNDO.length=0;if(deserialize(JSON.parse(o.before))){updTop();save()}}}
// the camera goes to where it falls, then draws back as the wave runs over the land
let nukeView=null;
function boomCam(ds){const b=doom.boom;if(!b)return;if(!nukeView)nukeView={z:cam.z,p:cam.pitch};const q=1-Math.exp(-ds*(b.t<2.6?2.6:.9)),far=b.t>4.4?in3()?V.whole()*1.12:Math.max(5.2,Math.min(CW,CH)/82):b.t>2.6?Math.min(CW,CH)/46:Math.max(9,Math.min(CW,CH)/34);
  if(b.t<3){cam.x=wx(cam.x+wd(b.x-cam.x)*q);cam.y+=(b.y-cam.y)*q}cam.z+=(far-cam.z)*q;clampCam()}
const borders=globalThis.PVBorders({geo,W,H,S,K:{WA,FO,HI,MO,FA,RU},own,notify,tl,log,has,members,townById,way,wayTo,route,pass,lack,asTrip,endTask,endTrip,in3:()=>in3(),ground:(x,y)=>in3()?V.floor(x,y):0,dirty(){landDirty=true},get gifts(){return gifts},get war(){return war},
  // one step along a path, on foot or by boat
  walk:stepOn,
  get ownVer(){return ownVer},get ter(){return ter},get struct(){return struct},get road(){return road},get plan(){return plan},get people(){return people},get towns(){return towns},get particles(){return particles}});
const gifts=globalThis.PVGifts({geo,get war(){return war},W,H,S,K:{WA,S_HOUSE,S_WALL},borders,own,notify,tl,log,has,members,townById,way,lack,raze,die,count:countStruct,dirty(){landDirty=true},hard:()=>hard,teach:sky.teach,inspire:sky.inspire,grief:sky.grief,show:sky.show,
  // one place explains something it knows to another
  share:shareIdea,
  get ter(){return ter},get struct(){return struct},get people(){return people},get towns(){return towns}});
const war=globalThis.PVWar({geo,W,H,S,K:{WA,FA,S_HOUSE,S_GRAN,S_WALL,S_TEMPLE,S_MARKET,S_MILL},get ages(){return ages},borders,gifts,notify,tl,log,has,members,townById,way,wayTo,route,pass,raze,markTile,asTrip,endTask,endTrip,count:countStruct,walk:stepOn,fall(p){die(p,'battle')},dirty(){landDirty=true},
  get ter(){return ter},get struct(){return struct},get structTown(){return structTown},get crop(){return crop},get cropSt(){return cropSt},get people(){return people},get towns(){return towns}});
const hard=globalThis.PVHard({geo,W,H,S,K:{G,FO,FA,WA,BR,SA,S_FACT,S_POWER},season,has,count:countStruct,members,folk:t=>t.mem&&t.mem.length?t.mem:townMembers(t),get junk(){return junk},tl,log,markTile,repaint:i=>dirtyTiles.add(i),lit:t=>ages.lit(t),get WF(){return WF},changed:i=>terrainChanged(i,true),
  get ter(){return ter},get woodA(){return woodA},fields:t=>townIdx(t).f,get deer(){return deerL},get towns(){return towns},get stump(){return stump},get tired(){return tired},get struct(){return struct},get plan(){return plan},get road(){return road},get trailSt(){return trailSt}});
const ruins=globalThis.PVRuins({geo,W,H,S,K:{G,WA,FO,MO,FA,RU,SA,S_HOUSE,S_WELL,S_GRAN,S_DOCK,S_WALL,S_TEMPLE,S_MARKET,S_HALL,S_PART,S_MILL,big:BIGS},pass,townById,markTile,redrawAround,news,tl,
  changed:i=>terrainChanged(i,true),moved(){siDirty=true},walk:i=>AD[i],water:i=>WF[i],
  get ter(){return ter},get struct(){return struct},get structTown(){return structTown},get houseLvl(){return houseLvl},get woodA(){return woodA},get bush(){return bush},get road(){return road},get trailSt(){return trailSt},get wear(){return wear},get plan(){return plan},get crop(){return crop},get cropSt(){return cropSt},get towns(){return towns}});
const sea=globalThis.PVSea({geo,W,H,S,K:{WA,BR,S_DOCK},notify,tl,log,has,pass,route,wayTo,asTrip,endTask,endTrip,townById,landOf,flagCol,byId,near:nearestPassable,person:makePerson,
  walk:stepOn,share:shareIdea,
  town(c,from){return makeTown(c,false,from)},max:MAXT,fields(){computeFields()},site:i=>{const s=chooseSite(i,14,true),r=ruins.site(60);return r>=0?r:s},room(i){dijkstra([i],AD,null,{maxN:4000});return tn},
  // the nearest shore somebody can walk to
  shore(c,ok){return dijkstra([c],TD,TP,{stop:ok,wa:.75,maxD:260})},
  leave(p){p.dead=true;p.trip=null;people.splice(people.indexOf(p),1);PM.delete(p.id);if(sel===p)selectPerson(null);for(const q of people)if(q.partner===p.id)q.partner=null},
  get sel(){return sel},get ter(){return ter},get struct(){return struct},get people(){return people},get towns(){return towns}});
const ages=globalThis.PVAges({geo,W,H,S,RAIL,TECH,K:{WA,MO,FO,HI,FA,RU,BR,S_DOCK,S_TEMPLE,S_CENTER,S_MILL,S_KEEP,S_FACT,S_STATION,S_POWER,S_HOSP,S_AIR,S_PAD,P_MILL,P_KEEP,P_FACT,P_STATION,P_POWER,P_HOSP,P_AIR,P_PAD},borders,moonshot:t=>moon.wants(t),far:t=>planet.base(t),get war(){return war},has,learn,landOf,townById,notify,news,tl,log,count:countStruct,pending:hasPlan,
  sites:t=>townIdx(t).a,fields:t=>townIdx(t).f.length,reindex(){siDirty=true},
  open:(t,j)=>(freeLand(j)||clearable(t,j)&&ter[j]!==FA||ter[j]===HI&&!struct[j]&&!plan[j]&&!road[j]&&!RAIL[j])&&!trailSt[j]&&!(t.stage&&onStreet(t,j)&&cheb(t.c,j)<7),
  plan1(t,type,i,wood){if(ter[i]===HI)ter[i]=G;clearLot(i);setPlan(t,i,type);t.wood-=wood},block:(t,type,wood,q)=>planBlock(t,type,wood,q),
  // a way for a railway: every tile has its own price, and it may go through rock and over water
  dig(s,e,price,most){const r=dijkstra([s],AD,AP,{price,maxD:most,stop:i=>i===e});return r<0?null:pathTo(AP,r,s)},
  track(j){if(ter[j]===FO||ter[j]===RU||ter[j]===FA)clearLot(j);bush[j]=0;berry[j]=0;markTile(j)},
  get ter(){return ter},get struct(){return struct},get structTown(){return structTown},get plan(){return plan},get road(){return road},get people(){return people},get towns(){return towns}});
const moon=globalThis.PVMoon({geo,W,H,S,K:{S_PAD,S_FACT,S_AIR,P_PAD},sites:t=>townIdx(t).a,war:{broken:i=>war.broken(i),any:id=>!!war.of(id)},has,count:countStruct,pending:hasPlan,ages,hard,landOf,flagCol,notify,log,tl,
  leave(p){p.dead=true;p.trip=null;people.splice(people.indexOf(p),1);PM.delete(p.id);if(sel===p)selectPerson(null);for(const q of people)if(q.partner===p.id)q.partner=null},show:s=>goMoon(s),name:()=>pick(FN),
  get lands(){return S.lands},get sel(){return sel},get struct(){return struct},get people(){return people},get towns(){return towns}});
const planet=globalThis.PVPlanet({geo,W,H,S,moon,has,notify,tl,log,show:s=>goMoon(s),veil:t=>veil(t),button:()=>farButton(),store:()=>{if(started)save()},open1:i=>freeLand(i)&&!trailSt[i],person:makePerson,
  zip:s=>squeeze(s),unzip:s=>unsqueeze(s),open:d=>deserialize(d),raw(){const d=serialize();delete d.far;if(leftAt)d.cam=leftAt;return JSON.stringify(d,tidy)},
  band(c){if(fieldsDirty)computeFields();const s=oldOrNew(c,14,45),t=makeTown(s>=0?s:c,false);t.food=10;computeFields();return t},
  make(){S.wxMode='auto';S.tempOff=0;const q=ri(1,1e9);if(Math.random()<.45)genIslands(q);else genValley(q,Math.random()<.6)},
  away(){home();leftAt={...cam};closeSheet();selectPerson(null);tool='look';openCat=null;buildTools();follow=false;glide=turnTo=back=brushAt=null;if(miniOn)showMini(false)},
  async flight(over){if(!in3())return over();const nap=ms=>new Promise(r=>setTimeout(r,ms));fly={z:V.whole()};await nap(750);V.hop(true);await nap(1000);over()},
  look(x,y){cam.x=x;cam.y=y;cam.z=Math.max(12,Math.min(CW,CH)/28)},
  opened(){leftAt=null;UNDO.length=0;stroke=null;selectPerson(null);redrawAll();if(in3()){turnTo=glide=back=null;cam.yaw=V.DEF_YAW;cam.pitch=V.DEF_PITCH;const z=cam.z;V.hop(false);clampCam();cam.z=V.whole();fly={z}}else clampCam();buildTools();updTop()},
  get boom(){return !!doom.boom},get ter(){return ter},get burn(){return burn},get people(){return people},get towns(){return towns}});
let leftAt=null; // where the view was when a trip to the other planet began
function farButton(){const b=$('bSea'),q=planet.other;b.style.display=q?'':'none';b.classList.toggle('on',!!q);if(q)b.setAttribute('aria-label','Go to '+q.name);$('bHome').innerHTML=ic('world')+'Back to '+esc(planet.here);if(sheetTab==='world')renderSheet()}
// ---------- going to the Moon and back. Time runs on in both places; only the view travels ----------
let onMoon=false,earthCam=null,moonSel=null,landed=null; // landed runs once the flight is over
function goMoon(s){
  if(!in3()||doom.boom||V.trip)return;s=s&&moon.sites.includes(s)?s:null;closeSheet();selectPerson(null);
  const near=()=>{const L=s?[s]:moon.sites;if(!L.length)return;cam.x=L.reduce((a,q)=>a+q.x,0)/L.length+.5;cam.y=L.reduce((a,q)=>a+q.y,0)/L.length+.5;moonSel=s;renderInfo();fly={z:s||L.length===1?15:7}};
  if(onMoon){turnTo=glide=null;near();return}
  if(miniOn)showMini(false);tool='look';openCat=null;buildTools();follow=false;glide=turnTo=back=brushAt=null;earthCam={...cam};fly={z:V.whole()};
  V.travel(true,()=>{onMoon=true;$('app').classList.add('moon');resize();cam.x=W/2;cam.y=H/2;cam.yaw=0;cam.pitch=.95;cam.z=V.whole();fly=null;landed=near})}
function arrive(){onMoon=false;moonSel=null;$('app').classList.remove('moon');renderInfo();resize();if(earthCam)Object.assign(cam,earthCam);earthCam=null;glide=turnTo=fly=back=null}
function goEarth(){if(!onMoon||V.trip)return;closeSheet();glide=turnTo=back=null;fly={z:V.whole()};V.travel(false,()=>{const z=earthCam?earthCam.z:16;arrive();cam.z=Math.min(z,V.whole());fly=null;landed=()=>{fly={z}}})}
function home(){if(V&&(onMoon||V.trip)){const m=onMoon;V.travel(false,null,true);landed=null;if(m)arrive();else earthCam=null}} // back at once, before the view jumps to somewhere on Earth
function quakeAt(c,r){
  const x0=c%W,y0=(c/W)|0;let rock=0,spring=false;const qo={k:'quake'},crack=Math.random()*3.14;S.shake=2.2;S.flash=Math.max(S.flash,.15);
  for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y)||dx*dx+dy*dy>r*r)continue;const j=idx(X,Y);
    if(ter[j]===MO&&Math.random()<.5){ter[j]=RU;rock++;markTile(j);redrawAround(j)}
    else if(ter[j]===FO&&Math.random()<.3){woodA[j]=Math.max(.1,woodA[j]-.5);markTile(j)}
    if(Math.random()<.62)sky.smash(j,.45,qo);
    if(!struct[j]&&(ter[j]===G||ter[j]===FA||ter[j]===SA)&&Math.abs(-Math.sin(crack)*dx+Math.cos(crack)*dy+Math.sin(dx*.9)*.8)<.62){reshape(j,RU);sky.scar(j,600)} // the ground splits open
    else if(struct[j]===S_DRY&&Math.random()<.5){struct[j]=S_WELL;siDirty=true;spring=true;markTile(j)}
    puff(X+.5,Y+.5,'#b9a88a',1)}
  if(!spring&&WF[c]>14&&ter[c]!==MO&&Math.random()<.5){for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y))continue;const j=idx(X,Y);if(!struct[j]&&ter[j]!==MO&&Math.abs(dx)+Math.abs(dy)<2){ter[j]=WA;fish[j]=1;bush[j]=0;road[j]=0;markTile(j);redrawAround(j)}}spring=true}
  for(const p of people)if(hyp(p.x-x0,p.y-y0)<r+1){p.scared=1.5;sky.harm(p,rnd(10,rnd(20,115)),qo)}
  for(const t of towns)t.cap=townCap(t);
  siDirty=true;painted=true;afterPaint();terrainChanged(c);
  const t=nearestTown(x0+.5,y0+.5,r+6),bits=[];if(rock)bits.push('rock crumbled');if(sky.toll(qo))bits.push(sky.toll(qo));if(spring)bits.push('a spring opened');
  notify('Earthquake'+(t?' near '+t.name:'')+(bits.length?': '+bits.join(', '):''),'quake',c);tl('You sent an earthquake'+(t?' near '+t.name:'')+(bits.length?': '+bits.join(', '):''),'power');
}
function cloudsTick(dt){
  for(let k=clouds.length-1;k>=0;k--){const c=clouds[k];c.t-=dt;c.x=wx(c.x+c.vx*dt);c.y=clamp(c.y+c.vy*dt,0,H);if(c.t<=0){clouds.splice(k,1);continue}
    const x0=c.x|0,y0=c.y|0,r=c.r;
    for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y)||dx*dx+dy*dy>r*r)continue;const j=idx(X,Y);
      if(fire[j]>0)fire[j]-=dt*6;if(bush[j])berry[j]=Math.min(4,berry[j]+dt*.15);if(ter[j]===FA)crop[j]=Math.min(1.05,crop[j]+dt*.05)}
    for(const p of nearPeople(c.x,c.y,r)){p.thirst=Math.min(100,p.thirst+14*dt);if(p.task&&p.task.k==='drink'&&p.thirst>90)endTask(p)}
    for(const t of towns)if(t.founded&&has(t,'pottery')&&hyp(t.c%W-c.x,((t.c/W)|0)-c.y)<r)t.water=Math.min(t.water+dt*1.2,t.pop*6)}
}
function spawnAt(px,py){
  const i=idx(Math.floor(wx(px)),clamp(py|0,0,H-1));
  if(POWERS.includes(tool)){godPower(tool,px,py);return}
  const j=nearestPassable(i);if(j<0)return;
  if(tool==='people')newBand(j,4);
  else if(tool==='deer'){for(let k=0;k<3;k++)makeAnimal('deer',j).x+=rnd(-.4,.4)}
  else if(tool==='wolf'){S.wolves=true;makeAnimal('wolf',j)}
}

// ---------- input ----------
const ptrs=new Map();let gest=null,lastSpawn=0;
const calm=!!(globalThis.matchMedia&&matchMedia('(prefers-reduced-motion:reduce)').matches);
const pt=e=>{const r=cv.getBoundingClientRect();return{x:e.clientX-r.left,y:e.clientY-r.top}};
// the map spot under a finger, in whichever view is showing
const groundAt=(sx,sy)=>in3()?V.pick(sx,sy):toWorld(sx,sy);
const onMap=w=>!in3()||w[3]!==false;
let glide=null,fly=null,back=null; // a flicked map slides on; fly is a zoom level the camera is gliding to; back is where you were before looking at the whole world
function seeWorld(){if(!in3())return;const far=V.whole();follow=false;glide=null;turnTo=null;if(cam.z>far*1.6){back={z:cam.z};fly={z:far}}else{fly={z:back?back.z:16};back=null}}
const SPIN_SLACK=.14; // two fingers must twist about 8 degrees before the view spins, so a pinch stays a pinch
const AIM={quake:8,bloom:9.5,meteor:7,twister:3,volcano:6,dragon:10,ufo:10,nuke:9};
function ring(w){if(!w||!onMap(w)){brushAt=null;return}brushAt=[w[0],w[1],paints(tool)||tool==='flood'?reach():AIM[tool]?AIM[tool]:tool==='plague'?7:tool==='rain'?5:tool==='bless'?5:.7]}
function pinchStart(){
  const[a,b]=[...ptrs.values()],mx=(a.x+b.x)/2,my=(a.y+b.y)/2;
  gest={mode:'pinch',d0:Math.hypot(a.x-b.x,a.y-b.y)||1,z0:cam.z,w:groundAt(mx,my),an:Math.atan2(b.y-a.y,b.x-a.x),turn:0,spun:0,yaw0:cam.yaw};
  if(in3())gest.h=V.heightAt(gest.w);follow=false;turnTo=null;fly=null;
}
cv.addEventListener('pointerdown',e=>{
  try{cv.setPointerCapture(e.pointerId)}catch(_){}
  if(V&&V.trip)return;const p=pt(e);ptrs.set(e.pointerId,p);sizeT=0;glide=null;
  if(ptrs.size===1&&e.button===2&&in3()){gest={mode:'orbit',lx:p.x,ly:p.y};return}
  if(ptrs.size===1){
    gest={mode:tool==='look'?'pan':TMAP[tool]!==undefined||tool==='berry'?'paint':'spawn',sx:p.x,sy:p.y,lx:p.x,ly:p.y,cx:cam.x,cy:cam.y,moved:false,t:performance.now()};
    if(in3()&&gest.mode==='pan')gest.dep=V.depthAt(p.x,p.y);
    if(gest.mode==='paint'){strokeStart();if(in3())V.freeze(true)}
    if(gest.mode!=='pan')ring(groundAt(p.x,p.y));
  }else if(ptrs.size===2){
    // a second finger soon after the first means "move the view": take back the dab of paint the first one left
    const slip=gest&&gest.mode==='paint'&&gest.started&&performance.now()-gest.t<350;
    const drew=stroke&&stroke.size;strokeEnd();if(slip&&drew)undo();if(V)V.freeze(false);brushAt=null;pinchStart();
  }
});
cv.addEventListener('pointermove',e=>{
  if(!ptrs.has(e.pointerId)||!gest)return;const p=pt(e);ptrs.set(e.pointerId,p);
  if(gest.mode==='orbit'){turnView(p.x-gest.lx,p.y-gest.ly);gest.lx=p.x;gest.ly=p.y;return}
  if(gest.mode==='pinch'&&ptrs.size>=2){const[a,b]=[...ptrs.values()];const d=Math.hypot(a.x-b.x,a.y-b.y),mx=(a.x+b.x)/2,my=(a.y+b.y)/2;
    if(in3()){
      const an=Math.atan2(b.y-a.y,b.x-a.x);let da=an-gest.an;if(da>Math.PI)da-=2*Math.PI;if(da<-Math.PI)da+=2*Math.PI;gest.an=an;gest.turn+=da;
      if(!gest.spun&&Math.abs(gest.turn)>SPIN_SLACK)gest.spun=Math.sign(gest.turn)*SPIN_SLACK;
      if(gest.spun)cam.yaw=gest.yaw0+gest.turn-gest.spun;
      cam.z=gest.z0*d/gest.d0;V.hold(gest.w,gest.h,mx,my);return}
    cam.z=clamp(gest.z0*d/gest.d0,3,48);cam.x=gest.w[0]-(mx-CW/2)/cam.z;cam.y=gest.w[1]-(my-CH/2)/cam.z;return}
  if(Math.hypot(p.x-gest.sx,p.y-gest.sy)>8)gest.moved=true;
  if(gest.mode==='pan'){if(gest.moved){follow=false;const t=performance.now(),dt=Math.max(4,t-(gest.vt||t-16)),k=Math.min(1,dt/60);gest.vx=(gest.vx||0)*(1-k)+(p.x-gest.lx)/dt*1000*k;gest.vy=(gest.vy||0)*(1-k)+(p.y-gest.ly)/dt*1000*k;gest.vt=t;if(in3())V.pan(gest.cx,gest.cy,p.x-gest.sx,p.y-gest.sy,gest.dep);else{cam.x=gest.cx-(p.x-gest.sx)/cam.z;cam.y=gest.cy-(p.y-gest.sy)/cam.z}}}
  else if(gest.mode==='paint'){if(!gest.moved)return;if(!gest.started){gest.started=true;gest.lw=groundAt(gest.sx,gest.sy);if(onMap(gest.lw))paintAt(gest.lw[0],gest.lw[1])}
    const w=groundAt(p.x,p.y);ring(w);
    if(onMap(w)&&onMap(gest.lw)){const[ax,ay]=gest.lw,by=w[1],bx=ax+wd(w[0]-ax),n=Math.min(200,Math.ceil(hyp(bx-ax,by-ay)/.5));for(let k=1;k<=n;k++)paintAt(ax+(bx-ax)*k/n,ay+(by-ay)*k/n);afterPaint()}gest.lw=w}
  else if(gest.mode==='spawn'){const w=groundAt(p.x,p.y);ring(w);
    if(!POWERS.includes(tool)&&performance.now()-lastSpawn>350&&gest.moved&&performance.now()-gest.t>200&&onMap(w)){spawnAt(w[0],w[1]);lastSpawn=performance.now();gest.fired=true}}
  gest.lx=p.x;gest.ly=p.y;
});
function pend(e){
  if(!ptrs.has(e.pointerId))return;ptrs.delete(e.pointerId);const off=e.type==='pointercancel';
  if(gest&&ptrs.size===0&&!off){
    if(gest.mode==='paint'&&!gest.started){const w=groundAt(gest.sx,gest.sy);if(onMap(w)){paintAt(w[0],w[1]);afterPaint()}}
    // powers and new creatures land where the finger lifts, so a two-finger move never sets one off
    if(gest.mode==='spawn'&&!gest.fired){const w=groundAt(gest.lx,gest.ly);if(onMap(w)){spawnAt(w[0],w[1]);lastSpawn=performance.now()}}
    if(gest.mode==='pan'&&!gest.moved)tapScreen(gest.sx,gest.sy);
    if(gest.mode==='pan'&&gest.moved&&in3()&&!calm&&performance.now()-gest.vt<60&&Math.hypot(gest.vx,gest.vy)>140){const k=Math.min(1,2600/Math.hypot(gest.vx,gest.vy));glide={x:gest.vx*k,y:gest.vy*k,dep:gest.dep}}
  }
  if(ptrs.size===0){gest=null;strokeEnd();brushAt=null;if(V)V.freeze(false)}else if(gest&&gest.mode==='pinch'){if(ptrs.size>=2)pinchStart();else gest={mode:'none'}}
}
cv.addEventListener('pointerup',pend);cv.addEventListener('pointercancel',pend);cv.addEventListener('contextmenu',e=>e.preventDefault());
cv.addEventListener('wheel',e=>{e.preventDefault();glide=fly=null;const p=pt(e),w=groundAt(p.x,p.y);
  if(in3()){const h=V.heightAt(w);cam.z*=Math.exp(-e.deltaY*.0015);if(onMap(w))V.hold(w,h,p.x,p.y);return}
  cam.z=clamp(cam.z*Math.exp(-e.deltaY*.0015),3,48);cam.x=w[0]-(p.x-CW/2)/cam.z;cam.y=w[1]-(p.y-CH/2)/cam.z},{passive:false});
// the round compass button: tap to turn a quarter, hold to go back to the usual view, drag to spin and tilt
function turnView(dx,dy){turnTo=null;cam.yaw-=dx*.0085;cam.pitch=clamp(cam.pitch+dy*.0065,V.MIN_PITCH,V.MAX_PITCH)}
let turnTo=null;const held=new Set(); // turnTo is the view the camera is gliding to
function turnQuarter(){turnTo={yaw:(turnTo||cam).yaw+Math.PI/2,pitch:(turnTo||cam).pitch}}
function straighten(){let d=(V.DEF_YAW-cam.yaw)%(2*Math.PI);if(d>Math.PI)d-=2*Math.PI;if(d<-Math.PI)d+=2*Math.PI;turnTo={yaw:cam.yaw+d,pitch:V.DEF_PITCH}}
{const o=$('orbit'),HOLD=450,SLIP=8;let g=null; // a thumb may slip a few pixels and still be a tap
  o.addEventListener('pointerdown',e=>{if(!in3())return;e.preventDefault();try{o.setPointerCapture(e.pointerId)}catch(_){}const q=g={id:e.pointerId,x:e.clientX,y:e.clientY,x0:e.clientX,y0:e.clientY,drag:false,t:e.timeStamp,was:turnTo||{yaw:cam.yaw,pitch:cam.pitch}};o.classList.add('held');
    setTimeout(()=>{if(g===q&&!q.drag)straighten()},HOLD)});
  o.addEventListener('pointermove',e=>{if(!g||e.pointerId!==g.id)return;const dx=e.clientX-g.x,dy=e.clientY-g.y;g.x=e.clientX;g.y=e.clientY;if(Math.hypot(g.x-g.x0,g.y-g.y0)>SLIP)g.drag=true;if(g.drag)turnView(dx,dy)});
  const end=e=>{if(!g||e.pointerId!==g.id)return;
    // go by when the finger really lifted: in a big world the phone can be late, and the hold may have started by mistake
    if(!g.drag&&e.type==='pointerup'){if(e.timeStamp-g.t<HOLD){turnTo=g.was;turnQuarter()}else straighten()}g=null;o.classList.remove('held')};
  o.addEventListener('pointerup',end);o.addEventListener('pointercancel',end);o.addEventListener('contextmenu',e=>e.preventDefault());
  o.addEventListener('keydown',e=>{const k={ArrowLeft:[14,0],ArrowRight:[-14,0],ArrowUp:[0,14],ArrowDown:[0,-14]}[e.key];if(k){e.preventDefault();e.stopPropagation();turnView(k[0],k[1])}else if(e.key==='Enter'||e.key===' '||e.key==='Home'){e.preventDefault();e.stopPropagation();if(e.key==='Home')straighten();else turnQuarter()}});
}
function viewKeys(rdt){
  if(turnTo){const d=turnTo.yaw-cam.yaw,e=turnTo.pitch-cam.pitch,k=calm||Math.abs(d)+Math.abs(e)<.004?1:Math.min(1,rdt*8);cam.yaw+=d*k;cam.pitch+=e*k;if(k===1)turnTo=null}
  if(fly){const d=Math.log(fly.z/cam.z),k=calm||Math.abs(d)<.01?1:Math.min(1,rdt*4);cam.z*=Math.exp(d*k);if(k===1)fly=null}
  // the whole world keeps turning for a while, a map close up stops soon
  if(glide){V.pan(cam.x,cam.y,glide.x*rdt,glide.y*rdt,glide.dep);const k=Math.exp(-rdt*(1.1+3.4*Math.min(1,Math.max(0,cam.z/V.whole()-1.2)/2.5)));glide.x*=k;glide.y*=k;if(Math.hypot(glide.x,glide.y)<12)glide=null}
  if(!held.size)return;for(const k of'qerf')if(held.has(k))turnTo=null;const t=rdt*1.6,m=rdt*CH*.9;let x=0,y=0;
  if(held.has('q'))cam.yaw-=t;if(held.has('e'))cam.yaw+=t;if(held.has('r'))cam.pitch+=t*.7;if(held.has('f'))cam.pitch-=t*.7;
  if(held.has('arrowleft')||held.has('a'))x+=m;if(held.has('arrowright')||held.has('d'))x-=m;if(held.has('arrowup')||held.has('w'))y+=m;if(held.has('arrowdown')||held.has('s'))y-=m;
  if(x||y){follow=false;V.pan(cam.x,cam.y,x,y,0)}
}
addEventListener('keydown',e=>{if(/^(INPUT|TEXTAREA)$/.test(e.target.tagName))return;if(e.key===' '){e.preventDefault();togglePause()}if(e.key==='+'||e.key==='=')faster();if(e.key==='-')slower();if(!e.ctrlKey&&!e.metaKey&&!e.altKey)held.add(e.key.toLowerCase())});
addEventListener('keyup',e=>held.delete(e.key.toLowerCase()));addEventListener('blur',()=>held.clear());
function orbitHint(){try{if(localStorage.getItem('pocket-valley-turn-hint'))return;localStorage.setItem('pocket-valley-turn-hint','1')}catch(_){return}
  setTimeout(()=>{if(in3())notify('Tap the round compass to turn the view, hold it to straighten, or drag it to spin and tilt','look')},1500)}
function ruinNote(r){selectPerson(null);notify(ruins.text(r),'flag',r.c)}
function tapScreen(sx,sy){
  if(!in3()){const[wx,wy]=toWorld(sx,sy);tapAt(wx,wy);return}
  const hit=V.tap(sx,sy);if(hit&&hit.far){planet.go();return}if(hit&&hit.orb){if(onMoon)goEarth();else goMoon();return}if(onMoon){moonSel=hit?hit.site:null;lastInfo='';renderInfo();return}
  if(hit&&hit.person)selectPerson(hit.person);else if(hit&&hit.tie)openSheet('towns');else if(hit&&hit.ruin)ruinNote(hit.ruin);else if(hit)openSheet('towns',hit.town.id);else selectPerson(null);
}
function tapAt(wx,wy){
  // finger-sized targets: about 26 screen px for people, 30 px for a village, whatever the zoom
  const pr=clamp(26/cam.z,.75,2.2),vr=clamp(30/cam.z,1.3,2.6);
  let best=null,bd=pr;for(const p of people){if(p.act==='sleep'&&p.inHouse)continue;let d=hyp(p.x+p.ox-wx,p.y+p.oy-wy+.1);if(p.trip)d=Math.min(d,hyp(p.x+p.ox-p.face*.75-wx,p.y+p.oy-wy+.1));if(d<bd){bd=d;best=p}}
  let vt=null,vd=vr;for(const t of towns){const d=hyp(t.c%W+.5-wx,((t.c/W)|0)+.5-wy);if(d<vd){vd=d;vt=t}}
  if(best&&(!vt||bd<=vd)){selectPerson(best);return}
  if(vt){openSheet('towns',vt.id);return}
  if(S.showLands!==false&&borders.spots().some(r=>hyp(r.spot%W+.5-wx,((r.spot/W)|0)+.5-1.4-14/cam.z-wy)<24/cam.z)){openSheet('towns');return}
  const r=ruins.near(wx,wy);if(r){ruinNote(r);return}
  selectPerson(null);
}

// ---------- info card ----------
const ACTS={work:'Working',drink:'Getting water',eat:'Eating',sleep:'Sleeping',warm:'Warming up by the fire',flee:'Running away',play:'Playing'};
const JOBS={food:'Finding food',wood:'Chopping wood',haul:'Carrying water home in jugs',dig:'Digging a tunnel',quarry:'Cutting stone',clean:'Clearing up trash',rest:'Taking a stroll',bridge:'Building a bridge',pave:'Paving a road',house:'Building a house',well:'Digging a well',farm:'Planting a field',granary:'Building a granary',dock:'Building a dock',wall:'Building a palisade',temple:'Building a temple',market:'Building the market',hall:'Building the city hall',up:'Improving a house',cwall:'Building the city wall',travel:'Walking to a new home',mill:'Building a windmill',keep:'Building a castle',fact:'Building a factory',station:'Building a railway station',power:'Building a power station',hosp:'Building a hospital',air:'Laying out an airfield',pad:'Building a launch pad',roam:'Wandering'};
function taskText(p){
  if(p.held)return p.up<0?'Aboard a flying saucer':'Up in the air';if(p.trip)return tripText(p);const T=p.task;if(!T)return 'Thinking';
  if(T.k==='work'&&T.job){const J=T.job;if(J.type==='food'){return{hunt:'Hunting deer',berry:'Picking berries',berry2:'Picking berries',fish:'Going fishing',fish2:'Fishing',harvest:'Harvesting the field',harvest2:'Harvesting the field',home:'Bringing food home',none:'Looking for food'}[J.st]||'Looking for food'}
    if(J.st==='home')return 'Bringing it home';if(J.type==='dig'&&p.town&&has(p.town,'blasting'))return 'Setting a blasting charge';return JOBS[J.type]||'Working'}
  if(T.k==='drink'){if(T.st==='none')return 'Thirsty, and can find no way to water';if(T.st==='rain')return 'Drinking rain';if(T.st==='store')return 'Drinking from the village jugs';return 'Walking to water'}
  if(T.k==='eat'&&T.st==='none')return 'Hungry, and can find no food';
  return ACTS[T.k]||'Busy';
}
let lastInfo='',infoPress=false;
function selectPerson(p){if(p)home();moonSel=null;sel=p;follow=!!p;lastInfo='';infoPress=false;renderInfo()}
function bar(lbl,v,col){return `<div class="bar"><span>${lbl}</span><i><b style="width:${Math.round(clamp(v,0,100))}%;background:${v<25?'var(--bad)':v<50?'var(--acc)':col||'var(--good)'}"></b></i></div>`}
function renderInfo(){
  const el=$('info');if(moonSel&&!moon.sites.includes(moonSel))moonSel=null;if(moonSel){const q=moon.about(moonSel),h=`<h3><span class="dot" style="background:${moonSel.col}"></span>${esc(q.title)}</h3><div class="sub">${esc(q.sub)}</div><div class="sub" style="color:var(--ink)">${q.folk.length?q.folk.map(esc).join('<br>'):'Nobody lives here right now.'}</div>${[q.next,planet.siteLine(moonSel)].filter(Boolean).map(t=>`<div class="sub">${esc(t)}</div>`).join('')}<div class="row"><button id="iClose">Close</button></div>`;el.style.display='block';if(h!==lastInfo&&!infoPress){lastInfo=h;el.innerHTML=h}return}
  if(!sel||sel.dead){el.style.display='none';return}
  const p=sel,t=p.town;el.style.display='block';
  const pb=q=>`<button class="pl" data-pid="${q.id}">${esc(q.name)}</button>`;
  const par=(p.parents||[]).map(byId).filter(Boolean),pt=byId(p.partner),kids=(p.kids||[]).map(byId).filter(Boolean);
  const fam=[pt?'Partner '+pb(pt):'',par.length?'Parents '+par.map(pb).join(' '):'',kids.length?'Children '+kids.slice(0,4).map(pb).join(' ')+(kids.length>4?' +'+(kids.length-4):''):''].filter(Boolean);
  const html=`<h3><span class="dot" style="background:${p.shirt}"></span>${esc(fullName(p))}</h3>
  <div class="sub">${p.age<5?'Child':'Adult'}, age ${Math.floor(p.age)} · ${t?esc(t.founded?t.name:'Looking for a home'):'Wanderer'}</div>
  ${p.hero||(p.traits||[]).length?`<div class="chips">${p.hero?'<span class="chip" style="background:#ffd166;color:#2a2310" title="Leads the way when the country sets out">Hero</span>':''}${(p.traits||[]).map(k=>`<span class="chip" title="${esc(TRAITS[k][1])}">${esc(TRAITS[k][0])}</span>`).join('')}</div>`:''}
  ${fam.length?`<div class="fam">${fam.join('<br>')}</div>`:''}
  <div class="sub" style="color:var(--ink)">${p.sick>0?'<b style="color:var(--bad)">Sick</b> · ':''}${esc(taskText(p))}</div>
  ${bar('Water',p.thirst)}${bar('Food',p.hunger)}${bar('Energy',p.energy)}${bar('Warmth',p.warmth)}${bar('Health',p.health)}
  <div class="row"><button id="iFollow" class="${follow?'on':''}">${follow?'Following':'Follow'}</button><button id="iClose">Close</button></div>`;
  if(html!==lastInfo&&!infoPress){lastInfo=html;el.innerHTML=html}
}

// ---------- sheet ----------
let sheetTab=null,pendingScen=null;
let followN=0,sheetFocus=null,sheetPress=false,lastTownsHtml='',histFilter='all';
const TLK={all:'All',birth:'Births',death:'Deaths',idea:'Inventions',family:'Families',village:'Settlements',land:'Countries',trade:'Trade',war:'Wars',event:'Events',power:'Your powers',build:'Buildings'};
function historyHtml(){
  histInit();const H=S.hist,P=H.pop.concat([people.length]),V=H.vil.concat([towns.filter(t=>t.founded).length]);
  const mx=Math.max(10,...P),n=P.length,Wc=320,Hc=120,X=k=>n<2?Wc:k/(n-1)*Wc,Y=v=>Hc-4-v/mx*(Hc-14);
  const line=P.map((v,k)=>`${X(k).toFixed(1)},${Y(v).toFixed(1)}`).join(' ');
  const vmx=Math.max(1,...V),vline=V.map((v,k)=>`${X(k).toFixed(1)},${(Hc-4-v/Math.max(8,vmx)*(Hc-14)).toFixed(1)}`).join(' ');
  const inv=S.tl.filter(e=>e.k==='idea').length;
  const ev=S.tl.filter(e=>histFilter==='all'||e.k===histFilter).slice(-60).reverse();
  return `<h4>People over time</h4>
  <svg viewBox="0 0 ${Wc} ${Hc}" class="chart" role="img" aria-label="Population chart, now ${people.length} people">
    <line x1="0" y1="${Y(mx)}" x2="${Wc}" y2="${Y(mx)}" class="gl"/><line x1="0" y1="${Y(0)}" x2="${Wc}" y2="${Y(0)}" class="gl"/>
    <polygon points="0,${Y(0)} ${line} ${X(n-1)},${Y(0)}" class="pa"/><polyline points="${line}" class="pl1"/><polyline points="${vline}" class="pl2"/>
    <text x="4" y="${Y(mx)+12}" class="ct">${mx} people</text></svg>
  <div class="lbl"><span>Day ${(H.from||0)+1}</span><span><b class="k1">People</b> · <b class="k2">Settlements</b></span><span>Day ${S.day+1}</span></div>
  <div class="stats"><span>Now <b>${people.length}</b></span>${[0,1,2].map(k=>{const n=towns.filter(t=>t.founded&&t.stage===k).length;return k&&!n?'':`<span>${['Villages','Towns','Cities'][k]} <b>${n}</b></span>`}).join('')}${S.lands.length?`<span>Countries <b>${S.lands.length}</b></span>`:''}<span>Born <b>${H.born}</b></span><span>Died <b>${H.died}</b></span><span>Inventions <b>${inv}</b></span></div>
  ${war.history(esc)}<h4>Timeline</h4><div class="seg wrap">${Object.keys(TLK).map(k=>`<button data-hf="${k}" class="${histFilter===k?'on':''}">${TLK[k]}</button>`).join('')}</div>
  ${ev.length?`<ul class="tl">${ev.map(e=>`<li class="k-${e.k}"><span>Day ${e.d}</span>${esc(e.txt)}</li>`).join('')}</ul>`:'<p>Nothing here yet.</p>'}`;
}
// what a settlement still needs before it grows into the next thing
function nextStep(t){
  if(t.stage===0)return 'Becomes a town at 20 people with 5 inventions ('+t.pop+' people, '+t.tech.length+' so far)';
  if(t.stage===1){const n=['45 people ('+t.pop+' now)'];if(!has(t,'masonry'))n.push('stone houses');if(!countStruct(t,S_MARKET))n.push('a market');const w=TOWN_DAYS-(S.day-(t.townDay??S.day));if(w>0)n.push(w+' more '+(w===1?'day':'days')+' as a town');return 'Becomes a city with '+nameList(n)}
  const L=landOf(t);if(L)return L.cap===t.id?members(L).length+' places answer to it':'';
  return countStruct(t,S_HALL)?'Can lead a country once other settlements are close enough':'Needs a city hall before it can lead a country';
}
let joinAsk=0;
function placesHtml(){
  const row=t=>`<button class="place" data-town="${t.id}"><span class="dot" style="background:${t.col}"></span><b>${esc(t.name)}</b><span>${t.founded?(isCapital(t)?'Capital':STAGE[t.stage]):'On the move'}</span><em>${t.pop||people.filter(p=>p.town===t).length}</em></button>`;
  const by=a=>a.sort((x,y)=>(isCapital(y)-isCapital(x))||y.stage-x.stage||y.pop-x.pop).map(row).join('');
  let h='';
  for(const L of S.lands){const M=members(L);if(!M.length)continue;h+=`<div class="land" style="border-color:${L.col}"><h5>${esc(L.name)}<span>${M.reduce((a,t)=>a+t.pop,0)} people, since day ${L.born+1}</span></h5><div class="deal">${ages.name(ages.landEra(L))}</div>${gifts.landHtml(L,esc)}${tradeHtml(L)}${by(M)}</div>`}
  h=war.html(esc)+borders.html(esc,joinAsk)+h;
  const free=towns.filter(t=>!t.land);if(free.length)h+=`<h4>${S.lands.length?'On their own':'Settlements'}</h4>${by(free)}`;
  h+=ruins.html(esc);
  if(!S.lands.length)h+='<p>Villages that do well grow into towns, then cities. A city with a hall can bring the settlements around it together into a country.</p>';
  return h;
}
function openSheet(tab,focus){sheetTab=tab;if(M)M.reset();sheetFocus=focus??null;lastTownsHtml='';$('sheet').classList.add('open');renderSheet();if(tab==='towns')$('shBody').scrollTop=0}
function closeSheet(){joinAsk=0;sheetTab=null;$('sheet').classList.remove('open')}
const SCEN=[['wall','Mountain wall','A village with water behind a mountain ridge'],['valley','River valley','A wandering band, rivers and hills'],['islands','Islands','Land scattered across the sea'],['meadow','Dry meadow','No water anywhere. Paint some in'],['random','Surprise me','A random new world']];
function startScenario(k){
  const seed=ri(1,1e9),was={name:planet.here,look:planet.look};sea.clear();
  if(k==='wall')genWall(seed);else if(k==='valley')genValley(seed);else if(k==='islands')genIslands(seed);else if(k==='meadow')genMeadow(seed);else genValley(seed,Math.random()<.6);
  planet.renew(was);if(S.world)redrawAll();farButton();
  const t=towns[0];if(t){cam.x=t.c%W+.5;cam.y=((t.c/W)|0)+.5}else{cam.x=W/2;cam.y=H/2}
  cam.z=Math.max(14,Math.min(CW,CH)/26);if(k==='wall'){cam.x=OX+56;cam.y=OY+40+LY;cam.z=Math.max(7,Math.min(CW/48,CH/40))}
  if(V){turnTo=glide=fly=back=null;cam.yaw=V.DEF_YAW;cam.pitch=V.DEF_PITCH;orbitHint()}
  selectPerson(null);S.paused=false;updTop();save();
}
const WX=[['auto','Auto'],['clear','Clear'],['rain','Rain'],['storm','Storm'],['drought','Heat wave'],['snow','Snow']];
function renderSheet(){
  for(const b of $('tabs').querySelectorAll('[data-tab]'))b.classList.toggle('on',b.dataset.tab===sheetTab);
  const B=$('shBody');
  if(sheetTab==='world'){
    B.innerHTML=`${sea.html(esc)}${ages.html()}${moon.html(esc,in3()?onMoon?'moon':'earth':'',planet.here)}${planet.html(esc)}<h4>Weather</h4><div class="seg">${WX.map(w=>`<button data-wx="${w[0]}" class="${S.wxMode===w[0]?'on':''}">${w[1]}</button>`).join('')}</div>
    <h4>Temperature</h4><div class="lbl"><span>Colder</span><span id="tLbl">${S.tempOff>0?'+':''}${S.tempOff}°</span><span>Hotter</span></div><input id="tOff" type="range" min="-15" max="15" step="1" value="${S.tempOff}">
    <h4>Wildlife</h4><div class="lbl"><span>Fewer deer</span><span>More deer</span></div><input id="deer" type="range" min="0" max="2.5" step=".1" value="${S.deerAmt}">
    <div class="seg"><button id="wolfT" class="${S.wolves?'on':''}">Wolves ${S.wolves?'on':'off'}</button></div>
    <h4>Surprises</h4><div class="seg"><button id="evT" class="${S.events!==false?'on':''}">Surprise events ${S.events!==false?'on':'off'}</button><button id="warT" class="${S.warOn!==false?'on':''}">Wars ${S.warOn!==false?'on':'off'}</button></div>
    <h4>Show on map</h4><div class="seg"><button id="rtT" class="${S.showRoutes?'on':''}">Paths to water</button><button id="plT" class="${S.showPlans?'on':''}">Building plans</button><button id="ldT" class="${S.showLands!==false?'on':''}">Country borders</button>${V?`<button id="v3T" class="${S.flat?'':'on'}">3D view</button>`:''}</div>
    <h4>New world</h4><div class="grid">${SCEN.map(s=>`<button data-scen="${s[0]}" class="${pendingScen===s[0]?'on':''}">${s[1]}</button>`).join('')}</div>
    ${pendingScen?`<p>This replaces ${planet.other?esc(planet.here)+', the planet you are on.'+stays():'your current world.'}</p><div class="row"><button id="scGo" class="on">Start ${esc(SCEN.find(s=>s[0]===pendingScen)[1])}</button><button id="scNo">Keep this one</button></div>${people.length?`<div class="row"><button id="scNuke" class="danger">${ic('nuke')} Nuke this one first</button></div>`:''}`:''}${M?M.sheet():''}`;
    if(M)M.draw($('mvW'));
    for(const b of B.querySelectorAll('[data-sea]'))b.onclick=()=>{const c=sea.act(b.dataset.sea);if(c!==true){selectPerson(null);closeSheet();home();cam.x=c.x;cam.y=c.y;cam.z=Math.max(cam.z,16);chase=c.id;follow='ship'}else renderSheet()};
    for(const b of B.querySelectorAll('[data-ride]'))b.onclick=()=>{const c=ages.ride(b.dataset.ride);if(!c)return renderSheet();selectPerson(null);closeSheet();home();cam.x=c.x;cam.y=c.y;cam.z=Math.max(cam.z,15);chase=c.id;follow='ship'};
    for(const b of B.querySelectorAll('[data-moon]'))b.onclick=()=>{const k=b.dataset.moon;if(k==='go')goMoon();else if(k==='home')goEarth();else{const o=moon.act(k);if(!o)return renderSheet();selectPerson(null);closeSheet();home();cam.x=o.i%W+1;cam.y=((o.i/W)|0)+1;cam.z=Math.max(9,Math.min(cam.z,13));follow=false}};
    for(const b of B.querySelectorAll('[data-far]'))b.onclick=()=>planet.go();
    for(const b of B.querySelectorAll('[data-wx]'))b.onclick=()=>{S.wxMode=b.dataset.wx;if(S.wxMode!=='auto')S.weather=S.wxMode;else rollWeather();renderSheet();updTop()};
    $('tOff').oninput=e=>{S.tempOff=+e.target.value;$('tLbl').textContent=(S.tempOff>0?'+':'')+S.tempOff+'°';updTop()};
    $('deer').oninput=e=>{S.deerAmt=+e.target.value};
    $('wolfT').onclick=()=>{S.wolves=!S.wolves;if(S.wolves&&!animals.some(a=>a.kind==='wolf'))sprinkle(2,'wolf',i=>ter[i]===FO||ter[i]===G);renderSheet()};
    $('evT').onclick=()=>{S.events=S.events===false;renderSheet()};$('warT').onclick=()=>{S.warOn=S.warOn===false;renderSheet()};
    $('rtT').onclick=()=>{S.showRoutes=!S.showRoutes;renderSheet()};$('plT').onclick=()=>{S.showPlans=!S.showPlans;renderSheet()};$('ldT').onclick=()=>{S.showLands=S.showLands===false;renderSheet()};if(V)$('v3T').onclick=()=>{S.flat=!S.flat;renderSheet()};
    for(const b of B.querySelectorAll('[data-scen]'))b.onclick=()=>{pendingScen=b.dataset.scen;renderSheet()};
    if(pendingScen){$('scGo').onclick=()=>{const k=pendingScen;pendingScen=null;closeSheet();startScenario(k)};$('scNo').onclick=()=>{pendingScen=null;renderSheet()};if($('scNuke'))$('scNuke').onclick=()=>{const k=pendingScen;pendingScen=null;closeSheet();const t=towns.filter(t=>t.founded).sort((a,b)=>b.pop-a.pop)[0];askNuke(t?t.c%W+.5:cam.x,t?((t.c/W)|0)+.5:cam.y,k)}}
  }else if(sheetTab==='towns'){
    if(!towns.length){lastTownsHtml='';B.innerHTML='<p>No villages yet. Open Life, pick People and tap the map to drop a band of villagers.</p>';return}
    if(sheetFocus!=null&&!townById(sheetFocus))sheetFocus=null;
    if(sheetFocus==null){const html=placesHtml();if(html!==lastTownsHtml){lastTownsHtml=html;B.innerHTML=html}return}
    const list=[townById(sheetFocus)];
    const html=list.map(t=>{
      const mem=people.filter(p=>p.town===t),wd=wf(t)[t.c],L=landOf(t);
      const ideas=DOMS.map(d=>nextTech(t,d)).filter((x,k,a)=>x&&a.indexOf(x)===k);
      const proj=[];if(hasPlan(t,P_DIG))proj.push(`Tunnel: ${t.pc[P_DIG]} rock tiles left`);if(hasPlan(t,P_BRIDGE))proj.push(`Bridge: ${t.pc[P_BRIDGE]} spans left`);if(hasPlan(t,P_WELL))proj.push('Digging a well');if(hasPlan(t,P_HOUSE))proj.push('Building houses');if(hasPlan(t,P_PAVE))proj.push('Paving trails');if(hasPlan(t,P_FARM))proj.push('Planting fields');if(hasPlan(t,P_GRAN))proj.push('Building a granary');if(hasPlan(t,P_DOCK))proj.push('Building a dock');if(hasPlan(t,P_WALL))proj.push(`Palisade: ${t.pc[P_WALL]} posts left`);if(hasPlan(t,P_TEMPLE))proj.push('Building a temple');if(hasPlan(t,P_MARKET))proj.push('Building a market');if(hasPlan(t,P_HALL))proj.push('Building a city hall');if(hasPlan(t,P_PALACE))proj.push('Building a palace');if(hasPlan(t,P_CWALL))proj.push(`City wall: ${t.pc[P_CWALL]} stones left`);if(hasPlan(t,P_UP))proj.push('Improving houses');for(const[p,k]of ages.LIST)if(hasPlan(t,p))proj.push(JOBS[k]);for(const q of ages.lines)if(q.n<q.p.length&&(q.a===t.id||q.b===t.id))proj.push('Railway to '+(townById(q.a===t.id?q.b:q.a)||{name:'?'}).name+': '+(q.p.length-q.n)+' tiles left');
      return `<div class="row" style="margin-top:4px"><button data-all="1">All places</button><button data-go="${t.c}">Go there</button></div>
      <div class="town"><h5><span class="dot" style="background:${t.col}"></span>${esc(t.name)}${t.founded?'':' (on the move)'}</h5>
      ${t.founded?`<div class="stats"><span>${STAGE[t.stage]}${L?(L.cap===t.id?', capital of ':' in ')+`<b style="color:${L.col}">${esc(L.name)}</b>`:''}</span><span>${ages.name(ages.era(t))}</span></div><div class="stats">${esc(nextStep(t))}</div>`:''}
      <div class="stats"><span>People <b>${mem.length}</b>/${t.cap}</span><span>Food <b>${Math.floor(t.food)}</b></span><span>Wood <b>${Math.floor(t.wood)}</b></span><span>Stone <b>${Math.floor(t.stone)}</b></span>${has(t,'pottery')?`<span>Water jugs <b>${Math.floor(t.water)}</b></span>`:''}</div>
      <div class="stats">${!t.founded?'':wd===Infinity?'<span class="warn">No way to reach water</span>':`<span>Walk to water <b>${Math.round(wd)}</b> steps</span>`}</div>
      ${doom.townHtml(t)}${war.townHtml(t)}${townTrade(t)}
      ${t.tech.length?`<div class="chips">${t.tech.map(id=>`<span class="chip">${esc(TECHBY[id].name)}</span>`).join('')}</div>`:''}
      ${ideas.length?'<div style="font-size:14px;color:var(--dim);margin-top:6px">Working out</div>'+ideas.map(x=>`<div class="idea">${esc(x.name)} <span style="color:var(--dim)">· ${esc(x.what)}</span><i><b style="width:${Math.min(100,Math.round((t.prog[x.id]||0)/x.cost*100))}%"></b></i></div>`).join(''):''}
      ${proj.length?`<div class="stats" style="margin-top:6px">${proj.map(esc).join(' · ')}</div>`:''}
      ${t.log.length?`<ul class="log">${t.log.map(l=>`<li>${esc(l)}</li>`).join('')}</ul>`:''}</div>`}).join('');
    if(html!==lastTownsHtml){lastTownsHtml=html;B.innerHTML=html}
  }else if(sheetTab==='hist'){
    const html=historyHtml();if(html!==lastTownsHtml){lastTownsHtml=html;B.innerHTML=html}
  }else{
    B.innerHTML=howTo();
  }
}
const howTo=()=>`<h4>Watching</h4><p>Villagers get thirsty, hungry, tired and cold, and decide for themselves what to do about it. Tap a villager to see what they are thinking and follow them. The dashed line from each village shows the way its people walk to water.</p>
    <h4>Shaping the world</h4><p>Tap Land at the bottom, pick mountains, water, forests, hills, plains, sand or berries, and drag on the map to paint. Tap Size to change how much you paint at once: a circle on the map shows how big it is. It works for land, berries and floods. Undo takes back your last strokes. Life drops in people, deer and wolves. Tap a village to see how it is doing.</p>
    <h4>Powers</h4><p>Pick a power and tap the map. Lightning, floods and earthquakes strike at once. What a power breaks stays broken for a while: burnt houses stand as black shells until people mend them, the ground stays scorched for weeks and the place has fewer births and less food. Meteor leaves a crater and star iron. Twister wanders and tears down what it meets. Volcano raises a mountain that pours lava, and in time its ash makes berries grow. Dragon burns a village street by street. Aliens bring a mother ship with a great ray, and saucers that beam people up. About half of them come home. People with spears or blasting powder fight back and can bring them down, but not quickly. Time slows down while any of these is happening. Play has to be running to watch.</p>
    <h4>Plague</h4><p>A plague hangs over the spot you tap for about 20 days as a green mist. Whoever walks in can catch it, many of them die, and travelers carry it home to other places. Those who live through it are safe from it for a long time. Bless a village or send Spring to clear the air and heal the sick.</p>
    <h4>Ending a world</h4><p>Nuke is the last of the powers. Tap where it should fall, then press Launch the nuke. Nothing is left, even the ice at the poles melts, and you can pick the next world right away, look around, or undo it. If you stay, the ground turns green and the ice freezes over again in a month or two. When you start a new world from the World menu you can also nuke the old one first.</p>
    <h4>Gifts</h4><p>Pick a gift and tap a village. Rain and blessings work at once, and Spring regrows the land and heals people. Gold, Sage and Hero lift a whole country for about 12 days. Gold also fills in for a bad harvest, keeps food from spoiling and has the trash carried off. A Sage starts with the idea that a place needs most. A country that likes its neighbors sends people over with carts, ideas or healing, and that neighbor may pass it on. A country that has fallen out with a neighbor, or is simply bold, sends raiders instead, and a won battle can take a village. The list of places says who would help and who would invade, so you can bring two countries closer or stir up trouble first. A festival cools old quarrels.</p>
    <h4>Ruins</h4><p>When a place empties, its buildings stay behind. They fall apart over the seasons, the fields turn to grass and young trees grow in the streets. Living villages nearby come for the stones. Now and then settlers move into old ruins that still have water, mend a few houses and use the old name again. Zoom in and tap a ruin to see whose it was.</p>
    <h4>Across the sea</h4><p>A place that knows boats and has at least 16 people can send a ship. Tap Send a ship in World, or wait: a busy land sends one by itself in time. Up to 10 settlers go aboard with food and wood and sail to a far coast, where they found a new place. You can watch the whole trip: tap Follow a ship in World. All of the globe moves on together, so the new land grows while you look elsewhere. Later ships bring more people and ideas.</p>
    ${V?`<h4>Looking around in 3D</h4><p>Tap the round compass button to turn the view a quarter, so four taps go all the way round. Hold it for a moment to straighten the view. You can also drag it: sideways spins, up and down tilts. With two fingers you can move, pinch to zoom and twist to spin, whichever tool is picked. Tap Look to move with one finger, and give the map a flick to keep it turning. To go back to the flat map, or save battery, turn off 3D view in World.</p>`:'<h4>Looking around</h4><p>Drag with two fingers to move and pinch to zoom, or tap Look to move with one finger.</p>'}
    <h4>How they solve problems</h4><p>Busy routes wear into trails, and trails are faster. Struggles give them ideas: long walks for water lead to clay jugs, then picks for tunnels, wells and blasting powder. Hunger leads to spears, fishing and farming. Crowding sends settlers off to found new villages, and the world has room for about 1,200 people. If water is cut off completely, they drink rain, dig through, or leave to find water. Spoiling food leads to granaries, wolf attacks to palisades, fishing to boats, and big villages build temples.</p>
    <h4>Hard times</h4><p>Life pushes back, and people find their own ways out. The trouble that hurts most is what they think about most, so a struggling place works out the answer sooner. They get through without you, only slower.</p>
    <h4>Trees</h4><p>A tree that is cut down is gone, and only a stump is left. It takes most of a year before a young tree has come up and grown tall enough to cut, so a busy village clears its own woods and has to walk further and further for wood. Long walks for wood lead to tree planting: from then on people leave a young tree wherever they cut one down. Spring brings the stumps back at once.</p>
    <h4>Sea water</h4><p>The sea is salty and makes people ill if they drink it. Rivers, lakes and wells are fresh, and show in a lighter blue. A place that has only the sea learns to boil it over a fire and catch the steam, which is slow and burns wood. A blessing makes the sea safe for a village for 6 days, and rain helps too.</p>
    <h4>Tired fields and bad harvests</h4><p>A field that is planted again and again turns pale and gives less food. In time farmers learn to let some fields rest under clover, and later to change what they plant. Some years the harvest fails in one part of the world and not in another. Places that stored food or have friends to trade with come through best. Food that is not in a granary spoils faster.</p>
    <h4>Hunting and fishing</h4><p>Deer and fish run out when a place takes too many, and they come back only when it eases off. People learn to leave the young ones alone.</p>
    <h4>Trash</h4><p>From about 18 people on, a place throws away more than rots, and heaps pile up in and around it. Trash makes people sick, slows new ideas and takes up good land. First they learn to carry it to a dump, and much later to use it again as wood and stone.</p>
    <h4>Smoke</h4><p>Factories and steam engines put a brown haze over a city, and people there get sick more often until the country works out cleaner power.</p>
    <h4>Satellites</h4><p>A country with planes can put satellites up, and you can see them circle the globe. Old ones stay up there as junk. The more junk there is, the more likely a Moon rocket is hit and has to turn back for repairs. After a few hits people build sweepers that clear the sky.</p>
    <h4>Towns, cities and countries</h4><p>A village that reaches 20 people and knows 5 inventions becomes a town, with paved streets, a market and bigger houses. At 45 people it becomes a city, with tall houses, a city hall and in time a stone wall. A city can then join the settlements around it into a country with its own name, color and border, and its capital builds a palace. More villages join as the years go by. Settlers who end up far from their capital are on their own, and can found a new country when they have grown. Tap the house button at the top for a list of every place and what each one needs to grow.</p>
    <h4>Ages</h4><p>A town that builds in stone can work out iron: better tools, windmills that make a harvest go further, armor and castles. From there only a city can start the steam age, with factories, brick houses, railways between the cities of a country and steamships that cross the sea twice as fast. Then comes electric light, with a power station that lights the streets at night, tower blocks, hospitals, cars on the paved roads and planes. Each country gets there in its own time, and struggles decide what it thinks of next. A country at war thinks of armor, a hungry one of windmills. One can run trains while its neighbor still carries spears, and that shows when they fight. Inside a country a railway spreads new ideas faster, and traders carry a little of what they saw across the border. The list of places says which age each country is in. In World you can follow a train or a plane.</p>
    <h4>Trade</h4><p>Once there are two countries, their towns and cities send traders with a cart, or a boat where there is no way over land, to places in the other country. They take what the other place is short of and bring something back, so a city cut off from food, wood or water can be kept going by its neighbors. Towns near mountains cut stone, and stone makes walls, halls and tall houses go up faster. A place with steady trade also builds and learns faster. In the list of places, tap Follow a trader to go along.</p>
    <h4>Neighbors</h4><p>When two countries grow until they touch, both send messengers to the border. After that they get closer or colder: trade, weddings and facing aliens or a dragon together help, while crowding and hunger hurt. Good friends become allies, hold a feast with fireworks and trade more. In time allies can join into one country. If they fall out over land, trade stops and people march to the border to shout and shove. Nobody dies in these quarrels unless they turn into a war, but the winner pushes the border back, and a small village can change sides. They make peace after a while. The list of places shows how each pair is getting on, and you can bring them closer, stir up trouble or join allies yourself. A mark on the map shows where it is happening: gold rings for allies, red spears for a quarrel.</p>
    <h4>Wars</h4><p>A quarrel that goes on for too long can turn into a war. Allies may join in on either side. An army gathers at one place, marches across the land under its flags and fights for the next one, while its people run out to defend it. People die in wars. A side that wins a battle can take the place, even a city or a capital. Houses and walls are left broken until they are repaired, fields are trampled, and for some weeks there are fewer births, less food and fewer traders. A war ends when one side has lost its will to go on, and you can make peace yourself in the list of places. You can also start a war there between two countries that have fallen out. History keeps a list of every war. To live without them, turn wars off in World.</p>
    <h4>The globe</h4><p>The world is round. Keep going east or west and you come back to where you started, and there is ice at the top and the bottom. Tap the globe button to see the whole world from space, drag or flick it to spin it, and pinch in on any spot to come down to its streets. Tap the globe button again to go back to where you were. The map button opens a small map of the world. Tap anywhere on it to go there.</p>
    ${V?`<h4>The Moon</h4><p>The Moon hangs beside the globe. A country that flies planes can work out rockets, build a launch pad outside a lit city and send two people up. They stay there for good, and every rocket after that adds something to their base: a dome, solar panels, a greenhouse, a garden under glass. Children are born there too. To go and look, tap the Moon beside the globe, or tap Go to the Moon in World. Tap a base to see who lives in it, and tap the Earth in the sky or Back to Earth to come home. Time runs on in both places.</p>`:''}
    <h4>Another planet</h4><p>A country with a big base on the Moon can work out starships and build one up there. It takes about six days. Then settlers fly off, find a new planet and give it a name. From then on the yellow button takes you there. They start from the beginning with simple tools, on land nobody has seen, under another sky. The planet you leave rests just as it is and does not move on until you come back with the same button. A later starship brings more people. The new planet has a Moon of its own, so its people can send a starship back one day. If you nuke a planet, you can go on with the other one.</p>
    <h4>Families</h4><p>Villagers pair up and have children, who play near their parents and take after them. Each person has one or two traits, like Brave or Lazy, that change how they live. Tap a name on a person's card to jump to their family.</p>
    <h4>History</h4><p>The History tab charts how many people there are and keeps a timeline of births, deaths, inventions and surprises. Turn surprise events off in World.</p>
    <h4>Try this</h4><p>In Mountain wall, close the gap at the bottom of the ridge with the Mountain tool and watch what they do. Or paint a river through the middle of a village.</p>
    <h4>Time</h4><p>Use the arrows at the top to slow down or speed up time, and the pause button to freeze it. Your world is saved ${APP?'on this phone':'in this browser'} as you play.</p>`;
for(const b of $('tabs').querySelectorAll('[data-tab]'))b.onclick=()=>openSheet(b.dataset.tab);
$('shBody').addEventListener('click',e=>{const h=e.target.closest&&e.target.closest('[data-hf]');if(h){histFilter=h.dataset.hf;lastTownsHtml='';renderSheet();return}
  const w=e.target.closest&&e.target.closest('[data-town],[data-all]');if(w){sheetFocus=w.dataset.town?+w.dataset.town:null;lastTownsHtml='';sheetPress=false;renderSheet();$('shBody').scrollTop=0;return}
  const tr=e.target.closest&&e.target.closest('[data-trader],[data-tp]');if(tr){sheetPress=false;let p=null;if(tr.dataset.tp)p=byId(+tr.dataset.tp);else{const L=S.lands.find(q=>q.id===+tr.dataset.trader),a=L?tradersOf(L):[];p=a.length?a[(followN++)%a.length]:null}
    if(p&&p.trip){closeSheet();home();cam.x=p.x;cam.y=p.y;cam.z=Math.max(cam.z,16);selectPerson(p)}else{lastTownsHtml='';renderSheet()}return}
  const ti=e.target.closest&&e.target.closest('[data-tie]');if(ti){sheetPress=false;const k=+ti.dataset.tie,w=ti.dataset.do;if((w==='join'||w==='war')&&joinAsk!==k){joinAsk=k;lastTownsHtml='';renderSheet();return}
    joinAsk=0;const r=borders.byKey(k),at=r?r.spot:-1;if(borders.nudge(k,w)&&at>=0){closeSheet();home();cam.x=at%W+.5;cam.y=((at/W)|0)+.5;cam.z=Math.max(cam.z,14);follow=false}else{lastTownsHtml='';renderSheet()}return}
  const pe=e.target.closest&&e.target.closest('[data-peace]');if(pe){sheetPress=false;war.calm(+pe.dataset.peace);lastTownsHtml='';renderSheet();return}
  const b=e.target.closest&&e.target.closest('[data-go]');if(!b)return;const c=+b.dataset.go;home();cam.x=c%W+.5;cam.y=((c/W)|0)+.5;cam.z=Math.max(cam.z,14);follow=false;closeSheet()});
$('sheet').addEventListener('pointerdown',()=>{sheetPress=true});
$('info').addEventListener('pointerdown',()=>{infoPress=true});
$('info').addEventListener('click',e=>{const b=e.target.closest&&e.target.closest('button');infoPress=false;if(!b)return;
  if(b.id==='iFollow'){follow=!follow;lastInfo='';renderInfo()}else if(b.id==='iClose')selectPerson(null);else if(b.dataset.pid){const q=byId(+b.dataset.pid);if(q)selectPerson(q)}});
for(const ev of['pointerup','pointercancel'])addEventListener(ev,()=>{setTimeout(()=>{sheetPress=false;infoPress=false},250)});
$('shClose').innerHTML=ic('close');$('shClose').onclick=closeSheet;

// ---------- overview map ----------
const MINI=$('mini'),mctx=MINI.getContext('2d');let mimg=null,miniOn=false;
MINI.width=W;MINI.height=H;
const MCOL=[[118,176,84],[52,104,56],[150,160,96],[132,134,142],[70,140,196],[222,204,150],[96,84,74],[150,108,66],[140,132,122],[176,138,70]];
const hex=c=>[1,3,5].map(k=>parseInt(c.slice(k,k+2),16));
function drawMini(){
  if(!miniOn)return;const own1=LK!==PVLooks[0],MC=own1?MCOL.map((c,k)=>k===4?LK.sea[1].map((v,e)=>(v*.6+LK.sea[0][e]*.4)*255):k<6?LK.pal[k]:c):MCOL;mimg=mimg||mctx.createImageData(W,H);const d=mimg.data,lc=[];for(const L of S.lands||[])lc[L.id]=hex(L.col);
  for(let i=0;i<N;i++){let [a,b,c]=MC[ter[i]];const o=own[i],q=o&&lc[o];
    if(road[i]===2){a=205;b=191;c=156}
    if(q){const edge=own[ea(i)]!==o||own[we(i)]!==o||(i>=W&&own[i-W]!==o)||(i<N-W&&own[i+W]!==o),k=edge?.95:.4;a+=(q[0]-a)*k;b+=(q[1]-b)*k;c+=(q[2]-c)*k}
    d[i*4]=a;d[i*4+1]=b;d[i*4+2]=c;d[i*4+3]=255}
  mctx.putImageData(mimg,0,0);
  for(const t of towns){if(!t.founded)continue;const x=t.c%W+.5,y=((t.c/W)|0)+.5,s=[2.2,3.4,4.8][t.stage];mctx.fillStyle='#10221d';mctx.beginPath();mctx.arc(x,y,s+1.2,0,7);mctx.fill();mctx.fillStyle=isCapital(t)?'#ffd84a':'#fff';mctx.beginPath();mctx.arc(x,y,s,0,7);mctx.fill()}
  for(const p of people)if(p.trip){const c=p.town?flagCol(p.town):'#fff';if(p.path&&p.pi<p.path.length){mctx.strokeStyle=c;mctx.globalAlpha=.8;mctx.lineWidth=1;mctx.setLineDash([2,2]);mctx.beginPath();mctx.moveTo(p.x,p.y);let lx=p.x;for(let k=p.pi+3;k<p.path.length;k+=4){const x=p.path[k]%W+.5,y=((p.path[k]/W)|0)+.5;if(Math.abs(x-lx)>W/2)mctx.moveTo(x,y);else mctx.lineTo(x,y);lx=x}mctx.stroke();mctx.setLineDash([]);mctx.globalAlpha=1}
    mctx.fillStyle='#10221d';mctx.fillRect(p.x-1.8,p.y-1.8,3.6,3.6);mctx.fillStyle=c;mctx.fillRect(p.x-1.1,p.y-1.1,2.2,2.2)}
  for(const s of S.ships||[])if(!s.land){mctx.fillStyle='#10221d';mctx.beginPath();mctx.arc(s.x,s.y,3.6,0,7);mctx.fill();mctx.fillStyle='#ffd84a';mctx.beginPath();mctx.arc(s.x,s.y,2.4,0,7);mctx.fill()}
  // where you are looking
  for(const at of[cam.x-W,cam.x,cam.x+W]){mctx.save();mctx.translate(at,cam.y);if(in3())mctx.rotate(-(cam.yaw||0));const w=Math.min(W*.42,CW/cam.z),h=Math.min(H*.96,CH/cam.z*(in3()?1.35:1));mctx.lineWidth=2.6;mctx.strokeStyle='rgba(10,24,21,.6)';mctx.strokeRect(-w/2,-h/2,w,h);mctx.lineWidth=1.5;mctx.strokeStyle='#fff';mctx.strokeRect(-w/2,-h/2,w,h);mctx.restore()}
}
function veil(txt){const v=$('veil');v.textContent=txt;v.classList.add('on');return()=>v.classList.remove('on')}
function showMini(v){miniOn=v;MINI.style.display=v?'block':'none';$('bMap').classList.toggle('on',v);drawMini()}
$('bSea').innerHTML=ic('planet');$('bSea').onclick=()=>{ask('');planet.go()}; // there once another planet has been found
$('bHome').innerHTML=ic('world')+'Back to Earth';$('bHome').onclick=goEarth;$('bGlobe').innerHTML=ic('world');$('bGlobe').onclick=seeWorld;
$('bMap').innerHTML=ic('map');$('bMap').onclick=()=>showMini(!miniOn);
{let on=false;const go=e=>{const q=MINI.getBoundingClientRect();cam.x=clamp((e.clientX-q.left)/(q.width||1)*W,0,W);cam.y=clamp((e.clientY-q.top)/(q.height||1)*H,0,H);follow=false;drawMini()};
  MINI.addEventListener('pointerdown',e=>{e.preventDefault();on=true;try{MINI.setPointerCapture(e.pointerId)}catch(_){}go(e)});
  MINI.addEventListener('pointermove',e=>{if(on)go(e)});for(const k of ['pointerup','pointercancel'])MINI.addEventListener(k,()=>{on=false})}

// ---------- top bar ----------
const SPEEDS=[.5,1,2,4,8,16,32];
function updTop(){
  $('bPause').innerHTML=ic(S.paused?'play':'pause');$('bPause').classList.toggle('on',S.paused);
  $('spd').textContent=(S.speed<1?'½':S.speed)+'×';
  const h=Math.floor(S.time),m=Math.floor((S.time-h)*60/15)*15;
  $('dayLbl').textContent=`Day ${S.day+1} · ${String(h).padStart(2,'0')}:${String(m).padStart(2,'0')}`;
  const wn={clear:'Clear',rain:'Rain',storm:'Storm',drought:'Heat wave',snow:'Snow'}[S.weather];
  $('wxLbl').textContent=`${SEASONS[season()]} · ${wn} · ${Math.round(temp())}°C · ${people.length} people`;
}
function togglePause(){S.paused=!S.paused;updTop()}
function faster(){const k=SPEEDS.indexOf(S.speed);S.speed=SPEEDS[Math.min(SPEEDS.length-1,k+1)];S.paused=false;updTop()}
function slower(){const k=SPEEDS.indexOf(S.speed);S.speed=SPEEDS[Math.max(0,k-1)];updTop()}
$('bPause').onclick=togglePause;$('bFast').innerHTML=ic('plus');$('bSlow').innerHTML=ic('minus');$('bFast').onclick=faster;$('bSlow').onclick=slower;
$('bMenu').innerHTML=ic('world');$('bMenu').onclick=()=>sheetTab==='world'?closeSheet():openSheet('world');
$('bTowns').innerHTML=ic('town');$('bTowns').onclick=()=>sheetTab==='towns'?closeSheet():openSheet('towns');

// ---------- save / load ----------
// Each array is squeezed to one byte a tile, and runs of the same value are counted instead of repeated
let bk=.2;const ARR=()=>({ter:[ter,1],wear:[wear,1],road:[road,1],trailSt:[trailSt,1],bush:[bush,1],berry:[berry,60],woodA:[woodA,200],fish:[fish,80],fire:[fire,30],burn:[burn,bk],plan:[plan,1],planTown:[planTown,0],
  struct:[struct,1],structTown:[structTown,0],crop:[crop,200],cropSt:[cropSt,1],prog:[prog,9],houseLvl:[houseLvl,1],berrySt:[berrySt,1],floodT:[floodT,4],floodOrig:[floodOrig,1],stump:[stump,1],tired:[tired,1],junk:[junk,1]});
function u8to64(u){let s='';for(let i=0;i<u.length;i+=0x8000)s+=String.fromCharCode.apply(null,u.subarray(i,i+0x8000));return btoa(s)}
function from64(s){const b=atob(s),u=new Uint8Array(b.length);for(let i=0;i<b.length;i++)u[i]=b.charCodeAt(i);return u}
function unb64(s,T){return new T(from64(s).buffer)}
const RLB=new Uint8Array(N*2+8);
function pack(a,k,slot){
  const u=new Uint8Array(N);for(let i=0;i<N;i++){const v=k?Math.round(a[i]*k):(slot.get(a[i])||0);u[i]=v<0?0:v>255?255:v}
  let n=0;for(let i=0;i<N&&n<N;){let j=i+1;while(j<N&&j-i<256&&u[j]===u[i])j++;RLB[n++]=u[i];RLB[n++]=j-i-1;i=j}
  return n<N?'r'+u8to64(RLB.subarray(0,n)):'b'+u8to64(u);
}
function unpack(s,a,k,ids,n){
  let u=from64(s.slice(1));if(s[0]==='r'){const o=new Uint8Array(n);let p=0;for(let i=0;i+1<u.length;i+=2){o.fill(u[i],p,p+u[i+1]+1);p+=u[i+1]+1}if(p!==n)throw 0;u=o}
  if(u.length!==n)throw 0;
  for(let i=0;i<n;i++)a[i]=k?u[i]/k:(u[i]?ids[u[i]-1]??-1:-1);
}
// what every new person or animal starts with is left out of a save and filled in again on opening
const NOBODY=asPerson({}),NOTHING=asAnimal({}),ALWAYS={id:1,x:1,y:1,ti:1,town:1};
function lean(o,base){for(const k in o)if(!ALWAYS[k]&&o[k]===base[k])delete o[k];return o}
const tidy=(k,v)=>typeof v==='number'&&!Number.isInteger(v)?Math.round(v*1000)/1000:v;
function serialize(){
  const A=ARR(),arr={},slot=new Map([...towns.map(t=>t.id),...ruins.list.map(r=>-1-r.id)].map((o,k)=>[o,k+1]));for(const k in A)arr[k]=pack(A[k][0],A[k][1],slot);
  return {v:2,bk,w:W,h:H,S:{...S},arr,towns:towns.map(t=>({...t,hf:null,route:null,si:null,pl:null,mem:null,fd:0,ft:0})),
    people:people.map(p=>lean({...p,town:towns.indexOf(p.town),task:null,path:null,nx:-1,far:0,act:p.act==='sleep'?'':p.act,trip:p.trip},NOBODY)),
    animals:animals.map(a=>lean({...a,target:null},NOTHING)),graves,cam:{...(onMoon&&earthCam||cam)},clouds,sky:sky.save(),far:planet.kept};
}
const OLD=[['ter',Uint8Array],['wear',Float32Array],['road',Uint8Array],['trailSt',Uint8Array],['bush',Uint8Array],['berry',Float32Array],['woodA',Float32Array],['fish',Float32Array],['fire',Float32Array],['burn',Float32Array],['plan',Uint8Array],['planTown',Int16Array],
  ['struct',Uint8Array],['structTown',Int16Array],['crop',Float32Array],['cropSt',Uint8Array],['prog',Float32Array],['houseLvl',Uint8Array],['berrySt',Uint8Array]];
// Worlds from before the globe were flat, in three sizes. Where each one sits on the globe: how wide and high it was, and where its corner goes.
const FLAT=[{w:OW,h:OH,x:OX,y:OY+LY},{w:PW,h:PH,x:PX,y:PY+LY},{w:LW,h:LH,x:0,y:LY}],flatOf=d=>d.v===1?FLAT[0]:FLAT.find(q=>q.w===d.w&&q.h===d.h);
// An older world can have a second land across the sea, squeezed inside its save. It has to be unpacked before the world is opened, because both lands go on the same globe.
async function prepare(d){
  if(d&&d.w!==W&&d.sea&&typeof d.sea.rest==='string'&&d.other===undefined)try{d.other=JSON.parse(await unsqueeze(d.sea.rest))}catch(_){d.other=null}
  return d}
// Reads a save into plain lists, with every spot on the map counted the way the globe counts them
function readWorld(d,half){
  if(!d||!d.arr||!Array.isArray(d.towns)||!Array.isArray(d.people)||!Array.isArray(d.animals))return null;
  const first=d.v===1,F=flatOf(d),got={};if(!first&&(d.v!==2||!F&&(d.w!==W||d.h!==H)))return null;const n=F?F.w*F.h:N,st={...d.S};
  if(first){for(const[k,T]of OLD){const v=unb64(d.arr[k],T);if(v.length!==n)return null;got[k]=v}
    if(d.arr2)try{const a=unb64(d.arr2.floodT,Float32Array),b=unb64(d.arr2.floodOrig,Uint8Array);if(a.length===n&&b.length===n){got.floodT=a;got.floodOrig=b}}catch(_){}else st.floods=0}
  else{const ids=[...d.towns.map(t=>t.id),...(Array.isArray(st.ruins)?st.ruins:[]).map(r=>r&&r.id>0?-1-r.id:-1)],A=(bk=d.bk||4,ARR());bk=.2;for(const k in A){if(d.arr[k]===undefined&&(k==='stump'||k==='tired'||k==='junk'))continue;got[k]=new A[k][0].constructor(n);unpack(d.arr[k],got[k],A[k][1],ids,n)}}
  const mx=F?F.x+(half?LW:0):0,my=F?F.y:0,mt=i=>!F||!(i>=0)?i:idx(i%F.w+mx,((i/F.w)|0)+my),mv=q=>({...q,x:wx(q.x+mx),y:q.y+my}),list=a=>Array.isArray(a)?a:[];
  const o={F,first,half,mx,my,got,st,towns:d.towns.map(t=>({stage:0,land:0,...t,c:mt(t.c)})),people:d.people.map(p=>({...mv(p),ti:mt(p.ti),home:mt(p.home),trip:p.trip?{...p.trip,x:mt(p.trip.x)}:null,farT:0})),
    animals:d.animals.map(a=>({...mv(a),ti:mt(a.ti),tx:first?-1:a.tx>=0?wx(a.tx+mx):-1,ty:first?-1:a.ty>=0?a.ty+my:-1})),
    graves:list(d.graves).filter(g=>g&&g.t>0).map(mv),clouds:list(d.clouds).map(mv),cam:{...d.cam},sky:F?[]:d.sky,sea:d.sea,come:[]};
  if(F){o.cam.x=(o.cam.x||0)+mx;o.cam.y=(o.cam.y||0)+my;
    st.ties=list(st.ties).filter(r=>r).map(r=>({...r,spot:mt(r.spot),g:r.g?{...r.g,s:mt(r.g.s)}:null}));st.ruins=list(st.ruins).filter(r=>r).map(r=>({...r,c:mt(r.c)}));
    st.dmg=list(st.dmg).filter(Array.isArray).map(q=>[mt(q[0]),...q.slice(1)]);st.pl=list(st.pl).filter(z=>z).map(mv);st.wars=list(st.wars).filter(w=>w).map(w=>w.A?{...w,A:{...w.A,s:mt(w.A.s)}}:w);
    for(const p of o.people)if(p.held){p.held=0;p.up=0}
    // ships that were under way make for the nearest place to land, and those still taking people aboard let them off again
    for(const s of list(st.ships))if(s&&Array.isArray(s.ppl)&&s.ppl.length)o.come.push({v:s,half:s.st==='out'?1-half:half,to:s.st==='load'?s.from:0});st.ships=[];
    for(const p of o.people)if(p.trip&&p.trip.k==='ship')p.trip=null}
  return o}
// The second land joins the first one: its places, countries and people get numbers that nobody else has
function joinWorld(o,b){
  const S1=o.st,S0=b.st,dd=(S0.day|0)-(S1.day|0),num=v=>+v||0,L=k=>{for(const s of[S0,S1])if(!Array.isArray(s[k]))s[k]=[]},max=a=>a.reduce((m,v)=>Math.max(m,num(v)),0);
  const dt=Math.max(num(S0.nextTown),1+max([...b.towns,...(S0.ruins||[])].map(t=>t.id))),dp=Math.max(num(S0.nextId),1+max([...b.people,...b.animals].map(p=>p.id))),T=i=>i>0?i+dt:i,P=i=>i?i+dp:i;
  for(const k of['lands','ties','trade','boons','ruins','wars','wlog','dmg','pl','tl'])L(k);
  const lm=new Map(),used=new Set(S0.lands.map(q=>q.id)),cols=S0.lands.map(q=>q.col);for(const q of S1.lands){let id=1;while(used.has(id))id++;used.add(id);lm.set(q.id,id);const col=cols.includes(q.col)?pickCol(LCOL,cols):q.col;cols.push(col);S0.lands.push({...q,id,col,cap:T(q.cap)})}
  const M=i=>lm.get(i)||0,on=(r,...K)=>{for(const k of K)if(isFinite(r[k])&&r[k]!==null)r[k]+=dd;return r},pair=r=>{const a=M(r.a),c=M(r.b);return a&&c?a<c?{...r,a,b:c}:{...r,a:c,b:a,...(r.ab?{ab:r.ba,ba:r.ab}:{}),...(r.shift?{shift:-r.shift}:{})}:null};
  for(const t of o.towns){t.id=T(t.id);t.land=M(t.land);if(t.old)t.old=T(t.old);on(t,'born','townDay','cityDay','lastSplit','tunT','brT','aidDay','scar');for(const k of['jobFail','failN','noRipe','noFish','noBerry','noRock'])delete t[k]}
  for(const r of S1.ties){const q=pair(r);if(q)S0.ties.push(on({...q,g:null},'since','last','ask','nd','od'))}
  for(const r of S1.trade){const q=pair(r);if(q)S0.trade.push(on(q,'day','last'))}
  for(const r of S1.boons)if(M(r.land))S0.boons.push(on({...r,land:M(r.land),town:T(r.town),todo:[]},'day','until'));
  for(const r of S1.ruins)S0.ruins.push(on({...r,id:T(r.id)},'born','day'));
  if(!S0.wars.length)for(const w of S1.wars)if(Array.isArray(w.s)&&Array.isArray(w.who))S0.wars.push(on({...w,id:P(w.id),s:w.s.map(a=>a.map(M)),who:w.who.map(M),took:[],A:null},'day'));
  S0.wlog=[...S1.wlog,...S0.wlog];for(const q of S1.dmg)S0.dmg.push([q[0],num(q[1])+dd]);
  const hrs=dd*24+num(S0.time)-num(S1.time);for(const z of S1.pl)S0.pl.push({...z,t0:num(z.t0)+hrs});if(S1.plg)S0.plg=S0.plg||{...S1.plg,t0:num(S1.plg.t0)+hrs,seen:(S1.plg.seen||[]).map(T)};
  S0.tl=[...S1.tl.filter(e=>e&&!S0.tl.some(q=>q.d===e.d&&q.txt===e.txt)),...S0.tl].sort((a,c)=>a.d-c.d||(a.h||0)-(c.h||0));if(S1.hist&&S0.hist){S0.hist.born=num(S0.hist.born)+num(S1.hist.born);S0.hist.died=num(S0.hist.died)+num(S1.hist.died)}
  S0.seen={...(S1.seen||{}),...(S0.seen||{})};const n=b.towns.length;
  for(const p of o.people){p.id=P(p.id);p.partner=P(p.partner);p.parents=(p.parents||[]).map(P);p.kids=(p.kids||[]).map(P);p.trip=null;p.carry=null;if(p.town>=0)p.town+=n}
  for(const a of o.animals)a.id=P(a.id);for(const c of o.come)c.to=T(c.to);
  for(const k of['structTown','planTown']){const a=o.got[k];for(let i=0;i<a.length;i++)a[i]=a[i]>=0?a[i]+dt:a[i]<-1?a[i]-dt:a[i]}
  b.towns.push(...o.towns);b.people.push(...o.people);b.animals.push(...o.animals);b.graves.push(...o.graves);b.clouds.push(...o.clouds);b.come.push(...o.come);
  S0.nextTown=dt+Math.max(num(S1.nextTown),1+max([...o.towns.map(t=>t.id-dt),...S1.ruins.map(r=>r.id)]));S0.nextId=dp+Math.max(num(S1.nextId),1+max([...o.people,...o.animals].map(p=>p.id-dp)))}
// Opens a saved world. An older, flat one keeps its land and people just as they were and becomes one side of the globe.
function deserialize(d){
  try{
    if(!d)return false;const sq=d.w!==W&&d.sea&&typeof d.sea==='object'?d.sea:null;if(sq&&typeof sq.rest==='string'&&d.other===undefined)return false; // prepare() has to come first
    const at=sq&&sq.at===1?1:0,b=readWorld(d,at),o=b&&sq&&d.other?readWorld(d.other,1-at):null;if(!b)return false;if(o&&!o.F)return false;
    const F=b.F,first=b.first;if(sq)for(const v of[...(sq.mail||[]),...(sq.voy||[])])if(v&&Array.isArray(v.ppl)&&v.ppl.length)b.come.push({v,half:v.to===1?1:0,to:0});if(o)joinWorld(o,b);
    resetWorld();const keep=S.brush,st=b.st;S.hist=null;S.tl=null;S.lastEvent=0;S.coldSnap=0;S.lands=[];S.trade=[];S.ties=[];S.boons=[];S.ships=[];S.lastShip=0;S.ruins=[];S.wars=[];S.wlog=[];S.dmg=[];S.pl=[];S.plg=null;S.rails=[];S.noRail=null;S.moon=null;S.orbit=null;S.hardSaid=null;S.fate=null;S.world=null;S.lastWar=undefined;S.warOn=true;S.oneDay=-99;S.seen=null;S.salt=0;Object.assign(S,st);S.shake=0;S.flash=0;S.brush=st.brush||keep;histInit();if(S.events===undefined)S.events=true;
    const A=ARR(),put=q=>{for(const k in A)if(q.got[k]){const a=A[k][0],g=q.got[k];if(!q.F)a.set(g);else for(let y=0;y<q.F.h;y++)for(let x=0;x<q.F.w;x++)a[idx(x+q.mx,y+q.my)]=g[y*q.F.w+x]}},seed=ri(1,1e9);
    if(F){ // the old land first, then the sea around it, then the other land if there is one
      const l=at?o:b,r=at?b:o;if(l){put(l);if(l.F.w<LW)growLand(l.F.w,l.F.h,l.F.x,l.F.y-LY,seed)}globe(seed,!r,1);if(r){put(r);coast(LW,seed+5,2)}}
    else put(b);
    towns=b.towns.map(t=>({...t,route:null,mem:[],si:null,pl:null,fd:2,hf:new Float32Array(N).fill(Infinity),wd:t.wd??Infinity}));
    for(const t of towns)TM.set(t.id,t);
    people=b.people.map(p=>asPerson({...p,x:wx(p.x),ti:idx(Math.floor(p.x),clamp(p.y|0,0,H-1)),town:towns[p.town]||null,task:null,path:null,nx:-1,fam:p.fam||pick(FAM),traits:p.traits||rollTraits(),parents:p.parents||[],kids:p.kids||[],partner:p.partner??null,sick:p.sick||0,immune:p.immune||0}));
    for(const p of people)PM.set(p.id,p);
    animals.push(...b.animals.map(a=>asAnimal({...a,target:null})));graves=b.graves.slice(-240);clouds=b.clouds;sky.load(b.sky);Object.assign(cam,b.cam);
    if(first){
      S.nextTown=1+Math.max(0,...towns.map(t=>t.id));
      // things this world has already seen don't need announcing again
      S.seen={};for(const t of towns)for(const id of t.tech||[])S.seen['idea:'+id]=1;for(const k of ['roads','farms','bridge','gran','dock','wall','wallUp'])if(towns.length>2)S.seen[k]=1;
    }
    if(F){S.nextId=Math.max(S.nextId||1,1+people.reduce((m,p)=>Math.max(m,p.id),0));for(const a of animals)if(b.animals.every(q=>q.id!==a.id))a.id=S.nextId++;tl(o?'The two lands turned out to be sides of one round world':'The world turned out to be round, with new lands across the sea','event')}
    S.seen=S.seen||{};S.lands=S.lands||[];if(!Array.isArray(S.trade))S.trade=[];for(const L of S.lands)if(!L.name){const t=towns.find(q=>q.id===L.cap);L.name=t?landName(t):'New land'}landDirty=true;borders.load();gifts.load();sea.load();ruins.load();war.load();doom.stop();doom.load();ages.load();moon.load();planet.load(d.far);
    allFields();hard.load();
    if(F){painted=true;afterPaint();for(const c of b.come)sea.bring(c.v,c.half*LW,c.to);allFields()}
    claimLands();redrawAll();
    if(F)setTimeout(()=>notify(o?'Your two lands are on one globe now. Zoom out and spin it':'The world is a globe now, with new lands across the sea. Zoom out and spin it','world',-1),900);
    return true;
  }catch(e){if(globalThis.__pvThrow)throw e;return false}
}
const KEY='pocket-valley-v1',APP=globalThis.PVApp||null; // PVApp is there only inside the Android app, which keeps the world in its own file
function save(){try{const s=JSON.stringify(serialize(),tidy);if(APP)APP.save(s);else localStorage.setItem(KEY,s)}catch(_){}}
function loadSaved(){try{const s=APP?APP.load():localStorage.getItem(KEY);return s?JSON.parse(s):null}catch(_){return null}}
document.addEventListener('visibilitychange',()=>{if(document.hidden&&started&&!doom.boom)save()});

// text squeezed for keeping: a resting land is about a quarter of its size
const through=async(u,t)=>new Uint8Array(await new Response(new Blob([u]).stream().pipeThrough(t)).arrayBuffer());
async function squeeze(s){if(!globalThis.CompressionStream)return s;try{return 'PV1:'+u8to64(await through(new TextEncoder().encode(s),new CompressionStream('gzip')))}catch(_){return s}}
async function unsqueeze(s){return s.startsWith('PV1:')?new TextDecoder().decode(await through(from64(s.slice(4)),new DecompressionStream('gzip'))):s}

// ---------- start screen ----------
let started=false;
const M=globalThis.PVMove?PVMove({serialize,deserialize,prepare,started:()=>started,hasWorld:()=>started||!!loadSaved(),
  opened(){UNDO.length=0;stroke=null;started=true;leaveStart();selectPerson(null);closeSheet();buildTools();updTop();save();if(V)orbitHint()}}):null; // move.js
// little pictures of the five worlds, drawn here so there is nothing to download
const HILLS='<path d="M0 62q40-16 84-4t76-6v32H0z" fill="#6fae58"/>',TREE=(x,y,s=1)=>`<path d="M${x} ${y-15*s}l${7*s} ${15*s}h${-14*s}z" fill="#2f6f45"/><path d="M${x-1} ${y}h2v3h-2z" fill="#6d4a2a"/>`,
  HUT=(x,y)=>`<path d="M${x-6} ${y-6}h12v8h-12z" fill="#f2dfb4"/><path d="M${x-9} ${y-6}l9-8 9 8z" fill="#c8633a"/>`,SKY=c=>`<path d="M0 0h160v84H0z" fill="${c}"/>`;
const PICS={
  wall:SKY('#a9dbe8')+'<path d="M-8 66l34-46 20 24 26-36 30 40 22-30 44 48z" fill="#8c9296"/><path d="M26 20l-11 15 9-3 6 5 7-4zM72 8L59 26l10-3 6 5 10-4zM124 18l-10 14 8-2 7 4 6-4z" fill="#fff"/>'+HILLS+HUT(52,72)+HUT(74,76)+HUT(96,71)+TREE(20,76)+TREE(134,74),
  valley:SKY('#bfe5e2')+'<path d="M0 50q36-30 72-6 40-28 88 2v38H0z" fill="#8fc06a"/>'+HILLS+'<path d="M84 50q-22 8-4 16t-26 18h36q24-10 6-19t-4-15z" fill="#4aa3d8"/>'+TREE(24,72,1.2)+TREE(38,77)+TREE(122,72,1.1)+TREE(138,78),
  islands:SKY('#bfe8f2')+'<path d="M0 40h160v44H0z" fill="#3b95cf"/><path d="M14 56q24-14 50 0-26 8-50 0zM92 50q20-11 44 0-22 7-44 0zM66 76q30-14 62 0-30 8-62 0z" fill="#f0d79a"/><path d="M20 54q18-13 38 0zM98 48q15-10 32 0zM74 73q22-13 46 0z" fill="#6fae58"/>'+TREE(38,51)+TREE(114,46,.8)+TREE(90,69,1.1)+HUT(106,70),
  meadow:SKY('#f6dfa6')+'<circle cx="126" cy="20" r="11" fill="#ffb547"/><path d="M0 56q44-12 88-2t72-4v34H0z" fill="#cdb765"/><path d="M0 70q50-9 160 0v14H0z" fill="#b89d50"/>'+HUT(60,68)+'<path d="M22 72l3-8 3 8M100 76l3-8 3 8M138 68l3-8 3 8" fill="none" stroke="#8a7437" stroke-width="2"/>',
  random:SKY('#7a6cc0')+'<path d="M0 58q40-18 84-4t76-6v36H0z" fill="#4f8f7a"/><path d="M30 14l2 5 5 2-5 2-2 5-2-5-5-2 5-2zM126 12l2 5 5 2-5 2-2 5-2-5-5-2 5-2z" fill="#ffe08a"/><g fill="none" stroke="#fff6dc" stroke-width="7" stroke-linecap="round"><path d="M66 32q0-14 15-14t15 13q0 9-10 13-5 2-5 9"/><path d="M81 66v.1"/></g>'};
function leaveStart(){ask('');$('start').style.display='none';$('app').classList.remove('title');resize();clampCam()}
let titleView='home';
function titleShow(v){titleView=v;$('start').classList.toggle('sub',v!=='home');$('logo').hidden=$('home').hidden=v!=='home';$('newW').hidden=v!=='new';$('how').hidden=v!=='how';$('start').scrollTop=0;
  if(v==='how')$('howBody').innerHTML=howTo();
  const to=v==='home'?null:$(v==='new'?'newW':'how').querySelector('.back');if(to)to.focus({preventScroll:true})}
function showStart(){
  home();  $('app').classList.add('title');$('start').style.display='flex';resize();
  if(V){cam.x=OX+50;cam.y=H/2-14;cam.z=V.whole()*1.08;cam.yaw=0;cam.pitch=.7}
  $('scen').innerHTML=SCEN.map(s=>`<button class="wcard" data-s="${s[0]}"><svg viewBox="0 0 160 84" preserveAspectRatio="xMidYMid slice" aria-hidden="true">${PICS[s[0]]}</svg><b>${s[1]}</b><small>${s[2]}</small></button>`).join('');
  for(const b of $('scen').querySelectorAll('button'))b.onclick=()=>{leaveStart();started=true;const o=!planet.other&&loadSaved();if(o&&o.far){S.moon=null;S.world=o.S&&o.S.world||null;planet.load(o.far)}startScenario(b.dataset.s)};
  for(const b of $('start').querySelectorAll('.back')){b.innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M15 5l-7 7 7 7" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg>Back';b.onclick=()=>titleShow('home')}
  $('ttNew').onclick=()=>titleShow('new');$('ttHow').onclick=()=>titleShow('how');titleShow('home');
  const sv=loadSaved();if(M)M.draw($('mvS'));
  if(sv){const n=(sv.people||[]).length;$('contRow').innerHTML=`<button id="cont">Continue<small>Day ${((sv.S&&sv.S.day)|0)+1} · ${n} ${n===1?'person':'people'}</small></button>`}
  if(sv)$('cont').onclick=async()=>{
    // keep one untouched copy of a world from before the globe
    let off=null;if(sv.w!==W){try{localStorage.setItem(KEY+'-before-globe',JSON.stringify(sv))}catch(_){}off=veil('Rolling the map into a globe');await new Promise(r=>setTimeout(r,60));await prepare(sv);setTimeout(off,300)}
    if(V){cam.yaw=V.DEF_YAW;cam.pitch=V.DEF_PITCH}
    if(deserialize(sv)){leaveStart();started=true;updTop();if(V)orbitHint()}else $('contRow').innerHTML='<p>That save could not be opened. Pick a new world.</p>'};
}

// ---------- loop ----------
const SEC_PER_HOUR=3,STEP=.02;let last=0,acc=0,uiT=0,saveT=0,drawT=0;
let rest=0;
function frame(now){
  const rdt=Math.min(.1,Math.max(0,(now-(last||now))/1000));last=now;let simMs=0;
  if(doom.boom){doom.tick(rdt);boomCam(rdt)}else if(planet.landing)planet.fall(rdt);else if(started&&!S.paused&&!planet.busy){acc+=rdt*sky.pace(S.speed)/SEC_PER_HOUR;let n=0;const t0=performance.now();while(acc>=STEP&&n<80&&(n<4||performance.now()-t0<14)){step(STEP);acc-=STEP;n++}if(acc>STEP*8)acc=STEP*8;simMs=performance.now()-t0}
  if(started&&!S.paused&&!doom.boom&&!planet.landing&&!planet.busy)sky.tick(rdt*Math.min(S.speed,1.6)); // the big powers keep a pace the eye can follow
  fieldsTick(rdt);
  // 3D draws at most 60 to 90 times a second, so fast screens don't drain the battery
  drawT+=rdt;if(!started&&rdt>=.1)rest=.25;if(rest>0&&!started)rest-=rdt;else if(!in3()||drawT>.0105||!rdt){if(in3()){viewKeys(drawT);if(!started&&!calm)cam.x+=drawT*7;V.pace(drawT,simMs)}render(drawT);drawT=0}
  uiT-=rdt;if(uiT<=0){uiT=.3;updTop();drawMini();if(sel||moonSel)renderInfo();if((sheetTab==='towns'||sheetTab==='hist')&&!sheetPress&&!(document.activeElement&&document.activeElement.closest&&document.activeElement.closest('#sheet')))renderSheet()}
  saveT+=rdt;if(started&&saveT>20&&!doom.boom&&!planet.busy){saveT=0;save()}
  requestAnimationFrame(frame);
}
// the phone's back button closes whatever is open and returns true, or false when there is nothing left to close
globalThis.__pvBack=()=>{if(!started){if(titleView==='home')return false;titleShow('home');return true}
  if(doom.boom||planet.busy)return true;if($('ask').classList.contains('on')){ask('');return true}
  if(sheetTab){if(pendingScen||(M&&M.busy)){pendingScen=null;M&&M.reset();renderSheet()}else closeSheet();return true}
  if(sel||moonSel){selectPerson(null);return true}if(onMoon){goEarth();return true}if(miniOn){showMini(false);return true}if(openCat){openCat=null;buildTools();return true}return false};
globalThis.__pvSave=()=>{if(started&&!doom.boom)save()};
globalThis.__pv={hard,salt:()=>hard.salt,WS:()=>WS,planet,startScenario,moon,goMoon,goEarth,home,get onMoon(){return onMoon},ages,learn,TECH,RAIL,road:()=>road,M,S,sky,doom,ask,askNuke,borders,gifts,war,sea,ruins,killTown,newBand,structTown:()=>structTown,coast,globe,step,geo,prepare,allPass:pass,tradeOut,stock,spare,tripText,way,WAYS,get people2(){return people.filter(p=>p.trip)},get people(){return people},get towns(){return towns},get animals(){return animals},genWall,genValley,genIslands,genMeadow,computeFields,render,showMini,get miniOn(){return miniOn},tick:fieldsTick,landsDay,claimLands,own:()=>own,allFields,openTown:id=>openSheet('towns',id),houseLvl:()=>houseLvl,get lands(){return S.lands},byId,tidy,townPlan,WF:()=>WF,ter:()=>ter,plan:()=>plan,applyPaint:(x,y,t)=>{const o=tool;tool=t;paintAt(x,y);afterPaint();tool=o},cam,startScenario,serialize,deserialize,idx,MO,WA,TU,RU,setStarted:v=>{started=v},undo,strokeStart,strokeEnd,tapAt,get graves(){return graves},get sheetFocus(){return sheetFocus},get undoCount(){return UNDO.length},die,godPower,eventsDay,historyHtml,renderInfo,renderSheet,openSheet,buildTools,get clouds(){return clouds},floodT:()=>floodT,struct:()=>struct,select:p=>{sel=p},hourly,get V(){return V},in3,get sel(){return sel},set tool(v){tool=v},get tool(){return tool},frame};
addEventListener("resize",()=>{resize();clampCam()});
// boot
resize();
if(globalThis.PV3D)V=PV3D({doom,borders,ruins,war,ages,moon,planet,get ships(){return S.ships||[]},drawTieMark,W,H,N,cv,ctx,cam,S,canvas:$('g'),dirtyTiles,NEED,season,downhill,waterAdj4,rr,drawDrop,drawDropScreen,drawBulb,time:()=>RT,
  own,get ownVer(){return ownVer},townById,flagCol,members,isCapital,get ter(){return ter},get road(){return road},get trailSt(){return trailSt},get bush(){return bush},get berrySt(){return berrySt},get stump(){return stump},get tired(){return tired},get salt(){return hard.salt},get junk(){return junk},hard,wf,tall:hard.tall,get woodA(){return woodA},get fish(){return fish},get fire(){return fire},get burn(){return burn},
  get plan(){return plan},get struct(){return struct},get structTown(){return structTown},get crop(){return crop},get cropSt(){return cropSt},get prog(){return prog},get houseLvl(){return houseLvl},get WF(){return WF},
  get people(){return planet.landing&&planet.landing.fresh?[]:people},get animals(){return animals},get towns(){return towns},get particles(){return particles},get graves(){return graves},get strikes(){return strikes},get clouds(){return clouds},get bombs(){return bombs},sky,get sky(){return sky.list},get shots(){return sky.shots},
  get sel(){return sel},get CW(){return CW},get CH(){return CH},get dpr(){return dpr},get rawDpr(){return globalThis.devicePixelRatio||1},get paused(){return S.paused||!started},get brushAt(){return brushAt}});
buildTools();updTop();
genWall(12345);cam.x=OX+56;cam.y=OY+40+LY;cam.z=Math.max(7,Math.min(CW/48,CH/40));
const hot=globalThis.claude&&globalThis.claude.hot;
async function boot(data){
  if(data&&data.world)await prepare(data.world);
  if(data&&data.world&&deserialize(data.world)){started=true;leaveStart();updTop()}
  else showStart();
  hot&&hot.snapshot&&hot.snapshot(()=>started?{world:serialize()}:{});
  requestAnimationFrame(frame);
}
if(hot&&hot.ready)hot.ready(boot);else boot(hot&&hot.data||{});
})();
