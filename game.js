(()=>{
'use strict';
// ---------- world constants ----------
const W=112,H=76,N=W*H,TS=16;
const G=0,FO=1,HI=2,MO=3,WA=4,SA=5,TU=6,BR=7,RU=8,FA=9;
const BASE=[1,1.7,2.6,Infinity,Infinity,1.3,1.1,1,1.4,1.25];
const P_DIG=1,P_BRIDGE=2,P_PAVE=3,P_HOUSE=4,P_WELL=5,P_FARM=6;
const S_HOUSE=1,S_CENTER=2,S_WELL=3,S_DRY=4;
const DX=[1,-1,0,0,1,1,-1,-1],DY=[0,0,1,-1,1,-1,1,-1],DD=[1,1,1,1,1.4142,1.4142,1.4142,1.4142];
const HOURS_PER_DAY=24,DAYS_PER_SEASON=6,SEASONS=['Spring','Summer','Autumn','Winter'];
const SEASON_T=[14,27,12,-3];
const SPD=9; // tiles per hour on grass
const clamp=(v,a,b)=>v<a?a:v>b?b:v;
const rnd=(a,b)=>a+Math.random()*(b-a);
const ri=(a,b)=>Math.floor(rnd(a,b+1));
const pick=a=>a[Math.floor(Math.random()*a.length)];
const idx=(x,y)=>y*W+x;
const inb=(x,y)=>x>=0&&y>=0&&x<W&&y<H;

// ---------- world state ----------
let ter,wear,road,trailSt,bush,berry,woodA,fish,fire,burn,plan,planTown,struct,structTown,crop,cropSt,prog,houseLvl,berrySt;
function alloc(){
  ter=new Uint8Array(N);wear=new Float32Array(N);road=new Uint8Array(N);trailSt=new Uint8Array(N);
  bush=new Uint8Array(N);berry=new Float32Array(N);berrySt=new Uint8Array(N);woodA=new Float32Array(N);fish=new Float32Array(N);
  fire=new Float32Array(N);burn=new Float32Array(N);plan=new Uint8Array(N);planTown=new Int16Array(N).fill(-1);
  struct=new Uint8Array(N);structTown=new Int16Array(N).fill(-1);crop=new Float32Array(N);cropSt=new Uint8Array(N);
  prog=new Float32Array(N);houseLvl=new Uint8Array(N);
}
alloc();
const S={time:6,day:0,speed:1,paused:false,weather:'clear',wxMode:'auto',tempOff:0,deerAmt:1,wolves:true,
  showRoutes:true,showPlans:true,nextId:1,shake:0,flash:0,scenario:'wall'};
let people=[],animals=[],towns=[],particles=[],graves=[],strikes=[];
let WF=new Float32Array(N); // distance to drinkable water
let fieldsDirty=true,dirtyTimer=0;
const dirtyTiles=new Set();
function markTile(i){dirtyTiles.add(i)}
function terrainChanged(){fieldsDirty=true;dirtyTimer=0.25}

function cost(i){
  let c=BASE[ter[i]];
  if(c===Infinity)return c;
  if(road[i]===2)c*=0.5;else if(trailSt[i])c*=trailSt[i]===2?0.65:0.8;
  if(fire[i]>0)c+=10;
  return c;
}
const pass=i=>BASE[ter[i]]!==Infinity;

// ---------- binary heap + dijkstra ----------
const HK=new Float64Array(N*9+16),HV=new Int32Array(N*9+16);let hn=0,hTop=0;
function hpush(k,v){let i=hn++;while(i>0){const p=(i-1)>>1;if(HK[p]<=k)break;HK[i]=HK[p];HV[i]=HV[p];i=p}HK[i]=k;HV[i]=v}
function hpop(){const top=HV[0];hTop=HK[0];const n=--hn;if(n>0){const k=HK[n],v=HV[n];let i=0;for(;;){let c=2*i+1;if(c>=n)break;if(c+1<n&&HK[c+1]<HK[c])c++;if(HK[c]>=k)break;HK[i]=HK[c];HV[i]=HV[c];i=c}HK[i]=k;HV[i]=v}return top}
// generic dijkstra. returns index where stop() was true, or -1
function dijkstra(srcs,cf,dist,par,opt={}){
  dist.fill(Infinity);if(par)par.fill(-1);hn=0;
  for(const s of srcs){dist[s]=0;hpush(0,s)}
  const four=opt.four,stop=opt.stop,maxN=opt.maxN||1e9,maxD=opt.maxD||Infinity;let cnt=0;
  const nd8=four?4:8;
  while(hn){
    const u=hpop(),du=hTop;if(du>dist[u])continue;
    if(stop&&stop(u))return u;
    if(++cnt>maxN||du>maxD)return -1;
    const ux=u%W,uy=(u/W)|0;
    for(let d=0;d<nd8;d++){
      const x=ux+DX[d],y=uy+DY[d];if(x<0||y<0||x>=W||y>=H)continue;
      const j=y*W+x;const c=cf(j);if(c===Infinity)continue;
      if(d>=4&&(cf(uy*W+x)===Infinity||cf(y*W+ux)===Infinity))continue;
      const nd=Math.fround(du+c*DD[d]);if(nd<dist[j]){dist[j]=nd;if(par)par[j]=u;hpush(nd,j)}
    }
  }
  return -1;
}
const SD=new Float32Array(N),SP=new Int32Array(N),AD=new Float32Array(N),AP=new Int32Array(N);
function pathTo(par,u,start){const p=[];let g=0;while(u!==start&&u>=0&&g++<N){p.push(u);u=par[u]}p.reverse();return p}
// nearest reachable tile satisfying pred from start; returns path (array of tiles) or null
function seek(start,pred,maxN=2500){
  const r=dijkstra([start],cost,SD,SP,{stop:pred,maxN});
  if(r<0)return null;return pathTo(SP,r,start);
}
function waterAdj(i){const x=i%W,y=(i/W)|0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&ter[idx(X,Y)]===WA)return true}return false}
function waterAdj4(i){const x=i%W,y=(i/W)|0;for(let d=0;d<4;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&ter[idx(X,Y)]===WA)return idx(X,Y)}return -1}
function computeFields(){
  const src=[];
  for(let i=0;i<N;i++){if(!pass(i))continue;if(struct[i]===S_WELL||waterAdj(i))src.push(i)}
  dijkstra(src,cost,WF,null);
  for(const t of towns){if(!t.hf)t.hf=new Float32Array(N);if(pass(t.c))dijkstra([t.c],cost,t.hf,null);else t.hf.fill(Infinity)}
  fieldsDirty=false;
}
// move one step down a field gradient from tile i (returns next tile or -1 at minimum)
function downhill(F,i){
  const x=i%W,y=(i/W)|0;let best=-1,bv=F[i];
  for(let d=0;d<8;d++){
    const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=Y*W+X;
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
const TA=['Oak','Fern','Mill','Brook','Stone','Ash','Willow','Clover','Bramble','Hazel','Pine','Moss','Thistle','Barley','Copper','Elder','Rush','Wren','Maple','Heather'];
const TB=['vale','ford','stead','hollow','field','wick','dell','combe','mere','bury','haven','croft'];
const FN=['Ada','Bo','Cy','Dot','Eli','Fay','Gus','Hal','Ivy','Jo','Kit','Lu','Mo','Ned','Ola','Pip','Quin','Rue','Sid','Tam','Uma','Vic','Wes','Xia','Yen','Zed','Ari','Bea','Cal','Dee','Ezra','Fin','Gil','Hana','Isa','Jem','Kai','Lin','Mae','Nia','Odo','Pia','Ren','Sol','Tia','Ulf','Vera','Wim'];
const SHIRTS=['#e5533d','#3f7fe0','#f2c23a','#8a5bd6','#3cb38a','#f07fb0','#ef8a2e','#2fb7c9','#d9d9d9','#7d9c3a'];
const SKIN=['#f1c9a5','#e0ac7e','#c68a5a','#8d5a3b','#f7d9bd','#a8714a'];
const HAIR=['#3b2a1e','#1e1a17','#7a4a24','#c9a24a','#a33b20','#d8d2c4','#5a3a24'];
const TCOL=['#ff7a3d','#4f8df0','#f4d03f','#b46ce0','#34c38f','#f0629b','#1fc2d0','#e8e8e8'];
function townName(){let n;do{n=pick(TA)+pick(TB)}while(towns.some(t=>t.name===n));return n}

// ---------- tech ----------
const TECH=[
  {id:'pottery',name:'Clay jugs',dom:['water'],cost:70,req:[],what:'Carry water home and keep a store'},
  {id:'mining',name:'Picks and tunnels',dom:['water','travel'],cost:170,req:['pottery'],what:'Dig tunnels through mountains'},
  {id:'wells',name:'Wells',dom:['water'],cost:200,req:['mining'],what:'Dig down for water, if there is any'},
  {id:'blasting',name:'Blasting powder',dom:['water','travel'],cost:260,req:['mining'],dug:8,what:'Blow open rock in moments'},
  {id:'spears',name:'Spears',dom:['food'],cost:60,req:[],what:'Better hunting, fight off wolves'},
  {id:'fishing',name:'Fishing',dom:['food'],cost:100,req:[],what:'Catch fish from the shore'},
  {id:'farming',name:'Farming',dom:['food'],cost:190,req:[],what:'Plant fields near the village'},
  {id:'roads',name:'Paved roads',dom:['travel'],cost:140,req:[],what:'Turn busy trails into fast roads'},
  {id:'carpentry',name:'Carpentry',dom:['build','travel'],cost:90,req:[],what:'Sturdier houses, bridge timbers'},
  {id:'bridges',name:'Bridges',dom:['travel','food'],cost:170,req:['carpentry'],what:'Build bridges over water'},
  {id:'masonry',name:'Stone houses',dom:['build'],cost:220,req:['mining'],what:'Bigger, warmer stone homes'},
  {id:'clothing',name:'Warm clothes',dom:['cold'],cost:90,req:[],what:'Lose warmth more slowly'},
];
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
  if(S.weather==='drought')T+=7;if(raining())T-=2;if(S.weather==='snow')T=Math.min(T,-1);
  return T;
}
const isCold=()=>temp()<8;
function rollWeather(){
  if(S.wxMode!=='auto'){S.weather=S.wxMode;return}
  const s=season(),r=Math.random();let w='clear';
  if(s===0||s===2)w=r<.5?'clear':r<.85?'rain':'storm';
  else if(s===1)w=r<.5?'clear':r<.65?'rain':r<.78?'storm':'drought';
  else w=r<.45?'clear':'snow';
  S.weather=w;
}

// ---------- entities ----------
function makeTown(c,founded,inherit){
  const t={id:S.nextId++,name:townName(),col:TCOL[towns.length%TCOL.length],c,founded,food:founded?40:12,wood:founded?24:4,stone:0,water:0,
    tech:inherit?inherit.tech.slice():[],prog:{},log:[],dug:0,failedWell:false,wellDone:false,wd:Infinity,crisis:0,bulb:0,
    hf:new Float32Array(N).fill(Infinity),stress:{},pc:{},fire:true,pop:0,cap:0,route:null,blockedFood:false,born:S.day};
  towns.push(t);fieldsDirty=true;
  if(founded){struct[c]=S_CENTER;structTown[c]=t.id;markTile(c)}
  return t;
}
function makePerson(ti,town,age){
  const p={id:S.nextId++,name:pick(FN),x:ti%W+.5,y:((ti/W)|0)+.5,ti,town,age:age??rnd(6,22),life:rnd(55,80),
    thirst:rnd(70,95),hunger:rnd(70,95),energy:rnd(70,100),warmth:100,health:100,task:null,think:Math.random(),carry:null,
    shirt:pick(SHIRTS),skin:pick(SKIN),hair:pick(HAIR),ox:rnd(-.22,.22),oy:rnd(-.18,.18),walk:0,act:'',home:-1,face:1,path:null,pi:0,nx:-1};
  people.push(p);return p;
}
function makeAnimal(kind,ti){
  const a={id:S.nextId++,kind,x:ti%W+.5,y:((ti/W)|0)+.5,ti,tx:-1,ty:-1,t:0,fed:rnd(0,20),flee:0,face:1,walk:0,target:null};
  animals.push(a);return a;
}
function log(t,msg){t.log.unshift('Day '+(S.day+1)+': '+msg);if(t.log.length>6)t.log.pop()}

// ---------- movement ----------
function moveTo(a,j,dt,mult=1){
  const tx=j%W+.5,ty=((j/W)|0)+.5,dx=tx-a.x,dy=ty-a.y,d=Math.hypot(dx,dy);
  const c=cost(j);if(c===Infinity)return 'blocked';
  const ci=pass(a.ti)?cost(a.ti):1;
  const sp=SPD*mult/((ci+c)/2)*dt;a.walk+=dt;
  if(Math.abs(dx)>.01)a.face=dx<0?-1:1;
  if(d<=sp){a.x=tx;a.y=ty;if(a.ti!==j){a.ti=j;if(a.town!==undefined)wear[j]=Math.min(wear[j]+1,250)}return true}
  a.x+=dx/d*sp;a.y+=dy/d*sp;return false;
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
const dist2=(a,i)=>{const x=i%W+.5,y=((i/W)|0)+.5;return Math.hypot(a.x-x,a.y-y)};

// ---------- people AI ----------
const needScore=(v,w)=>{const u=(100-v)/100;return u*u*w};
function scores(a){
  const night=isNight(),cold=isCold();
  const s={drink:needScore(a.thirst,2.3),eat:needScore(a.hunger,1.7),
    sleep:night?.36+(100-a.energy)/100*.9:(a.energy<18?.9:0),
    warm:cold&&a.warmth<85?needScore(a.warmth,2.1):0};
  const t=a.town;
  if(WF[a.ti]===Infinity&&!raining()&&!(t&&t.water>=1)){s.drink*=.12;if(a.age>=5)s.work=.5}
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
function startTask(a,k){a.task={k,st:0,t:0};a.path=null;a.nx=-1;a.act='';if(k==='work')assignJob(a)}
function endTask(a){a.task=null;a.act='';a.path=null;a.nx=-1;a.think=0}
function atCenter(a,t){return t&&t.founded&&dist2(a,t.c)<1.8}
function deposit(a){
  const t=a.town;if(!a.carry||!t)return;
  const c=a.carry;if(c.type==='food')t.food+=c.amt;else if(c.type==='wood')t.wood+=c.amt;else if(c.type==='water')t.water+=c.amt;else if(c.type==='stone')t.stone+=c.amt;
  a.carry=null;
}
function townMembers(t){return people.filter(p=>p.town===t)}

function updPerson(a,dt){
  const t=a.town,T=temp(),cold=T<8,outside=!(a.act==='sleep'&&a.inHouse);
  let tr=3.2;if(S.weather==='drought')tr*=1.7;if(T>28)tr*=1.25;if(raining()&&outside)tr*=.35;if(a.age<5)tr*=.85;
  a.thirst-=tr*dt;a.hunger-=1.7*dt*(a.age<5?.85:1);
  if(a.act!=='sleep')a.energy-=4.2*dt;
  const nearFire=t&&t.founded&&t.fire&&dist2(a,t.c)<2.6;
  if(cold&&!nearFire&&!(a.act==='sleep'&&a.inHouse))a.warmth-=(8-T)*.42*(has(t,'clothing')?.5:1)*dt;else a.warmth+=12*dt;
  if(nearFire)a.warmth+=18*dt;
  let hd=0;if(a.thirst<=0)hd+=2.5;if(a.hunger<=0)hd+=2;if(a.warmth<=0)hd+=3;
  a.health+=hd?-hd*dt:1.5*dt;
  a.thirst=clamp(a.thirst,0,100);a.hunger=clamp(a.hunger,0,100);a.energy=clamp(a.energy,0,100);a.warmth=clamp(a.warmth,0,100);a.health=Math.min(100,a.health);
  a.age+=dt/24;if(a.scared>0)a.scared-=dt;
  if(a.health<=0||a.age>a.life){die(a,a.health<=0?(a.thirst<=0?'thirst':a.hunger<=0?'hunger':'cold'):'age');return}
  if(t&&a.carry&&atCenter(a,t))deposit(a);
  a.think-=dt;if(a.think<=0||!a.task){a.think=.4+Math.random()*.5;decide(a)}
  if(a.task)runTask(a,dt);
}
function die(a,why){
  a.dead=true;graves.push({x:a.x,y:a.y,t:30});
  people.splice(people.indexOf(a),1);
  if(sel===a)selectPerson(null);
  const t=a.town;if(t&&why!=='age')log(t,a.name+' died of '+why);
}

function runTask(a,dt){
  const k=a.task.k,T=a.task,t=a.town;T.t+=dt;
  if(k==='drink'){
    if(T.st===0){
      const ws=WF[a.ti],ss=(t&&t.founded&&t.water>=1)?t.hf[a.ti]:Infinity;
      if(ss<ws*.9&&ss<Infinity)T.st='store';else if(ws<Infinity)T.st='water';else if(raining())T.st='rain';else{T.st='none';T.t=0}
    }
    if(T.st==='water'){const r=followField(a,WF,dt,0);if(r==='done')T.st='sip';else if(r==='stuck')T.st=0}
    else if(T.st==='sip'){a.act='drink';a.thirst+=75*dt;if(a.thirst>=99)endTask(a)}
    else if(T.st==='store'){const r=followField(a,t.hf,dt,1.5);if(r==='done'||r==='stuck'){if(t.water>=1){t.water-=1;a.thirst=Math.min(100,a.thirst+45);a.act='drink';if(a.thirst>94)endTask(a)}else T.st=0}}
    else if(T.st==='rain'){a.act='rain';if(raining())a.thirst+=12*dt;if(a.thirst>90||!raining())endTask(a)}
    else{a.act='thirsty';wanderNear(a,dt,t?t.c:a.ti,3);if(T.t>2)endTask(a)}
    return;
  }
  if(k==='eat'){
    if(T.st===0){if(t&&t.founded&&t.food>=1&&t.hf[a.ti]<70)T.st='store';else{const p=seek(a.ti,i=>bush[i]&&berry[i]>=1,1800);if(p){setPath(a,p);T.st='bush'}else{T.st='none';T.t=0}}}
    if(T.st==='store'){const r=followField(a,t.hf,dt,1.5);if(r==='done'||r==='stuck'){if(t.food>=1){T.e=(T.e||0)+dt;a.act='eat';if(T.e>.25){T.e=0;t.food-=1;a.hunger=Math.min(100,a.hunger+35);if(a.hunger>92)endTask(a)}}else T.st=0}}
    else if(T.st==='bush'){const r=followPath(a,dt);if(r==='done'){if(berry[a.ti]>=1){a.act='eat';T.e=(T.e||0)+dt;if(T.e>.3){T.e=0;berry[a.ti]-=1;a.hunger=Math.min(100,a.hunger+28);if(a.hunger>90)endTask(a)}}else T.st=0}else if(r==='blocked')T.st=0}
    else{a.act='hungry';wanderNear(a,dt,t?t.c:a.ti,4);if(T.t>2)endTask(a)}
    return;
  }
  if(k==='sleep'){
    if(T.st===0){
      if(a.home>=0&&struct[a.home]===S_HOUSE){const h=a.home;const p=seek(a.ti,i=>i===h,3000);if(p){setPath(a,p);T.st='home'}else T.st='camp'}
      else T.st='camp';
    }
    if(T.st==='home'){const r=followPath(a,dt);if(r!=='moving'){T.st='zz';a.inHouse=r==='done'}}
    else if(T.st==='camp'){if(t&&t.founded){const r=followField(a,t.hf,dt,2);if(r!=='moving'){T.st='zz';a.inHouse=false}}else{T.st='zz';a.inHouse=false}}
    else{a.act='sleep';a.energy+=(a.inHouse?16:11)*dt;if(a.inHouse)a.warmth+=14*dt;if(a.energy>=98||(!isNight()&&a.energy>65)){a.inHouse=false;endTask(a)}}
    return;
  }
  if(k==='warm'){
    if(t&&t.founded&&t.fire){const r=followField(a,t.hf,dt,2.2);if(r!=='moving'){a.act='warm';if(a.warmth>95)endTask(a)}}
    else{a.act='cold';if(T.t>1.5)endTask(a)}
    return;
  }
  if(k==='flee'){
    if(T.st===0){const p=seek(a.ti,i=>fire[i]<=0&&dist2(a,i)>3.5,600);if(p)setPath(a,p);T.st=1}
    const r=followPath(a,dt);if(r!=='moving'||T.t>2){a.scared=0;endTask(a)}
    return;
  }
  if(k==='play'){
    if(T.st===0){const c=t&&t.founded?t.c:a.ti;const tg=randNear(c,4);const p=tg>=0?seek(a.ti,i=>i===tg,400):null;if(p)setPath(a,p);T.st=1}
    if(T.st===1){if(followPath(a,dt)!=='moving'){T.st=2;T.t=0}}
    else{a.act='play';if(T.t>rnd(.5,1.5))endTask(a)}
    return;
  }
  if(k==='work'){runJob(a,dt);return}
  endTask(a);
}
function randNear(c,r){const x0=c%W,y0=(c/W)|0;for(let k=0;k<12;k++){const x=x0+ri(-r,r),y=y0+ri(-r,r);if(inb(x,y)&&pass(idx(x,y)))return idx(x,y)}return -1}
function wanderNear(a,dt,c,r){
  if(!a.path||a.pi>=a.path.length){if(Math.random()<dt*2){const tg=randNear(c,r);if(tg>=0){const p=seek(a.ti,i=>i===tg,300);if(p)setPath(a,p)}}return}
  followPath(a,dt);
}

// ---------- jobs ----------
function hasPlan(t,type){return (t.pc[type]||0)>0}
function assignJob(a){
  const t=a.town,T=a.task;
  if(!t){T.job={type:'roam'};return}
  if(!t.founded){T.job={type:'travel'};return}
  const mem=townMembers(t),pop=mem.length,cnt={};
  for(const p of mem)if(p.task&&p.task.job&&p!==a)cnt[p.task.job.type]=(cnt[p.task.job.type]||0)+1;
  const c=[];const add=(type,w,cap=99)=>{if(w>0&&(cnt[type]||0)<cap)c.push([type,w/(1+(cnt[type]||0)*.6)])};
  add('food',t.food<pop*6?.6+2.6*(1-t.food/(pop*6)):.15);
  add('wood',(t.wood<20?1.2:t.wood<60?.35:.03)+((hasPlan(t,P_BRIDGE)&&t.wood<6)?1:0));
  if(has(t,'pottery')&&t.wd>3&&t.wd<Infinity)add('haul',t.water<pop*4?(.4+2.4*(1-t.water/(pop*4)))*clamp(t.wd/20,.3,2):.03);
  if(hasPlan(t,P_DIG))add('dig',t.wd===Infinity?6:2.6,has(t,'blasting')?2:5);
  if(hasPlan(t,P_BRIDGE)&&t.wood>=3)add('bridge',1.6,3);
  if(hasPlan(t,P_PAVE))add('pave',.5,2);
  if(hasPlan(t,P_HOUSE))add('house',1.5,3);
  if(hasPlan(t,P_WELL))add('well',2,3);
  if(hasPlan(t,P_FARM))add('farm',1.2,2);
  let sum=0;for(const x of c)sum+=x[1];let r=Math.random()*sum,type='food';
  for(const x of c){r-=x[1];if(r<=0){type=x[0];break}}
  T.job={type,st:0,t:0};
}
function goHome(a,dt,t){const r=followField(a,t.hf,dt,1.2);if(r!=='moving'){deposit(a);return true}return false}
function runJob(a,dt){
  const J=a.task.job,t=a.town;J.t+=dt;
  if(!J){endTask(a);return}
  if(J.type==='travel'){const r=followField(a,t.hf,dt,.9);if(t.hf[a.ti]<=1.6)foundTown(t);if(r!=='moving'){a.act='';if(J.t>1)endTask(a)}return}
  if(J.type==='roam'){wanderNear(a,dt,a.ti,5);if(J.t>2)endTask(a);return}
  if(J.st==='home'){if(goHome(a,dt,t))endTask(a);return}
  switch(J.type){
    case 'food':return jobFood(a,J,t,dt);
    case 'wood':{
      if(J.st===0){const p=seek(a.ti,i=>ter[i]===FO&&woodA[i]>.2,2200);if(!p)return endTask(a);setPath(a,p);J.st=1}
      if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.st=2;J.t=0}else if(r==='blocked')J.st=0;return}
      a.act='chop';if(J.t>1.2){if(ter[a.ti]===FO){woodA[a.ti]-=.34;if(woodA[a.ti]<=.05){ter[a.ti]=G;woodA[a.ti]=0;markTile(a.ti);terrainChanged()}else markTile(a.ti)}a.carry={type:'wood',amt:3,look:'log'};a.act='';J.st='home'}
      return;
    }
    case 'haul':{
      if(J.st===0){const r=followField(a,WF,dt,0);if(r==='done'){J.st=1;J.t=0}else if(r==='stuck')endTask(a);return}
      a.act='fill';if(J.t>.4){a.carry={type:'water',amt:6,look:'jug'};a.act='';J.st='home'}
      return;
    }
    case 'dig':return jobDig(a,J,t,dt);
    case 'bridge':{
      if(J.st===0){if(!a.carry||a.carry.look!=='log'){if(!goHomeNoDep(a,dt,t))return;if(t.wood<3)return endTask(a);t.wood-=3;a.carry={type:'wood',amt:3,look:'log'}}J.st=1}
      if(J.st===1){const p=seek(a.ti,i=>pass(i)&&adjPlan(i,P_BRIDGE,t)>=0,3000);if(!p){deposit2(a,t);return endTask(a)}setPath(a,p);J.st=2}
      if(J.st===2){const r=followPath(a,dt);if(r==='done'){J.tile=adjPlan(a.ti,P_BRIDGE,t);if(J.tile<0){J.st=1;return}J.st=3;J.t=0}else if(r==='blocked')J.st=1;return}
      a.act='build';if(plan[J.tile]!==P_BRIDGE){J.st=1;return}
      prog[J.tile]+=dt;if(prog[J.tile]>=1.6){ter[J.tile]=BR;plan[J.tile]=0;prog[J.tile]=0;planTown[J.tile]=-1;t.pc[P_BRIDGE]--;a.carry=null;markTile(J.tile);redrawAround(J.tile);terrainChanged();
        if(!hasPlan(t,P_BRIDGE)){notify(t.name+' finished a bridge','bridge',J.tile);log(t,'Finished a bridge')}endTask(a)}
      return;
    }
    case 'pave':case 'house':case 'well':case 'farm':return jobBuild(a,J,t,dt);
  }
  endTask(a);
}
function goHomeNoDep(a,dt,t){return followField(a,t.hf,dt,1.2)!=='moving'}
function deposit2(a,t){if(a.carry&&a.carry.look==='log'){t.wood+=a.carry.amt;a.carry=null}}
function adjPlan(i,type,t){const x=i%W,y=(i/W)|0;for(let d=0;d<4;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(plan[j]===type&&planTown[j]===t.id)return j}return -1}
function redrawAround(i){const x=i%W,y=(i/W)|0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y))markTile(idx(X,Y))}}

function jobFood(a,J,t,dt){
  if(J.st===0){
    const opts=[];
    const ripe=seek(a.ti,i=>ter[i]===FA&&structTown[i]===t.id&&crop[i]>=1,1500);
    if(ripe){setPath(a,ripe);J.st='harvest';return}
    let deer=null,bd=16;for(const an of animals)if(an.kind==='deer'){const d=Math.hypot(an.x-a.x,an.y-a.y);if(d<bd){bd=d;deer=an}}
    // hunters leave the last few deer so the herd can grow back
    if(deer&&animals.reduce((n,an)=>n+(an.kind==='deer'),0)<6)deer=null;
    if(deer&&Math.random()<.6)opts.push('hunt');
    if(has(t,'fishing'))opts.push('fish');
    opts.push('berry');if(deer)opts.push('hunt');
    for(const o of opts){
      if(o==='hunt'){J.deer=deer;J.st='hunt';J.re=0;return}
      if(o==='fish'){const p=seek(a.ti,i=>{const w=waterAdj4(i);return w>=0&&fish[w]>=1},2200);if(p){setPath(a,p);J.st='fish';return}}
      if(o==='berry'){const p=seek(a.ti,i=>bush[i]&&berry[i]>=1.5,2200);if(p){setPath(a,p);J.st='berry';return}}
    }
    J.st='none';J.t=0;return;
  }
  if(J.st==='none'){a.act='';wanderNear(a,dt,t.c,5);if(J.t>1.5)endTask(a);return}
  if(J.st==='harvest'){const r=followPath(a,dt);if(r==='done'){J.st='harvest2';J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st==='harvest2'){a.act='farm';if(J.t>1){if(ter[a.ti]===FA&&crop[a.ti]>=1){crop[a.ti]=0;cropSt[a.ti]=0;markTile(a.ti);a.carry={type:'food',amt:10,look:'grain'}}a.act='';J.st='home'}return}
  if(J.st==='berry'){const r=followPath(a,dt);if(r==='done'){J.st='berry2';J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st==='berry2'){a.act='pick';if(J.t>.5){const g=Math.min(3,Math.floor(berry[a.ti]));if(g>0){berry[a.ti]-=g;a.carry={type:'food',amt:g,look:'berry'};J.st='home'}else J.st=0;a.act=''}return}
  if(J.st==='fish'){const r=followPath(a,dt);if(r==='done'){J.st='fish2';J.t=0}else if(r==='blocked')J.st=0;return}
  if(J.st==='fish2'){a.act='fish';const w=waterAdj4(a.ti);if(w<0){J.st=0;return}if(J.t>1){if(Math.random()<.65&&fish[w]>=1){fish[w]-=1;a.carry={type:'food',amt:3,look:'fish'};a.act='';J.st='home'}else J.t=.4}return}
  if(J.st==='hunt'){
    const d=J.deer;if(!d||d.dead||Math.hypot(d.x-a.x,d.y-a.y)>18||J.t>6){endTask(a);return}
    const dd=Math.hypot(d.x-a.x,d.y-a.y);
    if(dd<1.15){a.act='hunt';J.k=(J.k||0)+dt;if(J.k>.25){J.k=0;if(Math.random()<(has(t,'spears')?.75:.4)){killAnimal(d);a.carry={type:'food',amt:has(t,'spears')?10:8,look:'meat'};a.act='';J.st='home'}else{d.flee=1.5;d.fx=d.x-a.x;d.fy=d.y-a.y}}return}
    a.act='';J.re-=dt;
    if(!a.path||J.re<=0||a.pi>=a.path.length){J.re=.4;const di=d.ti;const p=seek(a.ti,i=>i===di,2500);if(!p){endTask(a);return}setPath(a,p)}
    if(moveSpeedBoost(a,dt)==='blocked')J.re=0;
    return;
  }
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
    if(blast){a.act='build';if(J.t>.3){bombs.push({i:J.tile,fuse:.55,town:t});a.carry=null;a.act='';J.st='run';const at=J.tile;const p=seek(a.ti,i=>dist2(a,i)>=3.5&&Math.hypot(i%W-at%W,((i/W)|0)-((at/W)|0))>=4,500);if(p)setPath(a,p)}return}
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
  markTile(i);redrawAround(i);terrainChanged();
  if(t&&!hasPlan(t,P_DIG)){notify(t.name+' broke through the mountain!','pick',i);log(t,'Finished a tunnel')}
}
function explode(b){
  const x0=b.i%W,y0=(b.i/W)|0,t=b.town;let n=0;
  for(let dy=-2;dy<=2;dy++)for(let dx=-2;dx<=2;dx++){const X=x0+dx,Y=y0+dy;if(!inb(X,Y)||dx*dx+dy*dy>5)continue;const j=idx(X,Y);
    if(plan[j]===P_DIG&&planTown[j]===t.id&&n<7){n++;ter[j]=RU;plan[j]=0;prog[j]=0;planTown[j]=-1;t.pc[P_DIG]=Math.max(0,(t.pc[P_DIG]||1)-1);t.dug++;t.stone+=1;markTile(j);redrawAround(j)}}
  terrainChanged();S.shake=.6;S.flash=Math.max(S.flash,.5);
  for(let k=0;k<36;k++)particles.push({x:x0+.5,y:y0+.5,vx:rnd(-5,5),vy:rnd(-6,3),life:rnd(.6,1.4),max:1.4,col:pick(['#ffcf4a','#ff7a2e','#8c8c94','#6e6a64','#fff2b0']),r:rnd(.08,.2),g:1});
  if(!t.blasted){t.blasted=true;notify('BOOM! '+t.name+' used blasting powder','boom',b.i)}
  if(t&&!hasPlan(t,P_DIG)){notify(t.name+' blasted a way through!','pick',b.i);log(t,'Blasted a passage through')}
}
function jobBuild(a,J,t,dt){
  const type={pave:P_PAVE,house:P_HOUSE,well:P_WELL,farm:P_FARM}[J.type];
  if(J.st===0){const p=seek(a.ti,i=>plan[i]===type&&planTown[i]===t.id,3000);if(!p)return endTask(a);setPath(a,p);J.st=1}
  if(J.st===1){const r=followPath(a,dt);if(r==='done'){J.tile=a.ti;J.st=2}else if(r==='blocked')J.st=0;return}
  const i=J.tile;if(plan[i]!==type){J.st=0;J.n=(J.n||0)+1;if(J.n>2)endTask(a);return}
  a.act=type===P_FARM?'farm':type===P_PAVE?'dig':'build';prog[i]+=dt;
  const need={[P_PAVE]:.7,[P_HOUSE]:4,[P_WELL]:7,[P_FARM]:1}[type];
  if(prog[i]>=need){
    plan[i]=0;prog[i]=0;planTown[i]=-1;t.pc[type]=Math.max(0,(t.pc[type]||1)-1);
    if(type===P_PAVE){road[i]=2;terrainChanged()}
    else if(type===P_HOUSE){struct[i]=S_HOUSE;structTown[i]=t.id;houseLvl[i]=has(t,'masonry')?2:has(t,'carpentry')?1:0}
    else if(type===P_FARM){ter[i]=FA;crop[i]=0;cropSt[i]=0;structTown[i]=t.id;terrainChanged()}
    else if(type===P_WELL){
      let gw=99;const x0=i%W,y0=(i/W)|0;for(let dy=-16;dy<=16;dy++)for(let dx=-16;dx<=16;dx++){const X=x0+dx,Y=y0+dy;if(inb(X,Y)&&ter[idx(X,Y)]===WA)gw=Math.min(gw,Math.hypot(dx,dy))}
      if(gw<=15){struct[i]=S_WELL;structTown[i]=t.id;t.wellDone=true;terrainChanged();notify(t.name+' struck water with a well!','well',i);log(t,'Dug a well and found water')}
      else{struct[i]=S_DRY;structTown[i]=t.id;t.failedWell=true;notify(t.name+' dug a well, but it came up dry','dry',i);log(t,'Dug a well: dry, no water underground here')}
    }
    markTile(i);endTask(a);
  }
}
function foundTown(t){
  if(t.founded)return;t.founded=true;struct[t.c]=S_CENTER;structTown[t.c]=t.id;markTile(t.c);fieldsDirty=true;
  notify('A new village: '+t.name,'flag',t.c);log(t,'Founded the village');
}

// ---------- towns ----------
function townCap(t){let c=0;for(let i=0;i<N;i++)if(struct[i]===S_HOUSE&&structTown[i]===t.id)c+=[4,4,6][houseLvl[i]];return c}
function nextTech(t,dom){return TECH.find(x=>x.dom.includes(dom)&&!has(t,x.id)&&x.req.every(r=>has(t,r))&&(!x.dug||t.dug>=x.dug))}
function learn(t,x){
  t.tech.push(x.id);t.bulb=4;t.planNow=true;log(t,'Invented '+x.name);
  notify(t.name+' invented '+x.name+'! '+x.what,'bulb',t.c);
}
function townHour(t){
  const mem=townMembers(t);t.pop=mem.length;
  if(!t.pop){killTown(t);return}
  if(!t.founded){unstickBand(t,mem);return}
  if(t.bulb>0)t.bulb--;
  t.wd=WF[t.c];
  if((isCold()||isNight())&&t.wood>0){t.wood=Math.max(0,t.wood-.1*(isCold()?1.6:.5))}
  t.fire=t.wood>0;
  if(raining()&&has(t,'pottery'))t.water=Math.min(t.water+.6,t.pop*6);
  // research
  const pop=t.pop,wd=t.wd;
  const fr=f=>mem.filter(f).length/pop;
  let sw=wd===Infinity?4.5:clamp((wd-10)/25,0,2)+fr(p=>p.thirst<40)*2;if(has(t,'pottery')&&t.water>pop*2)sw*=.5;
  const homeless=Math.max(0,pop-t.cap)/pop;
  const st={water:sw,food:fr(p=>p.hunger<40)*2+(t.food<pop*2?.6:0),travel:(wd===Infinity?1.2:clamp((wd-15)/30,0,1.5))+(t.blockedFood?.8:0),
    cold:isCold()?fr(p=>p.warmth<45)*2+.3:0,build:homeless*1.5+(t.wood>40?.2:0)};
  t.stress=st;const brains=Math.sqrt(pop)*.3;
  for(const dom in st){const x=nextTech(t,dom);if(!x)continue;t.prog[x.id]=(t.prog[x.id]||0)+(.1+st[dom])*brains;if(t.prog[x.id]>=x.cost)learn(t,x)}
  const h=Math.floor(S.time);
  if(h%6===0||t.planNow){t.planNow=false;townPlan(t,mem)}
  if(h===7)townDay(t,mem);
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
  t.c=s;fieldsDirty=true;
  if(t.wait>40||!bad){foundTown(t);return}
  log(t,'Picked a new place to settle');
}
function killTown(t){
  towns.splice(towns.indexOf(t),1);
  if(struct[t.c]===S_CENTER){struct[t.c]=0;markTile(t.c)}
  for(let i=0;i<N;i++){if(planTown[i]===t.id){plan[i]=0;planTown[i]=-1;prog[i]=0}if(structTown[i]===t.id)structTown[i]=-1}
  if(t.founded)notify(t.name+' is now empty','flag',t.c);
}
function countPlans(t){t.pc={};for(let i=0;i<N;i++)if(plan[i]&&planTown[i]===t.id)t.pc[plan[i]]=(t.pc[plan[i]]||0)+1}
function ringFind(c,r0,r1,ok){
  const x0=c%W,y0=(c/W)|0,out=[];
  for(let r=r0;r<=r1&&out.length<6;r++)for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){if(Math.max(Math.abs(dx),Math.abs(dy))!==r)continue;const X=x0+dx,Y=y0+dy;if(inb(X,Y)&&ok(idx(X,Y)))out.push(idx(X,Y))}
  return out.length?pick(out):-1;
}
const freeLand=i=>(ter[i]===G||ter[i]===SA)&&!struct[i]&&!plan[i]&&!bush[i]&&!road[i]&&fire[i]<=0;
function townPlan(t,mem){
  countPlans(t);t.cap=townCap(t);
  // homes
  const houses=[];for(let i=0;i<N;i++)if(struct[i]===S_HOUSE&&structTown[i]===t.id)houses.push(i);
  const occ={};for(const p of mem)if(p.home>=0&&struct[p.home]===S_HOUSE&&structTown[p.home]===t.id)occ[p.home]=(occ[p.home]||0)+1;else p.home=-1;
  for(const p of mem)if(p.home<0){const h=houses.find(i=>(occ[i]||0)<[4,4,6][houseLvl[i]]);if(h!==undefined){p.home=h;occ[h]=(occ[h]||0)+1}}
  const wd=t.wd;
  if(has(t,'mining')&&!hasPlan(t,P_DIG)&&(wd===Infinity||wd>26))planTunnel(t,wd);
  if(has(t,'wells')&&!t.failedWell&&!t.wellDone&&wd>16&&!hasPlan(t,P_WELL)){const i=ringFind(t.c,1,3,freeLand);if(i>=0){plan[i]=P_WELL;planTown[i]=t.id;t.pc[P_WELL]=1;notify(t.name+' is digging a well to look for water','well',i)}}
  planBridge(t);
  if(has(t,'roads')&&(t.pc[P_PAVE]||0)<8){let n=0;const x0=t.c%W,y0=(t.c/W)|0;
    for(let i=0;i<N&&n<10;i++){if(trailSt[i]===2&&!road[i]&&!plan[i]&&(ter[i]===G||ter[i]===SA||ter[i]===HI||ter[i]===FO)&&Math.hypot(i%W-x0,((i/W)|0)-y0)<30){plan[i]=P_PAVE;planTown[i]=t.id;n++}}
    t.pc[P_PAVE]=(t.pc[P_PAVE]||0)+n;if(n&&!t.roadsMsg){t.roadsMsg=true;notify(t.name+' is paving its busiest trails','road',t.c)}}
  if(t.pop+1>t.cap+(t.pc[P_HOUSE]||0)*4&&t.wood>=8&&(t.pc[P_HOUSE]||0)<2){const i=ringFind(t.c,2,7,freeLand);if(i>=0){plan[i]=P_HOUSE;planTown[i]=t.id;t.pc[P_HOUSE]=(t.pc[P_HOUSE]||0)+1;t.wood-=8}}
  if(has(t,'farming')){let farms=0;for(let i=0;i<N;i++)if(ter[i]===FA&&structTown[i]===t.id)farms++;
    if(farms<Math.ceil(t.pop/3)&&(t.pc[P_FARM]||0)<2){const i=ringFind(t.c,3,8,j=>freeLand(j)&&ter[j]===G);if(i>=0){plan[i]=P_FARM;planTown[i]=t.id;t.pc[P_FARM]=(t.pc[P_FARM]||0)+1;if(!t.farmMsg){t.farmMsg=true;notify(t.name+' is planting its first fields','farm',i)}}}}
}
function planTunnel(t,wd){
  const mc=has(t,'blasting')?2.2:3.5;
  const cf=i=>{const b=ter[i];if(b===MO)return fire[i]>0?Infinity:mc;return cost(i)};
  const r=dijkstra([t.c],cf,AD,AP,{four:true,maxN:N,stop:i=>waterAdj4(i)>=0});
  if(r<0)return;
  const alt=AD[r],path=pathTo(AP,r,t.c),digs=path.filter(i=>ter[i]===MO);
  if(!digs.length||digs.length>60)return;
  if(wd!==Infinity&&!(wd-alt>14&&alt<wd*.75))return;
  for(const i of digs){plan[i]=P_DIG;planTown[i]=t.id}
  t.pc[P_DIG]=digs.length;t.route=path;
  notify(t.name+(wd===Infinity?' is desperate: digging a tunnel to water':' plans a shortcut tunnel to water'),'pick',digs[0]);
  log(t,'Planned a '+digs.length+'-tile tunnel to reach water faster');
}
function planBridge(t){
  if(hasPlan(t,P_BRIDGE))return;
  const cf=i=>ter[i]===WA?3:cost(i);
  dijkstra([t.c],cf,AD,AP,{four:true,maxD:70});
  let best=-1,bs=8;
  for(let k=0;k<400;k++){const i=ri(0,N-1);if(AD[i]>=70||!pass(i))continue;if(!(bush[i]||ter[i]===FO||struct[i]===S_CENTER))continue;
    const h=t.hf[i],save=h===Infinity?60:h-AD[i]*1.5-10;if(save>bs){bs=save;best=i}}
  t.blockedFood=best>=0;
  if(best<0||!has(t,'bridges'))return;
  const path=pathTo(AP,best,t.c),br=path.filter(i=>ter[i]===WA);
  if(!br.length||br.length>10)return;
  for(const i of br){plan[i]=P_BRIDGE;planTown[i]=t.id}t.pc[P_BRIDGE]=br.length;
  notify(t.name+' plans a bridge to reach new land','bridge',br[0]);log(t,'Planned a bridge across the water');
}
function townDay(t,mem){
  const pop=mem.length,adults=mem.filter(p=>p.age>=5);
  // births
  if(adults.length>=2&&pop<t.cap&&people.length<200&&t.food>pop*3&&(t.wd<60||t.water>pop)){
    const n=pop>8&&Math.random()<.5?2:1;for(let k=0;k<n;k++){const b=makePerson(t.c,t,0);b.thirst=b.hunger=90}
  }
  // crisis: no water at all
  if(t.wd===Infinity)t.crisis++;else t.crisis=0;
  if(t.crisis>=2&&!hasPlan(t,P_DIG)&&adults.length>=4&&Math.random()<.6){
    const site=chooseSite(t.c,10,true);if(site>=0)migrate(t,adults.slice(0,Math.ceil(adults.length/2)),site,'Thirsty families left '+t.name+' to find water');
  }
  // split when crowded
  else if(pop>=16&&adults.length>=10&&towns.length<8&&people.length<190&&S.day-(t.lastSplit??t.born??0)>=5&&(pop-t.cap>=2||pop>=22)&&Math.random()<.45){
    const site=chooseSite(t.c,18,false);
    if(site>=0){t.lastSplit=S.day;const grp=adults.slice().sort(()=>Math.random()-.5).slice(0,Math.min(6,Math.floor(adults.length/3)));migrate(t,grp,site,'Settlers left '+t.name+' to start a new village')}
  }
}
function migrate(t,group,site,msg){
  const nt=makeTown(site,false,t);nt.food=Math.min(12,t.food);t.food-=nt.food;nt.wood=Math.min(12,t.wood);t.wood-=nt.wood;nt.lastSplit=S.day;
  for(const p of group){p.town=nt;p.home=-1;endTask(p)}
  notify(msg,'flag',site);log(t,msg);fieldsDirty=true;
}
function chooseSite(from,minD,needWater){
  dijkstra([from],cost,AD,null,{maxD:95});
  let best=-1,bs=-1e9;
  for(let i=0;i<N;i+=2){
    if(AD[i]>=95||!(ter[i]===G||ter[i]===SA)||struct[i]||plan[i])continue;
    const x=i%W,y=(i/W)|0;let md=1e9;for(const t of towns){const d=Math.hypot(t.c%W-x,((t.c/W)|0)-y);if(d<md)md=d}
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
  let near=null,nd=13;for(const t of towns){const d=Math.hypot(t.c%W-ti%W,((t.c/W)|0)-((ti/W)|0));if(d<nd){nd=d;near=t}}
  if(fieldsDirty)computeFields();
  let t=near;
  if(!t){const site=chooseSite(ti,14,false);t=makeTown(site>=0?site:ti,false);t.food=10;computeFields();notify('A band of '+n+' is looking for a place to live','flag',ti)}
  for(let k=0;k<n;k++){const p=makePerson(ti,t);p.x+=rnd(-.3,.3);p.y+=rnd(-.3,.3)}
}

// ---------- animals ----------
let pgrid=[];const GC=8,GW=Math.ceil(W/GC),GH=Math.ceil(H/GC);
function buildGrid(){pgrid=Array.from({length:GW*GH},()=>[]);for(const p of people)pgrid[((p.y/GC)|0)*GW+((p.x/GC)|0)]?.push(p)}
function nearPeople(x,y,r){const out=[];const gx0=Math.max(0,((x-r)/GC)|0),gx1=Math.min(GW-1,((x+r)/GC)|0),gy0=Math.max(0,((y-r)/GC)|0),gy1=Math.min(GH-1,((y+r)/GC)|0);
  for(let gy=gy0;gy<=gy1;gy++)for(let gx=gx0;gx<=gx1;gx++)for(const p of pgrid[gy*GW+gx])if(Math.hypot(p.x-x,p.y-y)<r)out.push(p);return out}
function killAnimal(a){a.dead=true;const k=animals.indexOf(a);if(k>=0)animals.splice(k,1);puff(a.x,a.y,'#d8c7a0',5)}
function animalStep(a,dt,sp,dx,dy){
  const d=Math.hypot(dx,dy)||1,nx=a.x+dx/d*sp*dt,ny=a.y+dy/d*sp*dt;
  if(nx<0||ny<0||nx>=W||ny>=H)return false;const j=idx(nx|0,ny|0);if(!pass(j))return false;
  a.x=nx;a.y=ny;a.ti=j;a.walk+=dt;if(Math.abs(dx)>.01)a.face=dx<0?-1:1;return true;
}
function updAnimal(a,dt){
  a.fed-=dt;
  if(fire[a.ti]>0){a.flee=1;a.fx=rnd(-1,1);a.fy=rnd(-1,1)}
  if(a.kind==='deer'){
    if(a.flee<=0){const ps=nearPeople(a.x,a.y,2.6);if(ps.length){a.flee=1;a.fx=a.x-ps[0].x;a.fy=a.y-ps[0].y}
      else for(const w of animals)if(w.kind==='wolf'&&Math.hypot(w.x-a.x,w.y-a.y)<5){a.flee=1.2;a.fx=a.x-w.x;a.fy=a.y-w.y;break}}
    if(a.flee>0){a.flee-=dt;if(!animalStep(a,dt,9,a.fx,a.fy)){a.fx=rnd(-1,1);a.fy=rnd(-1,1)}return}
    wander(a,dt,2.2);return;
  }
  // wolf
  if(a.fed<0){
    if(!a.target||a.target.dead||Math.hypot(a.target.x-a.x,a.target.y-a.y)>22){
      a.target=null;let bd=a.fed<-20?20:12;for(const d of animals)if(d.kind==='deer'){const q=Math.hypot(d.x-a.x,d.y-a.y);if(q<bd){bd=q;a.target=d}}
      if(!a.target&&isNight()&&a.fed<-8){const ps=nearPeople(a.x,a.y,7);if(ps.length)a.target=ps[0]}
    }
    const tg=a.target;
    if(tg){const d=Math.hypot(tg.x-a.x,tg.y-a.y);
      if(d<.6){
        if(tg.kind==='deer'){killAnimal(tg);a.fed=30;a.target=null}
        else{tg.health-=28;tg.scared=1.5;a.fed=14;a.target=null;
          if(has(tg.town,'spears')&&Math.random()<.55){killAnimal(a);if(tg.town)log(tg.town,tg.name+' fought off a wolf')}
          else{a.flee=1;a.fx=a.x-tg.x;a.fy=a.y-tg.y}}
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
  if(a.tx<0||Math.hypot(a.tx-a.x,a.ty-a.y)<.3){a.t-=dt;if(a.t>0)return;a.t=rnd(.3,1.5);
    for(let k=0;k<6;k++){const x=a.x+rnd(-4,4),y=a.y+rnd(-4,4);if(x>=0&&y>=0&&x<W&&y<H&&pass(idx(x|0,y|0))){a.tx=x;a.ty=y;break}}return}
  if(!animalStep(a,dt,sp,a.tx-a.x,a.ty-a.y))a.tx=-1;
}
function wildSpot(ok){
  // a quiet tile away from villages, for animals wandering in from elsewhere
  for(let k=0;k<500;k++){const i=ri(0,N-1);if(!pass(i)||!ok(i))continue;const x=i%W,y=(i/W)|0;
    if(towns.every(t=>Math.hypot(t.c%W-x,((t.c/W)|0)-y)>14))return i}
  return -1;
}
function animalLeaves(a){a.dead=true;const k=animals.indexOf(a);if(k>=0)animals.splice(k,1)}
function animalsDay(){
  let land=0;for(let i=0;i<N;i++)if(ter[i]===G||ter[i]===FO)land++;
  const deer=animals.filter(a=>a.kind==='deer'),wolves=animals.filter(a=>a.kind==='wolf');
  const cap=S.deerAmt<=0?0:Math.max(4,land/220*S.deerAmt);
  if(deer.length>=2&&deer.length<cap&&season()!==3){const n=Math.ceil(deer.length*.18);for(let k=0;k<n;k++){const p=pick(deer);makeAnimal('deer',p.ti)}}
  // herds wander back in when the valley has few deer left
  if(cap>0&&deer.length<cap*.35&&Math.random()<.6){const i=wildSpot(j=>ter[j]===G||ter[j]===FO);if(i>=0){const n=ri(2,3);for(let k=0;k<n;k++)makeAnimal('deer',i).x+=rnd(-.4,.4);if(deer.length<2)notify('A small herd of deer wandered into the valley','deer',i)}}
  // too many for the slider: some move on
  if(deer.length>cap*1.3+1){let n=Math.ceil((deer.length-cap)*.25);for(const d of deer.slice().sort(()=>Math.random()-.5)){if(n--<=0)break;animalLeaves(d)}}
  if(S.wolves&&wolves.length>=2&&wolves.length<Math.max(2,deer.length/7)&&Math.random()<.4)makeAnimal('wolf',pick(wolves).ti);
  // a lone wolf or a pair comes back once there are deer to hunt
  if(S.wolves&&wolves.length<2&&deer.length>=Math.min(10,Math.max(6,cap*.5))&&Math.random()<.3){const i=wildSpot(j=>ter[j]===FO||ter[j]===G);if(i>=0){makeAnimal('wolf',i);if(!wolves.length)makeAnimal('wolf',i)}}
  if(!S.wolves)for(const w of wolves)killAnimal(w);
}
// ---------- world ticks ----------
function hourly(){
  const s=season(),wx=S.weather;
  if(Math.floor(S.time)%8===0)rollWeather();
  const bg=s===3?0:(wx==='rain'||wx==='storm'?.16:wx==='drought'?.03:.09)*(s===1?1.1:1);
  const cg=s===3?0:(1/44)*(raining()?1.5:wx==='drought'?.4:1);
  let trailChange=false;
  for(let i=0;i<N;i++){
    const b=ter[i];
    if(bush[i]){berry[i]=Math.min(4,berry[i]+bg);const st=berry[i]<1?0:berry[i]<2.5?1:2;if(st!==berrySt[i]){berrySt[i]=st;markTile(i)}}
    if(b===WA)fish[i]=Math.min(3,fish[i]+.025);
    else if(b===FO&&woodA[i]<1)woodA[i]+=.008;
    else if(b===FA){crop[i]=Math.min(1.05,crop[i]+cg);const st=crop[i]<.33?0:crop[i]<.66?1:crop[i]<1?2:3;if(st!==cropSt[i]){cropSt[i]=st;markTile(i)}}
    if(wear[i]>0){wear[i]*=.992;const ts=wear[i]>55?2:wear[i]>14?1:0;if(ts!==trailSt[i]&&pass(i)&&b!==WA){trailSt[i]=ts;markTile(i);trailChange=true}}
    if(burn[i]>0){burn[i]-=1;if(burn[i]<=0)markTile(i)}
  }
  if(trailChange)terrainChanged();
  if(wx==='storm'&&Math.random()<.45){const i=ri(0,N-1);strike(i,true)}
  if(wx==='drought'&&Math.random()<.05){const i=ri(0,N-1);if(ter[i]===FO)fire[i]=rnd(3,6)}
  for(const t of towns.slice())townHour(t);
}
function strike(i,natural){
  strikes.push({x:i%W+.5,y:((i/W)|0)+.5,t:.35});S.flash=Math.max(S.flash,natural?.35:.5);
  if((ter[i]===FO||ter[i]===G)&&(!natural||Math.random()<(raining()?.35:.8)))fire[i]=rnd(3,7);
  for(const a of animals.slice())if(Math.hypot(a.x-(i%W+.5),a.y-(((i/W)|0)+.5))<1.2)killAnimal(a);
  for(const p of people)if(Math.hypot(p.x-(i%W+.5),p.y-(((i/W)|0)+.5))<2)p.scared=1;
}
function fireTick(dt){
  const rainK=raining()?4:1,dry=S.weather==='drought'?2.2:1;
  for(let i=0;i<N;i++){
    if(fire[i]<=0)continue;
    fire[i]-=dt*rainK;
    if(Math.random()<dt*.35*dry/rainK){const x=i%W,y=(i/W)|0,d=ri(0,7),X=x+DX[d],Y=y+DY[d];if(inb(X,Y)){const j=idx(X,Y);if(fire[j]<=0&&burn[j]<=0&&(ter[j]===FO||(ter[j]===G&&Math.random()<.25)||(ter[j]===FA)))fire[j]=rnd(2,5)}}
    if(fire[i]<=0){fire[i]=0;if(ter[i]===FO||ter[i]===FA){ter[i]=G;woodA[i]=0}bush[i]=0;burn[i]=48;markTile(i);terrainChanged()}
  }
}
function step(dt){
  S.time+=dt;S.hacc=(S.hacc||0)+dt;
  if(S.time>=24){S.time-=24;S.day++;animalsDay()}
  while(S.hacc>=1){S.hacc-=1;hourly()}
  buildGrid();
  for(const p of people.slice())if(!p.dead)updPerson(p,dt);
  for(const a of animals.slice())if(!a.dead)updAnimal(a,dt);
  for(let k=graves.length-1;k>=0;k--){graves[k].t-=dt;if(graves[k].t<=0)graves.splice(k,1)}
  for(const b of bombs.slice()){b.fuse-=dt;if(b.fuse<=0){bombs.splice(bombs.indexOf(b),1);explode(b)}}
  fireTick(dt);
}

// ---------- world generation ----------
function resetWorld(){
  alloc();people=[];animals=[];towns=[];particles=[];graves=[];strikes=[];bombs=[];UNDO.length=0;stroke=null;
  Object.assign(S,{time:7,day:0,hacc:0,weather:'clear',nextId:1,shake:0,flash:0});
  if(S.wxMode!=='auto')S.weather=S.wxMode;
  sel=null;
}
function finishWorld(){
  for(let i=0;i<N;i++){if(ter[i]===WA)fish[i]=3;if(ter[i]===FO)woodA[i]=rnd(.6,1);if(bush[i]){berry[i]=rnd(1.5,4);berrySt[i]=berry[i]<2.5?1:2}}
  computeFields();redrawAll();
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
function genWall(seed){
  resetWorld();const nz=makeNoise(seed),nz2=makeNoise(seed+7);
  ter.fill(G);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=idx(x,y);const f=nz(x/9,y/9);if(f>.6)ter[i]=FO;else if(nz2(x/7,y/7)>.72)ter[i]=HI;else if(Math.random()<.028)bush[i]=1}
  for(let y=0;y<H-4;y++){
    const cx=53+2*Math.sin(y/7)+(nz(y/5,3)-.5)*3,w=4+(nz(y/4,9)>.5?1:0);
    for(let x=Math.round(cx-w/2);x<=Math.round(cx+w/2);x++){if(inb(x,y)){ter[idx(x,y)]=MO;bush[idx(x,y)]=0}}
    for(const e of[Math.round(cx-w/2)-1,Math.round(cx+w/2)+1])if(inb(e,y)&&Math.random()<.6){ter[idx(e,y)]=HI;bush[idx(e,y)]=0}
  }
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const dx=(x-76)/8.5,dy=(y-30)/11.5,r=dx*dx+dy*dy+(nz2(x/4,y/4)-.5)*.5;const i=idx(x,y);if(r<1){ter[i]=WA;bush[i]=0}}
  for(let i=0;i<N;i++)if(ter[i]!==WA&&ter[i]!==MO&&waterAdj(i)&&Math.random()<.7){ter[i]=SA;bush[i]=0}
  placeVillage(38,38,10,3);
  sprinkle(9,'deer',i=>i%W<48);sprinkle(9,'deer',i=>i%W>60);sprinkle(2,'wolf',i=>i%W>62&&((i/W)|0)>45);
  S.scenario='wall';finishWorld();
}
function genValley(seed,river=true){
  resetWorld();const nz=makeNoise(seed),nz2=makeNoise(seed+3),nz3=makeNoise(seed+11);
  const rx0=W*(.45+Math.random()*.15);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){
    const i=idx(x,y),h=nz(x/24,y/24,5);let t=G;
    if(h>.7)t=MO;else if(h>.62)t=HI;else if(h<.3)t=WA;
    if(t===G){if(nz2(x/8,y/8)>.6)t=FO;else if(nz3(x/30,y/30)>.68)t=SA}
    ter[i]=t;
  }
  if(river)for(let y=0;y<H;y++){const cx=rx0+Math.sin(y/11)*8+(nz3(y/6,2)-.5)*6;const w=y%9<5?2:3;for(let x=Math.round(cx);x<Math.round(cx)+w;x++)if(inb(x,y)&&ter[idx(x,y)]!==MO)ter[idx(x,y)]=WA}
  for(let i=0;i<N;i++){if(ter[i]===G&&waterAdj(i)&&Math.random()<.45)ter[i]=SA;if(ter[i]===G&&Math.random()<.03)bush[i]=1}
  computeFields();
  let st=-1;for(let k=0;k<4000;k++){const i=ri(0,N-1);if(ter[i]===G&&WF[i]<40&&WF[i]>8&&i%W<rx0-6){st=i;break}}
  if(st<0)st=nearestPassable(idx(20,38));
  sprinkle(16,'deer',i=>ter[i]===G||ter[i]===FO);sprinkle(3,'wolf',i=>ter[i]===FO);
  S.scenario='valley';finishWorld();newBand(st,8);computeFields();
}
function genIslands(seed){
  resetWorld();const nz=makeNoise(seed),nz2=makeNoise(seed+5);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=idx(x,y);const e=Math.hypot((x-W/2)/(W/2),(y-H/2)/(H/2));const h=nz(x/14,y/14,5)-e*.32+.12;let t=WA;
    if(h>.73)t=MO;else if(h>.66)t=HI;else if(h>.5)t=nz2(x/7,y/7)>.58?FO:G;else if(h>.47)t=SA;ter[i]=t;if(t===G&&Math.random()<.035)bush[i]=1}
  computeFields();let st=-1,bd=-1;
  for(let k=0;k<3000;k++){const i=ri(0,N-1);if(ter[i]!==G)continue;dijkstra([i],cost,AD,null,{maxN:2500});let c=0;for(let j=0;j<N;j+=7)if(AD[j]<Infinity)c++;if(c>bd){bd=c;st=i}if(k>25)break}
  sprinkle(14,'deer',i=>ter[i]===G||ter[i]===FO);sprinkle(2,'wolf',i=>ter[i]===FO);
  S.scenario='islands';finishWorld();newBand(st,8);computeFields();
}
function genMeadow(seed){
  resetWorld();const nz=makeNoise(seed);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=idx(x,y);ter[i]=nz(x/10,y/10)>.66?FO:G;if(ter[i]===G&&Math.random()<.03)bush[i]=1}
  sprinkle(10,'deer',()=>true);
  S.scenario='meadow';finishWorld();newBand(idx(40,38),8);computeFields();
}

// ---------- terrain canvas ----------
const tcan=document.createElement('canvas');tcan.width=W*TS;tcan.height=H*TS;const tc=tcan.getContext('2d');
const hsl=(h,s,l)=>`hsl(${h},${s}%,${l}%)`;
function redrawAll(){for(let i=0;i<N;i++)drawTile(i);dirtyTiles.clear()}
function nb(i,f){const x=i%W,y=(i/W)|0;let c=0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&f(idx(X,Y)))c++}return c}
function drawTile(i){
  const x=(i%W)*TS,y=((i/W)|0)*TS,t=ter[i],h=hash(i),h2=hash(i+N);
  const g=tc;g.save();g.beginPath();g.rect(x,y,TS,TS);g.clip();
  const grass=()=>{g.fillStyle=hsl(96,44,46+h*6);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(100,45,38);for(let k=0;k<3;k++){const a=hash(i*3+k);g.fillRect(x+a*14,y+hash(i*5+k)*14,1,2)}};
  if(t===G||t===FO||t===HI||t===SA){
    if(t===SA){g.fillStyle=hsl(45,52,70+h*5);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(40,40,62);g.fillRect(x+h*12,y+h2*12,2,1)}
    else if(t===HI){g.fillStyle=hsl(78,32,50+h*5);g.fillRect(x,y,TS,TS);g.strokeStyle=hsl(70,30,38);g.lineWidth=1.4;g.beginPath();g.arc(x+8,y+12,6,Math.PI*1.1,Math.PI*1.9);g.stroke();g.beginPath();g.arc(x+4+h*6,y+6,3,Math.PI*1.1,Math.PI*1.9);g.stroke()}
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
    const shore=nb(i,j=>ter[j]!==WA&&ter[j]!==BR)>0;
    g.fillStyle=shore?hsl(198,58,54):hsl(206,60,42+h*3);g.fillRect(x,y,TS,TS);
    g.fillStyle='rgba(255,255,255,.18)';g.fillRect(x+h*10,y+h2*12,4,1);
    if(t===BR){g.fillStyle='#8a5a32';g.fillRect(x,y+3,TS,10);g.fillStyle='#a8723f';for(let k=0;k<4;k++)g.fillRect(x+k*4,y+3,3,10);g.fillStyle='#5a3a20';g.fillRect(x,y+2,TS,1.5);g.fillRect(x,y+12.5,TS,1.5)}
  }
  if(t===TU){g.fillStyle=hsl(225,6,40);g.fillRect(x,y,TS,TS);g.fillStyle='#4a3d33';g.fillRect(x+2,y+2,TS-4,TS-4);g.fillStyle='#5d4d40';g.fillRect(x+4,y+4,TS-8,TS-8);g.fillStyle='rgba(0,0,0,.25)';g.fillRect(x+2,y+2,TS-4,2)}
  if(t===RU){g.fillStyle=hsl(30,10,52+h*5);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(225,6,40);for(let k=0;k<5;k++)g.fillRect(x+hash(i*7+k)*13,y+hash(i*11+k)*13,3,2)}
  if(t===FA){
    g.fillStyle=hsl(28,42,34);g.fillRect(x,y,TS,TS);g.fillStyle=hsl(28,40,26);for(let r=0;r<4;r++)g.fillRect(x,y+2+r*4,TS,1);
    const st=cropSt[i],col=st===3?'#e9c548':st===2?'#6db33f':'#8ed35a';
    if(st>0||crop[i]>.05){g.fillStyle=col;for(let r=0;r<4;r++)for(let c=0;c<4;c++){const hh=st===0?1.5:st===1?3:4;g.fillRect(x+1.5+c*4,y+1+r*4+(4-hh),2,hh)}}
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
  if(t===FO){
    const n=1+Math.round(woodA[i]*2);
    for(let k=0;k<n;k++){const tx=x+3+hash(i*3+k)*10,ty=y+5+hash(i*7+k)*8,r=3.2+hash(i+k)*1.6;
      g.fillStyle='#5a3a22';g.fillRect(tx-.7,ty,1.6,3);g.fillStyle=hsl(122,38,24+hash(i*9+k)*8);g.beginPath();g.arc(tx,ty-1,r,0,7);g.fill();
      g.fillStyle='rgba(255,255,255,.12)';g.beginPath();g.arc(tx-1,ty-2,r*.45,0,7);g.fill()}
  }
  if(bush[i]&&(t===G||t===FO||t===HI||t===SA)){
    const bx=x+10,by=y+10;g.fillStyle=hsl(130,35,30);g.beginPath();g.arc(bx,by,4,0,7);g.arc(bx-3,by+1,3,0,7);g.fill();
    const st=berrySt[i];if(st){g.fillStyle='#e8344a';const n=st===1?2:5;for(let k=0;k<n;k++)g.fillRect(bx-5+hash(i*19+k)*8,by-3+hash(i*23+k)*5,1.8,1.8)}
  }
  if(burn[i]>0){g.fillStyle='rgba(45,32,22,.55)';g.fillRect(x,y,TS,TS)}
  g.restore();
}

// ---------- main canvas & camera ----------
const cv=document.getElementById('c'),ctx=cv.getContext('2d');
let dpr=1,CW=300,CH=300;const cam={x:38,y:38,z:18};
function resize(){dpr=Math.min(2,globalThis.devicePixelRatio||1);CW=cv.clientWidth||300;CH=cv.clientHeight||300;const w=Math.round(CW*dpr),h=Math.round(CH*dpr);if(cv.width!==w||cv.height!==h){cv.width=w;cv.height=h}}
function clampCam(){cam.z=clamp(cam.z,Math.max(3,Math.min(CW/W,CH/H)*.9),48);cam.x=clamp(cam.x,0,W);cam.y=clamp(cam.y,0,H)}
const toScreen=(x,y)=>[(x-cam.x)*cam.z+CW/2,(y-cam.y)*cam.z+CH/2];
const toWorld=(sx,sy)=>[(sx-CW/2)/cam.z+cam.x,(sy-CH/2)/cam.z+cam.y];
let sel=null,follow=false,RT=0;
const drops=[];for(let k=0;k<240;k++)drops.push({x:Math.random(),y:Math.random(),s:rnd(.6,1.2)});
function nightAlpha(){const h=S.time;if(h>=7&&h<=18.5)return 0;if(h>18.5&&h<21)return (h-18.5)/2.5*.55;if(h>=5&&h<7)return (7-h)/2*.55;return .55}
function puff(x,y,col,n){for(let k=0;k<n;k++)particles.push({x,y,vx:rnd(-.8,.8),vy:rnd(-1.4,-.2),life:rnd(.4,.9),max:.9,col,r:rnd(.05,.11),g:0})}

function render(rdt){
  RT+=rdt;resize();clampCam();
  if(follow&&sel&&!sel.dead){cam.x+=(sel.x-cam.x)*Math.min(1,rdt*4);cam.y+=(sel.y-cam.y)*Math.min(1,rdt*4)}
  for(const i of dirtyTiles)drawTile(i);dirtyTiles.clear();
  const z=cam.z;let sx=0,sy=0;if(S.shake>0){S.shake-=rdt;sx=rnd(-1,1)*S.shake*.4;sy=rnd(-1,1)*S.shake*.4}
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.fillStyle='#1b3b33';ctx.fillRect(0,0,CW,CH);
  const ox=CW/2-(cam.x+sx)*z,oy=CH/2-(cam.y+sy)*z;
  ctx.setTransform(dpr*z,0,0,dpr*z,dpr*ox,dpr*oy);
  const x0=Math.max(0,Math.floor(cam.x-CW/2/z-1)),x1=Math.min(W,Math.ceil(cam.x+CW/2/z+1)),y0=Math.max(0,Math.floor(cam.y-CH/2/z-1)),y1=Math.min(H,Math.ceil(cam.y+CH/2/z+1));
  ctx.imageSmoothingEnabled=z<TS;
  if(x1>x0&&y1>y0)ctx.drawImage(tcan,x0*TS,y0*TS,(x1-x0)*TS,(y1-y0)*TS,x0,y0,x1-x0,y1-y0);
  ctx.lineWidth=.06;
  // water sparkle + fish rings
  for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y);if(ter[i]!==WA)continue;const h=hash(i);const ph=(RT*.7+h*10)%4;
    if(h<.12&&ph<1){ctx.strokeStyle=`rgba(255,255,255,${.5*(1-ph)})`;ctx.lineWidth=.05;ctx.beginPath();ctx.moveTo(x+.2+h*3,y+.5);ctx.lineTo(x+.5+h*3,y+.5);ctx.stroke()}
    else if(fish[i]>=2&&h>.93&&ph<1.2){ctx.strokeStyle=`rgba(230,245,255,${.6*(1.2-ph)})`;ctx.lineWidth=.04;ctx.beginPath();ctx.arc(x+.5,y+.5,.1+ph*.25,0,7);ctx.stroke()}}
  if(S.weather==='snow'){ctx.fillStyle='rgba(245,248,255,.32)';ctx.fillRect(x0,y0,x1-x0,y1-y0)}
  if(S.weather==='drought'){ctx.fillStyle='rgba(255,170,60,.12)';ctx.fillRect(x0,y0,x1-x0,y1-y0)}
  // plans
  if(S.showPlans){
    ctx.lineWidth=.07;ctx.setLineDash([.18,.12]);
    for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y),p=plan[i];if(!p)continue;
      const col=p===P_DIG?'#ffb547':p===P_BRIDGE?'#e0a060':p===P_PAVE?'rgba(255,240,200,.7)':p===P_FARM?'#a6e36a':'#ffffff';
      ctx.strokeStyle=col;ctx.strokeRect(x+.08,y+.08,.84,.84);
      if(p===P_HOUSE){ctx.globalAlpha=.35;drawHouse(x,y,0);ctx.globalAlpha=1}
      if(p===P_WELL){ctx.beginPath();ctx.arc(x+.5,y+.5,.25,0,7);ctx.stroke()}
      if(prog[i]>0){const need={1:4.2,2:1.6,3:.7,4:4,5:7,6:1}[p];ctx.setLineDash([]);ctx.fillStyle='rgba(0,0,0,.5)';ctx.fillRect(x+.1,y-.08,.8,.12);ctx.fillStyle='#ffd166';ctx.fillRect(x+.1,y-.08,.8*Math.min(1,prog[i]/need),.12);ctx.setLineDash([.18,.12])}}
    ctx.setLineDash([]);
  }
  // water routes
  if(S.showRoutes)for(const t of towns){if(!t.founded||WF[t.c]===Infinity)continue;
    ctx.beginPath();let i=t.c;ctx.moveTo(i%W+.5,((i/W)|0)+.5);let g=0,end=i;
    while(g++<500){const j=downhill(WF,i);if(j<0)break;i=j;ctx.lineTo(i%W+.5,((i/W)|0)+.5);end=i}
    ctx.setLineDash([.25,.2]);ctx.lineDashOffset=-RT*.8;ctx.strokeStyle='rgba(255,255,255,.75)';ctx.lineWidth=.16;ctx.stroke();ctx.strokeStyle=t.col;ctx.lineWidth=.08;ctx.stroke();ctx.setLineDash([]);
    drawDrop(end%W+.5,((end/W)|0)+.2,.22,'#3fa9f5');
  }
  // structures
  for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y),s=struct[i];if(!s)continue;
    if(s===S_HOUSE)drawHouse(x,y,houseLvl[i]);else if(s===S_CENTER)drawCenter(x,y,towns.find(t=>t.c===i));else drawWell(x,y,s===S_WELL)}
  for(const t of towns)if(!t.founded){const x=t.c%W,y=(t.c/W)|0;ctx.globalAlpha=.6+.3*Math.sin(RT*3);drawFlag(x+.5,y+.9,t.col);ctx.globalAlpha=1}
  for(const g of graves){if(g.x<x0-1||g.x>x1+1||g.y<y0-1||g.y>y1+1)continue;ctx.globalAlpha=Math.min(1,g.t/6);ctx.fillStyle='#8f8a82';ctx.beginPath();ctx.arc(g.x,g.y-.12,.13,Math.PI,0);ctx.lineTo(g.x+.13,g.y+.08);ctx.lineTo(g.x-.13,g.y+.08);ctx.fill();ctx.globalAlpha=1}
  // fire
  for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const i=idx(x,y);if(fire[i]<=0)continue;flame(x+.5,y+.75,.55,i)}
  // creatures sorted by y
  const ents=[];for(const p of people)if(p.x>x0-1&&p.x<x1+1&&p.y>y0-1&&p.y<y1+1)ents.push(p);for(const a of animals)if(a.x>x0-1&&a.x<x1+1&&a.y>y0-1&&a.y<y1+1)ents.push(a);
  ents.sort((a,b)=>a.y-b.y);
  for(const e of ents){if(e.kind)drawAnimal(e,z);else drawPerson(e,z)}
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
      if(struct[i]===S_HOUSE){ctx.fillStyle=`rgba(255,210,120,${na*1.3})`;ctx.fillRect(x+.56,y+.6,.14,.14)}}
    ctx.globalCompositeOperation='source-over';
  }
  // lightning
  for(let k=strikes.length-1;k>=0;k--){const s=strikes[k];s.t-=rdt;if(s.t<=0){strikes.splice(k,1);continue}
    ctx.strokeStyle=`rgba(255,255,210,${s.t/.35})`;ctx.lineWidth=.14;ctx.beginPath();let yy=s.y-14,xx=s.x+rnd(-2,2);ctx.moveTo(xx,yy);while(yy<s.y){yy+=rnd(.8,1.8);xx+=rnd(-.7,.7)+(s.x-xx)*.25;ctx.lineTo(xx,Math.min(yy,s.y))}ctx.stroke()}
  // screen space: labels & weather
  ctx.setTransform(dpr,0,0,dpr,0,0);
  if(z>=7)for(const t of towns){if(!t.founded)continue;const[px,py]=toScreen(t.c%W+.5,((t.c/W)|0));
    ctx.font='600 14px Fredoka, system-ui, sans-serif';ctx.textAlign='center';const w=ctx.measureText(t.name).width+14;
    ctx.fillStyle='rgba(22,48,43,.8)';rr(ctx,px-w/2,py-z*1.1-22,w,20,8);ctx.fill();ctx.fillStyle='#fff';ctx.fillText(t.name,px,py-z*1.1-7);
    if(WF[t.c]===Infinity){const s=Math.max(14,z*.7);drawDropScreen(px+w/2+10,py-z*1.1-12,s/2,'#ff6b5b',true)}
    if(t.bulb>0)drawBulb(px-w/2-12,py-z*1.1-12,9)}
  if(raining()){const n=S.weather==='storm'?240:130;ctx.strokeStyle='rgba(200,220,255,.45)';ctx.lineWidth=1.2;ctx.beginPath();
    for(let k=0;k<n;k++){const d=drops[k];d.y+=rdt*1.6*d.s;d.x+=rdt*.25*d.s;if(d.y>1){d.y-=1;d.x=Math.random()}if(d.x>1)d.x-=1;const X=d.x*CW,Y=d.y*CH;ctx.moveTo(X,Y);ctx.lineTo(X-3,Y-11*d.s)}ctx.stroke();
    ctx.fillStyle=S.weather==='storm'?'rgba(20,25,45,.22)':'rgba(40,50,80,.12)';ctx.fillRect(0,0,CW,CH)}
  if(S.weather==='snow'){ctx.fillStyle='rgba(255,255,255,.85)';for(let k=0;k<150;k++){const d=drops[k];d.y+=rdt*.12*d.s;d.x+=Math.sin(RT+k)*rdt*.02;if(d.y>1){d.y-=1;d.x=Math.random()}const X=((d.x%1)+1)%1*CW,Y=d.y*CH;ctx.fillRect(X,Y,2.2*d.s,2.2*d.s)}}
  if(S.flash>0){ctx.fillStyle=`rgba(255,255,240,${S.flash})`;ctx.fillRect(0,0,CW,CH);S.flash=Math.max(0,S.flash-rdt*2.2)}
}
function rr(c,x,y,w,h,r){c.beginPath();c.moveTo(x+r,y);c.arcTo(x+w,y,x+w,y+h,r);c.arcTo(x+w,y+h,x,y+h,r);c.arcTo(x,y+h,x,y,r);c.arcTo(x,y,x+w,y,r);c.closePath()}
function drawDrop(x,y,s,col){ctx.fillStyle=col;ctx.beginPath();ctx.moveTo(x,y-s);ctx.bezierCurveTo(x+s*.9,y-s*.1,x+s*.7,y+s*.7,x,y+s*.7);ctx.bezierCurveTo(x-s*.7,y+s*.7,x-s*.9,y-s*.1,x,y-s);ctx.fill();ctx.strokeStyle='#fff';ctx.lineWidth=s*.18;ctx.stroke()}
function drawDropScreen(x,y,s,col,cross){drawDrop(x,y,s,col);if(cross){ctx.strokeStyle='#fff';ctx.lineWidth=2;ctx.beginPath();ctx.moveTo(x-s*.8,y-s*.9);ctx.lineTo(x+s*.8,y+s*.9);ctx.stroke()}}
function drawBulb(x,y,r){const a=.6+.4*Math.sin(RT*6);ctx.fillStyle=`rgba(255,220,80,${a*.35})`;ctx.beginPath();ctx.arc(x,y,r*1.8,0,7);ctx.fill();ctx.fillStyle='#ffd84a';ctx.beginPath();ctx.arc(x,y-1,r*.75,0,7);ctx.fill();ctx.fillStyle='#bfb8a8';ctx.fillRect(x-r*.35,y+r*.5,r*.7,r*.45)}
function drawHouse(x,y,lvl){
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
  drawFlag(x+.92,y+.85,t.col);
}
function drawWell(x,y,ok){ctx.fillStyle='#9a958c';ctx.beginPath();ctx.arc(x+.5,y+.6,.3,0,7);ctx.fill();ctx.fillStyle=ok?'#2f7fd0':'#6b5640';ctx.beginPath();ctx.arc(x+.5,y+.6,.19,0,7);ctx.fill();
  ctx.strokeStyle='#6a4a2a';ctx.lineWidth=.06;ctx.beginPath();ctx.moveTo(x+.2,y+.6);ctx.lineTo(x+.2,y+.15);ctx.lineTo(x+.8,y+.15);ctx.lineTo(x+.8,y+.6);ctx.stroke();
  if(!ok){ctx.strokeStyle='#3a2a1a';ctx.lineWidth=.04;ctx.beginPath();ctx.moveTo(x+.4,y+.52);ctx.lineTo(x+.5,y+.62);ctx.lineTo(x+.6,y+.55);ctx.stroke()}}
function flame(x,y,s,seed){const f=Math.sin(RT*14+seed)*.08,f2=Math.sin(RT*11+seed*2)*.06;
  ctx.fillStyle='#ff7a1e';ctx.beginPath();ctx.moveTo(x-s*.35,y);ctx.quadraticCurveTo(x-s*.3,y-s*.6,x+f,y-s*(1+f2));ctx.quadraticCurveTo(x+s*.3,y-s*.6,x+s*.35,y);ctx.fill();
  ctx.fillStyle='#ffd34a';ctx.beginPath();ctx.moveTo(x-s*.18,y);ctx.quadraticCurveTo(x-s*.15,y-s*.35,x+f*.6,y-s*(.6+f2));ctx.quadraticCurveTo(x+s*.15,y-s*.35,x+s*.18,y);ctx.fill()}
function drawPerson(p,z){
  const x=p.x+p.ox,y=p.y+p.oy+.3,kid=p.age<5,s=(kid?.7:1)*1.2;
  if(p.act==='sleep'&&p.inHouse)return;
  if(sel===p){ctx.strokeStyle='#ffd166';ctx.lineWidth=.07;ctx.beginPath();ctx.ellipse(x,y,.36,.16,0,0,7);ctx.stroke()}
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
function drawAnimal(a,z){
  const x=a.x,y=a.y+.3,deer=a.kind==='deer';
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
  play:'<path d="M8 5v14l11-7z" fill="currentColor" stroke="none"/>',
  pause:'<rect x="6" y="5" width="4" height="14" rx="1" fill="currentColor" stroke="none"/><rect x="14" y="5" width="4" height="14" rx="1" fill="currentColor" stroke="none"/>',
  minus:'<path d="M5 12h14"/>',plus:'<path d="M5 12h14M12 5v14"/>',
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
  brush:'<circle cx="7" cy="12" r="2"/><circle cx="16" cy="12" r="5"/>',
  bulb:'<path d="M9 18h6M10 21h4"/><path d="M12 3a6 6 0 00-3.5 10.9c.6.5 1 1.3 1 2.1h5c0-.8.4-1.6 1-2.1A6 6 0 0012 3z"/>',
  pick:'<path d="M4 9c4-5 12-5 16 0"/><path d="M12 7L6 21"/>',
  bridge:'<path d="M2 10h20M2 10v8M22 10v8M2 18c3-4 6-5 10-5s7 1 10 5M7 10v4M12 10v3M17 10v4"/>',
  well:'<path d="M5 12h14v8H5zM5 12l7-7 7 7M12 5v5"/>',dry:'<path d="M5 12h14v8H5zM5 12l7-7 7 7M9 15l3 3 3-3"/>',
  flag:'<path d="M5 21V3M5 4h12l-3 4 3 4H5"/>',farm:'<path d="M12 21V9M12 13c-3 0-5-2-5-5 3 0 5 2 5 5zM12 11c3 0 5-2 5-5-3 0-5 2-5 5zM4 21h16"/>',
  road:'<path d="M8 3L4 21M16 3l4 18M12 4v3M12 11v3M12 18v3"/>',boom:'<path d="M12 2l2 6 6-3-3 6 6 2-6 2 3 6-6-3-2 6-2-6-6 3 3-6-6-2 6-2-3-6 6 3z"/>',
  drop:'<path d="M12 3c4 5 6 8 6 11a6 6 0 01-12 0c0-3 2-6 6-11z"/>',
  undo:'<path d="M9 14L4 9l5-5"/><path d="M4 9h10a6 6 0 010 12h-3"/>',
};
const ic=(n,s)=>`<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"${s?` style="width:${s}px;height:${s}px"`:''}>${ICONS[n]||''}</svg>`;
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

// ---------- toasts ----------
const recent=new Map();
function notify(msg,icon,tile){
  const now=performance.now();if(recent.get(msg)>now-8000)return;recent.set(msg,now);
  const box=$('toasts');if(!box)return;
  const el=document.createElement('div');el.className='toast';el.innerHTML=ic(icon||'bulb')+'<span></span>';el.querySelector('span').textContent=msg;
  if(tile>=0)el.onclick=()=>{cam.x=tile%W+.5;cam.y=((tile/W)|0)+.5;cam.z=Math.max(cam.z,16);follow=false};
  box.prepend(el);while(box.children.length>3)box.lastChild.remove();
  setTimeout(()=>el.remove(),6000);
}

// ---------- tools ----------
// tool bar: Look, three groups that open a row of tools above the bar, brush size and undo
const CATS={
  land:{name:'Land',icon:'mountain',tools:[['mountain','Mountain'],['hill','Hills'],['water','Water'],['forest','Forest'],['grass','Plains'],['sand','Sand'],['berry','Berries']]},
  life:{name:'Life',icon:'people',tools:[['people','People'],['deer','Deer'],['wolf','Wolves']]},
  powers:{name:'Powers',icon:'bolt',tools:[['bolt','Lightning']]},
};
let tool='look',openCat=null;S.brush=2;
const catOf=t=>{for(const k in CATS)if(CATS[k].tools.some(x=>x[0]===t))return k;return null};
const toolName=t=>{for(const k in CATS){const x=CATS[k].tools.find(x=>x[0]===t);if(x)return x[1]}return 'Look'};
function buildTools(){
  const cur=catOf(tool);
  const btn=(attr,icon,label,cls)=>`<button ${attr} class="${cls||''}" aria-label="${esc(label)}">${ic(icon)}<span>${esc(label)}</span></button>`;
  let h=btn('data-k="look"','look','Look',tool==='look'?'on':'');
  for(const k in CATS){const c=CATS[k],mine=cur===k;h+=btn(`data-cat="${k}"`,mine?tool:c.icon,mine?toolName(tool):c.name,(mine?'on ':'')+(openCat===k?'open':''))}
  h+=btn('data-k="size"','brush','Size '+S.brush,'');
  h+=btn('data-k="undo"','undo','Undo',UNDO.length?'':'off');
  $('tools').innerHTML=h;
  const tr=$('tray');
  if(openCat){tr.classList.add('open');tr.innerHTML=CATS[openCat].tools.map(t=>btn(`data-tool="${t[0]}"`,t[0],t[1],tool===t[0]?'on':'')).join('')}
  else{tr.classList.remove('open');tr.innerHTML=''}
  for(const b of $('tools').querySelectorAll('button'))b.onclick=()=>{
    const k=b.dataset.k,c=b.dataset.cat;
    if(k==='look'){tool='look';openCat=null}
    else if(k==='size'){S.brush=S.brush===1?2:S.brush===2?4:1}
    else if(k==='undo'){undo();return}
    else if(c){openCat=openCat===c?null:c}
    buildTools()};
  for(const b of tr.querySelectorAll('button'))b.onclick=()=>{tool=b.dataset.tool;buildTools()};
}
const TMAP={mountain:MO,hill:HI,water:WA,forest:FO,grass:G,sand:SA};
let painted=false;
// ---------- undo (painting only) ----------
const UNDO=[];let stroke=null;
const UF=()=>[ter,bush,berry,berrySt,road,trailSt,wear,struct,structTown,crop,cropSt,fire,plan,planTown,prog,woodA,fish,houseLvl];
function strokeStart(){stroke=new Map()}
function remember(i){if(!stroke||stroke.has(i))return;stroke.set(i,UF().map(a=>a[i]))}
function strokeEnd(){if(stroke&&stroke.size){UNDO.push(stroke);if(UNDO.length>15)UNDO.shift();buildTools()}stroke=null}
function undo(){
  const st=UNDO.pop();if(!st){buildTools();return}
  const A=UF();
  for(const[i,v]of st){for(let k=0;k<A.length;k++)A[k][i]=v[k];
    if(plan[i]&&!towns.some(t=>t.id===planTown[i])){plan[i]=0;planTown[i]=-1;prog[i]=0}
    if(struct[i]&&struct[i]!==S_CENTER&&structTown[i]>=0&&!towns.some(t=>t.id===structTown[i]))structTown[i]=-1;
    markTile(i);redrawAround(i)}
  for(const t of towns)countPlans(t);
  painted=true;afterPaint();terrainChanged();buildTools();
}
function applyTile(i){
  if(struct[i]===S_CENTER)return;
  if(tool==='berry'){if(pass(i)&&ter[i]!==FA&&ter[i]!==TU&&ter[i]!==BR&&!struct[i]&&!bush[i]){remember(i);bush[i]=1;berry[i]=Math.max(berry[i],2);berrySt[i]=1;markTile(i)}return}
  const to=TMAP[tool];if(to===undefined)return;
  if(ter[i]===to&&!(to===G&&(road[i]||bush[i]||trailSt[i])))return;
  remember(i);ter[i]=to;
  if(to===FO)woodA[i]=1;
  if(to===WA)fish[i]=3;
  if(to===MO||to===WA||to===G){bush[i]=0;road[i]=0;trailSt[i]=0;wear[i]=0}
  if((to===MO||to===WA)&&struct[i]){struct[i]=0;structTown[i]=-1}
  crop[i]=0;cropSt[i]=0;fire[i]=0;
  if(plan[i]){const t=towns.find(t=>t.id===planTown[i]);if(t)t.pc[plan[i]]=Math.max(0,(t.pc[plan[i]]||1)-1);plan[i]=0;planTown[i]=-1;prog[i]=0}
  markTile(i);redrawAround(i);painted=true;
}
function paintAt(wx,wy){
  const r=S.brush,cx=Math.floor(wx),cy=Math.floor(wy),R=r-.5;
  for(let dy=-r;dy<=r;dy++)for(let dx=-r;dx<=r;dx++){if(dx*dx+dy*dy>R*R+.3)continue;const X=cx+dx,Y=cy+dy;if(inb(X,Y))applyTile(idx(X,Y))}
}
function afterPaint(){
  if(!painted)return;painted=false;
  if(!fieldsDirty){fieldsDirty=true;dirtyTimer=.15}
  for(const p of people)if(!pass(p.ti)){const j=nearestPassable(p.ti);if(j>=0){p.ti=j;p.x=j%W+.5;p.y=((j/W)|0)+.5;endTask(p)}}
  for(const a of animals.slice())if(!pass(a.ti)){const j=nearestPassable(a.ti);if(j>=0){a.ti=j;a.x=j%W+.5;a.y=((j/W)|0)+.5;a.tx=-1}else killAnimal(a)}
  for(const p of people)if(p.task&&p.path)p.path=null;
}
function spawnAt(wx,wy){
  const i=idx(clamp(wx|0,0,W-1),clamp(wy|0,0,H-1));
  if(tool==='bolt'){strike(i,false);return}
  const j=nearestPassable(i);if(j<0)return;
  if(tool==='people')newBand(j,4);
  else if(tool==='deer'){for(let k=0;k<3;k++)makeAnimal('deer',j).x+=rnd(-.4,.4)}
  else if(tool==='wolf'){S.wolves=true;makeAnimal('wolf',j)}
}

// ---------- input ----------
const ptrs=new Map();let gest=null,lastSpawn=0;
const pt=e=>{const r=cv.getBoundingClientRect();return{x:e.clientX-r.left,y:e.clientY-r.top}};
cv.addEventListener('pointerdown',e=>{
  try{cv.setPointerCapture(e.pointerId)}catch(_){}
  const p=pt(e);ptrs.set(e.pointerId,p);
  if(ptrs.size===1){
    gest={mode:tool==='look'?'pan':TMAP[tool]!==undefined||tool==='berry'?'paint':'spawn',sx:p.x,sy:p.y,lx:p.x,ly:p.y,cx:cam.x,cy:cam.y,moved:false};
    if(gest.mode==='paint')strokeStart();
    const[wx,wy]=toWorld(p.x,p.y);
    if(gest.mode==='spawn'){spawnAt(wx,wy);lastSpawn=performance.now()}
  }else if(ptrs.size===2){
    const[a,b]=[...ptrs.values()];const mx=(a.x+b.x)/2,my=(a.y+b.y)/2;
    strokeEnd();gest={mode:'pinch',d0:Math.hypot(a.x-b.x,a.y-b.y)||1,z0:cam.z,w:toWorld(mx,my)};follow=false;
  }
});
cv.addEventListener('pointermove',e=>{
  if(!ptrs.has(e.pointerId)||!gest)return;const p=pt(e);ptrs.set(e.pointerId,p);
  if(gest.mode==='pinch'&&ptrs.size>=2){const[a,b]=[...ptrs.values()];const d=Math.hypot(a.x-b.x,a.y-b.y),mx=(a.x+b.x)/2,my=(a.y+b.y)/2;
    cam.z=clamp(gest.z0*d/gest.d0,3,48);cam.x=gest.w[0]-(mx-CW/2)/cam.z;cam.y=gest.w[1]-(my-CH/2)/cam.z;return}
  if(Math.hypot(p.x-gest.sx,p.y-gest.sy)>8)gest.moved=true;
  if(gest.mode==='pan'){if(gest.moved){follow=false;cam.x=gest.cx-(p.x-gest.sx)/cam.z;cam.y=gest.cy-(p.y-gest.sy)/cam.z}}
  else if(gest.mode==='paint'){if(!gest.moved)return;if(!gest.started){gest.started=true;gest.lx=gest.sx;gest.ly=gest.sy;const[sx,sy]=toWorld(gest.sx,gest.sy);paintAt(sx,sy)}const[ax,ay]=toWorld(gest.lx,gest.ly),[bx,by]=toWorld(p.x,p.y);const n=Math.ceil(Math.hypot(bx-ax,by-ay)/.5);for(let k=1;k<=n;k++)paintAt(ax+(bx-ax)*k/n,ay+(by-ay)*k/n);afterPaint()}
  else if(gest.mode==='spawn'&&tool!=='bolt'&&performance.now()-lastSpawn>350&&gest.moved){const[wx,wy]=toWorld(p.x,p.y);spawnAt(wx,wy);lastSpawn=performance.now()}
  gest.lx=p.x;gest.ly=p.y;
});
function pend(e){
  if(!ptrs.has(e.pointerId))return;ptrs.delete(e.pointerId);
  if(gest&&gest.mode==='paint'&&!gest.started&&ptrs.size===0){const[wx,wy]=toWorld(gest.sx,gest.sy);paintAt(wx,wy);afterPaint()}
  if(gest&&gest.mode==='pan'&&!gest.moved&&ptrs.size===0){const[wx,wy]=toWorld(gest.sx,gest.sy);tapAt(wx,wy)}
  if(ptrs.size===0){gest=null;strokeEnd()}else if(gest&&gest.mode==='pinch')gest={mode:'none'};
}
cv.addEventListener('pointerup',pend);cv.addEventListener('pointercancel',pend);
cv.addEventListener('wheel',e=>{e.preventDefault();const p=pt(e);const w=toWorld(p.x,p.y);cam.z=clamp(cam.z*Math.exp(-e.deltaY*.0015),3,48);cam.x=w[0]-(p.x-CW/2)/cam.z;cam.y=w[1]-(p.y-CH/2)/cam.z},{passive:false});
addEventListener('keydown',e=>{if(e.target.tagName==='INPUT')return;if(e.key===' '){e.preventDefault();togglePause()}if(e.key==='+'||e.key==='=')faster();if(e.key==='-')slower()});
function tapAt(wx,wy){
  // finger-sized targets: about 26 screen px for people, 30 px for a village, whatever the zoom
  const pr=clamp(26/cam.z,.75,2.2),vr=clamp(30/cam.z,1.3,2.6);
  let best=null,bd=pr;for(const p of people){if(p.act==='sleep'&&p.inHouse)continue;const d=Math.hypot(p.x+p.ox-wx,p.y+p.oy-wy+.1);if(d<bd){bd=d;best=p}}
  let vt=null,vd=vr;for(const t of towns){const d=Math.hypot(t.c%W+.5-wx,((t.c/W)|0)+.5-wy);if(d<vd){vd=d;vt=t}}
  if(best&&(!vt||bd<=vd)){selectPerson(best);return}
  if(vt){openSheet('towns',vt.id);return}
  selectPerson(null);
}

// ---------- info card ----------
const ACTS={work:'Working',drink:'Getting water',eat:'Eating',sleep:'Sleeping',warm:'Warming up by the fire',flee:'Running away',play:'Playing'};
const JOBS={food:'Finding food',wood:'Chopping wood',haul:'Carrying water home in jugs',dig:'Digging a tunnel',bridge:'Building a bridge',pave:'Paving a road',house:'Building a house',well:'Digging a well',farm:'Planting a field',travel:'Walking to a new home',roam:'Wandering'};
function taskText(p){
  const T=p.task;if(!T)return 'Thinking';
  if(T.k==='work'&&T.job){const J=T.job;if(J.type==='food'){return{hunt:'Hunting deer',berry:'Picking berries',berry2:'Picking berries',fish:'Going fishing',fish2:'Fishing',harvest:'Harvesting the field',harvest2:'Harvesting the field',home:'Bringing food home',none:'Looking for food'}[J.st]||'Looking for food'}
    if(J.st==='home')return 'Bringing it home';if(J.type==='dig'&&p.town&&has(p.town,'blasting'))return 'Setting a blasting charge';return JOBS[J.type]||'Working'}
  if(T.k==='drink'){if(T.st==='none')return 'Thirsty, and can find no way to water';if(T.st==='rain')return 'Drinking rain';if(T.st==='store')return 'Drinking from the village jugs';return 'Walking to water'}
  if(T.k==='eat'&&T.st==='none')return 'Hungry, and can find no food';
  return ACTS[T.k]||'Busy';
}
function selectPerson(p){sel=p;follow=!!p;renderInfo()}
function bar(lbl,v,col){return `<div class="bar"><span>${lbl}</span><i><b style="width:${Math.round(clamp(v,0,100))}%;background:${v<25?'var(--bad)':v<50?'var(--acc)':col||'var(--good)'}"></b></i></div>`}
function renderInfo(){
  const el=$('info');if(!sel||sel.dead){el.style.display='none';return}
  const p=sel,t=p.town;el.style.display='block';
  el.innerHTML=`<h3><span class="dot" style="background:${p.shirt}"></span>${esc(p.name)}</h3>
  <div class="sub">${p.age<5?'Child':'Adult'}, age ${Math.floor(p.age)} · ${t?esc(t.founded?t.name:'Looking for a home'):'Wanderer'}</div>
  <div class="sub" style="color:var(--ink)">${esc(taskText(p))}</div>
  ${bar('Water',p.thirst)}${bar('Food',p.hunger)}${bar('Energy',p.energy)}${bar('Warmth',p.warmth)}${bar('Health',p.health)}
  <div class="row"><button id="iFollow" class="${follow?'on':''}">${follow?'Following':'Follow'}</button><button id="iClose">Close</button></div>`;
  $('iFollow').onclick=()=>{follow=!follow;renderInfo()};$('iClose').onclick=()=>selectPerson(null);
}

// ---------- sheet ----------
let sheetTab=null,pendingScen=null;
let sheetFocus=null,sheetPress=false,lastTownsHtml='';
function openSheet(tab,focus){sheetTab=tab;sheetFocus=focus??null;lastTownsHtml='';$('sheet').classList.add('open');renderSheet();if(tab==='towns')$('shBody').scrollTop=0}
function closeSheet(){sheetTab=null;$('sheet').classList.remove('open')}
const SCEN=[['wall','Mountain wall','A village with water behind a mountain ridge'],['valley','River valley','A wandering band, a river and hills'],['islands','Islands','Land scattered across the sea'],['meadow','Dry meadow','No water anywhere. Paint some in'],['random','Surprise me','A random new world']];
function startScenario(k){
  const seed=ri(1,1e9);
  if(k==='wall')genWall(seed);else if(k==='valley')genValley(seed);else if(k==='islands')genIslands(seed);else if(k==='meadow')genMeadow(seed);else genValley(seed,Math.random()<.6);
  const t=towns[0];if(t){cam.x=t.c%W+.5;cam.y=((t.c/W)|0)+.5}else{cam.x=W/2;cam.y=H/2}
  cam.z=Math.max(14,Math.min(CW,CH)/26);if(k==='wall'){cam.x=56;cam.y=40;cam.z=Math.max(7,Math.min(CW/48,CH/40))}
  selectPerson(null);S.paused=false;updTop();save();
}
const WX=[['auto','Auto'],['clear','Clear'],['rain','Rain'],['storm','Storm'],['drought','Heat wave'],['snow','Snow']];
function renderSheet(){
  for(const b of $('tabs').querySelectorAll('[data-tab]'))b.classList.toggle('on',b.dataset.tab===sheetTab);
  const B=$('shBody');
  if(sheetTab==='world'){
    B.innerHTML=`<h4>Weather</h4><div class="seg">${WX.map(w=>`<button data-wx="${w[0]}" class="${S.wxMode===w[0]?'on':''}">${w[1]}</button>`).join('')}</div>
    <h4>Temperature</h4><div class="lbl"><span>Colder</span><span id="tLbl">${S.tempOff>0?'+':''}${S.tempOff}°</span><span>Hotter</span></div><input id="tOff" type="range" min="-15" max="15" step="1" value="${S.tempOff}">
    <h4>Wildlife</h4><div class="lbl"><span>Fewer deer</span><span>More deer</span></div><input id="deer" type="range" min="0" max="2.5" step=".1" value="${S.deerAmt}">
    <div class="seg"><button id="wolfT" class="${S.wolves?'on':''}">Wolves ${S.wolves?'on':'off'}</button></div>
    <h4>Show on map</h4><div class="seg"><button id="rtT" class="${S.showRoutes?'on':''}">Paths to water</button><button id="plT" class="${S.showPlans?'on':''}">Building plans</button></div>
    <h4>New world</h4><div class="grid">${SCEN.map(s=>`<button data-scen="${s[0]}" class="${pendingScen===s[0]?'on':''}">${s[1]}</button>`).join('')}</div>
    ${pendingScen?`<p>This replaces your current world.</p><div class="row"><button id="scGo" class="on">Start ${esc(SCEN.find(s=>s[0]===pendingScen)[1])}</button><button id="scNo">Keep this one</button></div>`:''}`;
    for(const b of B.querySelectorAll('[data-wx]'))b.onclick=()=>{S.wxMode=b.dataset.wx;if(S.wxMode!=='auto')S.weather=S.wxMode;else rollWeather();renderSheet();updTop()};
    $('tOff').oninput=e=>{S.tempOff=+e.target.value;$('tLbl').textContent=(S.tempOff>0?'+':'')+S.tempOff+'°';updTop()};
    $('deer').oninput=e=>{S.deerAmt=+e.target.value};
    $('wolfT').onclick=()=>{S.wolves=!S.wolves;if(S.wolves&&!animals.some(a=>a.kind==='wolf'))sprinkle(2,'wolf',i=>ter[i]===FO||ter[i]===G);renderSheet()};
    $('rtT').onclick=()=>{S.showRoutes=!S.showRoutes;renderSheet()};$('plT').onclick=()=>{S.showPlans=!S.showPlans;renderSheet()};
    for(const b of B.querySelectorAll('[data-scen]'))b.onclick=()=>{pendingScen=b.dataset.scen;renderSheet()};
    if(pendingScen){$('scGo').onclick=()=>{const k=pendingScen;pendingScen=null;closeSheet();startScenario(k)};$('scNo').onclick=()=>{pendingScen=null;renderSheet()}}
  }else if(sheetTab==='towns'){
    if(!towns.length){lastTownsHtml='';B.innerHTML='<p>No villages yet. Open Life, pick People and tap the map to drop a band of villagers.</p>';return}
    const list=sheetFocus!=null?towns.slice().sort((a,b)=>(b.id===sheetFocus)-(a.id===sheetFocus)):towns;
    const html=list.map(t=>{
      const mem=people.filter(p=>p.town===t),wd=WF[t.c];
      const ideas=['water','food','travel','build','cold'].map(d=>nextTech(t,d)).filter((x,k,a)=>x&&a.indexOf(x)===k);
      const proj=[];if(hasPlan(t,P_DIG))proj.push(`Tunnel: ${t.pc[P_DIG]} rock tiles left`);if(hasPlan(t,P_BRIDGE))proj.push(`Bridge: ${t.pc[P_BRIDGE]} spans left`);if(hasPlan(t,P_WELL))proj.push('Digging a well');if(hasPlan(t,P_HOUSE))proj.push('Building houses');if(hasPlan(t,P_PAVE))proj.push('Paving trails');if(hasPlan(t,P_FARM))proj.push('Planting fields');
      return `<div class="town"${t.id===sheetFocus?' style="outline:2px solid var(--acc)"':''}><h5><span class="dot" style="background:${t.col}"></span>${esc(t.name)}${t.founded?'':' (on the move)'}</h5>
      <div class="stats"><span>People <b>${mem.length}</b>/${t.cap}</span><span>Food <b>${Math.floor(t.food)}</b></span><span>Wood <b>${Math.floor(t.wood)}</b></span><span>Stone <b>${Math.floor(t.stone)}</b></span>${has(t,'pottery')?`<span>Water jugs <b>${Math.floor(t.water)}</b></span>`:''}</div>
      <div class="stats">${!t.founded?'':wd===Infinity?'<span class="warn">No way to reach water</span>':`<span>Walk to water <b>${Math.round(wd)}</b> steps</span>`}</div>
      ${t.tech.length?`<div class="chips">${t.tech.map(id=>`<span class="chip">${esc(TECHBY[id].name)}</span>`).join('')}</div>`:''}
      ${ideas.length?'<div style="font-size:14px;color:var(--dim);margin-top:6px">Working out</div>'+ideas.map(x=>`<div class="idea">${esc(x.name)} <span style="color:var(--dim)">· ${esc(x.what)}</span><i><b style="width:${Math.min(100,Math.round((t.prog[x.id]||0)/x.cost*100))}%"></b></i></div>`).join(''):''}
      ${proj.length?`<div class="stats" style="margin-top:6px">${proj.map(esc).join(' · ')}</div>`:''}
      ${t.log.length?`<ul class="log">${t.log.map(l=>`<li>${esc(l)}</li>`).join('')}</ul>`:''}
      <div class="row"><button data-go="${t.c}">Go there</button></div></div>`}).join('');
    if(html!==lastTownsHtml){lastTownsHtml=html;B.innerHTML=html}
  }else{
    B.innerHTML=`<h4>Watching</h4><p>Villagers get thirsty, hungry, tired and cold, and decide for themselves what to do about it. Tap a villager to see what they are thinking and follow them. The dashed line from each village shows the way its people walk to water.</p>
    <h4>Shaping the world</h4><p>Tap Land at the bottom, pick mountains, water, forests, hills, plains, sand or berries, and drag on the map to paint. Size changes the brush, and Undo takes back your last strokes. Life drops in people, deer and wolves, and Powers holds lightning. Drag with two fingers to move and pinch to zoom, or tap Look to move with one finger. Tap a village to see how it is doing.</p>
    <h4>How they solve problems</h4><p>Busy routes wear into trails, and trails are faster. Struggles give them ideas: long walks for water lead to clay jugs, then picks for tunnels, wells and blasting powder. Hunger leads to spears, fishing and farming. Crowding sends settlers off to found new villages. If water is cut off completely, they drink rain, dig through, or leave to find water.</p>
    <h4>Try this</h4><p>In Mountain wall, close the gap at the bottom of the ridge with the Mountain tool and watch what they do. Or paint a river through the middle of a village.</p>
    <h4>Time</h4><p>Use the arrows at the top to slow down or speed up time, and the pause button to freeze it. Your world is saved in this browser as you play.</p>`;
  }
}
for(const b of $('tabs').querySelectorAll('[data-tab]'))b.onclick=()=>openSheet(b.dataset.tab);
$('shBody').addEventListener('click',e=>{const b=e.target.closest&&e.target.closest('[data-go]');if(!b)return;const c=+b.dataset.go;cam.x=c%W+.5;cam.y=((c/W)|0)+.5;cam.z=Math.max(cam.z,14);follow=false;closeSheet()});
$('sheet').addEventListener('pointerdown',()=>{sheetPress=true});
for(const ev of['pointerup','pointercancel'])addEventListener(ev,()=>{setTimeout(()=>{sheetPress=false},250)});
$('shClose').innerHTML=ic('close');$('shClose').onclick=closeSheet;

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
const ARR=()=>({ter,wear,road,trailSt,bush,berry,woodA,fish,fire,burn,plan,planTown,struct,structTown,crop,cropSt,prog,houseLvl,berrySt});
function b64(a){const u=new Uint8Array(a.buffer,a.byteOffset,a.byteLength);let s='';for(let i=0;i<u.length;i+=0x8000)s+=String.fromCharCode.apply(null,u.subarray(i,i+0x8000));return btoa(s)}
function unb64(s,T){const b=atob(s),u=new Uint8Array(b.length);for(let i=0;i<b.length;i++)u[i]=b.charCodeAt(i);return new T(u.buffer)}
function serialize(){
  const A=ARR(),arr={};for(const k in A)arr[k]=b64(A[k]);
  return {v:1,S:{...S},arr,towns:towns.map(t=>({...t,hf:null,route:null})),
    people:people.map(p=>({...p,town:towns.indexOf(p.town),task:null,path:null,nx:-1,act:p.act==='sleep'?'':p.act})),
    animals:animals.map(a=>({...a,target:null})),graves,cam:{...cam}};
}
function deserialize(d){
  if(!d||d.v!==1||!d.arr)return false;
  const A=ARR();for(const k in A){const T=A[k].constructor;const v=unb64(d.arr[k],T);if(v.length!==N)return false}
  ter=unb64(d.arr.ter,Uint8Array);wear=unb64(d.arr.wear,Float32Array);road=unb64(d.arr.road,Uint8Array);trailSt=unb64(d.arr.trailSt,Uint8Array);bush=unb64(d.arr.bush,Uint8Array);
  berry=unb64(d.arr.berry,Float32Array);woodA=unb64(d.arr.woodA,Float32Array);fish=unb64(d.arr.fish,Float32Array);fire=unb64(d.arr.fire,Float32Array);burn=unb64(d.arr.burn,Float32Array);
  plan=unb64(d.arr.plan,Uint8Array);planTown=unb64(d.arr.planTown,Int16Array);struct=unb64(d.arr.struct,Uint8Array);structTown=unb64(d.arr.structTown,Int16Array);
  crop=unb64(d.arr.crop,Float32Array);cropSt=unb64(d.arr.cropSt,Uint8Array);prog=unb64(d.arr.prog,Float32Array);houseLvl=unb64(d.arr.houseLvl,Uint8Array);berrySt=unb64(d.arr.berrySt,Uint8Array);
  Object.assign(S,d.S);S.shake=0;S.flash=0;
  towns=d.towns.map(t=>({...t,hf:new Float32Array(N).fill(Infinity),wd:t.wd??Infinity}));
  people=d.people.map(p=>({...p,town:towns[p.town]||null,task:null,path:null}));
  animals=d.animals;graves=(d.graves||[]).filter(g=>g&&g.t>0).slice(-80);particles=[];strikes=[];bombs=[];
  for(const t of towns)if(t.wd===null)t.wd=Infinity;
  Object.assign(cam,d.cam||{});
  computeFields();redrawAll();return true;
}
const KEY='pocket-valley-v1';
function save(){try{const s=JSON.stringify(serialize());localStorage.setItem(KEY,s)}catch(_){}}
function loadSaved(){try{const s=localStorage.getItem(KEY);return s?JSON.parse(s):null}catch(_){return null}}
document.addEventListener('visibilitychange',()=>{if(document.hidden&&started)save()});

// ---------- start screen ----------
let started=false;
function showStart(){
  $('start').style.display='flex';
  $('scen').innerHTML=SCEN.map(s=>`<button data-s="${s[0]}">${s[1]}<small>${s[2]}</small></button>`).join('');
  for(const b of $('scen').querySelectorAll('button'))b.onclick=()=>{$('start').style.display='none';started=true;startScenario(b.dataset.s)};
  const sv=loadSaved();
  if(sv)$('contRow').innerHTML='<button id="cont" class="on">Continue my world</button>';
  if(sv)$('cont').onclick=()=>{if(deserialize(sv)){$('start').style.display='none';started=true;updTop()}else $('contRow').innerHTML='<p>That save could not be opened. Pick a new world.</p>'};
}

// ---------- loop ----------
const SEC_PER_HOUR=3,STEP=.02;let last=0,acc=0,uiT=0,saveT=0;
function frame(now){
  const rdt=Math.min(.1,Math.max(0,(now-(last||now))/1000));last=now;
  if(started&&!S.paused){acc+=rdt*S.speed/SEC_PER_HOUR;let n=0;const t0=performance.now();while(acc>=STEP&&n<80&&(n<6||performance.now()-t0<14)){step(STEP);acc-=STEP;n++}if(acc>STEP*8)acc=STEP*8}
  if(fieldsDirty){dirtyTimer-=rdt;if(dirtyTimer<=0)computeFields()}
  render(rdt);
  uiT-=rdt;if(uiT<=0){uiT=.3;updTop();if(sel)renderInfo();if(sheetTab==='towns'&&!sheetPress&&!(document.activeElement&&document.activeElement.closest&&document.activeElement.closest('#sheet')))renderSheet()}
  saveT+=rdt;if(started&&saveT>20){saveT=0;save()}
  requestAnimationFrame(frame);
}
globalThis.__pv={S,step,get people(){return people},get towns(){return towns},get animals(){return animals},genWall,genValley,genIslands,genMeadow,computeFields,render,WF:()=>WF,ter:()=>ter,plan:()=>plan,applyPaint:(x,y,t)=>{const o=tool;tool=t;paintAt(x,y);afterPaint();tool=o},cam,startScenario,serialize,deserialize,idx,MO,WA,TU,RU,setStarted:v=>{started=v},undo,strokeStart,strokeEnd,tapAt,get graves(){return graves},get sheetFocus(){return sheetFocus},get undoCount(){return UNDO.length},die};
addEventListener("resize",()=>{resize();clampCam()});
// boot
resize();buildTools();updTop();
genWall(12345);cam.x=56;cam.y=40;cam.z=Math.max(7,Math.min(CW/48,CH/40));
const hot=globalThis.claude&&globalThis.claude.hot;
function boot(data){
  if(data&&data.world&&deserialize(data.world)){started=true;$('start').style.display='none';updTop()}
  else showStart();
  hot&&hot.snapshot&&hot.snapshot(()=>started?{world:serialize()}:{});
  requestAnimationFrame(frame);
}
if(hot&&hot.ready)hot.ready(boot);else boot(hot&&hot.data||{});
})();
