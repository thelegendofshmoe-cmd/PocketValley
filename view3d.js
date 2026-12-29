// Pocket Valley 3D view. Draws the world that game.js simulates; it never changes the simulation.
// game.js calls PV3D(A) once, where A gives live access to the world, and gets back the view or null when the
// device has no WebGL. Map x and y are ground coordinates, height is up. One tile is one unit.
// The map is flat in memory and wraps round from east to west. Everything here is placed on that flat map, and the
// last step before the screen, bend(), rolls it onto a ball. The spot the camera looks at is the top of the ball.
globalThis.PV3D=function(A){
'use strict';
const {W,H,N,cv,ctx,cam,S}=A;
const G=0,FO=1,HI=2,MO=3,WA=4,SA=5,TU=6,BR=7,RU=8,FA=9;
const P_DIG=1,P_BRIDGE=2,P_PAVE=3,P_HOUSE=4,P_WELL=5,P_FARM=6;
const S_HOUSE=1,S_CENTER=2,S_WELL=3,S_DRY=4,S_GRAN=5,S_DOCK=6,S_WALL=7,S_TEMPLE=8,S_MARKET=9,S_HALL=10,S_PART=11,S_MILL=12,S_KEEP=13,S_FACT=14,S_STATION=15,S_POWER=16,S_HOSP=17,S_AIR=18,S_PAD=19;
const DX=[1,-1,0,0,1,1,-1,-1],DY=[0,0,1,-1,1,-1,1,-1];
const clamp=(v,a,b)=>v<a?a:v>b?b:v,mix=(a,b,t)=>a+(b-a)*t,sstep=(a,b,v)=>{const t=clamp((v-a)/(b-a),0,1);return t*t*(3-2*t)};
const rnd=(a,b)=>a+Math.random()*(b-a);
const inb=(x,y)=>y>=0&&y<H; // there is no east or west edge
const wx=x=>(x%W+W)%W,wd=d=>d-W*Math.round(d/W),hyp=(a,b)=>Math.hypot(wd(a),b),idx=(x,y)=>y*W+(x<0?x+W:x>=W?x-W:x);
const we=i=>i%W?i-1:i+W-1,ea=i=>i%W===W-1?i-W+1:i+1;
const hash=i=>{let h=i*374761393;h=(h^(h>>>13))*1274126177;return((h^(h>>>16))>>>0)/4294967296};
const hex=s=>{if(s.length===4)s='#'+s[1]+s[1]+s[2]+s[2]+s[3]+s[3];const v=parseInt(s.slice(1),16);return[(v>>16)/255,((v>>8)&255)/255,(v&255)/255]};
const HEX=new Map(),col=s=>{let c=HEX.get(s);if(!c){c=hex(s);HEX.set(s,c)}return c};
const WL=-.14;            // water level
const DEF_YAW=.42,DEF_PITCH=.86,MIN_PITCH=.42,MAX_PITCH=1.5,FOV=.6;

const canvas=A.canvas;let gl=null,ang=null;
function getGL(){
  try{gl=canvas.getContext('webgl',{antialias:true,alpha:false,depth:true,stencil:false,powerPreference:'high-performance'})}catch(_){gl=null}
  if(!gl)return false;
  ang=gl.getExtension('ANGLE_instanced_arrays');
  const ok=ang&&gl.getExtension('OES_standard_derivatives');
  const p=gl.getShaderPrecisionFormat(gl.FRAGMENT_SHADER,gl.HIGH_FLOAT);
  return !!(ok&&p&&p.precision>0);
}
if(!getGL())return null;

// ---------- the round world ----------
// The flat map is a Mercator map of a ball: squares stay square, they only get smaller toward the poles. B is the spot in the
// middle of the view. In view space that spot is 0,0,0, up is up, and one tile there is one unit.
const RAD=W/(2*Math.PI),HH=H/2,B={x:0,y:HH,u:0,s:1,t:0,r:RAD};
function center(){B.x=wx(cam.x);B.y=cam.y;B.u=(cam.y-HH)/RAD;B.s=1/Math.cosh(B.u);B.t=Math.tanh(B.u);B.r=RAD/B.s}
function bend(x,h,y){
  const u=(y-HH)/RAD,s=1/Math.cosh(u),a=wd(x-B.x)/RAD/2,sa=Math.sin(a),ca=Math.cos(a),sh=Math.sinh((y-B.y)/RAD/2),ch=Math.cosh((u+B.u)/2),r=RAD+h*s;
  return [r*s*2*sa*ca/B.s,(h*s-r*2*s*B.s*(sh*sh+sa*sa))/B.s,r*s*(2*B.s*ch*sh+B.t*2*sa*sa)/B.s];
}
function flat(p){ // and back again: view space to [map x, height, map y]
  const E=p[0]*B.s,U=p[1]*B.s+RAD,Q=p[2]*B.s,r=Math.hypot(E,U,Q)||1e-6,q=clamp((Q*B.s+U*B.t)/r,-.999999,.999999),o=U*B.s-Q*B.t;
  return [B.x+Math.atan2(E,o)*RAD,(r-RAD)/Math.sqrt(1-q*q),HH+Math.atanh(q)*RAD];
}
const RIM=.06; // where the polar ice begins

// ---------- noise table (wraps at 256) ----------
const NOI=new Float32Array(65536);
{let s=77;const R=()=>{s=(s*1103515245+12345)&0x7fffffff;return s/0x7fffffff};
  for(const [cells,amp] of [[16,.5],[32,.27],[64,.15],[128,.08]]){const g=new Float32Array(cells*cells);for(let i=0;i<g.length;i++)g[i]=R();const st=256/cells;
    for(let y=0;y<256;y++)for(let x=0;x<256;x++){const fx=x/st,fy=y/st,x0=fx|0,y0=fy|0,x1=(x0+1)%cells,y1=(y0+1)%cells;let u=fx-x0,v=fy-y0;u=u*u*(3-2*u);v=v*v*(3-2*v);
      NOI[y*256+x]+=amp*((g[y0*cells+x0]*(1-u)+g[y0*cells+x1]*u)*(1-v)+(g[y1*cells+x0]*(1-u)+g[y1*cells+x1]*u)*v)}}}
const noi=(x,y)=>NOI[((y|0)&255)*256+((x|0)&255)];

// ---------- land heights: one point at every tile centre, edge and corner ----------
const VW=2*W+1,VH=2*H+1,vh=new Float32Array(VW*VH),hCur=new Float32Array(N),hTgt=new Float32Array(N),md=new Float32Array(N),lt=new Uint8Array(N).fill(255),lr=new Uint8Array(N),ls=new Uint8Array(N);
const way=i=>A.road[i]*4+A.trailSt[i]+(A.struct[i]===S_CENTER?16:0);
const isW=t=>t===WA||t===BR;
function mountainDepth(){ // how far each mountain tile is from the foot of the mountain
  const ter=A.ter;for(let i=0;i<N;i++)md[i]=ter[i]===MO?9:0;
  const f=(i,j,c)=>{if(md[j]+c<md[i])md[i]=md[j]+c};
  for(let e=0;e<2;e++){ // twice, so it also settles across the line where the map joins up
    for(let i=0;i<N;i++){if(!md[i])continue;const a=we(i),b=ea(i);f(i,a,1);if(i>=W){f(i,i-W,1);f(i,a-W,1.41);f(i,b-W,1.41)}}
    for(let i=N-1;i>=0;i--){if(!md[i])continue;const a=we(i),b=ea(i);f(i,b,1);if(i<N-W){f(i,i+W,1);f(i,b+W,1.41);f(i,a+W,1.41)}}}
}
function tileHeight(i){
  const ter=A.ter,t=ter[i],x=i%W,y=(i/W)|0,n=noi(x*5.2+9,y*5+31); // steps that fit the width, so the bumps join up too
  if(t===WA||t===BR){let c=0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y)||isW(ter[idx(X,Y)]))c++}return -.42-.5*(c/8)}
  if(t===SA)return .02+.08*n;if(t===FA)return .12;if(t===TU)return .1;if(t===RU)return .18+.1*hash(i);
  if(t===HI){let c=0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(inb(X,Y)&&(ter[idx(X,Y)]===HI||ter[idx(X,Y)]===MO))c++}return .55+.55*n+.6*(c/8)}
  if(t===MO){const D=Math.min(md[i],5);return 1.35+(D-1)*1.05+(noi(x*11.2+5,y*11+70)-.45)*2.2+hash(i+N)*.6}
  return .06+.16*n+.55*noi(x*2.4+60,y*2.3+20);
}
function vertexHeight(a,b){return b===0||b===VH-1?Math.min(vertexH(a,b),RIM-.04):vertexH(a,b)}
function vertexH(a,b){
  a%=2*W;const ter=A.ter;if(a&1&&b&1)return hCur[((b-1)>>1)*W+((a-1)>>1)];
  const xa=a&1?[(a-1)>>1]:[(a>>1)-1,a>>1],ya=b&1?[(b-1)>>1]:[(b>>1)-1,b>>1];
  let lo=0,nl=0,hi=0,nh=0,wa=0;
  for(const y of ya)for(const x of xa){if(!inb(x,y))continue;const i=idx(x,y),t=ter[i];if(t===MO){hi+=hCur[i];nh++}else{if(isW(t))wa++;lo+=hCur[i];nl++}}
  const j=hash(a*7919+b*104729)-.5;
  if(!nl)return hi/nh+j*.5;
  let base=lo/nl;if(wa&&(wa<nl||nh))base=WL+.012+(nl-wa)*.022;
  if(nh)return Math.max(base,WL+.03)+.13*(hi/nh-base);
  return base;
}
function gyFrom(F,x,y){ // ground height at any spot
  const a=Math.min(wx(x)*2,VW-1.001),b=clamp(y*2,0,VH-1.001),a0=a|0,b0=b|0,u=a-a0,v=b-b0,k=b0*VW+a0;
  return (F[k]*(1-u)+F[k+1]*u)*(1-v)+(F[k+VW]*(1-u)+F[k+VW+1]*u)*v;
}
let FL=vh;const gy=(x,y)=>gyFrom(FL,x,y); // FL is the ground being looked at: the Earth's, or the Moon's
const DECK=.13;
function walkY(x,y){const i=clamp(y|0,0,H-1)*W+Math.floor(wx(x));return A.ter[i]===BR?DECK+.03:Math.max(gyFrom(vh,x,y),WL)}

// ---------- ground picture: colours painted per tile, edges blended so tiles don't show ----------
const TS=16,CX=32,CY=32,NCX=Math.ceil(W/CX),NCY=Math.ceil(H/CY),TEX=CX*TS,tile=new Uint8Array(TS*TS*4);
const LOOKS=globalThis.PVLooks;let SKIN=LOOKS[0],PAL=SKIN.pal; // what this planet looks like
const ROCK=[0,0,0,1,0,0,0,0,.35,0];
function trailTile(j){return A.road[j]===2||A.trailSt[j]>0}
function links(i){ // pieces of path that cross this tile
  const x=i%W,y=(i/W)|0,out=[],{road,trailSt,ter,struct}=A;
  const w=j=>road[j]===2?.27:trailSt[j]===2?.2:.13;
  if(trailTile(i))for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(trailTile(j)||ter[j]===BR||ter[j]===TU||struct[j]===S_CENTER)out.push([.5,.5,.5+DX[d],.5+DY[d],w(i),road[i]===2?1:0])}
  for(let d=4;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,y),k=Y*W+x;if(trailTile(j)&&trailTile(k))out.push([.5+DX[d],.5,.5,.5+DY[d],Math.min(w(j),w(k)),road[j]===2&&road[k]===2?1:0])}
  if(trailTile(i))out.push([.5,.5,.5,.5,w(i),road[i]===2?1:0]);
  return out;
}
function paintTile(i,out){
  const ter=A.ter,x=i%W,y=(i/W)|0,t=ter[i],L=links(i),burnt=A.burn[i]>0,st=A.struct[i],h=hash(i);
  const own=t===FA||t===TU,BN=burnt?[A.burn[we(i)]>0,A.burn[ea(i)]>0,y>0&&A.burn[i-W]>0,y<H-1&&A.burn[i+W]>0]:null;
  // ground kinds of the 3x3 tiles around; fields and tunnels keep their own square
  const K=[];for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const Y=clamp(y+dy,0,H-1);let k=ter[idx(x+dx,Y)];if(k===FA)k=G;if(k===TU)k=dx||dy?RU:TU;if(k===BR)k=WA;K.push(k)}
  let same=true;for(let k=1;k<9;k++)if(K[k]!==K[0]){same=false;break}
  let o=0;
  for(let py=0;py<TS;py++)for(let px=0;px<TS;px++){
    const wx=x*TS+px,wy=y*TS+py,n1=noi(wx,wy),n2=noi(wx*2+90,wy*2+17),n3=noi(wx*5+3,wy*5+60),gr=hash(wx*31+wy*57251)-.5;
    let r,g,b,a;
    if(t===FA){
      const f=(py+.5)/TS*5,row=Math.abs((f%1)-.5)*2,e=sstep(0,.1,Math.min(px,TS-1-px,py,TS-1-py)/TS+.04);
      const q=.72+.5*row+gr*.12;r=mix(118,112*q,e);g=mix(150,74*q,e);b=mix(62,48*q,e);a=0;
    }else if(t===TU){const q=.9+gr*.25+(n3-.5)*.4;r=122*q;g=100*q;b=78*q;a=0}
    else if(same){const c=PAL[K[4]];r=c[0];g=c[1];b=c[2];a=ROCK[K[4]]}
    else{
      const u=(px+.5)/TS+(n1-.5)*1.1,v=(py+.5)/TS+(n2-.5)*.9;
      const fx=clamp(u+.5,0,1.999),fy=clamp(v+.5,0,1.999),ix=fx|0,iy=fy|0,sx=sstep(.25,.75,fx-ix),sy=sstep(.25,.75,fy-iy);
      r=g=b=a=0;
      for(let q=0;q<4;q++){const kx=ix+(q&1),ky=iy+(q>>1),w=((q&1)?sx:1-sx)*((q>>1)?sy:1-sy);if(!w)continue;const k=K[ky*3+kx],c=PAL[k];r+=c[0]*w;g+=c[1]*w;b+=c[2]*w;a+=ROCK[k]*w}
    }
    if(!own){const m=1+(n1-.5)*.34+(n3-.5)*.16+gr*(t===SA?.06:.13);r*=m*(1+(n2-.5)*.1);g*=m;b*=m*(1-(n2-.5)*.14)}
    if(st>=S_MARKET&&st!==S_MILL){const bx=wx%6,by=(wy+((wx/6|0)&1)*3)%6,q=(bx===0||by===0?.8:1)*(.93+.14*hash((wx/6|0)*131+((wy+((wx/6|0)&1)*3)/6|0)*977));r=206*q;g=196*q;b=176*q;a=0}
    else if(st&&st!==S_WALL&&st!==S_DOCK){const d=Math.hypot((px+.5)/TS-.5,(py+.5)/TS-.5),k=sstep(.62,.36,d+(n2-.5)*.25)*.75;r=mix(r,164,k);g=mix(g,136,k);b=mix(b,94,k)}
    let best=0,pv=0;const fx=(px+.5)/TS+(n3-.5)*.12,fy=(py+.5)/TS+(n2-.5)*.12;
    for(const l of L){const dx=l[2]-l[0],dy=l[3]-l[1],q=dx||dy?clamp(((fx-l[0])*dx+(fy-l[1])*dy)/(dx*dx+dy*dy),0,1):0,d=Math.hypot(fx-l[0]-dx*q,fy-l[1]-dy*q),k=sstep(l[4]+.07,l[4]-.05,d);if(k>best){best=k;pv=l[5]}}
    if(best>0){
      let c0=206,c1=180,c2=128,k=best*(pv?1:.82);
      if(pv){const bx=wx%5,by=(wy+((wx/5|0)&1)*2)%4,ed=bx===0||by===0?.78:1,q=ed*(.92+.2*hash((wx/5|0)*131+((wy+((wx/5|0)&1)*2)/4|0)*977));c0=200*q;c1=190*q;c2=168*q}
      r=mix(r,c0*(1+gr*.1),k);g=mix(g,c1*(1+gr*.1),k);b=mix(b,c2*(1+gr*.1),k);
    }
    if(burnt){let e=1;const X=(px+.5)/TS+(n3-.5)*.3,Y=(py+.5)/TS+(n2-.5)*.3;if(!BN[0])e*=sstep(0,.34,X);if(!BN[1])e*=sstep(0,.34,1-X);if(!BN[2])e*=sstep(0,.34,Y);if(!BN[3])e*=sstep(0,.34,1-Y);const q=mix(1,.34+.2*n3,e);r*=mix(1,q*1.1,e);g*=q;b*=mix(1,q*.95,e)}
    out[o++]=clamp(r,0,255);out[o++]=clamp(g,0,255);out[o++]=clamp(b,0,255);out[o++]=clamp(a*255,0,255);
  }
}

// ---------- shaders ----------
const LIGHTS=12;
const fx=(v,n=5)=>v.toFixed(n),FQ=2*Math.PI/W,wv=n=>fx(Math.round(n/FQ)*FQ,6); // wave lengths that fit round the world
const ROT=`
vec3 rot(vec3 v,vec3 U){vec3 k=vec3(U.z,0.,-U.x);return v*U.y+cross(k,v)+k*(dot(k,v)/max(.02,1.+U.y));}
`;
const BEND=`
uniform vec4 uF;vec3 bU;float bK;`+ROT+`
vec3 bend(vec3 p){
  float u=(p.z-${fx(HH)})/${fx(RAD)},u0=(uF.y-${fx(HH)})/${fx(RAD)},e=exp(u),s=2./(e+1./e),t=(e-1./e)/(e+1./e),s0=uF.z,t0=uF.w;
  float a=(p.x-uF.x)/${fx(W,1)};a=(a-floor(a+.5))*3.14159265;float a2=a*a,sa=a*(1.-a2*(1./6.-a2*(1./120.-a2*(1./5040.-a2*(1./362880.-a2/39916800.))))),ca=sqrt(max(0.,1.-sa*sa));
  float d=(p.z-uF.y)/${fx(2*RAD)},d2=d*d,sh=abs(d)<.6?d*(1.+d2*(1./6.+d2*(1./120.+d2/5040.))):(exp(d)-exp(-d))*.5,m=(u+u0)*.5,ch=(exp(m)+exp(-m))*.5;
  float r=${fx(RAD)}+p.y*s,q=1.-2.*sa*sa;bK=s/s0;bU=vec3(s*2.*sa*ca,t*t0+s*s0*q,t*s0-s*t0*q);
  return vec3(r*s*2.*sa*ca,p.y*s-r*2.*s*s0*(sh*sh+sa*sa),r*s*(2.*s0*ch*sh+t0*2.*sa*sa))/s0;
}
`;
const COMMON=`
uniform mat4 uVP;uniform mat4 uSM;uniform vec3 uSun,uSunC,uSky,uGnd,uCam,uHaze;uniform vec4 uPL[${LIGHTS}];uniform float uT,uSnow,uShOn,uHazeK,uSp,uRl,uFine;
`;
const VLIGHT=`
vec3 plights(vec3 p,vec3 n){vec3 s=vec3(0.);for(int k=0;k<${LIGHTS};k++){vec4 q=uPL[k];if(q.w<=0.)continue;vec3 d=q.xyz-p;float l=length(d);float f=max(0.,1.-l/3.4);s+=vec3(1.,.58,.24)*f*f*q.w*(.45+.55*max(0.,dot(n,d/max(l,.01))));}return s;}
`;
// how much of the ice at the poles a nuke has melted: uMelt is where it fell, how far its wave has come, and how much was gone already
const MELT=`
uniform vec4 uMelt;
float far(vec2 p){float x=p.x-uMelt.x;x-=${fx(W,1)}*floor(x/${fx(W,1)}+.5);return length(vec2(x,p.y-uMelt.y));}
float melt(float d){return max(uMelt.w,smoothstep(0.,45.,uMelt.z-d));}
`;
const FLIGHT=MELT+`
uniform sampler2D uSh;uniform float uShPx,uShK;
float unpk(vec4 c){return dot(c,vec4(1.,1./255.,1./65025.,1./16581375.));}
float shade(vec3 s,float nl){
  if(uShOn<.5)return 1.;vec3 p=s*.5+.5;if(p.x<.01||p.y<.01||p.x>.99||p.y>.99||p.z>1.)return 1.;
  float b=p.z-.0016-.004*(1.-nl),o=uShPx,v=0.;
  v+=step(b,unpk(texture2D(uSh,p.xy+vec2(-o,-o*.4))));v+=step(b,unpk(texture2D(uSh,p.xy+vec2(o*.4,-o))));
  v+=step(b,unpk(texture2D(uSh,p.xy+vec2(o,o*.4))));v+=step(b,unpk(texture2D(uSh,p.xy+vec2(-o*.4,o))));
  vec2 e=smoothstep(.38,.49,abs(p.xy-.5));return mix(1.,mix(v*.25,1.,max(e.x,e.y)),uShK);
}
vec3 light(vec3 c,vec3 n,vec3 sm,vec3 pl){float nl=max(0.,dot(n,uSun));return c*(mix(uGnd,uSky,n.y*.5+.5)+uSunC*nl*shade(sm,nl)+pl);}
vec3 haze(vec3 c,vec3 w){float d=length(w-uCam);c=mix(c,uHaze,clamp((d*uHazeK-.75)*.55,0.,.4)*(1.-uSp));
  if(uSp>0.){float f=1.-max(0.,dot(normalize(w+vec3(0.,uRl,0.)),(uCam-w)/d));c=mix(c,uHaze*vec3(.85,1.,1.2),uSp*(.08+.8*f*f*f));}return c;}
float ice(vec2 p){float e=min(p.y,${fx(H,1)}-p.y)+14.5*melt(far(p));return 1.-smoothstep(4.5,8.,e+2.6*sin(p.x*${wv(.09)}+1.)+1.8*sin(p.x*${wv(.23)}+p.y*.2)+1.2*sin(p.x*${wv(.61)}+p.y*.7)+.6*sin(p.x*${wv(1.9)}-p.y*1.3));}
`;
const HEAD='precision highp float;\n';
const PACK=`vec4 pk(float d){vec4 e=fract(d*vec4(1.,255.,65025.,16581375.));e-=e.yzww*vec4(1./255.,1./255.,1./255.,0.);return e;}`;
const DEPTHFS=HEAD+`varying float vD;${PACK}void main(){gl_FragColor=pk(clamp(vD,0.,.9999));}`;
const SEDGE=1/Math.cosh(HH/RAD),MOONFS=COMMON+FLIGHT+ROT+`HEADER
   float h2(vec2 p){p.x=mod(p.x,uWr);p=fract(p*vec2(.1031,.1030));p+=dot(p,p.yx+33.33);return fract((p.x+p.y)*p.x*7.);}
   float vn(vec2 p){vec2 i=floor(p),f=p-i;f=f*f*(3.-2.*f);return mix(mix(h2(i),h2(i+vec2(1.,0.)),f.x),mix(h2(i+vec2(0.,1.)),h2(i+vec2(1.,1.)),f.x),f.y);}
   void main(){GROUND;vec3 n=normalize(vN),f=normalize(cross(dFdx(vW),dFdy(vW)));if(f.y<0.)f=-f;n=normalize(mix(n,f,.35));
     float a=vn(vW.xz),b=uFine>0.?vn(vW.xz*4.):.5;c*=(.90+.12*a+.10*b*uFine+.04*(1.-uFine));
     if(uFine>0.){float e=.25;n=normalize(n+vec3(b-vn(vW.xz*4.+vec2(e,0.)),0.,b-vn(vW.xz*4.+vec2(0.,e)))*.55*uFine);}
     // small craters all over, too small for the ground itself to have
     if(uFine>0.){float s=4.;for(int k=0;k<2;k++){vec2 q=vW.xz/s,i=floor(q),d=fract(q)-.5;float r=h2(i+17.*s),R=(.10+.22*h2(i+5.))*step(.45,r);d-=(vec2(h2(i+31.),h2(i+47.))-.5)*(1.-2.2*R)*.8;float l=length(d);
       if(R>0.&&l<R*1.4){float e=l/R,z=e<1.?e*e:-(1.4-e)*2.;n=normalize(n-vec3(d.x,0.,d.y)/max(l,.001)*z*.62*uFine);c*=1.-.10*(1.-smoothstep(.6,1.,e))*uFine;}s=1.25;}}
     c*=1.+.5*(1.-n.y);gl_FragColor=vec4(light(c,TURN,vS,vL),1.);}`;
const SRC={
 land:[COMMON+BEND+VLIGHT+`attribute vec3 aP;attribute vec3 aN;varying vec3 vW,vP,vN,vS,vL,vU;
  void main(){vW=aP;vP=bend(aP);vN=aN;vU=bU;vec3 n=rot(aN,bU);vS=(uSM*vec4(vP+n*.03,1.)).xyz;vL=plights(vP,n);gl_Position=uVP*vec4(vP,1.);}`,
  COMMON+FLIGHT+ROT+`uniform sampler2D uTex,uOwn;uniform vec4 uBoom;uniform float uCap,uTint,uBw;uniform vec2 uO;varying vec3 vW,vP,vN,vS,vL,vU;
  vec4 own(vec2 p){return texture2D(uOwn,vec2(fract(p.x/${W}.),p.y/${H}.));}
  void main(){
    vec4 t=texture2D(uTex,(vW.xz-uO)/vec2(${CX}.,${CY}.));float rock=smoothstep(.35,.7,t.a);vec3 c=t.rgb;vec3 n=normalize(vN);
    vec3 f=normalize(cross(dFdx(vW),dFdy(vW)));if(f.y<0.)f=-f;n=normalize(mix(n,f,rock*.8));
    float band=sin(vW.y*7.+t.r*9.)*.5+.5;c=mix(c,c*(.8+.28*band)*vec3(1.03,1.,.97),rock);
    float cap=smoothstep(uCap,uCap+.9,vW.y+t.g*1.6-.8)*smoothstep(.42,.72,n.y)*rock;c=mix(c,vec3(.95,.97,1.),cap);
    c=mix(c,vec3(.90,.94,.99)*(.9+.12*t.g),ice(vW.xz)*step(${(WL).toFixed(3)},vW.y));
    float wet=(1.-rock)*(1.-smoothstep(${(WL).toFixed(3)},${(WL+.13).toFixed(3)},vW.y));c=mix(c,vec3(.80,.72,.50)*(.75+.35*t.g),wet*.85);
    c*=mix(1.,.62,smoothstep(${(WL).toFixed(3)},-1.,vW.y));
    c=mix(c,vec3(.82,.86,.93),uSnow*smoothstep(.35,.75,n.y)*(.82+.18*t.g)*step(${(WL).toFixed(3)},vW.y));
    if(uBoom.w>0.&&vW.y>${(WL).toFixed(3)}){vec2 bd=vW.xz-uBoom.xy;bd.x-=${W}.*floor(bd.x/${W}.+.5);float bm=uBoom.w*(1.-smoothstep(uBoom.z-5.,uBoom.z,length(bd)));c=mix(c,vec3(.17,.14,.11)*(.55+1.3*dot(c,vec3(.33))),bm*(.86-.3*rock));}
    float edge=0.;vec3 oc=vec3(0.);
    if(uTint>0.){vec2 p=vW.xz+.3*vec2(sin(vW.z*1.9)+.4*sin(vW.z*4.3),sin(vW.x*${wv(2.1)})+.4*sin(vW.x*${wv(3.9)}));vec4 o=own(p);
      if(o.a>.5&&vW.y>${(WL).toFixed(3)}){oc=o.rgb;c=mix(c,o.rgb*(.55+.6*dot(c,vec3(.33))),uTint);
        vec4 q=abs(own(p+vec2(uBw,0.))-o)+abs(own(p-vec2(uBw,0.))-o)+abs(own(p+vec2(0.,uBw))-o)+abs(own(p-vec2(0.,uBw))-o);edge=step(.02,q.r+q.g+q.b+q.a);}}
    vec3 lit=light(c,rot(n,normalize(vU)),vS,vL);lit=mix(lit,oc*(.45+.65*uSky+.35*uSunC),edge*.88);
    gl_FragColor=vec4(haze(lit,vP),1.);}`],
 landD:[BEND+`uniform mat4 uSM;attribute vec3 aP;varying float vD;void main(){gl_Position=uSM*vec4(bend(aP),1.);vD=gl_Position.z*.5+.5;}`,null],
 water:[COMMON+BEND+VLIGHT+`attribute vec4 aP;varying vec3 vW,vP,vS,vL,vU;varying float vQ,vF;
  void main(){vF=step(1.5,aP.w);vQ=aP.w-2.*vF;vec3 p=vec3(aP.x,aP.y+sin(uT*1.3+aP.x*${wv(1.1)}+aP.z*.7)*.018*vQ,aP.z);vW=p;vP=bend(p);vU=bU;vS=(uSM*vec4(vP,1.)).xyz;vL=plights(vP,bU);gl_Position=uVP*vec4(vP,1.);}`,
  COMMON+FLIGHT+ROT+`varying vec3 vW,vP,vS,vL,vU;varying float vQ,vF;uniform float uWave;uniform vec3 uSea0,uSea1;
  void main(){vec2 p=vW.xz;float t=uT;
    float a=cos(p.x*${wv(2.3)}+t*1.1+sin(p.y*1.7+t*.6))*uFine,b=cos(p.y*2.9-t*.9+sin(p.x*${wv(1.3)}-t*.4)*1.4)*uFine,c2=cos(p.x*${wv(4.7)}+p.y*4.7+t*1.9)*uFine;
    vec3 n=normalize(vec3((a*.07+c2*.035)*uWave,1.,(b*.07+c2*.035)*uWave));n=rot(n,normalize(vU));
    vec3 v=normalize(uCam-vP);float fr=pow(1.-max(0.,dot(n,v)),3.);
    float deep=smoothstep(.1,1.,vQ);vec3 c=mix(uSea0,uSea1,deep);c=mix(c,uSea0*vec3(1.,1.25,1.12)+vec3(.05,.08,.07),vF*.85);c+=.05*(a*b);
    float sh=shade(vS,1.);vec3 q=c*(uSky*1.05+uSunC*.55*sh+vL);q=mix(q,uHaze*1.02,fr*.55);
    vec3 hv=normalize(v+uSun);q+=uSunC*pow(max(0.,dot(n,hv)),260.)*.8*sh;
    float foam=smoothstep(.30,.06,vQ+.09*uFine*sin(p.x*${wv(5)}+p.y*4.+t*1.6)+.05*c2);q=mix(q,(uSky+uSunC*.7)*vec3(.95,.98,1.),foam*.62*uFine);
    float fl=ice(p);fl=smoothstep(.25,.6,fl+.3*sin(p.x*${wv(1.9)}+sin(p.y*2.1)*1.3)*sin(p.y*1.6+sin(p.x*${wv(1.4)}))*(1.-fl));q=mix(q,(uSky+uSunC*(.25+.5*max(0.,dot(n,uSun)))*sh)*vec3(.93,.97,1.),fl*.92);
    gl_FragColor=vec4(haze(q,vP),clamp(.60+.34*deep+foam*.2+fr*.3+fl,0.,1.));}`],
 prop:[COMMON+BEND+VLIGHT+`attribute vec3 aP;attribute vec3 aN;attribute vec4 aC;attribute vec4 iA,iB,iC;uniform float uNight,uWind;uniform vec3 uLeaf,uGrass;varying vec3 vW,vN,vS,vL;varying vec4 vC;varying float vE;
  void main(){
    float k=floor(aC.w*255.+.5);vec3 p=aP;vec3 n=aN;vE=0.;vC=vec4(aC.rgb,iC.a);
    if(k==1.)vC.rgb=aC.rgb*iC.rgb;
    else if(k==8.){vC.rgb=iC.rgb;vE=1.;}
    else if(k==2.){vC.rgb=mix(vec3(.30,.27,.24),vec3(1.,.80,.42),uNight);vE=uNight*iB.w;}
    else if(k==3.){vC.rgb=iC.rgb;float w=sin(uT*5.+iA.x+p.x*9.)*.09*p.x*2.;p.z+=w;p.y+=w*.2;}
    else if(k==4.||k==7.){vC.rgb=aC.rgb*iC.rgb*(k==7.?uLeaf:uGrass);float w=(sin(uT*1.6+iA.x*1.3+iA.z)+.5*sin(uT*3.1+iA.z*2.))*uWind*p.y;p.x+=w*.05;p.z+=w*.03;}
    else if(k==5.)vE=1.;
    else if(k==6.){vE=1.;float s=iB.w;p.x+=sin(uT*14.+s+p.y*6.)*.14*p.y;p.z+=cos(uT*11.+s*2.+p.y*5.)*.12*p.y;p.y*=1.+.16*sin(uT*17.+s*3.);}
    else if(k==9.||k==10.){float a=uT*(k==9.?1.1:23.)+iA.x*3.+iA.z,ca=cos(a),sa=sin(a);p.xy=vec2(p.x*ca-p.y*sa,p.x*sa+p.y*ca);n.xy=vec2(n.x*ca-n.y*sa,n.x*sa+n.y*ca);}
    p*=iB.xyz;n/=max(iB.xyz,vec3(.001));float c=cos(iA.w),s=sin(iA.w);p=vec3(p.x*c+p.z*s,p.y,p.z*c-p.x*s);n=normalize(vec3(n.x*c+n.z*s,n.y,n.z*c-n.x*s));
    p=bend(p+iA.xyz);n=rot(n,bU);vW=p;vN=n;vS=(uSM*vec4(p+n*.03,1.)).xyz;vL=plights(p,n);gl_Position=uVP*vec4(p,1.);}`,
  COMMON+FLIGHT+`uniform float uSnowP;varying vec3 vW,vN,vS,vL;varying vec4 vC;varying float vE;
  void main(){vec3 n=normalize(vN);vec3 c=mix(vC.rgb,vec3(.82,.86,.93),uSnow*uSnowP*smoothstep(.35,.8,n.y)*(1.-vE));vec3 q=light(c,n,vS,vL);q=mix(q,vC.rgb*1.12,vE);gl_FragColor=vec4(haze(q,vW),vC.a);}`],
 propD:[BEND+`uniform mat4 uSM;attribute vec3 aP;attribute vec4 iA,iB;varying float vD;void main(){vec3 p=aP*iB.xyz;float c=cos(iA.w),s=sin(iA.w);p=vec3(p.x*c+p.z*s,p.y,p.z*c-p.x*s)+iA.xyz;gl_Position=uSM*vec4(bend(p),1.);vD=gl_Position.z*.5+.5;}`,null],
 // people and animals: one body per kind, limbs and tools move in the shader
 body:[null,COMMON+FLIGHT+`varying vec3 vW,vN,vS,vL;varying vec3 vC;
  void main(){vec3 n=normalize(vN);gl_FragColor=vec4(haze(light(vC,n,vS,vL),vW),1.);}`],
 bodyD:[null,null],
 spr:[BEND+`uniform mat4 uVP;uniform vec3 uR,uU;attribute vec2 aQ;attribute vec4 iA,iB,iC;varying vec2 vQ;varying vec4 vC;varying vec2 vH;
  void main(){vQ=aQ;vC=iC;vH=iB.xy;vec3 p=bend(iA.xyz);p+=(uR*aQ.x+uU*aQ.y)*iA.w*bK;gl_Position=uVP*vec4(p,1.);}`,
  `varying vec2 vQ;varying vec4 vC;varying vec2 vH;void main(){float d=length(vQ);float a=vC.a*(vH.x>.5?smoothstep(1.,.8,d):pow(max(0.,1.-d),1.7));if(a<.004)discard;gl_FragColor=vec4(vC.rgb*a,a*(1.-vH.y));}`],
 fall:[BEND+`uniform mat4 uVP;uniform vec3 uR,uC,uB,uV;uniform float uT,uLen,uWid,uSn,uTop,uNear;uniform vec3 uCam;attribute vec2 aQ;attribute vec4 iA;varying float vA;varying vec2 vQ;
  void main(){vec3 q=fract(iA.xyz+vec3(uV.x,uV.y,uV.z)*uT*(.75+.5*iA.w));if(uSn>.5){q.x=fract(q.x+sin(uT*.9+iA.w*40.)*.02);}
    vec3 p=uC+(q-.5)*uB;vec3 dir=normalize(uV*uB);vec3 e=p-dir*uLen*(aQ.y*.5+.5);if(uTop>.5){e=bend(e);p=bend(p);}e+=uR*aQ.x*uWid;if(uSn>.5)e=p+uR*aQ.x*uWid+vec3(0.,1.,0.)*aQ.y*uWid;
    vA=uSn>.5?1.:(.5-aQ.y*.5);float r=length((q.xz-.5)*2.);vA*=uTop>.5?step(r,.95):1.;vec3 toC=p-uCam;vA*=smoothstep(uNear*.35,uNear,length(toC));vQ=aQ;gl_Position=uVP*vec4(e,1.);}`,
  `uniform vec4 uCol;uniform float uRound;varying float vA;varying vec2 vQ;void main(){float a=uCol.a*vA;if(uRound>.5)a*=smoothstep(1.,.35,length(vQ));gl_FragColor=vec4(uCol.rgb,1.)*a;}`],
 line:[BEND+`uniform mat4 uVP;attribute vec3 aP;attribute vec4 aC;attribute float aD;varying vec4 vC;varying float vD;void main(){vC=aC;vD=aD;gl_Position=uVP*vec4(bend(aP),1.);}`,
  `uniform float uT;varying vec4 vC;varying float vD;void main(){if(vD>=0.&&fract(vD*1.7-uT*1.1)>.56)discard;gl_FragColor=vec4(vC.rgb*vC.a,vC.a);}`],
 moon:[null,MOONFS.replace('HEADER','uniform sampler2D uMap;varying vec3 vW,vP,vN,vS,vL,vU;').replace('GROUND',`vec3 c=texture2D(uMap,vec2(vW.x/${W}.,vW.z/${H}.)).rgb`).replace('TURN','rot(n,normalize(vU))').replace(/uWr/g,'640.')],
 // the ground at the Moon's poles, where the map ends. It is laid out flat around the pole itself: across, up, across
 cap:[COMMON+ROT+VLIGHT+`uniform mat3 uM;uniform vec4 uF;attribute vec3 aP;attribute vec4 aN,aC;varying vec3 vW,vP,vN,vS,vL,vU,vC;
   void main(){float d=length(aP.xz),a=d/${fx(RAD)};vU=vec3(aP.xz*(sin(a)/max(d,.0001)),cos(a)).xzy;vW=vec3(aP.x,aP.y,aP.z)/${fx(SEDGE)};vC=aC.rgb;vN=aN.xyz;
     vP=uM*(vU*(${fx(RAD)}+aP.y))/uF.z-vec3(0.,${fx(RAD)}/uF.z,0.);vec3 n=uM*rot(aN.xyz,vU);vS=(uSM*vec4(vP+n*.03,1.)).xyz;vL=plights(vP,n);gl_Position=uVP*vec4(vP,1.);}`,
  MOONFS.replace('HEADER','uniform mat3 uM;varying vec3 vW,vP,vN,vS,vL,vU,vC;').replace('GROUND','vec3 c=vC').replace('TURN','uM*rot(n,normalize(vU))').replace(/uWr/g,'4096.')],
 capD:[`uniform mat4 uSM;uniform mat3 uM;uniform vec4 uF;attribute vec3 aP;varying float vD;void main(){float d=length(aP.xz),a=d/${fx(RAD)};vec3 p=uM*(vec3(aP.xz*(sin(a)/max(d,.0001)),cos(a)).xzy*(${fx(RAD)}+aP.y))/uF.z;p.y-=${fx(RAD)}/uF.z;gl_Position=uSM*vec4(p,1.);vD=gl_Position.z*.5+.5;}`,null],
 // the ice past the edge of the map once a nuke has reached it: it glows, breaks up into floes, and leaves dark sea with a small dirty cap in the middle
 pole:[COMMON+BEND+VLIGHT+MELT+`attribute vec3 aP,aN;attribute vec4 aC;varying vec3 vP,vN,vS,vL,vU,vC;varying vec2 vO,vF;varying float vK;
  void main(){float u=(aP.z-${fx(HH)})/${fx(RAD)},s=2./(exp(u)+exp(-u)),l=aP.x/${fx(RAD)},g=u<0.?0.:${fx(H,1)},w=clamp(1.-s/${fx(SEDGE)},0.,1.);vO=vec2(cos(l),sin(l))*s;
    float d=mix(far(vec2(aP.x,g)),abs(g-uMelt.y)+${fx(Math.acos(Math.tanh(HH/RAD))*RAD/SEDGE)},w),m=melt(d);vF=vec2(uMelt.z-d,m);vK=smoothstep(-.03,.05,mix(.66,.24,m)-s);
    vec3 p=aP;p.y=min(aP.y,mix(${fx(WL*SEDGE)}/s,aP.y,vK));if(w<.001){p.z+=(g>1.?-1.:1.)*(1.-vK);p.y-=.04*(1.-vK);}vP=bend(p);vU=bU;vC=aC.rgb;vN=mix(vec3(0.,1.,0.),aN,vK);vec3 n=rot(normalize(vN),bU);vS=(uSM*vec4(vP+n*.03,1.)).xyz;vL=plights(vP,n);gl_Position=uVP*vec4(vP,1.);}`,
  COMMON+FLIGHT+ROT+`uniform vec3 uSea0,uSea1;varying vec3 vP,vN,vS,vL,vU,vC;varying vec2 vO,vF;varying float vK;
  vec2 h2(vec2 p){vec3 q=fract(vec3(p.xyx)*vec3(.1031,.1030,.0973));q+=dot(q,q.yzx+33.33);return fract((q.xx+q.yz)*q.zy);}
  float vn(vec2 p){vec2 i=floor(p),f=p-i;f=f*f*(3.-2.*f);return mix(mix(h2(i).x,h2(i+vec2(1.,0.)).x,f.x),mix(h2(i+vec2(0.,1.)).x,h2(i+vec2(1.,1.)).x,f.x),f.y);}
  void main(){float m=vF.y,r=length(vO);vec2 p=vO*46.+vec2(80.,60.)+1.1*vec2(vn(vO*60.+9.),vn(vO*60.+70.)),c=floor(p);float a=9.,b=9.,id=0.;
    for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){vec2 g=c+vec2(float(x),float(y)),h=h2(g),q=g+.15+.7*h-p;float d=dot(q,q);if(d<a){b=a;a=d;id=fract(h.x*7.3+h.y*3.1);}else if(d<b)b=d;}
    float e=sqrt(b)-sqrt(a),q=mix(.66,.27,m)-r+(id-.5)*.30*m+(vn(vO*14.+30.)-.5)*.14*m,w=smoothstep(.03,.25,m)*(.03+.34*exp(-max(q,0.)*13.)),k=step(0.,q)*(m>.02?smoothstep(w,w+.07,e):1.);
    vec3 up=normalize(vU),n=rot(normalize(vN),up),v=normalize(uCam-vP);float sh=shade(vS,1.),fr;
    vec2 t=vO*${fx(RAD/SEDGE)};float A=cos(t.x*2.3+uT*1.1+sin(t.y*1.7+uT*.6))*uFine,B=cos(t.y*2.9-uT*.9+sin(t.x*1.3-uT*.4)*1.4)*uFine,D=cos(t.x*4.7+t.y*4.7+uT*1.9)*uFine;
    vec3 wn=rot(normalize(vec3(A*.07+D*.035,1.,B*.07+D*.035)),up);fr=pow(1.-max(0.,dot(wn,v)),3.);
    vec3 sea=(uSea1+.05*A*B)*(uSky*1.05+uSunC*.55*sh+vL);sea=mix(sea,uHaze*1.02,fr*.55);sea+=uSunC*pow(max(0.,dot(wn,normalize(v+uSun))),260.)*.8*sh;sea=mix(sea,vec3(.62,.54,.40)*(uSky+uSunC*.55*sh),.065); // the bottom shows through a little, as it does on the map
    float dirt=m*(.30+.55*vn(vO*30.)*vn(vO*9.+5.)*1.6);vec3 ic=mix(vC,vec3(.36,.345,.335),clamp(dirt,0.,.8));ic=mix(ic,vec3(.50,.70,.78),m*.5*(1.-smoothstep(w+.05,w+.22,e)));
    float hot=vF.x>0.?exp(-vF.x/22.):0.,front=vF.x>0.?exp(-vF.x/7.):0.;
    vec3 o=mix(sea+vec3(1.,.36,.08)*hot*1.2,light(ic,n,vS,vL)*(1.-.35*hot)+vec3(.9,.34,.08)*hot*.55,k);o+=vec3(1.,.62,.25)*front;
    gl_FragColor=vec4(haze(o,vP),1.);}`],
 // a ball hanging in the sky: the Moon seen from here, or the Earth seen from there
 orb:[`uniform vec4 uO;attribute vec2 aQ;varying vec2 vQ;void main(){vQ=aQ*1.5;gl_Position=vec4(uO.xy+aQ*uO.zw*1.5,0.,1.);}`,`uniform sampler2D uMap;uniform vec4 uTurn;uniform vec3 uL;uniform float uPx,uA,uAir;varying vec2 vQ;
   vec4 at(vec3 n){vec3 m=vec3(n.x,n.y*uTurn.y-n.z*uTurn.z,n.z*uTurn.y+n.y*uTurn.z);float s=clamp(m.y,-.9995,.9995);return texture2D(uMap,vec2(uTurn.x+atan(m.x,m.z)/6.2831853,uAir<.5?.5-asin(s)/3.14159265:.5-.5*log((1.+s)/(1.-s))*${fx(1/(2*Math.PI)*W/H)}));}
   void main(){float r=length(vQ),e=1./uPx,k=1.-smoothstep(1.-e,1.+e,r);vec3 n=vec3(vQ,sqrt(max(0.,1.-r*r)));if(r>1.)n=vec3(vQ/r,0.);vec4 t=at(n);float d=dot(n,uL);
     if(uAir<.5)d+=(at(normalize(n-uL*.03)).a-t.a)*2.6*max(0.,n.z);float lit=smoothstep(-.06,.5,d);
     vec3 c=t.rgb*(vec3(.075,.08,.10)+vec3(1.12,1.08,1.)*lit);
     if(uAir>.5){float f=1.-n.z;c+=vec3(1.,.74,.36)*(1.-t.a)*(1.-lit)*1.3;c=mix(c,vec3(.45,.70,1.),(.10+.75*f*f*f)*(.12+.88*lit));}
     float h=uAir>.5?exp(-max(0.,r-1.)*13.)*(1.-k)*(.15+.7*smoothstep(-.35,.5,d))*(1.-smoothstep(1.3,1.5,r)):0.;
     gl_FragColor=vec4(c*k+vec3(.36,.62,1.)*h,k)*uA;}`],
 // the sky; from far enough up it turns to space, with stars that stay put and a rim of air around the ball
 sky:[`attribute vec2 aQ;varying vec2 vQ;void main(){vQ=aQ;gl_Position=vec4(aQ,.9999,1.);}`,`uniform vec3 uA,uBt,uE,uFw,uRx,uUy,uM0,uM1,uM2,uHaloC;uniform float uSp;varying vec2 vQ;
  float hs(vec3 p){p=fract(p*vec3(.1031,.1030,.0973));p+=dot(p,p.yxz+33.33);return fract((p.x+p.y)*p.z);}
  void main(){vec3 c=mix(uBt,uA,smoothstep(0.,1.,vQ.y*.5+.5));
    if(uSp>0.){vec3 d=normalize(uFw+uRx*vQ.x+uUy*vQ.y);float m=max(0.,length(uE-d*dot(uE,d))-1.);
      vec3 s=vec3(.010,.014,.036),w=vec3(dot(d,uM0),dot(d,uM1),dot(d,uM2))*62.,g=floor(w);float h=hs(g+91.);
      if(h>.9){vec3 o=vec3(hs(g+7.),hs(g+31.),hs(g+57.))*.5+.25;float k=(h-.9)*10.;k*=k;s+=mix(vec3(.75,.85,1.),vec3(1.,.9,.72),fract(h*733.))*smoothstep(.09+.15*k,0.,length(w-g-o))*(.55+.75*k);}
      s+=uHaloC*(.85*exp(-m*24.)+.22*exp(-m*7.));c=mix(c,s,uSp);}
    gl_FragColor=vec4(c,1.);}`],
};
// parts of a body: 0 fixed colour, 1 shirt, 2 skin, 3 hair, 4/5 legs, 6/7 arms, 20+n tool n, 40+n carried thing n
const BODYVS=dep=>(dep?BEND+'uniform mat4 uSM;uniform float uT;varying float vD;':COMMON+BEND+VLIGHT+'varying vec3 vW,vN,vS,vL,vC;')+`
attribute vec3 aP;attribute vec3 aN;attribute vec4 aC;attribute vec4 iA,iB,iC,iD,iE;uniform float uHip,uArm,uIsP;
void main(){
  float k=floor(aC.w*255.+.5);vec3 p=aP,n=aN,c=aC.rgb;float act=iB.z,ph=iB.y,sd=iB.w,sw=sin(uT*9.+sd);
  float ang=0.,pv=uArm;bool limb=false;
  if(k==1.)c*=iC.rgb;else if(k==2.)c*=iD.rgb;else if(k==3.)c*=iE.rgb;
  if(k==4.||k==5.){ang=ph*(k==4.?1.:-1.)*(uIsP>.5?.75:.48);pv=uHip;limb=true;}
  if(uIsP>.5){
    bool work=act>=1.&&act<=4.;
    if(k==6.||k==7.){c*=iD.rgb;limb=true;ang=ph*(k==6.?-.6:.6);
      if(act==6.)ang=-2.8+sw*.1;else if(act==7.)ang=-1.3;else if(k==7.){if(work)ang=-1.55+sw*.75;else if(act==5.)ang=-1.25+sw*.03;else if(act==10.)ang=-2.1+sw*.25;else if(act==11.)ang=-1.9+sw*.9;else if(act==12.)ang=-.9+sw*.3;}
      if(iC.w>.5&&act<.5)ang=-2.75;}
    if(k>=20.&&k<40.){if(k-20.!=act)p*=0.;else{limb=true;ang=act==5.?-1.25+sw*.03:act==11.?-1.9+sw*.9:-1.55+sw*.75;}}
    if(k>=40.&&k-40.!=iC.w)p*=0.;
  }
  if(limb){float cs=cos(ang),s=sin(ang);p.y-=pv;p=vec3(p.x,p.y*cs-p.z*s,p.z*cs+p.y*s);n=vec3(n.x,n.y*cs-n.z*s,n.z*cs+n.y*s);p.y+=pv;}
  if(act==8.){p=vec3(p.x,p.z+.1,p.y-.32);n=vec3(n.x,n.z,n.y);}
  if(act==9.)p.y+=abs(sin(uT*7.+sd))*.14;
  if((act==1.||act==4.||act==12.)&&k<40.)p.z+=max(0.,p.y-.2)*.35;
  p*=iB.x;float cy=cos(iA.w),sy=sin(iA.w);p=bend(vec3(p.x*cy+p.z*sy,p.y,p.z*cy-p.x*sy)+iA.xyz);n=rot(vec3(n.x*cy+n.z*sy,n.y,n.z*cy-n.x*sy),bU);
  `+(dep?'gl_Position=uSM*vec4(p,1.);vD=gl_Position.z*.5+.5;}':'vC=c;vW=p;vN=n;vS=(uSM*vec4(p+n*.03,1.)).xyz;vL=plights(p,n);gl_Position=uVP*vec4(p,1.);}');
SRC.moon[0]=SRC.land[0];SRC.body[0]=BODYVS(false);SRC.bodyD[0]=BODYVS(true);

let P={};
function program(name){
  const s=SRC[name],mk=(type,src)=>{const o=gl.createShader(type);gl.shaderSource(o,src);gl.compileShader(o);if(!gl.getShaderParameter(o,gl.COMPILE_STATUS)&&!gl.isContextLost())throw new Error(name+': '+gl.getShaderInfoLog(o));return o};
  const p=gl.createProgram();
  gl.attachShader(p,mk(gl.VERTEX_SHADER,HEAD+s[0]));
  gl.attachShader(p,mk(gl.FRAGMENT_SHADER,s[1]?(name==='land'||name==='moon'||name==='cap'?'#extension GL_OES_standard_derivatives : enable\n':'')+HEAD+s[1]:DEPTHFS));
  gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS)&&!gl.isContextLost())throw new Error(name+' link: '+gl.getProgramInfoLog(p));
  const u={},a={};let n=gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);
  for(let k=0;k<n;k++){const q=gl.getActiveUniform(p,k).name.replace('[0]','');u[q]=gl.getUniformLocation(p,q)}
  n=gl.getProgramParameter(p,gl.ACTIVE_ATTRIBUTES);for(let k=0;k<n;k++){const q=gl.getActiveAttrib(p,k).name;a[q]=gl.getAttribLocation(p,q)}
  return {p,u,a};
}

// ---------- shapes ----------
function shape(){
  const v=[];let M=null;
  const o={v,
    at(x,y,z,ry=0,s=1){const c=Math.cos(ry),q=Math.sin(ry);M=p=>[(p[0]*c+p[2]*q)*s+x,p[1]*s+y,(p[2]*c-p[0]*q)*s+z];return o},home(){M=null;return o},
    tri(a,b,c,cl,k=0){if(M){a=M(a);b=M(b);c=M(c)}const ux=b[0]-a[0],uy=b[1]-a[1],uz=b[2]-a[2],wx=c[0]-a[0],wy=c[1]-a[1],wz=c[2]-a[2];let nx=uy*wz-uz*wy,ny=uz*wx-ux*wz,nz=ux*wy-uy*wx;const l=Math.hypot(nx,ny,nz)||1;const q=typeof cl==='string'?col(cl):cl;for(const p of[a,b,c])v.push([p[0],p[1],p[2],nx/l,ny/l,nz/l,q[0],q[1],q[2],k]);return o},
    quad(a,b,c,d,cl,k){return o.tri(a,b,c,cl,k).tri(a,c,d,cl,k)},
    // box standing on y0, top scaled by t
    box(cx,y0,cz,sx,sy,sz,cl,k=0,t=1,tz=t){const x=sx/2,z=sz/2,y1=y0+sy,b=[[-x,y0,-z],[x,y0,-z],[x,y0,z],[-x,y0,z]].map(p=>[p[0]+cx,p[1],p[2]+cz]),u=[[-x*t,y1,-z*tz],[x*t,y1,-z*tz],[x*t,y1,z*tz],[-x*t,y1,z*tz]].map(p=>[p[0]+cx,p[1],p[2]+cz]);
      for(let i=0;i<4;i++){const j=(i+1)%4;o.quad(b[j],b[i],u[i],u[j],cl,k)}o.quad(u[3],u[2],u[1],u[0],cl,k);return o},
    // round thing from y0 up, radius r0 at the bottom and r1 at the top
    cyl(cx,y0,cz,r0,r1,h,n,cl,k=0,cap=true){for(let i=0;i<n;i++){const a=i/n*Math.PI*2,b=(i+1)/n*Math.PI*2,p=(r,q,y)=>[cx+Math.cos(q)*r,y,cz+Math.sin(q)*r];
        if(r1>0)o.quad(p(r0,b,y0),p(r0,a,y0),p(r1,a,y0+h),p(r1,b,y0+h),cl,k);else o.tri(p(r0,b,y0),p(r0,a,y0),[cx,y0+h,cz],cl,k);if(cap&&r1>0)o.tri([cx,y0+h,cz],p(r1,b,y0+h),p(r1,a,y0+h),cl,k)}return o},
    ball(cx,cy,cz,rx,ry,rz,cl,k=0,sub=0){const t=(1+Math.sqrt(5))/2,V=[[-1,t,0],[1,t,0],[-1,-t,0],[1,-t,0],[0,-1,t],[0,1,t],[0,-1,-t],[0,1,-t],[t,0,-1],[t,0,1],[-t,0,-1],[-t,0,1]].map(p=>{const l=Math.hypot(...p);return p.map(q=>q/l)});
      let F=[[0,11,5],[0,5,1],[0,1,7],[0,7,10],[0,10,11],[1,5,9],[5,11,4],[11,10,2],[10,7,6],[7,1,8],[3,9,4],[3,4,2],[3,2,6],[3,6,8],[3,8,9],[4,9,5],[2,4,11],[6,2,10],[8,6,7],[9,8,1]].map(f=>f.map(i=>V[i]));
      for(let s=0;s<sub;s++){const Q=[];const m=(a,b)=>{const p=[a[0]+b[0],a[1]+b[1],a[2]+b[2]],l=Math.hypot(...p);return p.map(q=>q/l)};for(const[a,b,c]of F){const x=m(a,b),y=m(b,c),z=m(c,a);Q.push([a,x,z],[b,y,x],[c,z,y],[x,y,z])}F=Q}
      const f=p=>[cx+p[0]*rx,cy+p[1]*ry,cz+p[2]*rz];for(const q of F){const s=v.length;o.tri(f(q[0]),f(q[1]),f(q[2]),cl,k);if(!M)for(let i=0;i<3;i++){const e=v[s+i];for(let c=0;c<3;c++)e[3+c]=e[3+c]*.45+q[i][c]*.55}}return o},
    // roof with a ridge along x
    gable(cx,y0,cz,sx,h,sz,cl,end,k=0){const x=sx/2,z=sz/2,q=(a,b,c)=>[cx+a,y0+b,cz+c];o.quad(q(-x,0,z),q(x,0,z),q(x,h,0),q(-x,h,0),cl,k);o.quad(q(x,0,-z),q(-x,0,-z),q(-x,h,0),q(x,h,0),cl,k);o.tri(q(x,0,z),q(x,0,-z),q(x,h,0),end,k);o.tri(q(-x,0,-z),q(-x,0,z),q(-x,h,0),end,k);
      o.quad(q(-x,0,-z),q(x,0,-z),q(x,0,z),q(-x,0,z),cl,k);return o},
  };return o;
}
const SHAPES={};
{const s=n=>SHAPES[n]=shape();
 s('pine').cyl(0,-.1,0,.07,.05,.42,4,'#6b4527',0,false).cyl(0,.24,0,.36,0,.62,6,'#5b9048',4).cyl(0,.62,0,.27,0,.6,6,'#6aa352',4);
 s('leaf').cyl(0,-.1,0,.075,.05,.55,4,'#7a5232',0,false).ball(0,.78,0,.37,.38,.36,'#7fb653',7).ball(.2,.6,.14,.2,.19,.2,'#74aa4c',7);
 s('bush').ball(0,.12,0,.25,.2,.24,'#5f9a45',4).ball(.17,.09,.1,.15,.13,.15,'#6aa84c',4);
 const be=s('berry');for(let k=0;k<7;k++){const a=k*2.4,r=.1+.09*hash(k*5);be.ball(Math.cos(a)*r*1.4,.2+.1*hash(k+9)-r*.25,Math.sin(a)*r*1.4,.042,.042,.042,'#ea3a4e',0)}
 s('junk').cyl(0,-.06,0,.36,.12,.24,7,'#7a6650',0).box(.05,.12,.02,.17,.13,.15,'#d4583f',1).box(-.14,.09,.1,.14,.13,.13,'#f1ece0',1).box(.02,.09,-.17,.16,.11,.12,'#4f7fb5',1).box(.18,.07,.14,.12,.12,.11,'#efc94c',1).box(-.2,.05,-.1,.11,.1,.13,'#5b6068',1);
 s('stump').cyl(0,-.1,0,.13,.1,.25,7,'#6b4527',0).cyl(0,.15,0,.095,.095,.012,7,'#d9b27c',1);
 s('rock').ball(0,.07,0,.2,.15,.17,'#a19b91',1);
 const tu=s('tuft');for(let k=0;k<4;k++){const a=k*1.7,x=Math.cos(a)*.07,z=Math.sin(a)*.07;tu.tri([x-.025,0,z],[x+.025,0,z+.01],[x*1.9,.16+.05*(k%2),z*1.9],'#8cc455',4).tri([x+.025,0,z+.01],[x-.025,0,z],[x*1.9,.16+.05*(k%2),z*1.9],'#8cc455',4)}
 const fl=s('flower');fl.box(0,0,0,.012,.13,.012,'#6fae45',0);for(let k=0;k<5;k++){const a=k/5*6.283,b=a+.9;fl.tri([0,.14,0],[Math.cos(b)*.05,.15,Math.sin(b)*.05],[Math.cos(a)*.05,.15,Math.sin(a)*.05],'#ffffff',1)}
 const cr=s('crop');for(let r=0;r<5;r++)for(let c=0;c<4;c++){const x=-.36+c*.24+(r%2)*.05,z=-.4+r*.2;cr.tri([x-.04,0,z],[x+.04,0,z],[x+.01,.3,z+.03],'#ffffff',4).tri([x+.04,0,z],[x-.04,0,z],[x-.01,.27,z-.03],'#e8e8e8',4)}
 // homes: straw hut, timber house, stone house
 const door=(q,z)=>q.box(0,0,z,.18,.3,.03,'#4a3020',0);
 s('hut0').cyl(0,-.15,0,.38,.36,.55,8,'#c1935a',0,false).cyl(0,.36,0,.54,0,.62,8,'#e3c263',0).cyl(0,.34,0,.42,.54,.03,8,'#b8974a',0,false).box(0,0,.36,.18,.3,.05,'#4a3020',0).box(.27,.17,.26,.09,.09,.09,'#fff',2);
 const h1=s('hut1');door(h1.box(0,-.15,0,.76,.58,.62,'#a8703f',0).gable(0,.42,0,.94,.42,.84,'#8a4a2e','#94602f'),.31);h1.box(-.22,.17,.31,.12,.12,.03,'#fff',2).box(.24,.17,.31,.12,.12,.03,'#fff',2);for(const x of[-.37,.37])for(const z of[-.3,.3])h1.box(x,-.15,z,.06,.6,.06,'#6e4526',0);
 const h2=s('hut2');door(h2.box(0,-.15,0,.84,.68,.68,'#cbc4b8',0).gable(0,.52,0,1,.46,.9,'#c9503d','#bfb7aa'),.34);h2.box(-.25,.2,.34,.13,.14,.03,'#fff',2).box(.25,.2,.34,.13,.14,.03,'#fff',2).box(.26,.55,-.18,.14,.52,.14,'#9c958a',0);for(const x of[-.41,.41])for(let k=0;k<3;k++)h2.box(x,-.1+k*.22,.33,.07,.1,.05,'#9c958a',0);
 // a town house with a second floor, and a tall city house. Walls and roofs are tinted a little differently from house to house
 const h3=s('hut3');door(h3.box(0,-.15,0,.8,.62,.66,'#cdc4b2',0).box(0,.45,0,.88,.05,.74,'#6e4526',0).box(0,.5,0,.84,.42,.7,'#f2e2c4',0).gable(0,.92,0,1,.46,.92,'#fff','#e8d6b4',1),.33);for(const x of[-.24,.24])h3.box(x,.14,.33,.14,.17,.03,'#fff',2).box(x,.6,.35,.14,.18,.03,'#fff',2).box(x,.6,-.35,.14,.18,.03,'#fff',2);for(const x of[-.41,0,.41])h3.box(x,.5,.352,.05,.42,.02,'#7a5230',0);h3.box(.28,1,-.16,.13,.46,.13,'#9c958a',0);
 const h4=s('hut4');door(h4.box(0,-.15,0,.78,.6,.74,'#b9b2a6',0).box(0,.45,0,.76,1,.72,'#f1e6d2',0).box(0,.43,0,.84,.05,.8,'#8d867b',0).box(0,1.42,0,.86,.07,.82,'#8d867b',0).box(0,1.49,0,.84,.36,.8,'#fff',1,.62,.5),.37);for(let f=0;f<3;f++)for(const x of[-.22,0,.22]){if(!f&&!x)continue;const y=[.16,.62,1.06][f];h4.box(x,y,.365,.12,.2,.03,'#fff',2).box(x,y,-.365,.12,.2,.03,'#fff',2)}for(let f=1;f<3;f++)for(const z of[-.18,.18])for(const x of[-.385,.385])h4.box(x,[0,.62,1.06][f],z,.03,.2,.12,'#fff',2);h4.box(-.24,1.5,-.2,.13,.5,.13,'#8f6a58',0).box(.24,1.5,.1,.13,.44,.13,'#8f6a58',0);
 // the machine ages: a brick terrace, and a tower block with its windows lit in bands
 for(const L of['','L']){const h5=s('hut5'+L);h5.box(0,-.15,0,.92,1.2,.72,'#a8553f',0).box(0,.44,0,.94,.04,.74,'#d8c9b0',0).box(0,1.02,0,.96,.05,.76,'#d8c9b0',0).gable(0,1.05,0,.98,.34,.8,'#fff','#98492f',1);for(const x of[-.36,.36])h5.box(x,1.1,0,.13,.42,.3,'#7f3f2d',0);
  if(L){for(const z of[.362,-.362])for(const y of[.16,.66])h5.box(0,y,z,.66,.19,.02,'#fff',2)}else{door(h5,.365);for(const z of[.365,-.365])for(const x of[-.32,0,.32])for(const y of[.14,.62]){if(y<.2&&!x&&z>0)continue;h5.box(x,y-.03,z,.18,.03,.05,'#e6dac4',0).box(x,y,z,.13,.24,.03,'#fff',2)}for(const x of[-.09,.09])h5.cyl(x+.36,1.5,0,.03,.03,.1,5,'#c9835f',0)}
  const h6=s('hut6'+L);h6.box(0,-.15,0,.8,.5,.8,'#8f949b',0).box(0,.35,0,.66,2,.66,'#fff',1).box(0,2.35,0,.7,.06,.7,'#7d838b',0).box(-.12,2.4,-.1,.28,.16,.26,'#9aa0a7',0);for(let k=0;k<(L?4:6);k++){const y=L?.46+k*.48:.44+k*.32,q=L?.26:.17;h6.box(0,y,0,.69,q,.5,'#fff',2).box(0,y,0,.5,q,.69,'#fff',2)}
  h6.box(0,0,.4,.5,.26,.03,'#fff',2).box(0,.28,.44,.6,.04,.16,'#fff',1);if(!L)h6.box(.18,2.4,.16,.02,.44,.02,'#5a6068',0).box(.18,2.84,.16,.05,.05,.05,'#ff4a3d',5)}
 // a windmill, and the sails that turn on it
 s('mill').cyl(0,-.15,0,.36,.25,1.1,10,'#ece2cc',0,false).cyl(0,-.15,0,.38,.37,.3,10,'#a59d8f',0,false).cyl(0,.95,0,.29,.04,.27,10,'#8a4a2e',0).box(0,0,.33,.18,.32,.05,'#4a3020',0).box(0,.55,.28,.11,.14,.04,'#fff',2).box(0,.93,.27,.07,.07,.2,'#5b4433',0);
 {const w=s('sails');for(let k=0;k<4;k++){const a=k*1.5708+.3,c=Math.cos(a),q=Math.sin(a),P=(u,v,z=0)=>[c*u-q*v,q*u+c*v,z],face=(u0,u1,v0,v1,z,cl)=>w.quad(P(u0,v0,z),P(u1,v0,z),P(u1,v1,z),P(u0,v1,z),cl,9).quad(P(u0,v1,z),P(u1,v1,z),P(u1,v0,z),P(u0,v0,z),cl,9);face(0,.8,-.018,.018,.012,'#5b4433');face(.16,.78,.02,.19,0,'#fbf4e4');for(let b=0;b<4;b++)face(.2+b*.18,.225+b*.18,.02,.19,.01,'#9b7a54')}}
 // a castle on two by two tiles: four round towers, a wall between them and a tall keep in the middle
 {const k=s('keep'),A0='#bdb6a8',A1='#a49c8d',R='#4e6484';for(const x of[-.68,.68])for(const z of[-.68,.68]){k.cyl(x,-.2,z,.24,.21,1.35,9,A0,0,false).cyl(x,1.1,z,.26,.26,.12,9,A1,0).cyl(x,1.2,z,.27,0,.46,9,R,0).box(x,.72,z+(z>0?.2:-.2),.06,.16,.05,'#fff',2)}
  for(const z of[-.68,.68]){k.box(0,-.2,z,1.2,.92,.16,A0,0);for(let q=0;q<5;q++)k.box(-.44+q*.22,.72,z,.12,.12,.16,A1,0)}for(const x of[-.68,.68]){k.box(x,-.2,0,.16,.92,1.2,A0,0);for(let q=0;q<5;q++)k.box(x,.72,-.44+q*.22,.16,.12,.12,A1,0)}
  k.box(0,0,.765,.32,.46,.03,'#3c2a1c',0).box(0,-.15,-.06,.74,1.7,.7,'#cbc4b6',0).box(0,1.55,-.06,.84,.08,.8,A1,0);for(const x of[-.35,0,.35])for(const z of[-.39,.27])k.box(x,1.63,z,.14,.13,.12,A1,0);for(const x of[-.2,.2])for(const y of[.95,1.25])k.box(x,y,.295,.09,.18,.03,'#fff',2);for(const z of[-.2,.1])k.box(.375,1.1,z,.03,.18,.09,'#fff',2).box(-.375,1.1,z,.03,.18,.09,'#fff',2)}
 // a factory: a long brick hall under a saw-tooth roof with glass in every tooth, and two chimneys
 {const k=s('fact'),B1='#9c4b38';k.box(0,-.15,.1,1.72,.85,1.16,B1,0).box(0,-.15,.1,1.76,.22,1.2,'#7d7568',0);for(let q=0;q<4;q++){const a=-.86+q*.43,b=a+.43,z0=-.48,z1=.68;k.quad([a,1.02,z1],[b,.7,z1],[b,.7,z0],[a,1.02,z0],'#5f666e',0).quad([a,.7,z0],[a,.7,z1],[a,1.02,z1],[a,1.02,z0],'#fff',2).tri([a,.7,z1],[b,.7,z1],[a,1.02,z1],B1,0).tri([b,.7,z0],[a,.7,z0],[a,1.02,z0],B1,0);k.box(a+.215,.2,.685,.24,.28,.03,'#fff',2).box(a+.215,.2,-.485,.24,.28,.03,'#fff',2)}
  for(const x of[-.5,.42])k.cyl(x,-.1,-.74,.15,.1,2,9,'#a85a44',0,false).cyl(x,1.9,-.74,.12,.12,.09,9,'#5d4238',0);k.box(.62,-.05,.78,.36,.42,.2,'#6b5a48',0).box(-.62,0,.82,.24,.2,.2,'#a8703f',0).box(-.4,0,.84,.18,.16,.18,'#96653a',0)}
 // a power station: a turbine hall, two cooling towers and the first lamps
 {const k=s('power');for(const x of[-.44,.44])k.cyl(x,-.15,-.42,.42,.28,.95,12,'#d5d6d3',0,false).cyl(x,.8,-.42,.28,.33,.5,12,'#e2e3e0',0,false).cyl(x,1.24,-.42,.3,.3,.02,12,'#6f7376',0);k.box(0,-.15,.46,1.5,.75,.62,'#8b9299',0).box(0,.6,.46,1.56,.07,.68,'#5f666d',0);for(let q=0;q<5;q++)k.box(-.56+q*.28,.18,.775,.18,.3,.03,'#fff',2);k.cyl(.62,.5,.36,.07,.06,1.15,8,'#c8513e',0).cyl(.62,1.3,.36,.072,.07,.16,8,'#f4f0e6',0).box(-.5,.66,.46,.34,.12,.3,'#747b82',0);for(const x of[-.8,.8])k.box(x,0,.86,.03,.66,.03,'#4b5157',0).box(x,.66,.86,.09,.07,.09,'#ffe9a8',5)}
 {const k=s('hosp');k.box(0,-.15,0,.9,1.1,.72,'#f3f4f2',0).box(0,.95,0,.94,.07,.76,'#c9ced1',0).box(0,0,.4,.36,.3,.14,'#dfe4e6',0).box(0,0,.475,.22,.24,.02,'#fff',2);for(const y of[.2,.62])for(const x of[-.3,.3])for(const z of[.365,-.365])k.box(x,y,z,.17,.2,.03,'#fff',2);for(const[a,b]of[[.26,.085],[.085,.26]])k.box(0,.7-b/2,.375,a,b,.03,'#e02f3a',0).box(0,1.02,0,a*1.7,.03,b*1.7,'#e02f3a',0)}
 // an airfield: a strip, a hangar and a small control tower
 {const k=s('air');k.box(0,-.1,.42,1.9,.13,.62,'#5b6066',0);for(let q=0;q<6;q++)k.box(-.75+q*.3,.03,.42,.16,.008,.045,'#f4f4ee',0);k.box(0,-.1,-.3,1.8,.115,.84,'#85898c',0).box(-.42,0,-.5,.84,.34,.62,'#aab2b8',0).gable(-.42,.34,-.5,.9,.24,.66,'#7f8a94','#aab2b8').box(-.42,.02,-.185,.62,.3,.02,'#4a525a',0).box(.55,0,-.55,.2,.86,.2,'#e4e2da',0).box(.55,.86,-.55,.36,.2,.36,'#fff',2).box(.55,1.06,-.55,.4,.05,.4,'#c0473a',0);for(const x of[-.9,-.3,.3,.9])for(const z of[.1,.74])k.box(x,.02,z,.035,.05,.035,'#ffd98a',5)}
 // a station stands beside the track, which runs along z through the tile
 {const k=s('station');for(const x of[-.36,.36])k.box(x,-.1,0,.24,.2,.98,'#b7b0a3',0);k.box(-.38,.1,0,.2,.36,.6,'#a8553f',0).box(-.38,.46,0,.28,.05,.7,'#5b4a40',0).box(-.275,.18,0,.02,.16,.4,'#fff',2);for(const x of[-.27,.45])for(const z of[-.4,0,.4])k.box(x,.1,z,.03,.56,.03,'#4b5a4e',0);k.quad([-.5,.62,.5],[0,.8,.5],[0,.8,-.5],[-.5,.62,-.5],'#4f7a68',0).quad([0,.8,.5],[.5,.62,.5],[.5,.62,-.5],[0,.8,-.5],'#5b8a76',0).quad([-.5,.61,-.5],[0,.79,-.5],[0,.79,.5],[-.5,.61,.5],'#3c4f47',0).quad([0,.79,-.5],[.5,.61,-.5],[.5,.61,.5],[0,.79,.5],'#3c4f47',0)}
 s('helm').ball(0,0,0,.125,.12,.13,'#aeb6bf',0).cyl(0,-.015,0,.155,.155,.03,9,'#8b949e',0).cyl(0,.1,0,.02,0,.1,5,'#c23b2e',0);
 s('lamp').box(0,-.1,0,.025,.66,.025,'#3f464d',0).box(0,.55,.05,.02,.02,.12,'#3f464d',0).box(0,.49,.11,.07,.06,.07,'#fff',2);
 {const k=s('track');k.box(0,-.09,0,.44,.1,1.06,'#8d857a',0);for(let q=0;q<4;q++)k.box(0,.005,-.375+q*.25,.36,.03,.09,'#6b4a30',0);for(const x of[-.11,.11])k.box(x,.03,0,.03,.03,1.06,'#c3c9ce',0)}
 s('span').box(0,-.14,0,.42,.13,1.06,'#8a5a44',0).box(-.2,-.02,0,.03,.12,1.06,'#6d4333',0).box(.2,-.02,0,.03,.12,1.06,'#6d4333',0);s('pier').box(0,-1,0,.34,1,.16,'#a59d8f',0);
 s('portal').box(-.3,-.3,0,.2,.95,.24,'#a59d8f',0).box(.3,-.3,0,.2,.95,.24,'#a59d8f',0).box(0,.5,0,.86,.24,.28,'#b9b2a4',0).box(0,-.2,-.06,.42,.72,.05,'#15120f',0);
 {const k=s('engine');k.box(0,.09,0,.24,.07,.66,'#2b2f35',0).box(0,.16,-.2,.27,.27,.24,'#fff',1).box(0,.43,-.2,.31,.04,.3,'#2b2f35',0).box(0,.29,-.075,.2,.09,.02,'#fff',2);k.box(0,.17,.12,.18,.17,.42,'#fff',1).box(0,.33,.12,.12,.03,.42,'#fff',1).cyl(0,.33,.24,.035,.055,.17,7,'#2b2f35',0).ball(0,.36,.06,.05,.05,.05,'#e0b545',0).box(0,.2,.34,.08,.08,.03,'#ffe9a8',5).box(0,.04,.37,.24,.09,.08,'#c23b2e',0);for(const x of[-.13,.13]){for(const z of[-.22,0,.2])k.box(x,.02,z,.03,.13,.13,'#1d2024',0);k.box(x*1.12,.075,0,.015,.03,.5,'#c3c9ce',0)}}
 {const k=s('wagon');k.box(0,.09,0,.24,.05,.58,'#2b2f35',0).box(0,.14,0,.26,.24,.56,'#fff',1).box(0,.38,0,.28,.04,.6,'#e8e2d4',0);for(const z of[-.18,0,.18])for(const x of[-.132,.132])k.box(x,.24,z,.01,.09,.11,'#fff',2);for(const x of[-.12,.12])for(const z of[-.18,.18])k.box(x,.02,z,.03,.1,.1,'#1d2024',0)}
 {const k=s('goods');k.box(0,.09,0,.24,.05,.58,'#2b2f35',0).box(0,.14,0,.26,.05,.56,'#7a5a3c',0).box(-.12,.18,0,.02,.09,.56,'#7a5a3c',0).box(.12,.18,0,.02,.09,.56,'#7a5a3c',0);for(const x of[-.12,.12])for(const z of[-.18,.18])k.box(x,.02,z,.03,.1,.1,'#1d2024',0)}
 {const wh=(k,x,z)=>k.box(x,0,z,.05,.1,.1,'#1d2024',0),c=s('car');c.box(0,.05,0,.24,.1,.5,'#fff',1).box(0,.15,-.03,.21,.1,.27,'#fff',1,.85,.75).box(0,.165,-.03,.216,.06,.2,'#fff',2,.9,.9);for(const x of[-.08,.08])c.box(x,.08,.25,.05,.04,.02,'#fff3c4',5).box(x,.08,-.25,.05,.035,.02,'#e0362f',5);for(const x of[-.11,.11])for(const z of[-.16,.16])wh(c,x,z);
  const t=s('truck');t.box(0,.07,-.02,.24,.06,.74,'#3a3f45',0).box(0,.12,.26,.26,.24,.2,'#fff',1).box(0,.23,.365,.22,.09,.015,'#fff',2).box(0,.13,-.14,.28,.03,.52,'#8a6a48',0).box(-.135,.16,-.14,.02,.08,.52,'#8a6a48',0).box(.135,.16,-.14,.02,.08,.52,'#8a6a48',0);for(const x of[-.08,.08])t.box(x,.13,.365,.05,.04,.02,'#fff3c4',5);for(const x of[-.12,.12])for(const z of[-.26,.24])wh(t,x,z)}
 {const k=s('plane');k.box(0,-.08,0,.17,.17,.95,'#f4f5f3',0,.8,.96).box(0,-.06,.02,.176,.06,.9,'#fff',1).box(0,.07,.2,.12,.08,.2,'#fff',2).box(0,.0,.12,1.3,.03,.22,'#f4f5f3',0).box(-.56,.031,.12,.14,.004,.2,'#fff',1).box(.56,.031,.12,.14,.004,.2,'#fff',1).box(0,.02,-.42,.46,.025,.14,'#f4f5f3',0).box(0,.05,-.42,.025,.22,.15,'#fff',1).box(0,-.05,.48,.07,.09,.06,'#3a3f45',0)}
 {const k=s('prop0');k.box(0,-.24,0,.04,.48,.015,'#2b2f35',10).box(0,-.03,-.01,.06,.06,.05,'#c23b2e',10)}
 {const k=s('steamer');k.box(0,-.2,0,.62,.36,2.3,'#2f3a46',0,1.08,1.02).box(0,.16,0,.68,.04,2.36,'#c9a373',0).box(0,-.2,1.25,.34,.36,.4,'#2f3a46',0).box(0,.16,1.25,.36,.04,.42,'#c9a373',0).box(0,-.02,0,.7,.04,2.36,'#c23b2e',0).box(0,.2,-.25,.46,.26,1.1,'#f3efe4',0).box(0,.46,-.25,.52,.04,1.16,'#d8cfbd',0).box(0,.5,.12,.34,.18,.3,'#f3efe4',0).box(0,.55,.275,.28,.08,.02,'#fff',2);for(const z of[-.6,-.35,-.1])for(const x of[-.235,.235])k.box(x,.27,z,.02,.11,.12,'#fff',2);for(const z of[-.15,-.5])k.cyl(0,.48,z,.09,.09,.56,9,'#fff',1).cyl(0,.98,z,.095,.095,.1,9,'#23272c',0)}
 // market: four striped stalls around a small square, two tiles wide
 const mk2=s('market');{const C4=['#e5533d','#3f7fe0','#f2b93a','#3cb38a'],GO=['#e8344a','#f2a03a','#7fb653','#c98a4a'];for(let k=0;k<4;k++){const x=k&1?.5:-.5,z=k&2?.52:-.48;mk2.at(x,0,z,k&2?Math.PI:0);for(const a of[-.32,.32])for(const b of[-.2,.2])mk2.box(a,0,b,.05,b>0?.66:.8,.05,'#7a5230',0);
   mk2.box(0,0,.12,.66,.3,.2,'#a8703f',0);for(let q=0;q<5;q++)mk2.ball(-.26+q*.13,.34,.12,.055,.05,.055,GO[(q+k)%4],0);for(let q=0;q<5;q++){const u=-.4+q*.16,cl=q&1?'#fff6e6':C4[k];mk2.quad([u,.64,.34],[u+.16,.64,.34],[u+.16,.84,-.28],[u,.84,-.28],cl,0).quad([u+.16,.62,.34],[u,.62,.34],[u,.82,-.28],[u+.16,.82,-.28],cl,0)}}
  mk2.home().cyl(0,0,0,.2,.2,.16,8,'#b5aea2',0).cyl(0,.1,0,.05,.05,.4,6,'#b5aea2',0).ball(0,.54,0,.09,.09,.09,'#d8d1c3',0)}
 // city hall: stone, with a clock tower
 const ha=s('hall');ha.box(0,-.15,0,1.7,.25,1.3,'#b5aea2',0).box(0,.1,0,1.55,.85,1.1,'#e2d8c2',0).box(0,.95,0,1.68,.07,1.24,'#b5aea2',0).gable(0,1.02,0,1.66,.5,1.2,'#a5483a','#d6cbb4').box(0,.1,.35,.56,1.5,.56,'#eee5d2',0).box(0,1.6,.35,.64,.08,.64,'#b5aea2',0).cyl(0,1.68,.35,.42,0,.7,4,'#5b7a94',0).cyl(0,1.25,.35,.0,.0,.01,3,'#fff',0,false).ball(0,1.32,.63,.13,.13,.03,'#fdf6e0',5).box(0,1.32,.66,.02,.1,.015,'#3a2a1a',0).box(.03,1.31,.66,.08,.02,.015,'#3a2a1a',0).box(0,.1,.635,.26,.44,.03,'#4a3020',0);
 for(const x of[-.6,-.36,.36,.6])ha.box(x,.4,.56,.12,.32,.03,'#fff',2).box(x,.4,-.56,.12,.32,.03,'#fff',2);for(let k=0;k<3;k++)ha.box(0,-.15,.75+k*.09,.7-k*.02,.2-k*.06,.1,'#c9c2b4',0);
 // palace for a capital: white walls, four towers, a gold dome
 const pa=s('palace');pa.box(0,-.15,0,1.9,.25,1.8,'#bdb6a8',0).box(0,.1,0,1.5,.9,1.3,'#f3ecdc',0).box(0,1,0,1.6,.07,1.4,'#d8c48a',0).box(0,1.07,0,.9,.4,.9,'#f3ecdc',0).cyl(0,1.47,0,.4,.4,.14,10,'#d8c48a',0).ball(0,1.6,0,.4,.42,.4,'#efc14a',0,1).cyl(0,1.98,0,.04,.01,.34,5,'#ffe27a',0).box(0,.1,.66,.34,.56,.03,'#5a3a22',0);
 for(const x of[-.78,.78])for(const z of[-.7,.7])pa.cyl(x,-.1,z,.21,.19,1.6,8,'#ece3cf',0,false).cyl(x,1.5,z,.25,.25,.1,8,'#d8c48a',0).cyl(x,1.6,z,.26,0,.62,8,'#4a6fa8',0).box(x,1.05,z+.2,.09,.18,.03,'#fff',2);
 for(const x of[-.5,-.27,.27,.5])pa.box(x,.42,.655,.11,.34,.03,'#fff',2).box(x,.42,-.655,.11,.34,.03,'#fff',2);for(const x of[-.3,-.1,.1,.3])pa.box(x,1.16,.45,.09,.2,.02,'#fff',2);
 // city wall
 s('tower').cyl(0,-.3,0,.3,.26,1.3,8,'#a39d92',0,false).cyl(0,1,0,.33,.33,.1,8,'#8d877c',0);{const t=SHAPES.tower;for(let k=0;k<6;k++){const a=k/6*6.283;t.at(Math.cos(a)*.27,1.1,Math.sin(a)*.27,-a).box(0,0,0,.09,.14,.13,'#a39d92',0)}t.home()}
 s('stone').box(0,-.3,.5,.24,1.05,1,'#b0aa9e',0).box(0,.75,.5,.3,.06,1,'#8d877c',0);for(let k=0;k<3;k++)SHAPES.stone.box(0,.81,.2+k*.3,.26,.13,.16,'#b0aa9e',0);
 const cf=s('camp');for(let k=0;k<8;k++){const a=k/8*6.283;cf.ball(Math.cos(a)*.24,.03,Math.sin(a)*.24,.07,.06,.07,'#8c8178',0)}cf.at(0,.03,0,.5).box(0,0,0,.36,.07,.08,'#5a3a22',0).at(0,.06,0,2).box(0,0,0,.36,.07,.08,'#6a4628',0);
 s('flag').cyl(0,0,0,.028,.02,1.5,5,'#6a4a34',0).at(.02,1.12,0).quad([0,0,0],[.27,.03,0],[.27,.31,0],[0,.34,0],'#fff',3).quad([.27,.03,0],[0,0,0],[0,.34,0],[.27,.31,0],'#fff',3).quad([.27,.03,0],[.55,.1,0],[.55,.22,0],[.27,.31,0],'#fff',3).quad([.55,.1,0],[.27,.03,0],[.27,.31,0],[.55,.22,0],'#fff',3);
 s('crate').box(0,0,0,.3,.2,.24,'#a8703f',0).ball(-.06,.21,.02,.06,.06,.06,'#e8344a',0).ball(.06,.21,-.03,.055,.055,.055,'#e8344a',0).ball(.02,.21,.07,.05,.05,.05,'#efb13a',0);
 s('log').at(0,0,0).box(0,0,0,.44,.1,.1,'#7a4a26',0).box(-.225,.02,0,.02,.07,.07,'#d09a62',0).box(.225,.02,0,.02,.07,.07,'#d09a62',0);
 s('jug').cyl(0,0,0,.07,.1,.1,7,'#c46a3a',0).cyl(0,.1,0,.1,.045,.09,7,'#c46a3a',0).cyl(0,.19,0,.06,.06,.02,7,'#7cc8ff',0);
 const we=n=>{const q=s(n);q.cyl(0,-.1,0,.33,.31,.34,9,'#a8a297',0,false).cyl(0,.16,0,.24,.24,.01,9,n==='well'?'#3b8fe0':'#5d4a36',0).box(-.3,0,0,.06,.72,.06,'#6a4a2a',0).box(.3,0,0,.06,.72,.06,'#6a4a2a',0).gable(0,.7,0,.86,.24,.56,'#8f5a34','#8f5a34').box(0,.5,0,.6,.05,.05,'#6a4a2a',0);if(n==='well')q.box(.05,.34,0,.11,.12,.11,'#8a5a32',0);return q};we('well');we('dry');
 s('gran').box(-.2,-.1,-.2,.07,.26,.07,'#6e4526',0).box(.2,-.1,-.2,.07,.26,.07,'#6e4526',0).box(-.2,-.1,.2,.07,.26,.07,'#6e4526',0).box(.2,-.1,.2,.07,.26,.07,'#6e4526',0).cyl(0,.15,0,.34,.36,.55,9,'#cda05a',0).cyl(0,.3,0,.36,.365,.05,9,'#8a5f2c',0,false).cyl(0,.52,0,.37,.375,.05,9,'#8a5f2c',0,false).cyl(0,.68,0,.46,.2,.26,9,'#dcb84f',0).cyl(0,.93,0,.2,0,.14,9,'#dcb84f',0).box(0,.24,.35,.16,.24,.04,'#4a3020',0);
 const dk=s('dock');for(let k=0;k<8;k++)dk.box(0,0,.06+k*.17,.4,.05,.14,k%2?'#a8723f':'#96653a',0);for(const x of[-.18,.18])for(const z of[.3,1.2])dk.cyl(x,-.7,z,.04,.04,.86,5,'#6b4226',0);dk.box(0,0,-.2,.44,.16,.34,'#a8723f',0);
 const bo=s('boat');bo.quad([-.16,.14,-.3],[-.08,-.03,-.24],[-.08,-.03,.2],[-.17,.14,.18],'#7a4a2a',0).quad([.08,-.03,-.24],[.16,.14,-.3],[.17,.14,.18],[.08,-.03,.2],'#7a4a2a',0).tri([-.17,.14,.18],[-.08,-.03,.2],[0,.18,.42],'#8a5732',0).tri([.08,-.03,.2],[.17,.14,.18],[0,.18,.42],'#8a5732',0).quad([-.08,-.03,.2],[.08,-.03,.2],[0,.18,.42],[0,.18,.42],'#6b4226',0).quad([-.08,-.03,-.24],[-.16,.14,-.3],[.16,.14,-.3],[.08,-.03,-.24],'#6b4226',0).quad([-.14,.08,.2],[.14,.08,.2],[.14,.08,-.27],[-.14,.08,-.27],'#a8764a',0).cyl(0,.05,.02,.016,.012,.78,5,'#5a3a22',0).tri([0,.8,0],[0,.2,-.02],[.02,.2,-.4],'#f6f1e4',0).tri([0,.2,-.02],[0,.8,0],[.02,.2,-.4],'#f6f1e4',0).tri([0,.72,.04],[.02,.22,.32],[0,.22,.05],'#ece4d0',0).tri([.02,.22,.32],[0,.72,.04],[0,.22,.05],'#ece4d0',0);
 s('post').cyl(0,-.2,0,.075,.07,.88,6,'#8a5a32',0,false).cyl(0,.68,0,.07,0,.15,6,'#c59a63',0);
 s('rail').box(0,.2,.5,.045,.07,1,'#7a5230',0).box(0,.46,.5,.045,.07,1,'#7a5230',0).cyl(0,-.15,.33,.055,.05,.74,5,'#96653a',0,false).cyl(0,.59,.33,.05,0,.11,5,'#c59a63',0).cyl(0,-.15,.66,.055,.05,.74,5,'#96653a',0,false).cyl(0,.59,.66,.05,0,.11,5,'#c59a63',0);
 const te=s('temple');te.box(0,-.15,0,1,.24,1,'#cfc8ba',0).box(0,.09,0,.9,.08,.9,'#ddd6c8',0).box(0,.17,-.06,.54,.56,.54,'#d6cfc0',0).box(0,.17,.22,.18,.36,.03,'#4a3020',0).box(-.19,.36,.215,.08,.14,.02,'#fff',2).box(.19,.36,.215,.08,.14,.02,'#fff',2);for(const x of[-.36,-.12,.12,.36])te.cyl(x,.17,.38,.045,.04,.56,7,'#f0ebdf',0,false);for(const x of[-.36,.36])for(const z of[-.38,0])te.cyl(x,.17,z,.045,.04,.56,7,'#f0ebdf',0,false);te.box(0,.73,0,.94,.07,.94,'#e8e2d4',0).gable(0,.8,0,.98,.34,.98,'#e2bf5a','#f0ebdf').cyl(0,1.1,0,.03,.03,.12,6,'#c99a3a',0).ball(0,1.31,0,.1,.1,.1,'#ffe27a',5);
 // plainer versions for far views and for shadows
 s('hut3L').box(0,-.15,0,.84,1.07,.7,'#e2d5bb',0).gable(0,.92,0,1,.46,.92,'#fff','#e8d6b4',1);
 s('hut4L').box(0,-.15,0,.78,1.64,.74,'#d9d0bf',0).box(0,1.49,0,.84,.36,.8,'#fff',1,.62,.5);
 s('towerL').cyl(0,-.3,0,.3,.3,1.45,6,'#a39d92',0);s('stoneL').box(0,-.3,.5,.24,1.18,1,'#b0aa9e',0);
 s('personL').box(-.055,0,0,.085,.22,.1,'#454857',4).box(.055,0,0,.085,.22,.1,'#454857',5).box(0,.18,0,.25,.27,.155,'#fff',1,.82).box(-.15,.2,0,.06,.24,.08,'#fff',6).box(.15,.2,0,.06,.24,.08,'#fff',7).box(0,.44,.01,.19,.13,.18,'#fff',2).box(0,.55,-.01,.21,.1,.2,'#fff',3);
 {// aliens, the dragon and what gets thrown about
  const rim=(q,n,r,y,s,c2)=>{for(let k=0;k<n;k++){const a=k/n*6.283;q.ball(Math.cos(a)*r,y,Math.sin(a)*r,s,s,s,c2[k%c2.length],5)}};
  const sa=s('saucer');sa.cyl(0,-.16,0,.3,.98,.2,18,'#6d7c90',0,false).cyl(0,.04,0,.98,.98,.05,18,'#dfe8f0',0,false).cyl(0,.09,0,.98,.46,.17,18,'#aebccb',0).ball(0,.27,0,.4,.36,.4,'#7fdcff',5,1).cyl(0,-.2,0,.2,.3,.05,12,'#9dffcf',5);sa.quad([-.25,-.19,-.25],[.25,-.19,-.25],[.25,-.19,.25],[-.25,-.19,.25],'#c8ffe6',5);rim(sa,8,.98,.065,.06,['#5cffb0','#ffe16a']);
  const mo=s('mother');mo.cyl(0,-.75,0,1.1,3.3,.6,26,'#5b6a80',0,false).cyl(0,-.15,0,3.3,3.45,.2,26,'#dfe8f0',0,false).cyl(0,.05,0,3.45,2.1,.5,26,'#9fb0c3',0,false).cyl(0,.55,0,2.1,1.7,.18,26,'#c9d5e0',0).ball(0,.72,0,1.25,.95,1.25,'#7fdcff',5,2).cyl(0,-.84,0,.8,1.1,.1,20,'#9dffcf',5,false).cyl(0,1.55,0,.05,.02,.7,5,'#dfe8f0',0).ball(0,2.3,0,.1,.1,.1,'#ff6b8a',5);
  for(let k=0;k<20;k++){const a=k/20*6.283,b=a+.3142;mo.tri([0,-.84,0],[Math.cos(a)*.95,-.84,Math.sin(a)*.95],[Math.cos(b)*.95,-.84,Math.sin(b)*.95],'#c8ffe6',5)}rim(mo,16,3.42,-.05,.13,['#5cffb0','#ffe16a','#ff8ad0']);rim(mo,10,2.35,.5,.09,['#fff6c8']);for(let k=0;k<8;k++){const a=k/8*6.283;mo.at(Math.cos(a)*2.3,-.62,Math.sin(a)*2.3,-a).box(0,0,0,.9,.12,.1,'#45546a',0).home()}
  const D='#b5443f',D2='#8f2f3a',DL='#e8b06a',dr=s('dragon');dr.ball(0,0,.15,.34,.32,.62,D,0,1).ball(0,-.1,.2,.26,.26,.55,DL,0,1).ball(0,-.02,-.45,.25,.23,.4,D,0,1).ball(0,.16,.72,.17,.2,.3,D,0,1).ball(0,.32,.98,.14,.15,.2,D,0,1);
  dr.box(0,.33,1.18,.27,.2,.3,D,0,.85).box(0,.31,1.42,.2,.13,.3,D,0,.8).box(0,.24,1.38,.17,.06,.32,DL,0).ball(-.12,.51,1.2,.045,.045,.045,'#ffe16a',5).ball(.12,.51,1.2,.045,.045,.045,'#ffe16a',5).cyl(-.08,.5,1.06,.04,0,.26,5,'#f3e6c8',0).cyl(.08,.5,1.06,.04,0,.26,5,'#f3e6c8',0);
  for(let k=0;k<7;k++)dr.cyl(0,.28-Math.abs(k-2)*.03,.6-k*.24,.055,0,.17,4,'#f0c04a',0);for(const x of[-.2,.2]){dr.box(x,-.5,.35,.1,.32,.12,D2,0).box(x,-.55,.42,.13,.07,.2,D2,0).box(x,-.46,-.35,.12,.3,.16,D2,0).box(x,-.52,-.28,.14,.07,.22,D2,0)}
  const tl=s('dtail');tl.ball(0,0,0,.17,.16,.26,D,0).cyl(0,.1,0,.045,0,.14,4,'#f0c04a',0);const te2=s('dtip');te2.tri([-.2,0,.1],[.2,0,.1],[0,.02,-.42],'#f0c04a',0).tri([.2,0,.1],[-.2,0,.1],[0,.02,-.42],'#f0c04a',0);
  const me=s('meteor');me.ball(0,0,0,.62,.56,.6,'#6b5648',0,1).ball(.18,.12,.22,.42,.4,.4,'#ff9a3a',5).ball(-.25,-.1,.12,.38,.36,.36,'#ff6a1a',5).ball(.05,.3,-.2,.34,.3,.34,'#ffc24a',5);
  s('nuke').cyl(0,-.7,0,.12,.34,.35,8,'#4d5a52',0).cyl(0,-.35,0,.34,.34,.8,8,'#5e6e62',0).cyl(0,-.02,0,.35,.35,.12,8,'#ffcf3a',0).cyl(0,.45,0,.34,.14,.4,8,'#4d5a52',0).box(0,.7,0,.9,.4,.05,'#38433d',0).box(0,.7,0,.05,.4,.9,'#38433d',0);s('spear').box(0,0,0,.035,.035,.7,'#a8703f',0).box(0,-.015,.38,.08,.06,.14,'#dfe8f0',0,.3);s('rocket').box(0,-.05,0,.12,.12,.36,'#e5533d',0).ball(0,.01,.24,.07,.07,.12,'#fff2b0',5);s('lavaball').ball(0,0,0,.2,.2,.2,'#ffae3a',5,1);
  const cr2=s('crater');cr2.cyl(0,-.5,0,1.15,.62,.75,14,'#5a4a42',0,false).cyl(0,.17,0,.62,.52,.05,14,'#7a5a48',0,false);for(let k=0;k<14;k++){const a=k/14*6.283,b=(k+1)/14*6.283;cr2.tri([0,.12,0],[Math.cos(b)*.56,.14,Math.sin(b)*.56],[Math.cos(a)*.56,.14,Math.sin(a)*.56],'#ff7a2e',5)}
 }
 // ruins. The same buildings gone gray, dark and mossy, then broken ones, then low walls
 const age=(n,k=.45,cut=9)=>{const q=s('old_'+n);for(const v of SHAPES[n].v){const w=v.slice(),up=v[4]>.6?.55:v[1]<.25?.4:.12,g=(w[6]+w[7]+w[8])/3;if(w[9]===2){w[6]=.09;w[7]=.1;w[8]=.1}else{if(w[9]===1&&!/^hut[3-6]$/.test(n))w[6]=w[7]=w[8]=.5;const m=[.34,.43,.24],b=[.5,.49,.45];for(let c=0;c<3;c++){let x=w[6+c]*(1-k)+(b[c]*.5+g*.45)*k;w[6+c]=(x*(1-up)+m[c]*up)*.86}}w[9]=0;w[1]=Math.min(w[1],cut);q.v.push(w)}};
 // the launch pad, the rocket, and what stands on the Moon
 {const k=s('pad');k.box(0,-.1,0,1.92,.14,1.92,'#8f9498',0).box(.2,.04,.2,1.3,.05,1.3,'#777d82',0).cyl(.2,.09,.2,.3,.3,.02,12,'#3c4045',0);for(const[x,z]of[[-.72,-.72],[-.44,-.72],[-.72,-.44],[-.44,-.44]])k.box(x,.04,z,.045,2,.045,'#c0473a',0);
  for(let q=0;q<5;q++)k.box(-.58,.4+q*.4,-.58,.34,.035,.34,'#d9d5cc',0);k.box(-.22,1.44,-.22,.09,.05,.62,'#c0473a',0).box(-.34,1.44,-.45,.3,.05,.09,'#c0473a',0).box(-.58,2.04,-.58,.05,.3,.05,'#e4e2da',0).ball(-.58,2.38,-.58,.04,.04,.04,'#ff5a4a',5);
  k.cyl(.72,.04,-.62,.17,.17,.4,10,'#eef0f1',0).ball(.72,.44,-.62,.17,.1,.17,'#eef0f1',0,1).box(-.6,.04,.66,.5,.28,.36,'#b9bfc4',0).box(-.6,.14,.845,.34,.1,.01,'#fff',2);for(const[x,z]of[[.88,.88],[-.88,.88],[.88,-.88]])k.box(x,.03,z,.05,.09,.05,'#ffd98a',5)}
 {const k=s('rocket');k.cyl(0,.02,0,.13,.08,.12,10,'#4b5157',0,false).cyl(0,.13,0,.17,.17,.62,12,'#f4f3ee',0,false).cyl(0,.75,0,.172,.172,.1,12,'#ffffff',1,false).cyl(0,.85,0,.17,.15,.42,12,'#f4f3ee',0,false).cyl(0,1.27,0,.15,.05,.3,12,'#ffffff',1).cyl(0,1.57,0,.05,0,.1,8,'#e8e6df',0);
  for(let q=0;q<4;q++){const a=q*Math.PI/2+.785,c=Math.cos(a),d=Math.sin(a),p=(r,y)=>[c*r,y,d*r];k.tri(p(.15,.55),p(.34,.02),p(.15,.1),'#ffffff',1).tri(p(.15,.55),p(.15,.1),p(.34,.02),'#ffffff',1)}k.ball(0,1.02,.15,.05,.05,.03,'#2f4a66',0)}
 {const k=s('star');k.cyl(0,.30,0,.44,.50,.34,14,'#d9dde0',0,false).cyl(0,.64,0,.50,.50,1.25,14,'#f5f4ef',0,false).cyl(0,1.02,0,.505,.505,.14,14,'#ffffff',1,false).cyl(0,1.89,0,.50,.36,.52,14,'#f5f4ef',0,false).cyl(0,2.41,0,.36,.05,.55,14,'#ffffff',1).cyl(0,2.96,0,.03,0,.34,6,'#e8e6df',0).cyl(0,.12,0,.20,.30,.2,12,'#4b5157',0,false);
  for(let q=0;q<10;q++){const a=q/10*6.2832;k.at(Math.cos(a)*.492,1.52,Math.sin(a)*.492,1.571-a).box(0,0,0,.11,.15,.05,'#fff',2).home()}for(let q=0;q<4;q++){const a=q*Math.PI/2+.785,c=Math.cos(a),d=Math.sin(a),p=(r,y)=>[c*r,y,d*r];k.cyl(c*.66,.22,d*.66,.17,.17,.95,9,'#e6e9eb',0,false).cyl(c*.66,1.17,d*.66,.17,.02,.32,9,'#ffffff',1).cyl(c*.66,.10,d*.66,.10,.15,.12,8,'#4b5157',0,false).tri(p(.80,.95),p(1.08,0),p(.80,.3),'#ffffff',1).tri(p(.80,.95),p(.80,.3),p(1.08,0),'#ffffff',1)}k.box(0,.62,.5,.2,.32,.05,'#4a5a66',0)}
 {const k=s('scaf');for(const[x,z]of[[-.95,-.95],[.95,-.95],[-.95,.95]])k.box(x,0,z,.09,3.5,.09,'#c9862c',0);for(let q=0;q<5;q++){const y=.55+q*.7;k.box(0,y,-.95,1.9,.05,.07,'#d99a3a',0).box(-.95,y,0,.07,.05,1.9,'#d99a3a',0)}k.box(-.95,3.5,0,.12,.1,2.1,'#c9862c',0).box(-.4,3.42,.6,1.2,.07,.07,'#c9862c',0).box(0,-.04,0,2.4,.1,2.4,'#aeb4b9',0);for(const[x,z]of[[-.95,-.95],[.95,-.95],[-.95,.95]])k.ball(x,3.58,z,.07,.07,.07,'#ff6a4a',5)}
 const legs=(k,n,r0,y0,r1)=>{for(let q=0;q<n;q++){const a=q/n*6.2832+.785,c=Math.cos(a),d=Math.sin(a),e=.022,A=[c*r0-d*e,y0,d*r0+c*e],B=[c*r0+d*e,y0,d*r0-c*e],D=[c*r1-d*e,.02,d*r1+c*e],E=[c*r1+d*e,.02,d*r1-c*e];k.quad(A,B,E,D,'#c9ced2',0).quad(B,A,D,E,'#c9ced2',0).cyl(c*r1,0,d*r1,.07,.05,.03,7,'#b7a06a',0)}};
 {const k=s('lander');legs(k,4,.27,.42,.52);k.cyl(0,.24,0,.32,.34,.26,8,'#d3a63c',0).cyl(0,.12,0,.13,.08,.13,8,'#565b60',0,false).cyl(0,.5,0,.24,.2,.3,8,'#e6e9eb',0).cyl(0,.8,0,.2,.1,.08,8,'#cfd4d8',0).box(0,.56,.215,.12,.12,.03,'#2f4a66',0).box(.17,.86,0,.02,.18,.02,'#9aa1a7',0).ball(.17,1.05,0,.07,.03,.07,'#ffffff',0)}
 {const k=s('dome');k.ball(0,0,0,.95,.78,.95,'#eceff1',0,2).cyl(0,-.05,0,1.02,.98,.16,18,'#b8bec3',0,false).box(0,0,.9,.4,.44,.42,'#dfe3e6',0).box(0,.02,1.115,.24,.32,.015,'#53606b',0).box(0,.46,.9,.44,.05,.44,'#ffffff',1);
  for(let q=0;q<7;q++){const a=q/7*6.2832+.45+1.571;k.at(Math.cos(a)*.82,.24,Math.sin(a)*.82,1.571-a).box(0,0,0,.18,.13,.1,'#fff',2).home()}}
 {const k=s('sunpan');k.box(0,0,0,.05,.34,.05,'#aeb4b9',0);const a=[-.56,.2,.3],b=[.56,.2,.3],c=[.56,.62,-.26],d=[-.56,.62,-.26];k.quad(a,b,c,d,'#24407a',0).quad(b,a,d,c,'#cfd4d8',0);for(let q=0;q<5;q++){const x=-.56+q*.28;k.quad([x-.012,.206,.304],[x+.012,.206,.304],[x+.012,.626,-.256],[x-.012,.626,-.256],'#dfe6ea',0)}k.quad([-.56,.405,.034],[.56,.405,.034],[.56,.425,.008],[-.56,.425,.008],'#dfe6ea',0)}
 {const k=s('greenh');k.box(0,-.05,0,1.7,.16,.95,'#b9bfc4',0).box(0,.1,0,1.6,.04,.84,'#4a3a2c',0);for(let q=0;q<7;q++)for(let r=0;r<3;r++)k.ball(-.68+q*.226,.24,-.27+r*.27,.095,.13,.095,(q+r)%3?'#63b548':'#8fce4e',0);for(const x of[-.85,-.28,.28,.85])for(const d of[-1,1]){k.box(x,.1,d*.46,.03,.34,.03,'#dfe3e6',0);k.quad([x-.015,.44,d*.46],[x+.015,.44,d*.46],[x+.015,.68,0],[x-.015,.68,0],'#dfe3e6',0).quad([x+.015,.44,d*.46],[x-.015,.44,d*.46],[x-.015,.68,0],[x+.015,.68,0],'#dfe3e6',0)}k.box(0,.66,0,1.72,.03,.03,'#dfe3e6',0)}
 {const k=s('glassg');k.box(0,.1,0,1.7,.34,.95,'#ffffff',1).gable(0,.44,0,1.74,.24,.99,'#ffffff','#ffffff',1)}
 {const k=s('dish');k.box(0,0,0,.36,.12,.36,'#b8bec3',0).box(0,.1,0,.07,.42,.07,'#c9ced2',0);const m=(r,a,h)=>{const x=Math.cos(a)*r,y=Math.sin(a)*r;return[x,.66+y*.72+h*.7,-y*.7+h*.72]};for(let q=0;q<14;q++){const a=q/14*6.2832,b=(q+1)/14*6.2832;for(const[r,R,h,H]of[[0,.26,0,.05],[.26,.5,.05,.19]]){const A=m(r,a,h),B=m(R,a,H),D=m(R,b,H),E=m(r,b,h);if(r)k.quad(A,B,D,E,'#f3f5f6',0).quad(A,E,D,B,'#c3c9ce',0);else k.tri(A,B,D,'#f3f5f6',0).tri(A,D,B,'#c3c9ce',0)}}const t=m(0,0,.42);k.ball(t[0],t[1],t[2],.045,.045,.045,'#ff6a4a',5)}
 {const k=s('garden');k.cyl(0,-.05,0,1.66,1.62,.18,22,'#b8bec3',0).cyl(0,.12,0,1.5,1.5,.03,22,'#6cb04a',0).cyl(.55,.14,.5,.4,.4,.02,14,'#5fb4d8',0);for(const[x,z,r]of[[-.6,-.5,.3],[.1,-.75,.26],[-.8,.4,.27],[.75,-.4,.24],[-.15,.2,.22]])k.cyl(x,.14,z,.035,.03,.3,5,'#7a5232',0,false).ball(x,.6*1,z,r,r*1.05,r,'#6fb84c',0);for(let q=0;q<8;q++){const a=q/8*6.2832;let P=null;for(let j=0;j<=6;j++){const e=j/6*1.45,R=Math.cos(e)*1.62,Y=.1+Math.sin(e)*1.4,w=.02,A=[Math.cos(a)*R-Math.sin(a)*w,Y,Math.sin(a)*R+Math.cos(a)*w],B=[Math.cos(a)*R+Math.sin(a)*w,Y,Math.sin(a)*R-Math.cos(a)*w];if(P)k.quad(P[0],P[1],B,A,'#e3e7ea',0).quad(P[1],P[0],A,B,'#e3e7ea',0);P=[A,B]}}}
 s('glass').ball(0,0,0,1,1,1,'#ffffff',1,2);
 {const k=s('rover');k.box(0,.14,0,.34,.09,.6,'#dfe3e6',0).box(0,.23,.14,.3,.05,.24,'#ffffff',1).box(0,.23,-.18,.26,.16,.16,'#d3a63c',0).box(.13,.23,.24,.02,.3,.02,'#aeb4b9',0).box(.13,.5,.26,.09,.06,.05,'#3b434b',0);for(const x of[-.2,.2])for(const z of[-.22,0,.22])k.ball(x,.085,z,.035,.085,.085,'#3f454b',0)}
 s('boulder').ball(0,.12,0,.34,.28,.27,'#8b8984',0).ball(.2,.06,.12,.2,.17,.19,'#7d7b77',0);
 s('mflag').box(0,0,0,.025,.95,.025,'#e8eaec',0).box(.24,.62,0,.46,.3,.018,'#ffffff',1).box(.24,.93,0,.48,.015,.02,'#e8eaec',0);
 s('astro').box(-.055,0,0,.088,.22,.1,'#eceff1',4).box(.055,0,0,.088,.22,.1,'#eceff1',5).box(-.055,0,.02,.095,.05,.135,'#9aa1a7',4).box(.055,0,.02,.095,.05,.135,'#9aa1a7',5).box(0,.18,0,.27,.27,.18,'#f4f6f7',0,.88).box(0,.3,.005,.262,.05,.178,'#ffffff',1).box(0,.2,-.14,.2,.27,.11,'#c9ced2',0)
  .ball(0,.555,0,.145,.145,.145,'#f7f8f9',0,1).ball(0,.56,.06,.112,.095,.1,'#c98a2c',0,1).box(-.16,.19,0,.072,.23,.085,'#ffffff',6).box(.16,.19,0,.072,.23,.085,'#ffffff',7);
 for(const n of['hut0','hut1','hut2','hut3','hut4','gran','temple','market','hall','palace','stone','tower','post','hut5','hut6','mill','keep','fact','station','power','hosp','air','pad'])age(n);
 const MS='#5f7d42',MD='#4d6a38',ivy=(q,x,z,h,w=.16)=>q.box(x,-.05,z,w,h,.05,MD,0,.6).box(x+.04,h*.4,z,w*.7,h*.45,.07,MS,0,.5);
 {const q=s('ruinw');q.box(0,-.12,0,.78,.16,.64,'#5a5140',0).box(0,.03,0,.66,.02,.52,'#5d6b40',0);for(const[x,z,h]of[[-.36,-.28,.75],[.36,-.28,.5],[-.36,.28,.42],[.36,.28,.66]])q.box(x,-.1,z,.08,h,.08,'#6b5138',0).box(x,h-.12,z,.1,.04,.1,MS,0);
  q.box(0,-.05,-.29,.7,.3,.05,'#7d6246',0).box(-.19,.24,-.29,.32,.2,.05,'#745a40',0).box(-.37,-.05,.0,.05,.26,.5,'#7a5f44',0).box(.22,-.05,.29,.24,.34,.05,'#7a5f44',0);
  q.at(.02,.1,.02,.7).box(0,0,0,.07,.07,.86,'#54402c',0).at(-.08,.17,-.02,2.2).box(0,0,0,.06,.06,.7,'#604a34',0).home();ivy(q,-.24,-.32,.42);q.ball(.18,.05,.1,.13,.07,.11,MS,0).ball(-.2,.05,.16,.1,.06,.1,MD,0)}
 {const q=s('burnt');q.box(0,-.12,0,.8,.16,.66,'#3d342c',0);for(const[x,z,h]of[[-.36,-.28,.8],[.36,-.28,.42],[-.36,.28,.36],[.36,.28,.7]])q.box(x,-.1,z,.08,h,.08,'#2f2721',0);q.box(-.1,-.05,-.29,.5,.34,.05,'#5d4835',0).box(-.24,.26,-.29,.24,.2,.05,'#3a2f27',0).box(-.37,-.05,.02,.05,.3,.46,'#54412f',0).box(.24,-.05,.29,.22,.4,.05,'#4a392a',0);
  q.at(.02,.12,.02,.7).box(0,0,0,.07,.07,.92,'#2b231d',0).at(-.08,.2,-.02,2.2).box(0,0,0,.06,.06,.74,'#372c23',0).at(.12,.08,.1,1.3).box(0,0,0,.05,.05,.6,'#2b231d',0).home();q.ball(.14,.03,.12,.17,.06,.14,'#4a443e',0).ball(-.18,.03,.14,.13,.05,.12,'#57504a',0)}
 {const q=s('ruins');q.box(0,-.15,0,.86,.2,.72,'#8b867b',0).box(0,.05,0,.68,.02,.54,'#5d6b40',0);for(const[x,z,w,d,h]of[[-.3,-.31,.22,.1,.72],[-.08,-.31,.24,.1,.5],[.14,-.31,.2,.1,.32],[.33,-.31,.18,.1,.62],[-.38,-.12,.1,.3,.44],[-.38,.18,.1,.3,.26],[.38,-.1,.1,.34,.36],[.38,.2,.1,.22,.54],[-.25,.31,.3,.1,.3],[.28,.31,.26,.1,.4]])q.box(x,-.1,z,w,h+.1,d,(x*10|0)%2?'#a39c8f':'#969085',0).box(x,h-.02,z,w*1.02,.05,d*1.05,h>.4?MS:'#8d877b',0);
  q.box(.1,.02,.08,.16,.12,.14,'#9c968a',0,.8).box(-.12,.02,.0,.12,.09,.13,'#8d877b',0,.8).box(.02,.02,-.14,.1,.1,.1,'#a39c8f',0,.7).box(.16,-.15,.46,.16,.12,.13,'#8f897d',0,.8);ivy(q,-.28,-.37,.6);ivy(q,.38,.26,.4,.12);ivy(q,-.44,.1,.24,.12);q.ball(-.2,.06,.12,.12,.07,.12,MS,0)}
 {const q=s('ruinl');for(const[x,z,w,d,h]of[[-.27,-.3,.32,.11,.22],[.2,-.3,.3,.11,.12],[-.36,.05,.11,.36,.14],[.36,-.05,.11,.3,.2],[-.16,.3,.3,.11,.1],[.3,.28,.18,.13,.17]])q.box(x,-.12,z,w,h+.12,d,'#8e887c',0,.95).box(x,h-.01,z,w*.98,.045,d*1.02,MS,0,.8);
  q.box(.08,-.06,.04,.17,.15,.14,'#969085',0,.8).box(-.13,-.06,-.08,.12,.11,.12,'#878175',0,.8).ball(.02,.02,-.12,.16,.07,.12,MD,0).ball(.2,.02,.16,.13,.06,.12,MS,0).ball(-.2,.01,.14,.11,.05,.1,MS,0)}
 {const q=s('broke');for(const v of SHAPES.ruins.v){const w=v.slice();if(w[7]>w[6]*1.04){const g=(w[6]+w[7]+w[8])/3;w[6]=g*.62;w[7]=g*.54;w[8]=g*.48}q.v.push(w)}} // the same walls broken just now: soot where the moss would be
 s('rubble').box(-.12,-.06,.1,.2,.2,.18,'#969085',0,.8).box(.13,-.06,-.06,.22,.16,.2,'#8a8478',0,.8).box(.05,-.06,.25,.13,.12,.12,'#a39c8f',0,.7).ball(-.02,.02,-.18,.15,.07,.1,MS,0);
 s('grave').box(0,-.05,0,.2,.24,.06,'#9a958d',0).box(0,.18,0,.16,.06,.06,'#a5a098',0,.6,1);
 s('bomb').cyl(0,0,0,.11,.11,.22,8,'#c0392b',0).cyl(.04,.22,0,.015,.015,.09,4,'#3a2a1a',0).ball(.04,.33,0,.05,.05,.05,'#ffe16a',5);
 s('flame').cyl(0,0,0,.24,.17,.3,6,'#ff6a1a',6,false).cyl(0,.3,0,.17,0,.62,6,'#ff8a2a',6).cyl(0,.05,0,.15,.1,.3,5,'#ffc93c',6,false).cyl(0,.35,0,.1,0,.36,5,'#ffe06a',6);
 s('puff').ball(0,0,0,1,1,1,'#ffffff',1,1);
 const ri=s('ring');for(let k=0;k<28;k++){const a=k/28*6.2832,b=(k+1)/28*6.2832,p=(r,q)=>[Math.cos(q)*r,0,Math.sin(q)*r];ri.quad(p(1,b),p(1,a),p(.86,a),p(.86,b),'#fff',8)}
 s('frame').box(0,0,-.43,.92,.05,.06,'#fff',1).box(0,0,.43,.92,.05,.06,'#fff',1).box(-.43,0,0,.06,.05,.8,'#fff',1).box(.43,0,0,.06,.05,.8,'#fff',1);
 const de=s('deck');for(let k=0;k<5;k++)de.box(0,0,-.4+k*.2,.74,.05,.175,k%2?'#a8723f':'#94623a',0);for(const x of[-.37,.37]){de.box(x,-.75,-.36,.07,1.08,.07,'#6b4226',0).box(x,.24,0,.05,.05,1.02,'#7a5230',0).box(x,-.06,0,.07,.06,1.02,'#6b4226',0)}
 s('arch').box(-.42,-.1,0,.1,.95,.12,'#7a5230',0).box(.42,-.1,0,.1,.95,.12,'#7a5230',0).box(0,.85,0,1.02,.11,.14,'#8a5f38',0);
 // a trader's cart, seen from behind the mule: a deck on two wheels with sides, shafts and the country's pennant
 const ca=s('cart');ca.box(0,.2,0,.44,.05,.66,'#a8703f',0).box(-.21,.25,0,.04,.12,.66,'#8a5a32',0).box(.21,.25,0,.04,.12,.66,'#8a5a32',0).box(0,.25,-.32,.44,.12,.04,'#8a5a32',0).box(-.15,.22,.58,.03,.03,.56,'#7a5230',0).box(.15,.22,.58,.03,.03,.56,'#7a5230',0);
 for(const x of[-.27,.27]){ca.at(x,.19,0);for(let k=0;k<8;k++){const a=k*.7854,b=a+.7854,p=(r,q)=>[0,Math.sin(q)*r,Math.cos(q)*r];for(const e of[-.025,.025]){const o=q=>[q[0]+e,q[1],q[2]];const A1=o(p(.19,a)),B1=o(p(.19,b)),A2=o(p(.14,a)),B2=o(p(.14,b));ca.quad(A1,B1,B2,A2,'#4a3020',0).quad(A2,B2,B1,A1,'#4a3020',0)}if(k%2===0){ca.quad(p(.15,a-.1),p(.15,a+.1),p(.02,a+1),p(.02,a-1),'#c9925a',0).quad(p(.02,a-1),p(.02,a+1),p(.15,a+.1),p(.15,a-.1),'#c9925a',0)}}ca.home()}
 ca.cyl(-.19,.3,-.3,.014,.012,.75,4,'#5a3a22',0).quad([-.19,1.03,-.3],[-.19,1.0,-.62],[-.19,.8,-.6],[-.19,.78,-.3],'#ffffff',1).quad([-.19,.78,-.3],[-.19,.8,-.6],[-.19,1.0,-.62],[-.19,1.03,-.3],'#ffffff',1);
 s('sack').ball(-.08,.1,0,.1,.12,.1,'#d9bd86',0).ball(.1,.1,.03,.1,.13,.1,'#cfae74',0).ball(.01,.26,.01,.095,.11,.1,'#dcc290',0);
 const bt=s('tboat');bt.quad([-.3,.36,-.55],[-.15,-.02,-.45],[-.15,-.02,.4],[-.32,.36,.36],'#7a4a2a',0).quad([.15,-.02,-.45],[.3,.36,-.55],[.32,.36,.36],[.15,-.02,.4],'#7a4a2a',0).tri([-.32,.36,.36],[-.15,-.02,.4],[0,.5,.9],'#8a5732',0).tri([.15,-.02,.4],[.32,.36,.36],[0,.5,.9],'#8a5732',0).tri([-.15,-.02,.4],[.15,-.02,.4],[0,.5,.9],'#6b4226',0).quad([-.15,-.02,-.45],[-.3,.36,-.55],[.3,.36,-.55],[.15,-.02,-.45],'#6b4226',0).quad([-.28,.1,.36],[.28,.1,.36],[.27,.1,-.52],[-.27,.1,-.52],'#a8764a',0)
  .tri([-.3,.33,.36],[.3,.33,.36],[0,.47,.87],'#a8764a',0).tri([.3,.33,.36],[-.3,.33,.36],[0,.47,.87],'#a8764a',0).quad([-.32,.36,.36],[-.27,.1,.36],[-.27,.1,-.52],[-.3,.36,-.55],'#8a5a34',0).quad([.3,.36,-.55],[.27,.1,-.52],[.27,.1,.36],[.32,.36,.36],'#8a5a34',0).quad([.3,.36,-.55],[-.3,.36,-.55],[-.27,.1,-.52],[.27,.1,-.52],'#8a5a34',0)
  .cyl(0,.08,.2,.026,.018,1.35,5,'#5a3a22',0).tri([0,1.38,.17],[0,.38,.14],[.05,.38,-.52],'#ffffff',1).tri([0,.38,.14],[0,1.38,.17],[.05,.38,-.52],'#ffffff',1).tri([0,1.22,.24],[.03,.4,.72],[0,.4,.26],'#f6f1e4',0).tri([.03,.4,.72],[0,1.22,.24],[0,.4,.26],'#f6f1e4',0);
 // the ship that crosses the sea: a deep hull with a raised stern, two masts and square sails with the country's band
 const sp=s('ship'),hull=[[-1.5,.2,.62,.95],[-1.1,.34,.6,.72],[-.4,.44,.6,.6],[.4,.42,.6,.6],[1,.28,.62,.68],[1.55,.03,.72,.86]];
 for(let k=0;k<5;k++){const a=hull[k],b=hull[k+1],c=k%2?'#7a4a2a':'#744627';for(const d of[-1,1]){const A=[d*a[1]*1.15,a[3],a[0]],B=[d*b[1]*1.15,b[3],b[0]],A2=[d*a[1]*.55,-.12,a[0]*.9],B2=[d*b[1]*.55,-.12,b[0]*.9];
   if(d>0)sp.quad(A2,A,B,B2,c,0).quad(A,A2,B2,B,c,0);else sp.quad(A,A2,B2,B,c,0).quad(A2,A,B,B2,c,0);const A3=[d*a[1]*1.19,a[3]-.1,a[0]],B3=[d*b[1]*1.19,b[3]-.1,b[0]],A4=[d*a[1]*1.19,a[3],a[0]],B4=[d*b[1]*1.19,b[3],b[0]];if(d>0)sp.quad(A3,A4,B4,B3,'#c9925a',0);else sp.quad(A4,A3,B3,B4,'#c9925a',0)}
  const y=k?.42:.62,y2=k?.42:.62;sp.quad([-a[1]*1.05,y,a[0]],[-b[1]*1.05,y2,b[0]],[b[1]*1.05,y2,b[0]],[a[1]*1.05,y,a[0]],'#a8764a',0)}
 sp.quad([-.23,.95,-1.5],[-.11,-.12,-1.35],[.11,-.12,-1.35],[.23,.95,-1.5],'#6b4226',0).quad([.23,.95,-1.5],[.11,-.12,-1.35],[-.11,-.12,-1.35],[-.23,.95,-1.5],'#6b4226',0).cyl(0,.8,1.75,.03,.02,.02,4,'#5a3a22',0);
 for(const[z,h,w,b]of[[.62,2.75,.82,.3],[-.55,2.3,.68,.26]]){sp.cyl(0,.3,z,.05,.03,h-.3,6,'#5a3a22',0).box(0,h-.28,z+.03,w*2+.1,.05,.05,'#5a3a22',0);
  const n=4,y0=h-.28,y1=.95,bul=q=>Math.sin(q*3.1416)*b+.06;for(let k=0;k<n;k++){const u=k/n,v=(k+1)/n,ya=y0+(y1-y0)*u,yb=y0+(y1-y0)*v,wa=w*(1-.1*u),wb=w*(1-.1*v),band=k===1,c=band?'#ffffff':'#f3ead2',m=band?1:0;
   sp.quad([-wa,ya,z+bul(u)],[-wb,yb,z+bul(v)],[wb,yb,z+bul(v)],[wa,ya,z+bul(u)],c,m).quad([wa,ya,z+bul(u)],[wb,yb,z+bul(v)],[-wb,yb,z+bul(v)],[-wa,ya,z+bul(u)],c,m)}}
 sp.quad([0,2.95,.62],[0,2.72,.62],[.02,2.78,.1],[.02,2.9,.12],'#ffffff',1).quad([.02,2.9,.12],[.02,2.78,.1],[0,2.72,.62],[0,2.95,.62],'#ffffff',1);
 // villager
 const pe=s('person');pe.box(-.052,0,0,.078,.22,.09,'#454857',4).box(.052,0,0,.078,.22,.09,'#454857',5).box(-.052,0,.02,.082,.04,.12,'#4f3524',4).box(.052,0,.02,.082,.04,.12,'#4f3524',5)
  .box(0,.18,0,.25,.26,.155,'#ffffff',1,.82).box(0,.2,0,.262,.035,.168,'#6b4a30',0).ball(0,.535,0,.105,.11,.105,'#ffffff',2,0).ball(0,.572,-.018,.112,.092,.112,'#ffffff',3,0)
  .box(-.042,.53,.098,.02,.032,.016,'#20242c',0).box(.042,.53,.098,.02,.032,.016,'#20242c',0)
  .box(-.143,.2,0,.056,.215,.065,'#ffffff',6).box(.143,.2,0,.056,.215,.065,'#ffffff',7).box(-.143,.33,0,.066,.09,.075,'#e9e9e9',1).box(.143,.33,0,.066,.09,.075,'#e9e9e9',1);
 // tools hang from the right hand, pointing down before the arm swings up
 const tool=(k,f)=>f(k+20);
 tool(1,k=>pe.box(.143,-.1,0,.028,.36,.028,'#8a6038',k).box(.143,-.11,0,.03,.045,.26,'#aab0b8',k));
 tool(2,k=>pe.box(.143,-.08,0,.028,.34,.028,'#8a6038',k).box(.143,-.1,-.05,.03,.11,.12,'#c7ccd4',k));
 tool(3,k=>pe.box(.143,-.02,0,.028,.28,.028,'#8a6038',k).box(.143,-.05,0,.06,.07,.15,'#5a5f66',k));
 tool(4,k=>pe.box(.143,-.14,0,.026,.4,.026,'#8a6038',k).box(.143,-.15,-.06,.11,.03,.12,'#9aa0a8',k));
 tool(5,k=>pe.box(.143,-.42,0,.02,.66,.02,'#8a6038',k));
 tool(11,k=>pe.box(.143,-.3,0,.024,.66,.024,'#8a6038',k).cyl(.143,-.42,0,0.001,.035,.12,4,'#c7ccd4',k));
 const Y=.71,c=(n,f)=>f(n+40);
 c(1,k=>pe.cyl(0,Y,0,.07,.1,.09,7,'#c46a3a',k).cyl(0,Y+.09,0,.1,.05,.08,7,'#c46a3a',k).cyl(0,Y+.17,0,.05,.05,.02,7,'#7cc8ff',k));
 c(2,k=>pe.box(0,Y,0,.46,.1,.1,'#7a4a26',k).box(.235,Y+.015,0,.02,.07,.07,'#d09a62',k).box(-.235,Y+.015,0,.02,.07,.07,'#d09a62',k));
 c(3,k=>pe.ball(0,Y+.07,0,.13,.08,.09,'#b5523b',k).box(.15,Y+.05,0,.09,.035,.035,'#f3e3c8',k));
 c(4,k=>{pe.cyl(0,Y,0,.08,.12,.07,7,'#b98a4e',k);for(let q=0;q<5;q++)pe.ball(Math.cos(q*1.25)*.06,Y+.08,Math.sin(q*1.25)*.06,.042,.042,.042,'#e8344a',k)});
 c(5,k=>pe.ball(0,Y+.05,0,.15,.05,.06,'#a9c4d6',k).tri([-.13,Y+.05,0],[-.23,Y+.11,0],[-.23,Y-.01,0],'#8fb0c4',k).tri([-.23,Y+.11,0],[-.13,Y+.05,0],[-.23,Y-.01,0],'#8fb0c4',k));
 c(6,k=>pe.cyl(0,Y,0,.05,.1,.22,6,'#e9c548',k).cyl(0,Y+.08,0,.085,.085,.03,6,'#b88a2a',k));
 c(7,k=>pe.ball(0,Y+.07,0,.12,.09,.1,'#9a958c',k));
 c(8,k=>pe.box(0,Y,0,.15,.14,.15,'#c0392b',k).ball(.05,Y+.18,0,.03,.03,.03,'#ffe16a',k));
 const an=(n,b,d,f)=>{const q=s(n);for(const[x,z,k]of[[-.07,.17,4],[.07,.17,5],[-.07,-.17,5],[.07,-.17,4]])q.box(x,0,z,.045,.27,.05,d,k);f(q,b,d)};
 an('deer','#b07c45','#7c522b',(q,b)=>{q.ball(0,.34,0,.115,.125,.27,b,0).ball(0,.36,-.25,.05,.06,.05,'#f4ead8',0).at(0,.4,.22).box(0,0,0,.08,.22,.09,b,0,.8).home().ball(0,.64,.31,.06,.065,.11,b,0).box(-.065,.68,.24,.05,.03,.03,b,0).box(.065,.68,.24,.05,.03,.03,b,0).box(0,.61,.41,.03,.03,.03,'#2a211a',0);
   for(const m of[-1,1])q.box(m*.045,.69,.27,.018,.15,.018,'#e3d3b0',0).box(m*.085,.77,.27,.075,.017,.017,'#e3d3b0',0).box(m*.12,.77,.27,.016,.09,.016,'#e3d3b0',0)});
 an('mule','#9a8670','#6f5d4a',(q,b,d)=>{q.ball(0,.35,-.01,.125,.13,.27,b,0).at(0,.4,.2).box(0,0,0,.09,.2,.1,b,0,.85).home().ball(0,.61,.28,.065,.07,.12,b,0).ball(0,.575,.38,.05,.05,.06,'#cbbba3',0).cyl(-.04,.67,.23,.025,.006,.13,4,d,0).cyl(.04,.67,.23,.025,.006,.13,4,d,0).box(0,.47,.17,.03,.17,.07,'#54463a',0).box(0,.2,-.28,.03,.2,.03,d,0).box(0,.42,-.02,.25,.06,.2,'#b5523b',0)});
 an('wolf','#7b8189','#565b62',(q,b,d)=>{q.ball(0,.31,-.02,.105,.11,.27,b,0).ball(0,.35,.17,.115,.12,.12,'#8d939b',0).ball(0,.43,.31,.085,.08,.1,b,0).box(0,.37,.42,.055,.05,.1,'#9aa0a7',0).box(0,.405,.475,.03,.025,.02,'#1c1e22',0).cyl(-.05,.49,.28,.03,0,.09,4,d,0).cyl(.05,.49,.28,.03,0,.09,4,d,0).box(-.035,.45,.395,.02,.018,.01,'#ffe26a',0).box(.035,.45,.395,.02,.018,.01,'#ffe26a',0).box(0,.27,-.3,.06,.1,.14,b,0,.8).box(0,.18,-.36,.055,.13,.07,d,0)});
}

for(const n of ['tuft','crop','flower'])for(const q of SHAPES[n].v){q[3]*=.3;q[4]=.95;q[5]*=.3}

// ---------- buffers ----------
const STATIC=['pine','leaf','bush','berry','rock','stump','junk','tuft','flower','crop','arch','deck'];
let mesh={},chunks=[],landIdx,landN,landIdx2,landN2,landIdx3,landN3,waterIdx,waterIdx3,waterN3,quad,ownTex,ownSeen=-1,aniso=null,shTex,shFb,shRb,shSize=0,dynBuf={},sprBuf,rainBuf,lineBuf,skirt,oneInst;
const texQ=new Set();let texFlushT=0,topoAll=true,skirtDirty=true;const work=new Uint8Array(TEX*CY*TS*4);let wc=null,wy=0; // the ground picture being painted, one piece of land at a time
function build(){
  P={};for(const k in SRC)P[k]=program(k);
  mesh={};for(const n in SHAPES){const v=SHAPES[n].v,ab=new ArrayBuffer(v.length*20),f=new Float32Array(ab),b=new Uint8Array(ab),sb=new Int8Array(ab);
    v.forEach((q,i)=>{f[i*5]=q[0];f[i*5+1]=q[1];f[i*5+2]=q[2];for(let k=0;k<3;k++){sb[i*20+12+k]=Math.round(q[3+k]*127);b[i*20+16+k]=Math.round(clamp(q[6+k],0,1)*255)}b[i*20+19]=q[9]});
    const bf=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,bf);gl.bufferData(gl.ARRAY_BUFFER,ab,gl.STATIC_DRAW);mesh[n]={b:bf,n:v.length};dynBuf[n]=gl.createBuffer()}
  // land triangles fan out from each tile centre
  const nx=2*CX+1,id=[];for(let y=0;y<CY;y++)for(let x=0;x<CX;x++){const o=(2*y+1)*nx+2*x+1,r=[o-nx-1,o-nx,o-nx+1,o+1,o+nx+1,o+nx,o+nx-1,o-1];for(let k=0;k<8;k++)id.push(o,r[(k+1)%8],r[k])}
  landN=id.length;landIdx=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,landIdx);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(id),gl.STATIC_DRAW);
  // from far away each tile needs only its corners and its middle
  const i2=[];for(let y=0;y<CY;y++)for(let x=0;x<CX;x++){const o=(2*y+1)*nx+2*x+1,q=[o-nx-1,o-nx+1,o+nx+1,o+nx-1];for(let k=0;k<4;k++)i2.push(o,q[(k+1)%4],q[k])}
  landN2=i2.length;landIdx2=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,landIdx2);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(i2),gl.STATIC_DRAW);
  // and from space one piece is two tiles by two
  const i3=[];for(let y=0;y<CY;y+=2)for(let x=0;x<CX;x+=2){const o=2*y*nx+2*x,m=o+nx*(y+2<CY?3:1)+(x+2<CX?3:1),q=[o,o+4,o+4*nx+4,o+4*nx];for(let k=0;k<4;k++)i3.push(m,q[(k+1)%4],q[k])}
  landN3=i3.length;landIdx3=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,landIdx3);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(i3),gl.STATIC_DRAW);
  const w3=[];for(let y=0;y<CY/2;y++)for(let x=0;x<CX/2;x++){const k=y*(CX/2+1)+x,d=CX/2+1;w3.push(k,k+d,k+1,k+1,k+d,k+d+1)}
  waterN3=w3.length;waterIdx3=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,waterIdx3);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(w3),gl.STATIC_DRAW);
  const wi=[];for(let t=0;t<CX*CY;t++){const o=t*9;for(const[a,b]of[[0,0],[1,0],[0,1],[1,1]]){const k=o+b*3+a;wi.push(k,k+3,k+1,k+1,k+3,k+4)}}
  waterIdx=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,waterIdx);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(wi),gl.STATIC_DRAW);
  quad=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,quad);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-1,-1,1,-1,-1,1,-1,1,1,-1,1,1]),gl.STATIC_DRAW);
  chunks=[];for(let cy=0;cy<NCY;cy++)for(let cx=0;cx<NCX;cx++)chunks.push({cx,cy,x0:cx*CX,y0:cy*CY,x1:Math.min(W,(cx+1)*CX),y1:Math.min(H,(cy+1)*CY),land:gl.createBuffer(),water:gl.createBuffer(),wide:gl.createBuffer(),sea:false,inst:gl.createBuffer(),wn:0,geo:true,props:true,ready:false,tex:gl.createTexture(),fine:null,full:false,off:{},cnt:{},lod:{},hi:9});
  sprBuf=gl.createBuffer();lineBuf=gl.createBuffer();
  const rr=new Float32Array(600*4);for(let k=0;k<rr.length;k++)rr[k]=hash(k*13+5);rainBuf=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,rainBuf);gl.bufferData(gl.ARRAY_BUFFER,rr,gl.STATIC_DRAW);
  skirt={b:gl.createBuffer(),n:0};oneInst=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,oneInst);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([0,0,0,0,1,1,1,0,1,1,1,1]),gl.STATIC_DRAW);
  gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL,false);gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);
  aniso=gl.getExtension('EXT_texture_filter_anisotropic');wc=null;
  const par=(mag,min)=>{gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,mag);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,min)};
  groundPar=()=>{par(gl.LINEAR,gl.LINEAR_MIPMAP_LINEAR);if(aniso)gl.texParameterf(gl.TEXTURE_2D,aniso.TEXTURE_MAX_ANISOTROPY_EXT,Math.min(4,gl.getParameter(aniso.MAX_TEXTURE_MAX_ANISOTROPY_EXT)))};
  for(const c of chunks){gl.bindTexture(gl.TEXTURE_2D,c.tex);groundPar()}
  ownTex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,ownTex);par(gl.NEAREST,gl.NEAREST);ownSeen=-1;
  shSize=0;topoAll=true;skirtDirty=true;
}
function shadowTarget(sz){
  if(shSize===sz)return;if(shTex){gl.deleteTexture(shTex);gl.deleteFramebuffer(shFb);gl.deleteRenderbuffer(shRb)}
  shSize=sz;shTex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,shTex);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,sz,sz,0,gl.RGBA,gl.UNSIGNED_BYTE,null);
  for(const[k,v]of[[gl.TEXTURE_MIN_FILTER,gl.NEAREST],[gl.TEXTURE_MAG_FILTER,gl.NEAREST],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.texParameteri(gl.TEXTURE_2D,k,v);
  shRb=gl.createRenderbuffer();gl.bindRenderbuffer(gl.RENDERBUFFER,shRb);gl.renderbufferStorage(gl.RENDERBUFFER,gl.DEPTH_COMPONENT16,sz,sz);
  shFb=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,shFb);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,shTex,0);gl.framebufferRenderbuffer(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.RENDERBUFFER,shRb);
  if(gl.checkFramebufferStatus(gl.FRAMEBUFFER)!==gl.FRAMEBUFFER_COMPLETE)Q.shadow=0;
  gl.bindFramebuffer(gl.FRAMEBUFFER,null);
}

// ---------- keeping the land in step with the world ----------
const moving=new Set();let propTurn=0;
const chunkAt=(x,y)=>chunks[((y/CY)|0)*NCX+((x/CX)|0)];
// x0 to x1 may run past either end of the map, since it joins up there
function touchGeo(x0,y0,x1,y1){const a=Math.floor((x0-2)/CX),b=Math.min(a+NCX-1,Math.floor((x1+2)/CX));for(let cy=Math.max(0,((y0-2)/CY)|0);cy<=Math.min(NCY-1,((y1+2)/CY)|0);cy++)for(let k=a;k<=b;k++){const c=chunks[cy*NCX+(k%NCX+NCX)%NCX];c.geo=c.props=true}}
function vertsIn(x0,y0,x1,y1){const w=2*W,a0=2*x0,a1=Math.min(a0+w-1,2*x1+2);for(let b=Math.max(0,2*y0);b<=Math.min(VH-1,2*y1+2);b++)for(let k=a0;k<=a1;k++){const a=(k%w+w)%w,h=vh[b*VW+a]=vertexHeight(a,b);if(!a)vh[b*VW+w]=h}}
function rebuildAll(){
  lt.set(A.ter);ls.set(A.salt);for(let i=0;i<N;i++)lr[i]=way(i);mountainDepth();moving.clear();for(let i=0;i<N;i++)hCur[i]=hTgt[i]=tileHeight(i);vertsIn(0,0,W-1,H-1);
  for(const c of chunks){c.geo=c.props=true;c.hi=9;c.ready=c.full=c.mip=false;blur(c);coarse(c);c.sea=openSea(c)}skirtDirty=true;texQ.clear();topoAll=false;wc=null;
}
// nothing but water: its plain picture will do, and need not be painted
function openSea(c){for(let y=c.y0;y<c.y1;y++)for(let x=c.x0;x<c.x1;x++)if(A.ter[y*W+x]!==WA)return false;return true}
// one flat color per tile stands in until the detailed picture of that piece of land is painted
function coarse(c){c.dull=false;const u=new Uint8Array(CX*CY*4);for(let y=0;y<CY;y++)for(let x=0;x<CX;x++){const i=Math.min(H-1,c.y0+y)*W+Math.min(W-1,c.x0+x),q=PAL[A.ter[i]],o=(y*CX+x)*4,b=A.burn[i]>0&&!isW(A.ter[i])?.86:0;u[o]=mix(q[0],30,b);u[o+1]=mix(q[1],26,b);u[o+2]=mix(q[2],23,b);u[o+3]=ROCK[A.ter[i]]*255}
  gl.bindTexture(gl.TEXTURE_2D,c.tex);gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,CX,CY,0,gl.RGBA,gl.UNSIGNED_BYTE,u);gl.generateMipmap(gl.TEXTURE_2D)}
function workTile(i){paintTile(i,tile);const x=(i%W)-wc.x0,y=((i/W)|0)-wc.y0;for(let q=0;q<TS;q++)work.set(tile.subarray(q*TS*4,(q+1)*TS*4),((y*TS+q)*TEX+x*TS)*4)}
// Every piece of land has a half-size picture. Only the nearest few get a full-size one on top, so a big map doesn't fill the phone's memory.
const SHARP=24,FINE_Z=4,HT=TS/2,half=new Uint8Array(TEX/2*CY*HT*4),halfTile=new Uint8Array(HT*HT*4);let groundPar=null,rest=0;
const reach=c=>hyp((c.x0+c.x1)/2-cam.x,(c.y0+c.y1)/2-cam.y)+(chunkSeen(c)?0:60);
function shrink(src,w,h,out){const W2=w>>1,H2=h>>1,s=w*4;for(let y=0;y<H2;y++){let a=y*2*s,o=y*W2*4;for(let x=0;x<W2;x++,a+=8,o+=4)for(let k=0;k<4;k++)out[o+k]=(src[a+k]+src[a+k+4]+src[a+k+s]+src[a+k+s+4]+2)>>2}}
function blur(c){if(c.fine){gl.deleteTexture(c.fine);c.fine=null}}
function picture(tex,w,h,px){gl.bindTexture(gl.TEXTURE_2D,tex);gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,w,h,0,gl.RGBA,gl.UNSIGNED_BYTE,px);gl.generateMipmap(gl.TEXTURE_2D)}
// room for one more full-size picture: the one furthest away makes way, unless this piece is further still
function makeRoom(c){let n=0,b=null,bd=-1;for(const q of chunks)if(q.fine&&q!==c){n++;const d=reach(q);if(d>bd){bd=d;b=q}}if(n<SHARP)return true;if(bd<=reach(c))return false;blur(b);return true}
function painted(c){
  if(!c.full){shrink(work,TEX,CY*TS,half);picture(c.tex,TEX/2,CY*HT,half);c.full=true}
  if(!c.fine&&cam.z>=FINE_Z&&makeRoom(c)){c.fine=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,c.fine);groundPar();picture(c.fine,TEX,CY*TS,work)}
}
// what to paint next: land without a picture, then a full-size one for what is close to the eye
function nextPiece(){
  let b=null,bd=1e9;for(const c of chunks)if(!c.full&&!c.sea){const d=reach(c);if(d<bd){bd=d;b=c}}
  if(b&&chunkSeen(b)||cam.z<FINE_Z||rest-->0)return b;
  const near=chunks.filter(c=>!c.sea).map(c=>[reach(c),c]).sort((p,q)=>p[0]-q[0]).slice(0,SHARP).find(q=>!q[1].fine&&chunkSeen(q[1]));if(near)return near[1];rest=15;return b;
}
function paintLand(ms){ // a slice of time each frame
  const t0=performance.now();
  while(true){
    if(!wc){wc=nextPiece();if(!wc)return;wy=wc.y0}
    for(;wy<wc.y1;wy++){for(let x=wc.x0;x<wc.x1;x++)workTile(wy*W+x);if(performance.now()-t0>ms){wy++;break}}
    if(wy>=wc.y1){painted(wc);wc=null}
    if(performance.now()-t0>ms)return}
}
function syncLands(){
  if(ownSeen===A.ownVer)return;ownSeen=A.ownVer;const u=new Uint8Array(N*4),q={};for(const L of S.lands||[])q[L.id]=col(L.col);
  for(let i=0;i<N;i++){const c=A.own[i]&&q[A.own[i]];if(c){u[i*4]=c[0]*255;u[i*4+1]=c[1]*255;u[i*4+2]=c[2]*255;u[i*4+3]=255}}
  gl.bindTexture(gl.TEXTURE_2D,ownTex);gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,W,H,0,gl.RGBA,gl.UNSIGNED_BYTE,u);
}
function syncWorld(rdt){
  const bo=A.doom.boom;melted.m=A.doom.melt;melted.r=-1e4;if(bo&&bo.r>0){melted.x=bo.x;melted.y=bo.y;melted.r=bo.w}if(bo&&bo.r>0){black.x=bo.x;black.y=bo.y;black.r=bo.r;black.s=1}else if(topoAll)black.s=0;else if(black.s>0&&!texQ.size)black.s=Math.max(0,black.s-rdt*.6);
  const d=A.dirtyTiles;if(topoAll){d.clear();rebuildAll()}
  if(d.size){const ter=A.ter;let x0=1e9,y0=1e9,x1=-1e9,y1=-1,xr=-1;
    for(const i of d){texQ.add(i);const x=i%W,y=(i/W)|0,c=chunkAt(x,y);c.props=true;if(c.sea&&ter[i]!==WA)c.sea=false;const q=way(i);if(lt[i]!==ter[i]||lr[i]!==q){lr[i]=q;for(let e=0;e<8;e++){const X=x+DX[e],Y=y+DY[e];if(inb(X,Y))texQ.add(idx(X,Y))}}
      if(isW(ter[i])&&ls[i]!==A.salt[i]){ls[i]=A.salt[i];c.wet=true}
      if(lt[i]!==ter[i]){lt[i]=ter[i];if(xr<0)xr=x;const v=xr+wd(x-xr);if(v<x0)x0=v;if(v>x1)x1=v;if(y<y0)y0=y;if(y>y1)y1=y}}
    d.clear();
    if(y1>=0){mountainDepth();const b0=Math.max(0,y0-6),b1=Math.min(H-1,y1+6),a0=x0-6,a1=Math.min(a0+W-1,x1+6);
      for(let y=b0;y<=b1;y++)for(let x=a0;x<=a1;x++){const i=y*W+wx(x),h=tileHeight(i);if(Math.abs(h-hTgt[i])>1e-4){hTgt[i]=h;moving.add(i)}}
      vertsIn(x0-1,Math.max(0,y0-1),x1+1,Math.min(H-1,y1+1));touchGeo(x0-1,y0-1,x1+1,y1+1)}}
  if(moving.size){ // land rises and sinks into place instead of popping
    let x0=1e9,y0=1e9,x1=-1e9,y1=-1,xr=-1;const k=1-Math.exp(-rdt*9);
    for(const i of moving){const e=hTgt[i]-hCur[i];if(Math.abs(e)<.015){hCur[i]=hTgt[i];moving.delete(i)}else hCur[i]+=e*k;if(xr<0)xr=i%W;const x=xr+wd(i%W-xr),y=(i/W)|0;if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y}
    vertsIn(x0,y0,x1,y1);touchGeo(x0,y0,x1,y1)}
  // when most of the world changed at once, whole pieces are painted again instead of tile by tile
  if(texQ.size>12000){for(const i of texQ){const c=chunkAt(i%W,(i/W)|0);if(c.full){c.full=false;blur(c)}c.dull=true}texQ.clear();wc=null}
  let few=3;for(const c of chunks)if(c.dull&&!c.full&&few>0){few--;coarse(c)}
  if(texQ.size){let n=0;gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);
    for(const i of texQ){texQ.delete(i);const x=i%W,y=(i/W)|0,c=chunkAt(x,y);if(c===wc&&y<wy)workTile(i);if(!c.full){c.dull=true;continue}paintTile(i,tile);shrink(tile,TS,TS,halfTile);
      gl.bindTexture(gl.TEXTURE_2D,c.tex);gl.texSubImage2D(gl.TEXTURE_2D,0,(x-c.x0)*HT,(y-c.y0)*HT,HT,HT,gl.RGBA,gl.UNSIGNED_BYTE,halfTile);
      if(c.fine){gl.bindTexture(gl.TEXTURE_2D,c.fine);gl.texSubImage2D(gl.TEXTURE_2D,0,(x-c.x0)*TS,(y-c.y0)*TS,TS,TS,gl.RGBA,gl.UNSIGNED_BYTE,tile)}c.mip=true;if(++n>=70)break}texFlushT+=1e-6}
  if(texFlushT>0){texFlushT+=rdt;if(texFlushT>.25||cam.z>14&&texFlushT>.02&&moving.size===0){for(const c of chunks)if(c.mip){c.mip=false;for(const t of [c.tex,c.fine])if(t){gl.bindTexture(gl.TEXTURE_2D,t);gl.generateMipmap(gl.TEXTURE_2D)}}texFlushT=0}}
  syncLands();
  if(skirtDirty){buildSkirt(skirt);skirtDirty=false}
}
// land out of sight is only rebuilt once you look at it
const whole=c=>{buildLand(c);buildWater(c);c.geo=false;buildProps(c);c.props=false;c.ready=true};
function ensure(list,spare){let left=2;propTurn++;for(let k=0;k<list.length;k++){const c=list[(k+propTurn)%list.length];if(c.geo)whole(c);else if(c.wet&&left>0){left--;buildWater(c);c.wet=false}else if(c.props&&left>0){left--;buildProps(c);c.props=false}}
  if(spare){let b=null,bd=1e9;for(const c of chunks)if(!c.ready){const d=reach(c);if(d<bd){bd=d;b=c}}if(b)whole(b)}} // the rest of the world is made ready bit by bit, so spinning it never waits
const jit=(a,b,s)=>a%(2*CX)===0||b%(2*CY)===0||(a&1&&b&1)?0:(hash(a*3571+b*92821+s)-.5)*.26;
const EH=vh,landArr=new Float32Array((2*CX+1)*(2*CY+1)*6);
function buildLand(c,vh=EH){
  let o=0,hi=0;for(let b=2*c.y0;b<=2*(c.y0+CY);b++)for(let a=2*c.x0;a<=2*(c.x0+CX);a++){const A0=a,B0=b,k=B0*VW+A0,h=vh[k];if(h>hi)hi=h;
    const l=vh[A0?k-1:k+2*W-1],r=vh[A0<VW-1?k+1:k-2*W+1],u=vh[B0?k-VW:k],d=vh[B0<VH-1?k+VW:k],nx=l-r,nz=u-d,q=1/Math.sqrt(nx*nx+1+nz*nz);
    landArr[o++]=A0*.5+jit(A0,B0,0);landArr[o++]=h;landArr[o++]=B0*.5+jit(A0,B0,9);landArr[o++]=nx*q;landArr[o++]=q;landArr[o++]=nz*q}
  c.hi=hi;gl.bindBuffer(gl.ARRAY_BUFFER,c.land);gl.bufferData(gl.ARRAY_BUFFER,landArr,gl.DYNAMIC_DRAW);
}
const waterArr=new Float32Array(CX*CY*9*4);
function waterShare(a,b){const ter=A.ter;let w=0,n=0;const xa=a&1?[(a-1)>>1]:[(a>>1)-1,a>>1],ya=b&1?[(b-1)>>1]:[(b>>1)-1,b>>1];for(const y of ya)for(const x of xa){if(!inb(x,y))continue;n++;if(isW(ter[idx(x,y)]))w++}return w/n}
function buildWater(c){
  const ter=A.ter;let o=0,n=0;
  for(let y=c.y0;y<c.y1;y++)for(let x=c.x0;x<c.x1;x++){const i=y*W+x;let near=isW(ter[i]),land=false,fr=isW(ter[i])&&!A.salt[i];for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;if(isW(ter[idx(X,Y)])){near=true;if(!isW(ter[i])&&!A.salt[idx(X,Y)])fr=true}else land=true}const f=fr?2:0;if(!near)continue;n++;
    for(let b=0;b<3;b++)for(let a=0;a<3;a++){const u=2*x+a,v=2*y+b,s=waterShare(u,v);waterArr[o++]=u*.5+jit(u,v,0);waterArr[o++]=WL;waterArr[o++]=v*.5+jit(u,v,9);waterArr[o++]=s===1?(a===1&&b===1&&land?.7:land?.8:1)+f:s*.36+f}}
  c.wn=n*24;if(n){gl.bindBuffer(gl.ARRAY_BUFFER,c.water);gl.bufferData(gl.ARRAY_BUFFER,waterArr.subarray(0,o),gl.DYNAMIC_DRAW);
    o=0;for(let y=c.y0;y<=c.y0+CY;y+=2)for(let x=c.x0;x<=c.x0+CX;x+=2){const s=waterShare(2*x,2*y);waterArr[o++]=x;waterArr[o++]=WL;waterArr[o++]=y;const q=y<H&&idx(Math.min(x,W-1),y),f=isW(ter[q||0])&&!A.salt[q||0]?2:0;waterArr[o++]=(s===1?1:.32+.4*s)+f}
    gl.bindBuffer(gl.ARRAY_BUFFER,c.wide);gl.bufferData(gl.ARRAY_BUFFER,waterArr.subarray(0,o),gl.DYNAMIC_DRAW)}
}
function buildSkirt(skirt){ // the ice over both poles, from the last row of the map to the pole itself
  const s=shape(),n=144,rows=[.8,1.8,3,4.4,6,8,10.2,12.6,15.2,18,21,24,27,29.6,31.4].map(d=>Math.atanh(Math.sin(Math.atan(Math.sinh(HH/RAD))+d/57.3)));
  for(const d of[-1,1]){const P=(k,j)=>{const x=k*W/n;if(j<-1)return[x,-1.3,HH+d*HH];if(j<0)return[x,RIM,HH+d*HH];
      const u=rows[j],c=Math.cosh(u),l=k/n*6.2832,X=Math.cos(l)/c,Y=Math.sin(l)/c,q=noi(X*34+90,Y*34+90+d*40),o=noi(X*90+20,Y*90+70);return[x,(j===rows.length-1?1.7:Math.min(1,.25+j*.3)*(.35+1.9*q*q+.5*o)+j*.06)*c,HH+d*u*RAD]},T=(a,b,c,q)=>d>0?s.tri(a,b,c,q):s.tri(a,c,b,q);
    for(let j=-2;j<rows.length-1;j++)for(let k=0;k<n;k++){const v=.025*hash(k*3+j*77),q=[.87+v,.92+v,.98],a=P(k,j),b=P(k+1,j),c=P(k,j+1),e=P(k+1,j+1);if(k+j&1){T(a,c,e,q);T(a,e,b,q)}else{T(a,c,b,q);T(b,c,e,q)}}}
  const v=s.v,ab=new ArrayBuffer(v.length*20),f=new Float32Array(ab),b=new Uint8Array(ab),sb=new Int8Array(ab);
  v.forEach((q,i)=>{f[i*5]=q[0];f[i*5+1]=q[1];f[i*5+2]=q[2];for(let k=0;k<3;k++){sb[i*20+12+k]=Math.round(q[3+k]*127);b[i*20+16+k]=Math.round(q[6+k]*255)}});
  gl.bindBuffer(gl.ARRAY_BUFFER,skirt.b);gl.bufferData(gl.ARRAY_BUFFER,ab,gl.DYNAMIC_DRAW);skirt.n=v.length;
}
const FLOWERS=['#ffffff','#ffe36a','#ff9ac0','#b99cff'];
function buildProps(c){
  const L={};for(const n of STATIC)L[n]=[];const {ter,woodA,bush,berrySt,cropSt,crop,struct,road,trailSt,stump,junk}=A;const T=[[],[],[],[]],R=[[],[],[],[]];
  const add=(l,x,z,y,yaw,s,sy,q,m=0)=>l.push(x,y,z,yaw,s,sy,s,m,q[0],q[1],q[2],1);
  for(let y=c.y0;y<c.y1;y++)for(let x=c.x0;x<c.x1;x++){const i=y*W+x,t=ter[i];
    if(t===FO){const n=1+Math.round(woodA[i]*2),kind=noi(x*6+40,y*6+11)>.5;
      for(let k=0;k<n;k++){const px=x+.18+hash(i*3+k)*.64,pz=y+.18+hash(i*7+k)*.64,s=(.78+hash(i+k*331)*.5)*A.tall(woodA[i]),v=.82+hash(i*9+k)*.36,p=kind?hash(i*5+k)<.85:hash(i*5+k)<.12;
        add((p?T:R)[k||hash(i*17)>.5?k+1:0],px,pz,gy(px,pz)-.03,hash(i*11+k)*6.28,s,s*(.9+hash(i*13+k)*.35),[v,v,v*.95])}}
    if(junk[i]&&!struct[i]&&!isW(t)&&t!==FA){const n=junk[i]>3?2:1;for(let k=0;k<n;k++){const px=x+.25+hash(i*13+k)*.5,pz=y+.25+hash(i*17+k)*.5,s=.75+.15*junk[i]/n;add(L.junk,px,pz,gy(px,pz)-.02,hash(i*19+k)*6.28,s,s*(.8+hash(i+k*31)*.4),[1,1,1])}}
    if(t===G&&stump[i]&&!struct[i])for(let k=0;k<2;k++){const px=x+.2+hash(i*3+k)*.6,pz=y+.2+hash(i*7+k)*.6,s=.85+hash(i+k*331)*.5;add(L.stump,px,pz,gy(px,pz)-.03,hash(i*11+k)*6.28,s,s,[1,1,1])}
    else if(t===RU)for(let k=0;k<3;k++){const px=x+.15+hash(i*7+k)*.7,pz=y+.15+hash(i*11+k)*.7,s=.45+hash(i*3+k)*.5;add(L.rock,px,pz,gy(px,pz)-.02,hash(i+k)*6,s,s,[1,1,1])}
    else if(t===HI&&hash(i*3)<.3){const px=x+.2+hash(i*5)*.6,pz=y+.2+hash(i*9)*.6,s=.5+hash(i*4)*.7;add(L.rock,px,pz,gy(px,pz)-.03,hash(i)*6,s,s*.9,[.95,.97,.93])}
    else if(t===MO&&hash(i*3)<.07){const px=x+.2+hash(i*5)*.6,pz=y+.2+hash(i*9)*.6,s=.8+hash(i*4)*.8;add(L.rock,px,pz,gy(px,pz)-.12,hash(i)*6,s,s*1.1,[.8,.81,.86])}
    else if(t===FA){if(cropSt[i]>0||crop[i]>.05){const st=cropSt[i],w=A.hard.pale(i),s=[.35,.7,1.05,1.25][st]*(1-w*.45),q=col(['#a5e06c','#8ed35a','#74bb3c','#efcb4e'][st]);add(L.crop,x+.5,y+.5,.11,0,1-w*.25,s,[q[0]+(.8-q[0])*w*.5,q[1]+(.72-q[1])*w*.5,q[2]+(.5-q[2])*w*.5])}
      else if(A.tired[i]>=128)for(let k=0;k<7;k++){const px=x+.1+hash(i*29+k)*.8,pz=y+.1+hash(i*37+k)*.8;add(k%3?L.tuft:L.flower,px,pz,.1,hash(i*43+k)*6,1.1,1,k%3?[.8,1,.7]:[1,.8,.95])}}
    else if(t===TU){const e=ter[ea(i)]===MO||ter[we(i)]===MO,v=y>0&&ter[i-W]===MO||y+1<H&&ter[i+W]===MO;if(hash(i*17)<.6)add(L.arch,x+.5,y+.5,.08,e&&!v?0:v&&!e?Math.PI/2:0,1,1,[1,1,1])}
    else if(t===BR){const f=j=>ter[j]!==WA&&ter[j]!==MO,e=(f(ea(i))?1:0)+(f(we(i))?1:0),v=(y>0&&f(i-W)?1:0)+(y+1<H&&f(i+W)?1:0);add(L.deck,x+.5,y+.5,DECK-.05,e>v?Math.PI/2:0,1,1,[1,1,1])}
    if((t===G||t===SA&&hash(i)<.15)&&!(A.burn[i]>0)&&!struct[i]&&!road[i]&&!trailSt[i]&&!bush[i]){const h=hash(i*23);
      if(h<.5)for(let k=0;k<(h<.2?3:2);k++){const px=x+hash(i*29+k),pz=y+hash(i*37+k),v=.8+hash(i*41+k)*.35;add(L.tuft,px,pz,gy(px,pz)-.01,hash(i*43+k)*6,1,.8+hash(i*47+k)*.7,[v,v,v*.9])}
      else if(h<.6&&t===G)for(let k=0;k<3;k++){const px=x+.2+hash(i*29+k)*.6,pz=y+.2+hash(i*37+k)*.6;add(L.flower,px,pz,gy(px,pz),0,1.1,1,col(FLOWERS[(hash(i*53)*4)|0]))}}
    if(bush[i]&&(t===G||t===FO||t===HI||t===SA)){const px=x+.62,pz=y+.6,h=gy(px,pz)-.02,yw=hash(i*19)*6,s=.95+hash(i*21)*.25;add(L.bush,px,pz,h,yw,s,s,[1,1,1]);if(berrySt[i])add(L.berry,px,pz,h,yw,s*(berrySt[i]===1?.8:1.05),s*(berrySt[i]===1?.85:1.03),[1,1,1])}
  }
  // trees go in order: the first in half the tiles, the first in the others, then second and third, so a far view can draw fewer
  L.pine=[].concat(...T);L.leaf=[].concat(...R);const lo=q=>{let s=0;return q.map(l=>(s+=l.length)/12)};c.lod={pine:lo(T),leaf:lo(R)};
  let tot=0;for(const n of STATIC){c.off[n]=tot*4;c.cnt[n]=L[n].length/12;tot+=L[n].length}
  const f=new Float32Array(tot);let o=0;for(const n of STATIC){f.set(L[n],o);o+=L[n].length}
  gl.bindBuffer(gl.ARRAY_BUFFER,c.inst);gl.bufferData(gl.ARRAY_BUFFER,f,gl.DYNAMIC_DRAW);
}

// ---------- camera ----------
if(!(cam.yaw>-1e9))cam.yaw=DEF_YAW;if(!(cam.pitch>0))cam.pitch=DEF_PITCH;
// C: the eye in view space, and how far out it is: q is 0 near the ground and 1 with the whole ball in view, sp fades sky into space
const C={px:0,py:0,pz:0,r:[1,0,0],u:[0,1,0],f:[0,0,-1],F:1,dist:1,h:0,q:0,sp:0,first:true};
let CWp=300,CHp=300;
const VP=new Float32Array(16),SM=new Float32Array(16);
// tiles per point of screen when the whole ball just fits
const out=()=>{const a=Math.min(CWp*.44,CHp*.33),F=CHp/2/Math.tan(FOV/2);return a/(1-a/F)/RAD};
function clampCam(){cam.z=clamp(cam.z,out(),110);if(!isFinite(cam.x))cam.x=W/2;cam.x=wx(cam.x);cam.y=clamp(cam.y,0,H);if(!isFinite(cam.yaw))cam.yaw=DEF_YAW;if(!isFinite(cam.pitch))cam.pitch=DEF_PITCH;cam.pitch=clamp(cam.pitch,MIN_PITCH,MAX_PITCH)}
function aim(rdt,shx=0,shy=0){
  clampCam();center();const zr=cam.z/out(),q=C.q=sstep(2.8,1.15,zr),F=C.F=CHp/2/Math.tan(FOV/2),dist=C.dist=F/cam.z*mix(1,1/B.s,sstep(4.5,1.5,zr)),D=dist+q*B.r,tx=shx,tz=shy;C.sp=sstep(3.4,1.7,zr);
  const g=Math.min(2.2,Math.max(0,gy(cam.x,cam.y)))*.7;C.h=C.first?g:C.h+(g-C.h)*Math.min(1,rdt*5);C.first=false;const ty=C.h*(1-q)-q*B.r;
  const sy=Math.sin(cam.yaw),cy=Math.cos(cam.yaw);let p=mix(cam.pitch,mix(cam.pitch,MAX_PITCH,.72),q);
  // lift the eye over any mountain it would sit inside
  if(q<.3)for(let k=0;k<14;k++){const e=flat([tx+D*sy*Math.cos(p),ty+D*Math.sin(p),tz+D*cy*Math.cos(p)]);if(e[2]<0||e[2]>H||e[1]>gy(e[0],e[2])+1||p>=MAX_PITCH)break;p=Math.min(MAX_PITCH,p+.08)}
  const sp=Math.sin(p),cp=Math.cos(p);C.p=p;C.px=tx+D*sy*cp;C.py=ty+D*sp;C.pz=tz+D*cy*cp;
  const r=C.r=[cy,0,-sy],u=C.u=[-sy*sp,cp,-cy*sp],f=C.f=[-sy*cp,-sp,-cy*cp];
  const near=Math.max(.3,dist*.1),far=D+B.r*1.7+70,sx=F/(CWp/2),syy=F/(CHp/2),a=(far+near)/(near-far),b=2*far*near/(near-far);
  const ex=-(r[0]*C.px+r[1]*C.py+r[2]*C.pz),ey=-(u[0]*C.px+u[1]*C.py+u[2]*C.pz),ez=f[0]*C.px+f[1]*C.py+f[2]*C.pz;
  for(let c=0;c<3;c++){VP[c*4]=r[c]*sx;VP[c*4+1]=u[c]*syy;VP[c*4+2]=-f[c]*a;VP[c*4+3]=f[c]}
  VP[12]=ex*sx;VP[13]=ey*syy;VP[14]=ez*a+b;VP[15]=-ez;
}
// where a line from the eye along d enters and leaves a ball of this size around the middle of the world, or null
function through(d,rr){const y=C.py+B.r,b=C.px*d[0]+y*d[1]+C.pz*d[2],c=C.px*C.px+y*y+C.pz*C.pz-rr*rr,q=b*b-c;if(q<0)return null;const s=Math.sqrt(q);return[-b-s,-b+s]}
const seenAt=P=>{const a=P[0]-C.px,b=P[1]-C.py,c=P[2]-C.pz,q=a*C.f[0]+b*C.f[1]+c*C.f[2];return q<.1?null:[CWp/2+(a*C.r[0]+c*C.r[2])/q*C.F,CHp/2-(a*C.u[0]+b*C.u[1]+c*C.u[2])/q*C.F,q,Math.hypot(a,b,c)]};
function project(x,h,y){ // where a spot shows on the screen, or null behind the eye or round the back of the world
  const P=bend(x,h,y),s=seenAt(P);if(!s)return null;const l=s[3],t=through([(P[0]-C.px)/l,(P[1]-C.py)/l,(P[2]-C.pz)/l],(RAD-1.5)/B.s);return t&&t[0]>0&&t[0]<l?null:s}
let frozen=null; // land as it was when a stroke began, so a rising mountain doesn't drag the brush toward you
function ray(sx,sy){const a=(sx-CWp/2)/C.F,b=-(sy-CHp/2)/C.F,d=[0,1,2].map(k=>C.f[k]+C.r[k]*a+C.u[k]*b),l=Math.hypot(...d);return d.map(v=>v/l)}
const along=(d,t)=>[C.px+d[0]*t,C.py+d[1]*t,C.pz+d[2]*t];
function pick(sx,sy){ // map spot under a finger: [x, y, distance, on the map]
  const d=ray(sx,sy),F=frozen||FL,s=through(d,(RAD+8.5)/B.s);
  if(s&&s[1]>0){const top=p=>p[2]<0||p[2]>H?.8:Math.max(gyFrom(F,p[0],p[2]),WL),step=Math.max(.22,C.dist/420);let t=Math.max(0,s[0]);
    for(let k=0;k<1800&&t<s[1];k++){const p=flat(along(d,t));if(p[1]<-1.2)break;
      if(p[1]<=top(p)){let a=Math.max(0,t-step),b=t;for(let q=0;q<9;q++){const m=(a+b)/2,e=flat(along(d,m));if(e[1]<=top(e))b=m;else a=m}const e=flat(along(d,b));return[wx(e[0]),e[2],b,e[2]>=0&&e[2]<=H]}
      t+=step}}
  const t=Math.max(.1,-(C.px*d[0]+(C.py+B.r)*d[1]+C.pz*d[2])),e=flat(along(d,t));return[wx(e[0]),e[2],t,false]; // beside the ball: the nearest spot on its rim
}
// sliding the map: how far the ground under the finger moves per pixel
function pan(cx,cy,dx,dy,dep){const k=(dep||C.dist)/C.F,s=mix(Math.max(.35,Math.sin(C.p)),1,C.q),r=dx*k,f=dy*k/s,sy=Math.sin(cam.yaw),c=Math.cos(cam.yaw);cam.x=wx(cx-r*c-f*sy);cam.y=clamp(cy+r*sy-f*c,0,H)}
// keep a map spot (at height h) under a point on the screen while zooming and spinning
function hold(w,h,sx,sy){clampCam();for(let k=0;k<6;k++){aim(0);const d=ray(sx,sy),t=through(d,(RAD+h*B.s)/B.s);if(!t||t[0]<0)return;const g=flat(along(d,t[0])),a=wd(w[0]-g[0]),b=w[1]-g[2];if(Math.abs(a)>W/5||Math.abs(b)>H/3)return;cam.x=wx(cam.x+a);cam.y=clamp(cam.y+b,0,H);if(Math.abs(a)+Math.abs(b)<.004)break}aim(0)}
const heightAt=w=>w[3]?Math.max(gy(w[0],w[1]),WL):0;
const depthAt=(sx,sy)=>{const p=pick(sx,sy),e=seenAt(bend(p[0],0,clamp(p[1],0,H)));return clamp(e?e[2]:C.dist,C.dist*.45,C.dist*1.8)};
const hidden=(x,h,y)=>{const p=project(x,h,y);if(!p)return true;const g=pick(p[0],p[1]);return g[3]&&g[2]<p[3]-1.3};

// ---------- things that move: gathered fresh each frame ----------
const lists={},ghosts={};
const mk=n=>({a:new Float32Array(12*32),n:0,w:12});
function put(set,n,x,y,z,yaw,sx,sy,sz,m,q,al){let l=set[n];if(!l)l=set[n]=mk(n);if((l.n+1)*12>l.a.length){const b=new Float32Array(l.a.length*2);b.set(l.a);l.a=b}const a=l.a,o=l.n*12;l.n++;a[o]=x;a[o+1]=y;a[o+2]=z;a[o+3]=yaw;a[o+4]=sx;a[o+5]=sy;a[o+6]=sz;a[o+7]=m;a[o+8]=q[0];a[o+9]=q[1];a[o+10]=q[2];a[o+11]=al}
const ONE=[1,1,1],TINT=[col('#5a719e'),col('#b5523f'),col('#b5523f'),col('#8a5a44'),col('#5f8a86'),col('#c47a45'),col('#6f5a86')],PALE=['#cfd4d8','#e8dcc3','#b9cbd6','#d9b79c','#c2cdb8','#e6e3dc','#a9b4c4','#cfa58e'].map(c=>col(c));
const LOW={hut3:'hut3L',hut4:'hut4L',tower:'towerL',stone:'stoneL',person:'personL',hut5:'hut5L',hut6:'hut6L'};
const add=(n,x,z,yaw=0,s=1,m=0,q=ONE,dy=0)=>put(lists,n,x,gy(x,z)+dy,z,yaw,s,s,s,m,q,1);
const bodies={person:{a:new Float32Array(20*64),n:0},astro:{a:new Float32Array(20*64),n:0},deer:{a:new Float32Array(20*64),n:0},wolf:{a:new Float32Array(20*64),n:0},mule:{a:new Float32Array(20*64),n:0}};
function putBody(k,v){const l=bodies[k];if((l.n+1)*20>l.a.length){const b=new Float32Array(l.a.length*2);b.set(l.a);l.a=b}l.a.set(v,l.n*20);l.n++}
let spr=new Float32Array(12*256),sprN=0;
function sprite(x,y,z,s,q,al,hard,glow){if((sprN+1)*12>spr.length){const b=new Float32Array(spr.length*2);b.set(spr);spr=b}const o=sprN*12;sprN++;spr[o]=x;spr[o+1]=y;spr[o+2]=z;spr[o+3]=s;spr[o+4]=hard;spr[o+5]=glow;spr[o+8]=q[0];spr[o+9]=q[1];spr[o+10]=q[2];spr[o+11]=al}
let line=new Float32Array(8*600),lineN=0;
function lv(p,q,al,d){if((lineN+1)*8>line.length){const b=new Float32Array(line.length*2);b.set(line);line=b}const o=lineN*8;lineN++;line[o]=p[0];line[o+1]=p[1];line[o+2]=p[2];line[o+3]=q[0];line[o+4]=q[1];line[o+5]=q[2];line[o+6]=al;line[o+7]=d}
function strip(a,b,c,d,q,al,d0=-1,d1=-1){lv(a,q,al,d0);lv(b,q,al,d0);lv(c,q,al,d1);lv(b,q,al,d0);lv(d,q,al,d1);lv(c,q,al,d1)}

const seen=new Map();let seenT=0; // smoothed place, heading and stride of every creature
const crowd=new Uint8Array(N);
function track(e,x,y,rdt){
  let m=seen.get(e.id);if(!m||hyp(m.x-x,m.y-y)>3.5){m={x,y,h:walkY(x,y),yaw:hash(e.id)*6.28,ph:hash(e.id)*6,amp:0};seen.set(e.id,m)}
  m.seen=seenT;const k=1-Math.exp(-rdt*(11+5*S.speed)),dx=wd(x-m.x)*k,dy=(y-m.y)*k,d=Math.hypot(dx,dy);m.x=wx(m.x+dx);m.y+=dy;m.h+=(walkY(m.x,m.y)-m.h)*(1-Math.exp(-rdt*16));
  const go=rdt>0?d/rdt:0;if(go>.12){turn(m,Math.atan2(dx,dy),rdt,11);m.ph+=Math.min(d*8.5,.9)}m.amp+=((go>.12?1:0)-m.amp)*Math.min(1,rdt*9);return m;
}
// someone lifted off the ground tumbles as they go
function aloft(e,m,rdt){m.up=(m.up||0)+(Math.max(0,e.up)-(m.up||0))*(1-Math.exp(-rdt*14));if(e.up>0){m.yaw+=rdt*3.2;m.amp=1;m.ph+=rdt*9}else if(m.up<.03)m.up=0}
function turn(m,to,rdt,sp){let e=(to-m.yaw)%6.2832;if(e>3.1416)e-=6.2832;if(e<-3.1416)e+=6.2832;m.yaw+=e*Math.min(1,rdt*sp)}
const ACT={dig:1,chop:2,build:3,farm:4,fish:5,rain:6,warm:7,sleep:8,play:9,drink:10,eat:10,fill:12,hunt:11,pick:12};
const LOOK={jug:1,log:2,meat:3,berry:4,fish:5,grain:6,stone:7,charge:8};
const bubbles=[];
const SHAPE2={[S_MILL]:'mill',[S_KEEP]:'keep',[S_FACT]:'fact',[S_STATION]:'station',[S_POWER]:'power',[S_HOSP]:'hosp',[S_AIR]:'air',[S_PAD]:'pad'},BIG2=new Set([S_KEEP,S_FACT,S_POWER,S_AIR,S_PAD]);
// ---------- the machine ages ----------
function modern(i,s,x,y,lod,night,rdt,near){ // castles, windmills, factories and what came after
  const cx=x+.5,cy=y+.5,run=near&&!A.paused,on=A.ages.lit(A.townById(structTownOf(i)))?1:.8;
  if(s===S_MILL){const yaw=hash(i)*6.28,k=lod*1.08,h=gy(cx,cy);add('mill',cx,cy,yaw,k,1);put(lists,'sails',cx+Math.sin(yaw)*.37*k,h+.965*k,cy+Math.cos(yaw)*.37*k,yaw,k,k,k,0,ONE,1)}
  else if(s===S_KEEP){const k=1.04*Math.min(lod,1.35),t=A.townById(structTownOf(i));add('keep',x+1,y+1,0,k,1);put(lists,'flag',x+1,gy(x+1,y+1)+1.62*k,y+1,.3,.75*k,.75*k,.75*k,0,t?col(A.flagCol(t)):ONE,1)}
  else if(s===S_FACT){const k=Math.min(lod,1.3);add('fact',x+1,y+1,0,k,1);if(run)for(const a of[-.5,.42])if(Math.random()<rdt*2.6)smoke(x+1+a*k,y+1-.74*k,2*k,.75)}
  else if(s===S_POWER){const k=Math.min(lod,1.3);add('power',x+1,y+1,0,k,1);if(run)for(const a of[-.44,.44])if(Math.random()<rdt*2.2)steam(x+1+a*k,y+1-.42*k,1.3*k);if(night>.2)sprite(x+1,gy(x+1,y+1)+.7,y+1.6,2.6,[1,.93,.7],.4*night,0,1)}
  else if(s===S_HOSP){add('hosp',cx,cy,0,lod*1.02,on);if(night>.3)sprite(cx,gy(cx,cy)+.7*lod,cy+.45,1.1,[1,.96,.88],.4*night,0,1)}
  else if(s===S_AIR){add('air',x+1,y+1,0,Math.min(lod,1.2),1);if(near&&night>.2)for(const a of[-.9,-.3,.3,.9])for(const b of[.1,.74])sprite(x+1+a,gy(x+1,y+1)+.06,y+1+b,.3,[1,.85,.5],.6*night,0,1)}
  else if(s===S_PAD){const k=Math.min(lod,1.25);add('pad',x+1,y+1,0,k,1);if(near&&night>.2)sprite(x+1-.58*k,gy(x+1,y+1)+2.38*k,y+1-.58*k,.5,[1,.35,.3],night*(.5+.5*Math.sin(A.time()*3)),0,1);
    const o=A.moon.shots.find(o=>o.i===i&&o.st==='prep');if(o&&o.q>A.moon.READY){const q=clamp((o.q-A.moon.READY)/.3,.35,1);put(lists,'rocket',x+1+.2*k,gy(x+1,y+1)+.1*k,y+1+.2*k,.4,k*1.2,k*q*1.32,k*1.2,0,col(o.col),1);if(run&&o.q>.8&&Math.random()<rdt*3)steam(x+1+.5*k,y+1+.2*k,.5*k)}}
  else if(s===S_STATION){add('station',cx,cy,stationYaw(i),Math.min(lod,1.25),1);if(night>.3)sprite(cx,gy(cx,cy)+.5,cy,1.1,[1,.8,.45],.4*night,0,1)}}
const structTownOf=i=>A.structTown[i];
function steam(x,y,h){A.particles.push({x,y,h:gy(x,y)+h,vh:.55,vz:rnd(-.08,.1),vx:rnd(.04,.2),vy:0,life:2.4,max:2.4,col:'#f4f6f8',r:.2,g:0,soft:1,grow:1.6,al:.6})}
function stationYaw(i){for(const r of S.rails||[]){const L=r.p.length;if(r.p[0]===i&&r.n>1)return dir(r.p[0],r.p[1]);if(r.p[L-1]===i&&r.n>=L)return dir(r.p[L-1],r.p[L-2])}return((hash(i)*2)|0)*1.571}
const dir=(a,b)=>Math.atan2(wd(b%W-a%W),((b/W)|0)-((a/W)|0));
// a railway as a smooth line of points, two to a tile: level through a mountain and up on a bridge over water
const ways=new Map(),HAT=.6;
function lineOf(r){const now=performance.now();let w=ways.get(r.id);if(w&&w.n===r.n&&now<w.till)return w;
  const n=r.n,p=r.p,x=[],y=[];x[0]=p[0]%W+.5;y[0]=((p[0]/W)|0)+.5;for(let k=1;k<n;k++){x[k]=x[k-1]+wd(p[k]%W+.5-x[k-1]);y[k]=((p[k]/W)|0)+.5}
  for(let q=0;q<2;q++){let a=x[0],b=y[0];for(let k=1;k<n-1;k++){const u=(a+2*x[k]+x[k+1])/4,v=(b+2*y[k]+y[k+1])/4;a=x[k];b=y[k];x[k]=u;y[k]=v}}
  const g=[],h=[],kind=[];for(let k=0;k<n;k++){const t=A.ter[p[k]];kind[k]=t===MO?1:t===WA?2:0;g[k]=gy(x[k],y[k]);h[k]=Math.max(g[k],WL+(kind[k]===2?.34:.1))}
  for(let k=0;k<n;k++)if(kind[k]===1){let e=k;while(e<n&&kind[e]===1)e++;const a=k?h[k-1]:g[k],b=e<n?h[e]:a;for(let q=k;q<e;q++)h[q]=a+(b-a)*(q-k+1)/(e-k+1);k=e}
  for(let q=0;q<3;q++)for(let k=1;k<n-1;k++)h[k]=Math.max(kind[k]===1?-9:h[k],(h[k-1]+h[k+1])/2-.02);
  const M=Math.max(1,(n-1)*2+1),X=new Float32Array(M),Y=new Float32Array(M),Z=new Float32Array(M),Q=new Uint8Array(M);
  for(let k=0;k<M;k++){const a=k>>1,b=Math.min(n-1,a+(k&1));X[k]=(x[a]+x[b])/2;Y[k]=(y[a]+y[b])/2;Z[k]=(h[a]+h[b])/2;const q=kind[a]===1&&kind[b]===1?1:kind[a]===2||kind[b]===2?2:0;Q[k]=q;if(q!==1)Z[k]=Math.max(Z[k],gy(X[k],Y[k])+.02);if(q===0&&Z[k]-gy(X[k],Y[k])>.3)Q[k]=2}
  w={n,M,X,Y,Z,Q,till:now+1800+Math.random()*900};ways.set(r.id,w);return w}
function on(w,u){u=clamp(u*2,0,w.M-1);const a=Math.min(w.M-1,u|0),b=Math.min(w.M-1,a+1),q=u-a;return{x:w.X[a]+(w.X[b]-w.X[a])*q,y:w.Y[a]+(w.Y[b]-w.Y[a])*q,h:w.Z[a]+(w.Z[b]-w.Z[a])*q,in:w.Q[a]===1&&w.Q[b]===1}}
const PAINT=['#c23b2e','#2f6fb0','#2f7d57','#d9982b','#7a4fa0','#f1efe8','#30363d','#3aa3a0'].map(c=>col(c));
const roll=new Map();
function railways(T,lod,night,rdt,near,far,vis){
  if(!S.rails)return;for(const r of S.rails){if(r.n<2)continue;const w=lineOf(r);
    if(!far)for(let k=0;k<w.M-1;k++){const x=(w.X[k]+w.X[k+1])/2,y=(w.Y[k]+w.Y[k+1])/2;if(!vis(wx(x),y))continue;const q0=w.Q[k],q1=w.Q[k+1],ya=Math.atan2(w.X[k+1]-w.X[k],w.Y[k+1]-w.Y[k]),L=Math.hypot(w.X[k+1]-w.X[k],w.Y[k+1]-w.Y[k]),h=(w.Z[k]+w.Z[k+1])/2+.03;
      if(q0===1&&q1===1)continue;put(lists,'track',wx(x),h,y,ya,1,1,L*1.03,0,ONE,1);
      if(q0===2||q1===2){put(lists,'span',wx(x),h,y,ya,1,1,L,0,ONE,1);if(k%3===0)put(lists,'pier',wx(x),h-.1,y,ya,1,1.4,1,0,ONE,1)}
      if((q0===1)!==(q1===1))put(lists,'portal',wx(x),h,y,q1===1?ya+Math.PI:ya,1,1,1,0,ONE,1)}
    if(!A.ages.running(r))continue;let m=roll.get(r.id);if(!m||Math.abs(m.x-r.x)>6)roll.set(r.id,m={x:r.x});m.x+=(r.x-m.x)*(1-Math.exp(-rdt*(6+3*S.speed)));
    const c=on(w,m.x);if(!vis(wx(c.x),c.y))continue;const k=Math.min(lod,1.5)*1.12,L=r.p.length-1,d=r.d,paint=PAINT[(hash(r.id)*5)|0],full=r.w>0;
    for(let q=0;q<4;q++){const u=clamp(m.x,2.1*k*.72,L-0)-0*q,at=d>0?Math.max(q===0?0:-1,Math.max(m.x,2.2*k)-q*.72*k):Math.min(L,Math.min(m.x,L-2.2*k)+q*.72*k),a=on(w,at),b=on(w,at+d*.3),b2=on(w,at-d*.3);if(a.in)continue;
      const yaw=Math.atan2(b.x-b2.x,b.y-b2.y),h=a.h+.075,X=wx(a.x);if(q===0){put(lists,'engine',X,h,a.y,yaw,k,k,k,1,paint,1);if(!A.paused&&!full&&near&&Math.random()<rdt*7)A.particles.push({x:X+Math.sin(yaw)*.24*k,y:a.y+Math.cos(yaw)*.24*k,h:h+.52*k,vh:.6,vz:0,vx:rnd(-.05,.12),vy:0,life:1.7,max:1.7,col:'#e4e4e4',r:.1,g:0,soft:1,grow:1.4,al:.7});if(night>.2)sprite(X+Math.sin(yaw)*.5*k,h+.24*k,a.y+Math.cos(yaw)*.5*k,1.1*k,[1,.93,.7],.7*night,0,1)}
      else if(q===3&&r.g){put(lists,'goods',X,h,a.y,yaw,k,k,k,0,ONE,1);cargo(r.g,X,h+.18*k,a.y,yaw,k*.8,0)}else put(lists,'wagon',X,h,a.y,yaw,k,k,k,1,paint,1)}}}
const sky2=new Map();
function planes(T,lod,night,rdt,far,vis){
  for(const o of A.ages.planes){let m=sky2.get(o.id);if(!m||hyp(m.x-o.x,m.y-o.y)>12)sky2.set(o.id,m={x:o.x,y:o.y,h:o.h,yaw:o.yaw,hx:0,g:0});const k=1-Math.exp(-rdt*(6+3*S.speed)),d=wd(o.x-m.x)*k;m.x=wx(m.x+d);m.y+=(o.y-m.y)*k;m.h+=(o.h-m.h)*k;turn(m,o.yaw,rdt,3+S.speed);m.g+=(gy(m.x,clamp(m.y,0,H-1))-m.g)*(1-Math.exp(-rdt*2));
    if(!vis(m.x,m.y))continue;const s=1.05*Math.max(1,Math.min(lod*1.15,2.2)),h=Math.max(m.g,WL)+m.h+.16*s,c=PAINT[(hash(o.id)*5)|0];put(lists,'plane',m.x,h,m.y,m.yaw,s,s,s,1,c,1);const sn=Math.sin(m.yaw),cs=Math.cos(m.yaw);if(o.w<=0)put(lists,'prop0',m.x+sn*.53*s,h,m.y+cs*.53*s,m.yaw,s,s,s,0,ONE,1);
    if(night>.2){for(const[a,q]of[[-.64,[1,.2,.15]],[.64,[.2,1,.4]]])sprite(m.x+cs*a*s,h+.03,m.y-sn*a*s,.45*s,q,.8*night,0,1);if(Math.sin(T*6+o.id)>.6)sprite(m.x,h+.1*s,m.y,.8*s,[1,1,1],.8*night,0,1)}
    if(m.h>2)for(const a of[-.45,.45])for(let q=1;q<5;q++)sprite(m.x+cs*a*s-sn*(.4+q*.5)*s,h,m.y-sn*a*s-cs*(.4+q*.5)*s,(.16+q*.06)*s,[1,1,1],.22*(1-q/5)*(1-.6*night),0,0)}}
function lamps(t,night){ // street lamps along the paved streets of a place with power
  const c=t.c%W,r=(t.c/W)|0;for(let y=-11;y<=11;y++)for(let x=-11;x<=11;x++){if(r+y<0||r+y>=H)continue;const X=wx(c+x),Y=r+y,i=Y*W+X;if(A.road[i]!==2||(X+Y*2)%5||!near2(X,Y))continue;const e=A.road[Y*W+wx(X+1)]===2;add('lamp',X+(e?.5:.12),Y+(e?.12:.5),e?0:1.571,1,1);
    if(night>.15)sprite(X+(e?.5:.23),gy(X+.5,Y+.5)+.5,Y+(e?.23:.5),1.15,[1,.88,.6],.55*night,0,1)}}
// who takes the car: it waits for them at the paved road and is left there again
function drives(p,m){const t=p.town;if(!t||!t.cars||p.age<5||p.act||p.up||A.road[p.ti]!==2||p.trip&&!p.trip.k)return m.car=false;if(m.car)return true;return m.car=!!p.path&&p.path.length>4&&hash(p.id*3)<.6}

function ruin(i,s,k,cx,cy,lod){ // an empty building: gone gray, then broken open, then low walls
  const h=hash(i),yaw=((h*4)|0)*1.571+(k>1?(hash(i+3)-.5)*.3:0),l=A.houseLvl[i];
  if(s===S_PART)return;
  if(s===S_WALL){const x=i%W,y=(i/W)|0,id=A.structTown[i];if(k>1&&h<(k>2?.5:.25)){add('rubble',cx,cy,h*6,1);return}
    if(!l){add('old_post',cx,cy,h,k>1?.72:1);return}let n=0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(A.struct[j]!==S_WALL||A.structTown[j]!==id||!A.houseLvl[j]||k>1&&hash(j)<(k>2?.5:.25))continue;if(d>3){const a=idx(X,y),b=Y*W+x;if(A.struct[a]===S_WALL||A.struct[b]===S_WALL)continue}n++;
      if(d===0||d===2||d===4||d===6)put(lists,'old_stone',cx,(gy(cx,cy)+gy(X+.5,Y+.5))/2-(k>1?.3*hash(i+d):0),cy,Math.atan2(DX[d],DY[d]),1,1,Math.hypot(DX[d],DY[d]),0,ONE,1)}
    if(n!==2||(x*7+y*5)%6===0)add('old_tower',cx,cy,h,1,0,ONE,k>1?-.35*h:0);return}
  if(s===S_TEMPLE){add('old_temple',cx,cy,0,1.12*lod,0,ONE,k>2?-.16*lod:0);return}
  if(s===S_HALL){if(k===1)add(l?'old_palace':'old_hall',cx+.5,cy+.5,0,1.05*Math.min(lod,1.4));else add('ruins',cx+.5,cy+.5,yaw,2.1);return}
  if(s===S_MARKET){if(k===1)add('old_market',cx+.5,cy+.5,0,1.05*Math.min(lod,1.3));else for(const[a,b]of[[0,0],[1,1]])add(k===2?'ruinw':'ruinl',cx+a,cy+b,yaw+a,.8);return}
  if(s>=S_MILL){const b=BIG2.has(s)?.5:0;if(k===1)add('old_'+SHAPE2[s],cx+b,cy+b,b||s===S_STATION?0:yaw,1.02*Math.min(lod,1.3));else if(b)for(const[a,c]of[[0,0],[1,1],[1,0]])add(k===2?'ruins':'ruinl',cx+a,cy+c,yaw+a+c,.95);else add(k===2?'ruinw':'ruinl',cx,cy,yaw,1);return}
  if(k===1)add(s===S_GRAN?'old_gran':'old_hut'+l,cx,cy,yaw,Math.min(lod,1.25)*.98);
  else add(k===3?'ruinl':s===S_HOUSE&&l>1?'ruins':'ruinw',cx,cy,yaw,(k===3?.9+.2*hash(i+5):l>2?1.12:.98)*Math.min(lod,1.25))}
function hit(i,s,cx,cy,lod,rdt,near){ // broken in a war, waiting for repairs
  const l=A.houseLvl[i],yaw=((hash(i)*4)|0)*1.571+(hash(i+3)-.5)*.3;
  if(s===S_WALL){add('rubble',cx,cy,hash(i)*6,l?1.25:.8);if(!l)add('old_post',cx,cy,hash(i),.6)}
  else if(s===S_MARKET){add('burnt',cx,cy,yaw,.85);add('burnt',cx+1,cy+1,yaw+1,.85)}
  else if(s===S_TEMPLE)add('broke',cx,cy,yaw,1.15*lod);
  else if(BIG2.has(s)){add('broke',cx,cy,yaw,1.05);add('burnt',cx+1,cy+1,yaw+1,.9);add('broke',cx+1,cy,yaw+2,.85);add('rubble',cx,cy+1,yaw,1.1)}
  else if(s>=S_MILL)add('broke',cx,cy,yaw,1.05*lod);
  else add(s===S_HOUSE&&l>1?'broke':'burnt',cx,cy,yaw,(l>2?1.12:.98)*Math.min(lod,1.25));
  if(near&&!A.paused&&Math.random()<rdt*(A.war.fresh(i)?2.2:.12))smoke(cx,cy,.4,.5)}
function gather(rdt,na){
  for(const k in lists)lists[k].n=0;for(const k in ghosts)ghosts[k].n=0;for(const k in bodies)bodies[k].n=0;sprN=0;lineN=0;bubbles.length=0;seenT++;
  const {struct,houseLvl,plan,fire,ter,prog,structTown,towns}=A,z=cam.z,T=A.time(),night=na/.55,big=clamp(10/(z*.64),1,2.5),lod=clamp(9/z,1,1.7),near=z>=9;
  const vis=near2,far=z<2.4;sight(viewRadius()+3); // from space people are too small to see
  rockets(rdt,T,lod);shipHere(T,lod);const fires=[],byC=new Map();for(const t of towns)byC.set(t.c,t);
  const look=A.ruins.look;
  for(let y=0;y<H;y++)for(let e=rowR[y],n=e<0?0:Math.min(W,2*e|0),q=wx(Math.ceil(cam.x-e)),k=0;k<n;k++){const x=q+k<W?q+k:q+k-W,i=y*W+x,s=struct[i],p=plan[i];
    if(fire[i]>0){fires.push(i);if(vis(x,y)){add('flame',x+.5,y+.5,0,.85,i);if(ter[i]===FO)add('flame',x+.3,y+.68,1,.6,i+3);sprite(x+.5,gy(x+.5,y+.5)+.5,y+.5,1.5,[1,.5,.15],.35+.35*night,0,1);if(!A.paused&&Math.random()<rdt*5)smoke(x+.5,y+.5,.9)}}
    if(!s&&!p)continue;const cx=x+.5,cy=y+.5;
    const gone=structTown[i]<-1?look(i):0;if(gone&&s!==S_DOCK&&s!==S_WELL&&s!==S_DRY){ruin(i,s,gone,cx,cy,lod);continue}
    if(!gone&&A.war.broken(i)){hit(i,s,cx,cy,lod,rdt,near);continue}
    if(s===S_HOUSE){const t=A.townById(structTown[i]);let yaw=0;if(t){const dx=wd(t.c%W-x),dy=((t.c/W)|0)-y;yaw=Math.abs(dx)>Math.abs(dy)?(dx>0?1.57:-1.57):dy>0?0:3.14}else yaw=((hash(i)*4)|0)*1.57;
      const l=houseLvl[i],lamp=t&&A.ages.lit(t);if(l===6){const k=Math.min(lod,1.25)*.98;put(lists,'hut6',cx,gy(cx,cy),cy,yaw,k,k*(.62+.55*hash(i*11)),k,hash(i*3)<.97?1:0,PALE[(hash(i*7)*8)|0],1)}else add('hut'+l,cx,cy,yaw,(l>2?Math.min(lod,1.25):lod)*.98,hash(i*3)<(lamp?.97:.85)?1:0,l>2?TINT[(hash(i*7)*TINT.length)|0]:ONE);if(lamp&&night>.2)sprite(cx+Math.sin(yaw)*.42,gy(cx,cy)+(l>5?1.1:.4),cy+Math.cos(yaw)*.42,far?3.4:cam.z<9?1.9:l>5?1.5:.9,[1,.86,.55],(far?.6:.45)*night,0,1);
      else if(night>.3)sprite(cx+Math.sin(yaw)*.42,gy(cx,cy)+.25,cy+Math.cos(yaw)*.42,.55,[1,.72,.32],.4*night,0,1);
      if(l>=2&&near&&!A.paused&&Math.random()<rdt*.8)smoke(cx+Math.cos(yaw)*.26,cy-Math.sin(yaw)*.26,[0,0,1.1,1.5,2,1.6,2.6][l],.5)}
    else if(s===S_CENTER){const t=byC.get(i);if(t)centre(t,cx,cy,lod,night)}
    else if(s===S_GRAN)add('gran',cx,cy,hash(i)*6,lod);
    else if(s===S_DOCK){const w=A.waterAdj4(i);let yaw=0;if(w>=0){const dx=wd(w%W-x),dy=((w/W)|0)-y;yaw=Math.atan2(dx,dy);if(gone<2){const bx=cx+dx*1.05+dy*.55,by=cy+dy*1.05+dx*.55;put(lists,'boat',bx,WL+.03+Math.sin(T*1.7+i)*.03,by,yaw+Math.sin(T*.6+i)*.12,lod,lod,lod,0,ONE,1)}}put(lists,'dock',cx,.14,cy,yaw,1,1,1,0,ONE,1)}
    else if(s===S_MARKET)add('market',x+1,y+1,0,1.05*Math.min(lod,1.3));
    else if(s===S_HALL){const t=A.townById(structTown[i]),k=1.05*Math.min(lod,1.4),l=houseLvl[i],dz=l?0:.35;add(l?'palace':'hall',x+1,y+1,0,k,hash(i*3)<.9?1:0);const f=t?col(A.flagCol(t)):ONE;put(lists,'flag',x+1,gy(x+1,y+1)+(l?2.15:2.1)*k,y+1+dz*k,.3,.8*k,.62*k,.8*k,0,f,1);
      if(night>.3)sprite(x+1,gy(x+1,y+1)+.6,y+1.8,1.6,[1,.75,.35],.35*night,0,1)}
    else if(s===S_WALL&&houseLvl[i]){const id=structTown[i];let n=0,st=0;for(let d=0;d<8;d++){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(struct[j]!==S_WALL||structTown[j]!==id||!houseLvl[j])continue;if(d>3){const a=idx(X,y),b=Y*W+x;if(struct[a]===S_WALL&&houseLvl[a]||struct[b]===S_WALL&&houseLvl[b])continue}n++;st+=d<4?(d<2?1:-1):9;
        if(d===0||d===2||d===4||d===6)put(lists,'stone',cx,(gy(cx,cy)+gy(X+.5,Y+.5))/2,cy,Math.atan2(DX[d],DY[d]),1,1,Math.hypot(DX[d],DY[d]),0,ONE,1)}
      if(n!==2||(x*7+y*5)%6===0)add('tower',cx,cy,0,n<2?1.15:1)}
    else if(s===S_WALL){add('post',cx,cy,0,1);const id=structTown[i];for(const d of[0,2,4,6]){const X=x+DX[d],Y=y+DY[d];if(!inb(X,Y))continue;const j=idx(X,Y);if(struct[j]===S_WALL&&structTown[j]===id&&!houseLvl[j])put(lists,'rail',cx,(gy(cx,cy)+gy(X+.5,Y+.5))/2,cy,Math.atan2(DX[d],DY[d]),1,1,Math.hypot(DX[d],DY[d]),0,ONE,1)}}
    else if(s===S_TEMPLE){add('temple',cx,cy,0,1.12*lod,1);sprite(cx,gy(cx,cy)+1.46*lod,cy,.8+.08*Math.sin(T*3),[1,.88,.5],.3+.45*night,0,1)}
    else if(s>=S_MILL)modern(i,s,x,y,lod,night,rdt,near);
    else if(s===S_WELL)add('well',cx,cy,hash(i)*3,lod);else if(s===S_DRY)add('dry',cx,cy,hash(i)*3,lod);
    if(p&&S.showPlans){const q=col(p===P_DIG?'#ffb547':p===P_BRIDGE?'#e0a060':p===P_PAVE?'#fff0c8':p===P_FARM?'#a6e36a':'#ffffff'),h=Math.max(gy(cx,cy),WL)+(ter[i]===MO?.12:.04);put(ghosts,'frame',cx,h,cy,0,1,1,1,0,q,p===P_PAVE?.5:.9);
      if(p===P_HOUSE)put(ghosts,'hut0',cx,h,cy,0,1,1,1,0,ONE,.42);if(p===P_WELL)put(ghosts,'ring',cx,h+.03,cy,0,.3,1,.3,0,q,.8);
      if(p===7||p===10)put(ghosts,p===7?'gran':'temple',cx,h,cy,0,1,1,1,0,ONE,.3);
      if(p===11||p===12||p===15)put(ghosts,p===11?'market':p===12?'hall':'palace',x+1,h,y+1,0,1,1,1,0,ONE,.32);
      if(p>15&&p<24){const b=p===17||p===18||p===20||p>21?1:.5;put(ghosts,SHAPE2[p-4],x+b,h,y+b,0,1,1,1,0,ONE,.32)}
      if(prog[i]>0)bubbles.push({bar:Math.min(1,prog[i]/(p===1?4.2:p===2?1.6:A.NEED[p]||4)),x:cx,h:h+.35,y:cy})}
  }
  for(const t of towns){const x=t.c%W+.5,y=((t.c/W)|0)+.5;
    if(!t.founded&&vis(x,y))put(ghosts,'flag',x,gy(x,y),y,0,lod*1.1,lod*1.1,lod*1.1,0,col(t.col),.6+.3*Math.sin(T*3));
    if(t.founded&&t.smog>.05&&vis(x,y)){const n=7+t.stage*3;for(let j=0;j<n;j++){const b=j*2.4+t.id,d=(.8+j*.55)*(1+t.stage*.2),X=x+Math.cos(b+T*.03)*d,Y=clamp(y+Math.sin(b+T*.03)*d,0,H-.01);sprite(X,gy(X,Y)+2.6+.6*Math.sin(j*1.7+T*.2),Y,7.5,[.47,.42,.35],.5*t.smog*(1-j/n*.4),0,0)}}
    if(t.founded&&t.blessed>0&&vis(x,y)){const r=3.2+Math.sin(T*2)*.2;put(ghosts,'ring',x,gy(x,y)+.1,y,T*.2,r,1,r,0,[1,.89,.48],.6);sprite(x,gy(x,y)+.6,y,3.6,[1,.86,.4],.16,0,1);if(!A.paused&&Math.random()<rdt*9){const a=Math.random()*6.28,q=Math.random()*r;A.particles.push({x:x+Math.cos(a)*q,y:y+Math.sin(a)*q,vx:0,vy:-.6,life:1.2,max:1.2,col:'#ffe27a',r:.07,g:0})}}}
  for(const g of A.graves)if(vis(g.x,g.y))add('grave',g.x,g.y,hash((g.x*50)|0)*.8-.4,1,0,ONE,-.3*(1-Math.min(1,g.t/6)));
  for(const b of A.bombs){const x=b.i%W+.5,y=((b.i/W)|0)+.5;add('bomb',x,y,0,1.2);sprite(x+.05,gy(x,y)+.42,y,.3+.12*Math.sin(T*40),[1,.7,.2],.9,0,1)}
  for(const t of towns)if(near&&t.founded&&A.ages.lit(t))lamps(t,night);
  railways(T,lod,night,rdt,near,far,vis);planes(T,lod,night,rdt,far,vis);
  // people
  // when many work on the same spot, draw them spread around it (where they really are doesn't change)
  crowd.fill(0);for(const p of A.people)if(p.act&&!p.inHouse)crowd[p.ti]++;
  for(const p of A.people){
    let tx=p.x+p.ox,ty=p.y+p.oy;const n=p.act&&!p.inHouse?crowd[p.ti]:0;
    if(n>3){const an=p.id*2.4,q=Math.min(1.5,.28*Math.sqrt(n))*Math.sqrt(.1+.85*hash(p.id+3)),x2=tx+Math.cos(an)*q,y2=ty+Math.sin(an)*q,j=(clamp(y2,0,H-1)|0)*W+(wx(x2)|0);if(j===p.ti||(ter[j]!==MO&&!isW(ter[j])&&!struct[j])){tx=x2;ty=y2}}
    const m=track(p,tx,ty,rdt);if(p.up<0||p.act==='sleep'&&p.inHouse)continue;if(far||!vis(m.x,m.y))continue;
    if(p.up>0||m.up>0){aloft(p,m,rdt);m.h+=m.up}
    const act=ACT[p.act]||0,job=p.task&&p.task.job;
    if(act&&act<5&&job&&job.tile>=0&&job.tile!==p.ti)turn(m,Math.atan2(wd(job.tile%W+.5-m.x),((job.tile/W)|0)+.5-m.y),rdt,8);
    else if(act===5||act===12||p.act==='drink'){const w=A.waterAdj4(p.ti);if(w>=0&&p.act!=='pick')turn(m,Math.atan2(wd(w%W+.5-m.x),((w/W)|0)+.5-m.y),rdt,8)}
    const s=(p.age<5?.68:1)*big,a=col(p.shirt),b=col(p.skin),c=col(p.hair);
    if(drives(p,m)){const k=big*1.08,cs=Math.cos(m.yaw),sn=Math.sin(m.yaw),x=m.x-cs*.17,y=m.y+sn*.17;put(lists,'car',x,m.h+.02,y,m.yaw,k,k,k,1,PAINT[(hash(p.id*7)*8)|0],1);if(night>.2)sprite(x+sn*.4*k,m.h+.12*k,y+cs*.4*k,.55*k,[1,.95,.75],.6*night,0,1);continue}
    putBody('person',[m.x,m.h,m.y,m.yaw,s,Math.sin(m.ph)*m.amp,act,p.id%50,a[0],a[1],a[2],p.carry&&act!==8?LOOK[p.carry.look]||0:0,b[0],b[1],b[2],0,c[0],c[1],c[2],0]);
    if(p.up>0){m.h-=m.up;continue}m.h-=m.up||0;
    if(p.trip&&(!p.trip.k||p.trip.amt))trader(p,m,big,col(A.flagCol(p.town||0)),rdt,T);else if(p.trip)marcher(p,m,big,col(A.flagCol(p.town||0)),rdt,T);
    if(p.hero){const w=.5+.5*Math.sin(T*3+p.id);sprite(m.x,m.h+.55*s,m.y,1.15*big,[1,.82,.35],.34+.1*w,0,1);put(ghosts,'ring',m.x,m.h+1.02*s,m.y,T*.8,.15*big,1,.15*big,0,[1,.88,.45],.95)}
    if(A.sel===p){put(ghosts,'ring',m.x,m.h+.05,m.y,T,.42*big,1,.42*big,0,[1,.82,.4],.95)}
    if(p.sick>0){const w=Math.sin(T*4+p.id);sprite(m.x+.1,m.h+.85*s,m.y,.07*big,[.56,.82,.31],.6+.3*w,1,0);sprite(m.x-.08,m.h+(.98+.05*w)*s,m.y+.04,.05*big,[.56,.82,.31],.6,1,0)}
    if(act===5&&near){const sn=Math.sin(m.yaw),cs=Math.cos(m.yaw),X=m.x+cs*.143*s+sn*.62*s,Z=m.y-sn*.143*s+cs*.62*s,x2=X+sn*.16,z2=Z+cs*.16,r=C.r,w=.006*Math.max(1,18/z);strip([X-r[0]*w,m.h+.62*s,Z-r[2]*w],[X+r[0]*w,m.h+.62*s,Z+r[2]*w],[x2-r[0]*w,WL,z2-r[2]*w],[x2+r[0]*w,WL,z2+r[2]*w],[1,1,1],.7)}
    if(z>=13){let ic=null;if(p.act==='thirsty'||p.thirst<28)ic='drop';else if(p.act==='hungry'||p.hunger<28)ic='food';else if(p.warmth<30)ic='cold';if(act===8&&!ic)ic='z';if(ic)bubbles.push({ic,x:m.x,h:m.h+(act===8?.4:.9)*s,y:m.y,id:p.id})}
  }
  for(const e of A.animals){const m=track(e,e.x,e.y,rdt);if(far||!vis(m.x,m.y))continue;aloft(e,m,rdt);const v=.88+hash(e.id*7)*.24;putBody(e.kind==='deer'?'deer':'wolf',[m.x,m.h+m.up,m.y,m.yaw,(e.kind==='deer'?1:1.02)*Math.min(2.2,big),Math.sin(m.ph*1.15)*m.amp,0,e.id%50,v,v,v,0,1,1,1,0,1,1,1,0])}
  if(seen.size>(A.people.length+A.animals.length)*1.4+20)for(const[k,m]of seen)if(m.seen!==seenT)seen.delete(k);
  // sparks, dust and glitter: the simulation gives a map spot and a push, the third dimension is added here
  const ps=A.particles;for(let k=ps.length-1;k>=0;k--){const p=ps[k];p.life-=rdt;if(p.life<=0){ps.splice(k,1);continue}
    if(p.h===undefined){p.h=walkY(p.x,p.y)+.3;p.vh=-p.vy+(p.g?2:0);p.vz=p.g?rnd(-5,5)*.7:rnd(-.5,.5);p.vx*=p.g?.7:1}
    p.x+=p.vx*rdt;p.y+=p.vz*rdt;p.h+=p.vh*rdt;if(p.g){p.vh-=9*rdt;const g=walkY(p.x,p.y)+.05;if(p.h<g){p.h=g;p.vh*=-.35;p.vx*=.6;p.vz*=.6}}
    const a=Math.min(1,p.life/p.max*1.5);sprite(p.x,p.h,p.y,p.r*(p.grow?p.grow+(1-p.life/p.max)*2.4:1.25)*Math.max(1,12/z),col(p.col),a*(p.al||1),p.soft?0:1,p.glow||(p.col==='#ffe27a'?.8:0))}
  // god rain clouds
  for(const c of A.clouds){const a=clamp(Math.min(c.t/1.5,(10-c.t+.3)/1.5),0,1),h=5.2;for(let k=0;k<9;k++){const q=hash(k+7),an=k*2.39,rr=c.r*.62*Math.sqrt(k/9);const s=c.r*(.34+q*.16)*(.5+.5*a);put(ghosts,'puff',c.x+Math.cos(an)*rr,h+q*.7+Math.sin(T*.8+k)*.08,c.y+Math.sin(an)*rr,an,s,s*.55,s,0,[.80,.84,.92],.93*a)}}
  skyThings(rdt,T,night,lod);
  borderland(T,night,lod,vis);shipping(T,lod,vis);
  // jumping fish leave rings
  if(near){for(let y=0;y<H;y++)for(let e=rowR[y],n=e<0?0:Math.min(W,2*e|0),v=wx(Math.ceil(cam.x-e)),k=0;k<n;k++){const x=v+k<W?v+k:v+k-W,i=y*W+x;if(ter[i]!==WA)continue;const q=hash(i);if(q<=.93||A.fish[i]<2)continue;const ph=(T*.7+q*90)%5;if(ph<1.2){const s=.08+ph*.3;put(ghosts,'ring',x+.5,WL+.035,y+.5,0,s,1,s,0,[.92,.97,1],.6*(1.2-ph)/1.2)}}}
  // paths to water
  if(S.showRoutes&&z>=5)routes(T,rdt);
  // lightning
  const st=A.strikes;for(let k=st.length-1;k>=0;k--){const s=st[k];s.t-=rdt;if(s.t<=0){st.splice(k,1);continue}
    let h=13,x=s.x+rnd(-2,2),y=s.y+rnd(-1,1);const g=gy(s.x,s.y),w=.07*Math.max(1,14/z),r=C.r,al=s.t/.35;
    while(h>g){const h2=Math.max(g,h-rnd(.7,1.6)),q=(h2-g)/13,x2=mix(s.x,x+rnd(-.7,.7),Math.min(1,q*3)),y2=mix(s.y,y+rnd(-.7,.7),Math.min(1,q*3));for(const[W2,a2,c2]of[[w*3.4,.25,[.6,.7,1]],[w,1,[1,1,.88]]])strip([x-r[0]*W2,h,y-r[2]*W2],[x+r[0]*W2,h,y+r[2]*W2],[x2-r[0]*W2,h2,y2-r[2]*W2],[x2+r[0]*W2,h2,y2+r[2]*W2],c2,al*a2);x=x2;y=y2;h=h2}
    sprite(s.x,g+.4,s.y,4.5,[.8,.86,1],.7*al,0,1)}
  if(A.brushAt){const b=A.brushAt,r=Math.max(.5,b[2]);put(ghosts,'ring',b[0],Math.max(gyFrom(vh,b[0],clamp(b[1],0,H)),WL)+.12,b[1],0,r,1,r,0,[1,.95,.7],.9)}
  return fires;
}
// ---------- the big powers (powers.js moves them, this draws them) ----------
const glows=[],eyes=new Map(); // eyes: the land height each flyer rides over, eased so it doesn't bob on every hill
function rideH(o,x,y,rdt){let g=eyes.get(o.id);const to=Math.max(WL,gy(x,clamp(y,0,H-.01)));if(g===undefined)g=to;g+=(to-g)*(1-Math.exp(-rdt*2.2));eyes.set(o.id,g);return g}
function beamDown(x,h,y,r0,r1,q,al,T){ // a glowing cone of light with rings climbing up it
  const g=Math.max(WL,gy(x,y))+.04,n=16;for(let k=0;k<n;k++){const a=k/n*6.2832,b=(k+1)/n*6.2832;strip([x+Math.cos(a)*r1,g,y+Math.sin(a)*r1],[x+Math.cos(b)*r1,g,y+Math.sin(b)*r1],[x+Math.cos(a)*r0,h,y+Math.sin(a)*r0],[x+Math.cos(b)*r0,h,y+Math.sin(b)*r0],q,al*(k%2?.8:1.1))}
  for(let k=0;k<4;k++){const e=(T*.8+k/4)%1,r=mix(r1,r0,e);put(ghosts,'ring',x,mix(g,h,e),y,T,r,1,r,0,[.75,1,.88],al*2.2*(1-e*.5))}
  put(ghosts,'ring',x,g+.03,y,T,r1,1,r1,0,[.8,1,.9],.7);sprite(x,g+.3,y,r1*2.6,q,.35,0,1)}
const LEV=(x,y)=>Math.max(WL,gy(x,clamp(y,0,H-.01)));
function plagueMist(rdt,T,dk){ // green air that drifts over the place for as long as it lasts
  for(const z of A.doom.zones){if(!nearBy(z.x,z.y,z.r+6))continue;const q=A.doom.fade(z),n=44;
    for(let k=0;k<n;k++){const a=k*2.4+T*.05*(k%2?1:-1),d=z.r*Math.sqrt((k+.5)/n),x=z.x+Math.cos(a)*d+Math.sin(T*.23+k)*.6,y=z.y+Math.sin(a)*d+Math.cos(T*.19+k*1.7)*.6,b=.75+.25*Math.sin(T*.5+k*2);
      put(ghosts,'puff',x,LEV(x,y)+.42+.22*Math.sin(T*.4+k),y,k+T*.08,1.8*b+.6,.42,1.6*b+.6,0,[.5*dk,.66*dk,.16*dk],.4*q);if(k%2)sprite(x,LEV(x,y)+.5,y,3.2,[.45*dk,.64*dk,.1*dk],.34*q,0,0)}
    if(!A.paused&&Math.random()<rdt*16*q){const a=Math.random()*6.283,d=z.r*Math.sqrt(Math.random()),x=z.x+Math.cos(a)*d,y=z.y+Math.sin(a)*d;A.particles.push({x,y,h:LEV(x,y)+.2,vh:.5,vx:0,vy:0,vz:0,life:2.4,max:2.4,col:'#a9d64a',r:.09,g:0,al:.8})}}}
function mushroom(b,T){ // falling, then the flash, the ring that runs over the land, and the cloud
  const g=LEV(b.x,b.y),e=b.t-2.6;if(e<0){const h=g+b.h;put(lists,'nuke',b.x,h,b.y,T*3,1.5,1.5,1.5,0,ONE,1);sprite(b.x,h+1.6,b.y,1.6,[1,.7,.3],.7,0,1);const q=1+e/2.6;put(ghosts,'ring',b.x,g+.12,b.y,T,4.5-q*3,1,4.5-q*3,0,[1,.35,.25],.35+.5*q);return}
  const up=1-Math.exp(-e*.42),end=clamp((b.T-b.t)/3.5,0,1),hot=clamp(1-e/7,0,1),top=g+5+up*21,cap=3+up*9.5,C=(k)=>{const v=hash(k*13)*.16;return[.36+.64*hot+v*.5,.31+.32*hot+v*.4,.29+.02*hot+v*.3]};
  if(e<1.6){sprite(b.x,g+2,b.y,34*(1-e/2),[1,.96,.82],1-e/1.6,0,1)}sprite(b.x,g+3+up*8,b.y,18,[1,.6,.25],.7*hot,0,1);sprite(b.x,top,b.y,cap*2.6,[1,.45,.15],.55*hot*end,0,1);
  for(let k=0;k<14;k++){const q=k/13,r=(1.5+(1-q)*(1-q)*2.2+q*q*1.2)*(.6+up*.6);put(ghosts,'puff',b.x+Math.sin(k*2+T*.7)*.4,g+(top-g)*q,b.y+Math.cos(k*3+T*.6)*.4,k+T*.9,r,1.5+up,r,0,C(k),.92*end)}
  for(let k=0;k<30;k++){const l=k<14?0:k<24?1:2,n=[14,10,6][l],a=(k%n)/n*6.283+T*(.12+l*.05)+l,r=cap*[.78,.55,.24][l],s=cap*[.42,.46,.5][l]*(.9+.2*hash(k));put(ghosts,'puff',b.x+Math.cos(a)*r,top+[0,.24,.4][l]*cap+Math.sin(T*.8+k)*.3,b.y+Math.sin(a)*r,k-T*.4,s,s*.72,s,0,C(k+20),.9*end)}
  const w=Math.min(13,3+b.r*.4);for(let k=0;k<18;k++){const a=k/18*6.283+T*.05,x=b.x+Math.cos(a)*w,y=b.y+Math.sin(a)*w;put(ghosts,'puff',x,LEV(x,y)+.8,y,k,2.8,1.4+.5*hash(k),2.8,0,C(k+60),.7*end*clamp(1.4-e/9,0,1))}
  if(b.r<b.most){const n=96;for(let k=0;k<n;k++){const a=k/n*6.2832,c=(k+1)/n*6.2832,X=b.x+Math.cos(a)*b.r,Y=b.y+Math.sin(a)*b.r;if(Y<-30||Y>H+30||!nearBy(X,Y,20))continue;const P=(t,r,h)=>{const x=b.x+Math.cos(t)*r,y=b.y+Math.sin(t)*r;return[x,LEV(x,y)+h,y]},i=Math.max(0,b.r-5);
      strip(P(a,b.r,2.6),P(c,b.r,2.6),P(a,b.r,.1),P(c,b.r,.1),[1,.82,.5],.85);strip(P(a,b.r,2.4),P(c,b.r,2.4),P(a,i,.3),P(c,i,.3),[1,.42,.12],.5);if(k%2)sprite(X,LEV(X,Y)+1,Y,5,[1,.55,.2],.5,0,1);if(k%3===0)put(ghosts,'puff',P(a,i,1)[0],LEV(X,Y)+1.2,P(a,i,1)[2],k,2.6,1.6,2.6,0,[.42,.36,.32],.6)}}
  for(let k=0;k<150;k++){const top=k&1,l=hash(k*7)*W,q=hash(k*11+3),D=Math.acos(Math.tanh(HH/RAD))*(1-q*q*.8),u=Math.atanh(Math.cos(D)),y=HH+(top?1:-1)*u*RAD,sc=Math.cosh(u)*SEDGE,near=Math.abs((top?H:0)-b.y),d=mix(Math.hypot(wd(l-b.x),near),near+107,1-1/sc),a=(b.w-d-4)/(150+90*hash(k+5)); // steam off the ice at the poles
    if(a<=0||a>=1||!nearBy(l,y,24))continue;const s=(3.5+13*Math.sqrt(a))*sc,v=.80+.16*hash(k+9);sprite(l,(1+13*a)*sc,y,s*1.5,[v,v*(.95+.05*a),v*(.90+.10*a)],.7*(1-a)*Math.min(1,a*9),0,0)}
  glows.push([b.x,g+4,b.y,8*hot]);}
function skyThings(rdt,T,night,lod){
  glows.length=0;for(const g of burns)glows.push(g);const dk=1-night*.68;plagueMist(rdt,T,dk);if(A.doom.boom)mushroom(A.doom.boom,T);if(!A.sky.length&&!A.shots.length){if(eyes.size)eyes.clear();return}
  for(const o of A.sky){
    if(o.k==='ufo'||o.k==='mother'){if(o.wait>0)continue;const big=o.k==='mother',s=(big?1:lod*.95),g=rideH(o,o.x,o.y,rdt),h=g+o.h+Math.sin(T*2+o.id)*.07,yaw=T*(big?.35:o.st==='fall'?9:1.6);
      put(lists,big?'mother':'saucer',o.x,h,o.y,yaw,s,s,s,0,o.hitT>0?[1.6,1,.8]:ONE,1);sprite(o.x,h-(big?.9:.2),o.y,big?5.5:1.9*s,[.5,1,.75],.3+.25*night,0,1);
      if(o.st==='beam')beamDown(o.bx??o.x,h-.2*s,o.by0??o.y,.24*s,.85,[.6,1,.78],.2,T);if(big&&o.st==='give')beamDown(o.x,h-.85,o.y,.9,2.5,[.6,1,.78],.15,T);if(!big&&o.st==='zap'&&o.z<.8)sprite(o.x,h-.25,o.y,1.2*(1-o.z)+.4,[.7,1,.5],.8,0,1)}
    else if(o.k==='dragon'){const s=1.15*lod,g=rideH(o,o.x,o.y,rdt),sn=Math.sin(o.yaw),cs=Math.cos(o.yaw),f=Math.sin(T*(o.st==='dive'?4:7.5)),h=g+o.h-f*.12*s;
      const P=(a,b,c)=>[o.x+(a*cs+c*sn)*s,h+b*s,o.y+(c*cs-a*sn)*s];put(lists,'dragon',o.x,h,o.y,o.yaw,s,s,s,0,o.hitT>0?[1.7,1.2,1]:ONE,1);
      let tx=0;for(let k=0;k<7;k++){const z=-.8-k*.3,w=Math.sin(T*3-k*.7)*(.05+k*.045);tx=w;const p=P(w,-.02-k*.015+Math.sin(T*2.2-k*.6)*.04*k*.4,z),q=(1-k*.115)*s;put(lists,k<6?'dtail':'dtip',p[0],p[1],p[2],o.yaw,q,q,q,0,ONE,1)}
      const bk=clamp(o.bank||0,-.6,.6);for(const d of[-1,1]){const up=f*.85+bk*d*.6,mid=f*.45+.22+bk*d*.35,sh=P(.2*d,.2,.42),el=P(1.05*d,.25+mid,.62),tip=P(2.35*d,.15+up,.05),t2=P(1.75*d,.05+up*.75,-.5),t3=P(1.05*d,.02+mid*.8,-.62),rt=P(.18*d,.08,-.42),c1=[.70*dk,.23*dk,.22*dk],c2=[.60*dk,.17*dk,.20*dk],c3=[.78*dk,.33*dk,.24*dk];
        strip(sh,el,rt,t3,c1,1);strip(el,tip,t3,t2,c2,1);const bone=(a,b)=>strip([a[0],a[1]+.05*s,a[2]],[b[0],b[1]+.05*s,b[2]],[a[0],a[1]-.03*s,a[2]],[b[0],b[1]-.02*s,b[2]],c3,1);bone(sh,el);bone(el,tip);bone(el,t2);bone(el,t3)}
      if(o.brT>0){const m=P(0,.32,1.7);sprite(m[0],m[1],m[2],1.5*s,[1,.55,.2],.8,0,1);glows.push([m[0]+sn*1.5,Math.max(.6,m[1]-1),m[2]+cs*1.5,2.2])}}
    else if(o.k==='twister'){const g=rideH(o,o.x,o.y,rdt),pw=o.pw||0,wet=isW(A.ter[clamp(o.y|0,0,H-1)*W+(wx(o.x)|0)]),c=wet?[.74*dk,.84*dk,.92*dk]:[.62*dk,.57*dk,.50*dk];
      for(let k=0;k<17;k++){const q=k/16,r=(.22+q*.55+q*q*1.55)*pw,x=o.x+Math.sin(T*2.6-q*3.4)*.55*q,y=o.y+Math.cos(T*2.1-q*3)*.45*q,h=g+q*6.4*Math.max(.3,pw);put(ghosts,'puff',x,h,y,-T*8+k,r,.26+q*.12,r*.9,0,[c[0]+q*.12,c[1]+q*.12,c[2]+q*.13],.52*pw);
        if(k%2===0){const a=-T*9+k*1.9,X=x+Math.cos(a)*r,Y=y+Math.sin(a)*r;sprite(X,h,Y,.16+q*.2,wet?[.9,.96,1]:[.45,.36,.26],.75*pw,0,0)}}
      put(ghosts,'ring',o.x,g+.06,o.y,-T*4,1.5*pw,1,1.5*pw,0,[.75*dk,.68*dk,.55*dk],.5*pw);for(let k=0;k<6;k++){const a=-T*5+k*1.047;sprite(o.x+Math.cos(a)*1.3,g+.2,o.y+Math.sin(a)*1.3,.9*pw,[.70*dk,.63*dk,.52*dk],.4,0,0)}}
    else if(o.k==='volcano'){const g=gy(o.x,o.y),pw=o.pw||0;if(o.t>3){const e=clamp((o.t-3)/2,0,1);put(lists,'crater',o.x,g+.05*e,o.y,0,e,e,e,0,ONE,1)}if(pw>0){sprite(o.x,g+.5,o.y,3.4,[1,.5,.15],.6*pw*(1+.1*Math.sin(T*11)),0,1);glows.push([o.x,g+1.6,o.y,3*pw])}
      for(let k=0;k<o.flow.length;k++){const f=o.flow[k],al=clamp(f[2]*2,0,1)*clamp((o.T-o.t)/3,0,1),q=clamp(1-f[2]/18,.25,1),h=walkY(f[0],f[1])+.03,fr=.66+(k%3)*.09;put(ghosts,'puff',f[0],h,f[1],k,fr,.05,fr,0,[.9*q+.1,.36*q+.05*Math.sin(T*3+k),.08],al*.95);sprite(f[0],h+.15,f[1],1.3,[1,.45,.1],.35*al*q,0,1);if(k%4===0&&glows.length<4)glows.push([f[0],h+.6,f[1],1.1*q*al])}}
    else if(o.k==='meteor'){const x=o.px??o.x,y=o.py??o.y,g=Math.max(WL,gy(x,clamp(y,0,H-.01))),h=g+o.h+.3;put(lists,'meteor',x,h,y,T*5,lod,lod,lod,0,ONE,1);sprite(x,h,y,4.5,[1,.6,.25],.75,0,1);sprite(x,h,y,2,[1,.95,.7],.8,0,1);const q=clamp(o.t/o.T,0,1);put(ghosts,'ring',o.x,Math.max(WL,gy(o.x,o.y))+.08,o.y,T,3.4-q*2.2,1,3.4-q*2.2,0,[1,.6,.25],.3+.5*q);glows.push([o.x,1.5,o.y,2.5*q])}
    else if(o.k==='gold'){const q=clamp(Math.min(o.t,o.T-o.t),0,1),h=Math.max(WL,gy(o.x,clamp(o.y,0,H-.01)));sprite(o.x,h+1,o.y,12,[1,.8,.3],.32*q,0,1);put(ghosts,'ring',o.x,h+.15,o.y,T,5.5,1,5.5,0,[1,.85,.35],.5*q);if(glows.length<4)glows.push([o.x,3,o.y,2.6*q])}
    else if(o.k==='hero'){const q=clamp(Math.min(o.t*3,o.T-o.t),0,1);beamDown(o.x,Math.max(WL,gy(o.x,clamp(o.y,0,H-.01)))+11,clamp(o.y,0,H-.01),1.1,.8,[1,.9,.5],.2*q,T);if(glows.length<4)glows.push([o.x,2,o.y,2*q])}
    else if(o.k==='fete'){const q=clamp(Math.min(o.t,o.T-o.t),0,1),C3=[[1,.55,.3],[1,.85,.35],[1,.45,.6],[.5,.85,1]];for(let k=0;k<14;k++){const a=k/14*6.2832,x=clamp(o.x+Math.cos(a)*3.8,0,W-.01),y=clamp(o.y+Math.sin(a)*3.8,0,H-.01),h=Math.max(WL,gy(x,y))+1.25+Math.sin(T*1.7+k*1.3)*.1;sprite(x,h,y,.26,C3[k%4],q,1,.8);sprite(x,h,y,1,C3[k%4],.35*q,0,1)}if(glows.length<4)glows.push([o.x,3,o.y,2.4*q])}
    else if(o.k==='sage'){const x=o.x,y=clamp(o.y,0,H-.01),h=Math.max(WL,walkY(x,y))+(o.up||0),yaw=o.yaw||0,s=1.25*lod,q=o.up?clamp(1-o.up/4,0,1):1,cs=Math.cos(yaw),sn=Math.sin(yaw);
      if(q>.15)putBody('person',[x,h,y,yaw,s*(.4+.6*q),Math.sin(T*7)*(o.t<5.5?.5:.25),0,7,.93,.95,1,0,.88,.67,.5,0,.95,.95,.97,0]);const X=x+cs*.24*s,Y=y-sn*.24*s;strip([X-.03*C.r[0]*s,h,Y-.03*C.r[2]*s],[X+.03*C.r[0]*s,h,Y+.03*C.r[2]*s],[X-.03*C.r[0]*s,h+1*s,Y-.03*C.r[2]*s],[X+.03*C.r[0]*s,h+1*s,Y+.03*C.r[2]*s],[.55,.4,.25],q);sprite(X,h+1.05*s,Y,.5*s,[.7,.88,1],q,0,1);sprite(X,h+1.05*s,Y,.14*s,[1,1,1],q,1,1);sprite(x,h+.5,y,2.4*s,[.7,.85,1],.4*q,0,1);put(ghosts,'ring',x,Math.max(WL,walkY(x,y))+.06,y,T,.9+.1*Math.sin(T*2),1,.9+.1*Math.sin(T*2),0,[.75,.88,1],.5*q)}
    else if(o.k==='bloom'){const q=1-o.t/o.T,h=Math.max(WL,gy(o.x,clamp(o.y,0,H-.01)));for(let k=0;k<44;k++){const a=k/44*6.2832,b=(k+1)/44*6.2832,p=(t,r)=>{const x=o.x+Math.cos(t)*r,y=o.y+Math.sin(t)*r;return[x,Math.max(WL,gy(x,clamp(y,0,H-.01)))+.22,y]},r=Math.max(.1,o.r);strip(p(a,r),p(b,r),p(a,Math.max(0,r-1.6)),p(b,Math.max(0,r-1.6)),[.85,1,.6],.75*q)}sprite(o.x,h+.5,o.y,4,[1,.95,.6],.5*q,0,1)}
  }
  for(const s of A.shots){if(s.k==='ray'){const g=Math.max(WL,gy(s.x,s.y)),h=Math.max(WL,gy(s.x0,clamp(s.y0,0,H-.01)))+s.h0,r=C.r,al=1-s.t/s.T;for(const[w,a,q]of s.big?[[1.5,.35,[.5,1,.5]],[.7,1,[.92,1,.85]]]:[[.22,.35,[.5,1,.5]],[.07,1,[.92,1,.85]]])strip([s.x0-r[0]*w,h,s.y0-r[2]*w],[s.x0+r[0]*w,h,s.y0+r[2]*w],[s.x-r[0]*w,g,s.y-r[2]*w],[s.x+r[0]*w,g,s.y+r[2]*w],q,al*a);sprite(s.x,g+.3,s.y,(s.big?9:3)*al+1,[.7,1,.5],.8*al,0,1);continue}
    if(s.px===undefined)continue;const x=s.px,y=clamp(s.py,0,H-.01),g=Math.max(WL,gy(x,y)),h=(s.k==='lava'?Math.max(g,gy(s.x0,clamp(s.y0,0,H-.01))*(1-s.t/s.T)):g)+s.ph;put(lists,s.k==='lava'?'lavaball':s.k,s.px,h,s.py,s.yaw||0,lod,lod,lod,0,ONE,1);if(s.k!=='spear')sprite(s.px,h,s.py,1.1*lod,[1,.6,.2],.6,0,1)}
}
// the mule walks a little behind the trader and the cart behind the mule, each pulled along by the one in front
const CARGO={food:'sack',wood:'log',stone:'rock',water:'jug'};
function pull(m,k,x,y,d){let q=m[k];if(!q||hyp(q.x-x,q.y-y)>d+3)q=m[k]={x:x-Math.sin(m.yaw)*d,y:y-Math.cos(m.yaw)*d,yaw:m.yaw};const dx=wd(x-q.x),dy=y-q.y,l=Math.hypot(dx,dy)||1;if(l>d){q.x=x-dx/l*d;q.y=y-dy/l*d;q.yaw=Math.atan2(dx,dy)}return q}
function cargo(g,x,h,y,yaw,s,dz){const n=CARGO[g];if(!n)return;const sn=Math.sin(yaw),cs=Math.cos(yaw),at=(a,b,c,r,k)=>put(lists,n,x+(a*cs+b*sn)*s,h+c*s,y+(b*cs-a*sn)*s,yaw+r,k*s,k*s,k*s,0,ONE,1);
  if(g==='food'){at(0,dz+.14,0,.2,1);at(0,dz-.16,0,2,.95)}else if(g==='wood'){for(let k=0;k<5;k++)at(k<3?(k-1)*.12:(k-3.5)*.12,dz,k<3?0:.1,1.571,1.3)}
  else if(g==='stone'){at(-.08,dz+.15,0,0,.75);at(.09,dz-.02,0,1,.7);at(-.05,dz-.18,0,2,.7)}else{at(-.1,dz+.17,0,0,1);at(.1,dz+.08,0,1,1);at(-.09,dz-.09,0,2,1);at(.08,dz-.19,0,3,1)}}
function marcher(p,m,big,q,rdt,T){ // on the way to the border: every third one carries the flag
  const s=big*1.05,g=p.trip,r=A.borders.byKey(g.tie),at=g.k==='war'?A.war.face(g):r&&r.g?r.g.s:-1;m.mule=m.cart=null;if(g.k==='ship')return;
  if(g.st==='stay'&&at>=0)turn(m,Math.atan2(wd(at%W+.5-m.x),((at/W)|0)+.5-m.y),rdt,8);
  if(A.ter[clamp(m.y|0,0,H-1)*W+(wx(m.x)|0)]===WA)put(lists,'tboat',m.x,WL+.02+Math.sin(T*1.8+p.id)*.025,m.y,m.yaw,s*1.1,s*1.1,s*1.1,0,q,1);
  if(p.town&&p.town.tech.includes('armor'))put(lists,'helm',m.x,m.h+HAT*s,m.y,m.yaw,s,s,s,0,ONE,1);
  if(g.n%3===0){const cs=Math.cos(m.yaw),sn=Math.sin(m.yaw);put(lists,'flag',m.x-cs*.17*s,m.h+.06,m.y+sn*.17*s,m.yaw+1.57,s*1.05,s*1.05,s*1.05,0,q,1)}
}
function borderland(T,night,lod,vis){ // flags along a shared border, and a fire where two countries meet
  if(!S.lands||S.lands.length<2||S.showLands===false)return;
  if(cam.z>=7)for(const p of A.borders.posts()){const x=p.i%W+.5,y=((p.i/W)|0)+.5;if(!vis(x,y))continue;const L=S.lands.find(q=>q.id===p.l);if(!L)continue;add('flag',x,y,hash(p.i)*.6,1.15*lod,0,col(L.col))}
  for(const r of A.borders.spots()){const x=r.spot%W+.5,y=((r.spot/W)|0)+.5;if(!(r.g||r.st==='feud')||!vis(x,y))continue;add('camp',x,y,0,lod*.8);add('flame',x,y,0,.36*lod,r.spot,ONE,.05);sprite(x,gy(x,y)+.3,y,(.9+.06*Math.sin(T*9))*lod,[1,.55,.2],.2+.6*night,0,1);if(cam.z>=9&&!A.paused&&Math.random()<.04)smoke(x,y,.6,.3)}
}
function shipping(T,lod,vis){ // ships that carry settlers across the sea, with everyone aboard on deck
  for(const s of A.ships){if(s.land||!vis(s.x,s.y))continue;const k=1.15*Math.max(1,lod*.9),h=WL+.02+Math.sin(T*1.3+s.id)*.04,cs=Math.cos(s.yaw),sn=Math.sin(s.yaw);
    const stm=s.tech&&s.tech.includes('steamships');if(stm&&!A.paused&&Math.random()<.12)smoke(s.x-sn*.3*k,s.y-cs*.3*k,1.5*k,.7);
    put(lists,stm?'steamer':'ship',s.x,h,s.y,s.yaw+Math.sin(T*.9)*.02,k,k,k,0,col(s.col||'#e8483f'),1);
    for(let n=0;n<Math.min(10,s.ppl.length);n++){const p=s.ppl[n],dx=(n%2?.2:-.2)*k,dz=(-1.15+(n>>1)*.5)*k,a=col(p.shirt),b=col(p.skin),c=col(p.hair);putBody('person',[s.x+dx*cs+dz*sn,h+(n<2?.62:.42)*k,s.y+dz*cs-dx*sn,s.yaw+Math.sin(T*.5+n)*.5,(p.age<5?.6:.85)*k,0,0,n,a[0],a[1],a[2],0,b[0],b[1],b[2],0,c[0],c[1],c[2],0])}
    if(s.st!=='load')for(let n=0;n<6;n++){const q=(T*.7+n/6)%1,b=1.2+q*2.6,w=(.25+q*.7)*(n%2?1:-1);sprite(s.x-sn*b*k+w*cs*k,WL+.05,s.y-cs*b*k-w*sn*k,(.35+q*.5)*k,[.92,.97,1],.38*(1-q),0,0)}}
}
function trader(p,m,big,q,rdt,T){
  const s=big*1.05,g=p.trip.amt?p.trip.good:'';
  if(A.ter[clamp(m.y|0,0,H-1)*W+(wx(m.x)|0)]===WA){const h=WL+.02+Math.sin(T*1.8+p.id)*.025;put(lists,'tboat',m.x,h,m.y,m.yaw,s*1.1,s*1.1,s*1.1,0,q,1);cargo(g,m.x,h+.1*s,m.y,m.yaw,s*.9,-.3);m.mule=m.cart=null;return}
  if(p.town&&p.town.cars){m.mule=null;const b=pull(m,'cart',m.x,m.y,.3*s),h=walkY(b.x,b.y),k=s*1.1;put(lists,'truck',b.x,h+.02,b.y,b.yaw,k,k,k,1,q,1);cargo(g,b.x-Math.sin(b.yaw)*.14*k,h+.18*k,b.y-Math.cos(b.yaw)*.14*k,b.yaw,k*.75,0);return}
  const a=pull(m,'mule',m.x,m.y,.62*s),b=pull(m,'cart',a.x,a.y,.78*s);
  putBody('mule',[a.x,walkY(a.x,a.y),a.y,a.yaw,s,Math.sin(m.ph*1.1)*m.amp,0,p.id%50,1,1,1,0,1,1,1,0,1,1,1,0]);
  const h=walkY(b.x,b.y);put(lists,'cart',b.x,h,b.y,b.yaw,s,s,s,0,q,1);cargo(g,b.x,h+.25*s,b.y,b.yaw,s,0);
}
function smoke(x,y,h,al=.4){A.particles.push({x,y,h:gy(x,y)+h,vh:.7,vz:rnd(-.1,.15),vx:rnd(.05,.3),vy:0,life:1.8,max:1.8,col:'#b9b6b2',r:.12,g:0,soft:1,grow:1.2,al})}
function centre(t,x,y,l,night){
  const T=A.time();add('camp',x,y,0,l);if(t.fire){add('flame',x,y,0,.42*l,t.c,ONE,.05);sprite(x,gy(x,y)+.3,y,(.95+.06*Math.sin(T*9))*l,[1,.55,.2],.2+.6*night,0,1);if(cam.z>=9&&!A.paused&&Math.random()<.05)smoke(x,y,.7,.3)}
  add('flag',x+.42,y-.36,.3,l,0,col(A.flagCol(t)));
  if(t.food>0){add('crate',x-.62,y+.3,.3);if(t.food>60)add('crate',x-.66,y+.62,-.2,.9);if(t.food>200)add('crate',x-.64,y+.46,.1,.85,0,ONE,.2)}
  const lg=Math.min(6,Math.ceil(t.wood/15));for(let k=0;k<lg;k++)add('log',x+.72,y+.3+(k<3?k*.11:k<5?(k-3)*.11+.055:.11),0,1,0,ONE,k<3?0:k<5?.1:.2);
  if(t.water>0){add('jug',x-.62,y-.32,0,1);if(t.water>12)add('jug',x-.42,y-.5,1,.9)}
  if(t.stone>0){add('rock',x+.74,y-.12,1,.6);if(t.stone>4)add('rock',x+.6,y-.02,2,.5)}
}
let routeT=0;const routeCache=new Map();
function routes(T,rdt){
  routeT-=rdt;if(routeT<=0){routeT=.4;routeCache.clear();for(const t of A.towns){const F=A.wf(t);if(!t.founded||F[t.c]===Infinity)continue;const p=[t.c];let i=t.c,g=0;while(g++<500){const j=A.downhill(F,i);if(j<0)break;i=j;p.push(i)}routeCache.set(t.id,p)}}
  const w=.075*Math.max(1,11/cam.z);
  for(const t of A.towns){const p=routeCache.get(t.id);if(!p||p.length<2)continue;const pts=[];let d=0;
    for(let k=0;k<p.length;k++){let x=p[k]%W+.5,y=((p[k]/W)|0)+.5;if(k){x=pts[pts.length-1][0]+wd(x-pts[pts.length-1][0]);const a=pts[pts.length-1],mx=(a[0]+x)/2,my=(a[1]+y)/2,q=Math.hypot(x-a[0],y-a[1])/2;d+=q;pts.push([mx,my,d]);d+=q}pts.push([x,y,d])}
    const q=col(t.col),c2=[mix(q[0],1,.45),mix(q[1],1,.45),mix(q[2],1,.45)];let L=null;
    for(let k=0;k<pts.length;k++){const a=pts[Math.max(0,k-1)],b=pts[Math.min(pts.length-1,k+1)],l=Math.hypot(b[0]-a[0],b[1]-a[1])||1,nx=-(b[1]-a[1])/l*w,ny=(b[0]-a[0])/l*w,P0=pts[k],h=walkY(P0[0],P0[1])+.07,u=[P0[0]+nx,h,P0[1]+ny],v=[P0[0]-nx,h,P0[1]-ny];if(L)strip(L[0],L[1],u,v,c2,.92,L[2],P0[2]);L=[u,v,P0[2]]}
    const e=pts[pts.length-1];bubbles.push({ic:'end',x:e[0],h:walkY(e[0],e[1])+.35,y:e[1]})}
}
// how far from the middle of the view things can still be seen, never past the horizon
const viewRadius=()=>{const e=Math.hypot(C.px,C.py+B.r,C.pz)/B.r,hz=(Math.acos(Math.min(1,1/e))+.16)*B.r;return C.q>.02?hz:Math.min(340,hz,Math.hypot(CWp/2,CHp/2/Math.max(.35,Math.sin(C.p||cam.pitch))*1.35)/cam.z)};
const rowR=new Float32Array(H+1); // for each row, how many tiles to either side are in sight; below 0 for none
function sight(R){const cg=Math.cos(Math.min(Math.PI,R/B.r));for(let y=0;y<=H;y++){const u=(clamp(y+.5,0,H)-HH)/RAD,s=1/Math.cosh(u),t=Math.tanh(u),c=(cg-t*B.t)/(s*B.s);rowR[y]=c>1?-1:c<-1?W/2:Math.min(W/2,Math.acos(c)*RAD+1.5)}}
const near2=(x,y)=>Math.abs(wd(x-cam.x))<=rowR[clamp(y|0,0,H)];
const nearBy=(x,y,m)=>Math.abs(wd(x-cam.x))<=rowR[clamp((y>cam.y?Math.max(cam.y,y-m):Math.min(cam.y,y+m))|0,0,H)]+m; // the same for something m tiles wide

// ---------- drawing ----------
const Q={level:0,ratio:2,shadow:2048,skip:1};// quality steps down by itself when frames are slow
const LEVELS=[{ratio:2,shadow:2048,skip:1},{ratio:1.5,shadow:1024,skip:1},{ratio:1.25,shadow:1024,skip:2},{ratio:1,shadow:0,skip:1}];
let slowT=0,slowN=0,frameNo=0;
function setLevel(n){Q.level=clamp(n,0,LEVELS.length-1);Object.assign(Q,LEVELS[Q.level])}
function pace(rdt,simMs){ // called by the frame loop with real frame time
  if(rdt>.09||rdt<=0)return;slowT+=Math.max(0,rdt-simMs/1000);slowN++;if(slowN<50)return;const ms=slowT/slowN*1000;slowT=slowN=0;if(ms>25&&Q.level<LEVELS.length-1)setLevel(Q.level+1);
}
function use(p){gl.useProgram(p.p);return p}
const enabled=new Uint8Array(16),div=new Uint8Array(16);
function attrs(p,set){ // set: name -> [buffer,size,type,norm,stride,offset,divisor]
  const on=new Uint8Array(16);for(const n in p.a){const l=p.a[n],s=set[n];if(!s)continue;on[l]=1;gl.bindBuffer(gl.ARRAY_BUFFER,s[0]);gl.vertexAttribPointer(l,s[1],s[2],s[3],s[4],s[5]);if(!enabled[l]){gl.enableVertexAttribArray(l);enabled[l]=1}if(div[l]!==s[6]){ang.vertexAttribDivisorANGLE(l,s[6]);div[l]=s[6]}}
  for(let l=0;l<16;l++)if(enabled[l]&&!on[l]){gl.disableVertexAttribArray(l);enabled[l]=0}
}
const mset=(b)=>({aP:[b,3,5126,false,20,0,0],aN:[b,3,5120,true,20,12,0],aC:[b,4,5121,true,20,16,0]});
function iset(o,b,off,n=3){const s=n===3?48:80;['iA','iB','iC','iD','iE'].slice(0,n).forEach((k,i)=>o[k]=[b,4,5126,false,s,off+i*16,1]);return o}
const black={x:0,y:0,r:0,s:0}; // ground a nuke has just burnt, shown at once while its picture is still being painted
const melted={x:0,y:0,r:-1e4,m:0}; // the ice at the poles: where the wave of a nuke is now, and how much ice was gone already
let E={};// this frame's light and air
function common(p){const u=p.u;if(u.uVP)gl.uniformMatrix4fv(u.uVP,false,VP);if(u.uSM)gl.uniformMatrix4fv(u.uSM,false,SM);const v=(n,q)=>{if(u[n])gl.uniform3f(u[n],q[0],q[1],q[2])},f=(n,q)=>{if(u[n])gl.uniform1f(u[n],q)};if(u.uMap)gl.uniform1i(u.uMap,0);
  v('uSun',E.sun);v('uSunC',E.sunC);v('uSky',E.sky);v('uGnd',E.gnd);v('uCam',[C.px,C.py,C.pz]);v('uHaze',E.haze);if(u.uPL)gl.uniform4fv(u.uPL,E.pl);if(u.uMelt)gl.uniform4f(u.uMelt,melted.x,melted.y,melted.r,melted.m);f('uT',E.T);f('uSnow',E.snow);f('uShOn',Q.shadow&&cam.z>3?1:0);f('uShK',E.shK*sstep(3,4.5,cam.z));f('uHazeK',moonOn?0:1/Math.max(60,C.dist*1.5));
  f('uShPx',shSize?1/shSize:0);f('uNight',E.night);f('uWind',E.wind);v('uLeaf',E.leaf);v('uGrass',moonOn?ONE:SKIN.grass);v('uSea0',SKIN.sea[0]);v('uSea1',SKIN.sea[1]);f('uCap',E.cap);f('uWave',E.wind);f('uSnowP',.85);v('uR',C.r);v('uU',C.u);if(u.uF)gl.uniform4f(u.uF,B.x,B.y,B.s,B.t);f('uSp',moonOn?0:C.sp);f('uRl',B.r);f('uFine',sstep(1.8,5,cam.z));
  if(u.uTex){gl.uniform1i(u.uTex,0);gl.activeTexture(gl.TEXTURE2);gl.bindTexture(gl.TEXTURE_2D,ownTex);gl.uniform1i(u.uOwn,2);gl.activeTexture(gl.TEXTURE0);const on=S.showLands!==false&&S.lands&&S.lands.length&&!A.doom.boom;gl.uniform4f(u.uBoom,black.x,black.y,black.r,black.s);f('uTint',on?mix(.34,.1,sstep(4,16,cam.z)):0);f('uBw',Math.max(.1,1.5/cam.z))}if(u.uSh){gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,shTex);gl.uniform1i(u.uSh,1);gl.activeTexture(gl.TEXTURE0)}
}
let turnNo=0;
function chunkBall(c){ // a ball around the piece of land, in view space
  if(c.at===turnNo)return c.b;c.at=turnNo;const y=(c.y0+c.y1)/2,m=c.y0<=HH&&c.y1>=HH?0:Math.min(Math.abs(c.y0-HH),Math.abs(c.y1-HH)),s=1/Math.cosh(m/RAD)/B.s,p=bend((c.x0+c.x1)/2,c.hi/2,y);
  p.push((Math.hypot(CX,CY)/2+c.hi/2+3)*s);const Y=p[1]+B.r,l=Math.hypot(p[0],Y,p[2]),ey=C.py+B.r,e=Math.hypot(C.px,ey,C.pz);
  // round the back of the world?
  p.push(Math.acos(clamp((p[0]*C.px+Y*ey+p[2]*C.pz)/l/e,-1,1))-p[3]/B.r<Math.acos(Math.min(1,B.r/e))+Math.acos(1/(1+(c.hi+.6)*s/B.r)));return c.b=p}
function chunkSeen(c){const p=chunkBall(c),r=p[3],a=p[0]-C.px,b=p[1]-C.py,d=p[2]-C.pz,q=a*C.f[0]+b*C.f[1]+d*C.f[2];if(!p[4]||q<-r)return false;
  const X=Math.abs(a*C.r[0]+d*C.r[2]),Y=Math.abs(a*C.u[0]+b*C.u[1]+d*C.u[2]),kx=CWp/2/C.F,ky=CHp/2/C.F;return X<q*kx+r*Math.sqrt(1+kx*kx)&&Y<q*ky+r*Math.sqrt(1+ky*ky)}
let calls=0,tris=0;
const inst=(n,k)=>{ang.drawArraysInstancedANGLE(gl.TRIANGLES,0,n,k);calls++;tris+=n*k/3};
function drawLand(p,cs){const lo=cam.z<(p===P.landD?16:9),lw=cam.z<2.6,n=lw?landN3:lo?landN2:landN;gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,lw?landIdx3:lo?landIdx2:landIdx);for(const c of cs){if(p.u.uTex){gl.bindTexture(gl.TEXTURE_2D,c.fine||c.tex);gl.uniform2f(p.u.uO,c.x0,c.y0)}attrs(p,{aP:[c.land,3,5126,false,24,0,0],aN:[c.land,3,5126,false,24,12,0]});gl.drawElements(gl.TRIANGLES,n,gl.UNSIGNED_SHORT,0);calls++;tris+=n/3}}
function drawStatic(p,cs,names,far){for(const n of names)for(const c of cs){let k=c.cnt[n];if(c.lod[n])k=c.lod[n][far];if(!k)continue;attrs(p,iset(mset(mesh[n].b),c.inst,c.off[n]));inst(mesh[n].n,k)}}
function upload(){for(const set of[lists,ghosts])for(const n in set){const l=set[n];if(!l.n)continue;l.b=l.b||gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,l.b);gl.bufferData(gl.ARRAY_BUFFER,l.a.subarray(0,l.n*12),gl.DYNAMIC_DRAW)}
  for(const n in bodies){const l=bodies[n];if(!l.n)continue;l.b=l.b||gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,l.b);gl.bufferData(gl.ARRAY_BUFFER,l.a.subarray(0,l.n*20),gl.DYNAMIC_DRAW)}}
function drawLists(p,set,skip,lo){for(const n in set){const l=set[n];if(!l.n||skip&&skip(n))continue;const m=mesh[lo&&LOW[n]||n];attrs(p,iset(mset(m.b),l.b,0));inst(m.n,l.n)}}
function drawBodies(p,lo){for(const n in bodies){const l=bodies[n];if(!l.n)continue;const P0=n==='person'||n==='astro';gl.uniform1f(p.u.uHip,P0?.2:.27);if(p.u.uArm)gl.uniform1f(p.u.uArm,.4);gl.uniform1f(p.u.uIsP,P0?1:0);const m=mesh[lo&&LOW[n]||n];attrs(p,iset(mset(m.b),l.b,0,5));inst(m.n,l.n)}}

const v3mix=(a,b,t)=>[mix(a[0],b[0],t),mix(a[1],b[1],t),mix(a[2],b[2],t)],v3s=(a,s)=>[a[0]*s,a[1]*s,a[2]*s];
let snowK=0,wxK=0,windK=1;
function air(rdt,na,fires){
  const t=S.time,night=na/.55,dusk=4*night*(1-night),w=S.weather,storm=w==='storm',wet=storm||w==='rain';
  snowK+=((w==='snow'?1:0)-snowK)*Math.min(1,rdt*.8);wxK+=((storm?1:wet?.65:w==='snow'?.35:0)-wxK)*Math.min(1,rdt*1.2);windK+=((storm?2.6:wet?1.5:1)-windK)*Math.min(1,rdt);
  let a;if(t>=5&&t<21)a=mix(.2,.8,(t-5)/16);else a=mix(.3,.7,((t<5?t+24:t)-21)/8);a*=Math.PI;
  let sun=[-Math.cos(a)*-1,Math.sin(a)*1.05,.42];const l=Math.hypot(...sun);sun=sun.map(v=>v/l);
  const heat=w==='drought'?1:0;
  let sunC=v3mix([.80,.73,.57],[.17,.24,.46],night);sunC=v3mix(sunC,[.98,.55,.30],dusk*.75);sunC=v3s(sunC,1-wxK*.6);if(heat)sunC=v3mix(sunC,[1.1,.88,.6],.5*(1-night));
  let sky=v3mix([.42,.49,.58],[.21,.27,.49],night);sky=v3mix(sky,[.60,.52,.62],dusk*.5);sky=v3mix(sky,v3s([.46,.50,.57],1-night*.55),wxK*.7);
  const gnd=v3mix([.24,.23,.18],[.09,.12,.22],night);
  let top=v3mix([.40,.66,.88],[.035,.055,.15],night),bot=v3mix([.80,.90,.93],[.12,.17,.34],night);bot=v3mix(bot,[.98,.68,.48],dusk*.8);top=v3mix(top,[.42,.42,.66],dusk*.6);
  const grey=v3s([.50,.56,.62],1-night*.72);top=v3mix(top,v3s(grey,.8),wxK*.85);bot=v3mix(bot,grey,wxK*.75);if(heat)bot=v3mix(bot,[.96,.84,.62],.6*(1-night));
  const pl=new Float32Array(LIGHTS*4);let n=0;const lamp=(x,h,y,s)=>{if(n<LIGHTS){const q=bend(x,h,y);pl.set([q[0],q[1],q[2],s],n*4);n++}};
  const dq=q=>hyp(q.c%W-cam.x,((q.c/W)|0)-cam.y);for(const q of A.towns.slice().sort((a,b)=>dq(a)-dq(b)))if(q.founded&&q.fire&&n<8){const x=q.c%W+.5,y=((q.c/W)|0)+.5;lamp(x,gy(x,y)+.6,y,(.15+1.25*night)*(1+.07*Math.sin(E.T*9+q.id)))}
  fires.sort((p,q)=>hyp(p%W-cam.x,(p/W|0)-cam.y)-hyp(q%W-cam.x,(q/W|0)-cam.y));for(const g of glows)lamp(...g);for(const i of fires)lamp(i%W+.5,.9,((i/W)|0)+.5,(.5+.8*night)*(1+.15*Math.sin(E.T*13+i)));
  const se=A.season(),K=SKIN.air,tint=(a,k)=>[a[0]*mix(1,K[0],k),a[1]*mix(1,K[1],k),a[2]*mix(1,K[2],k)];top=tint(top,1.6);bot=tint(bot,1.2);sky=tint(sky,.6);
  Object.assign(E,{sun,sunC,sky,gnd,top,bot,haze:v3mix(top,bot,.7),pl,snow:snowK,night,wind:windK,cap:se===3?1.6:3.1,leaf:[[1,1.03,.95],[.97,1,.9],[1.75,.98,.55],[1.25,1.02,.95]][se].map((v,q)=>v*SKIN.leaf[q]),shK:(1-wxK*.55)*(night>.5?.6:.9)*clamp(Math.min(Math.abs(t-5),Math.abs(t-21))/.7,0,1)});
}
function sunView(){
  const R=clamp(viewRadius()*.92,7,76),s=E.sun;let r=[s[2],0,-s[0]];const l=Math.hypot(...r);r=r.map(v=>v/l);const u=[s[1]*r[2]-s[2]*r[1],s[2]*r[0]-s[0]*r[2],s[0]*r[1]-s[1]*r[0]];
  // aim a little beyond the middle, since a tilted view sees further that way
  const k=R*.22*Math.cos(C.p),c=[-Math.sin(cam.yaw)*k,0,-Math.cos(cam.yaw)*k],o=[cam.x,0,cam.y],px=2*R/(shSize||1024),dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const step=v=>Math.round((dot(c,v)+dot(o,v))/px)*px-dot(o,v),cx=step(r),cy=step(u),cz=dot(c,s),D=R+14+R*R/2/B.r; // in whole steps along the ground, so shadows don't crawl
  for(let i=0;i<3;i++){SM[i*4]=r[i]/R;SM[i*4+1]=u[i]/R;SM[i*4+2]=-s[i]/D;SM[i*4+3]=0}SM[12]=-cx/R;SM[13]=-cy/R;SM[14]=cz/D;SM[15]=1;
}

// ---------- the Moon ----------
// It hangs in the sky beside the globe, and from up there the Earth hangs beside the Moon. The Moon is a ball of the same size, with its own ground.
const MB=1.3,MSP=globalThis.PVMoonSpots||[],OW=512,OH=256; // the height of its plains, and the size of the two pictures
let moonOn=false,mh=null,trip=null,orbAt=null,mTex=null,eTex=null,mPx=null,ePx=null,mFresh=true,eFresh=true,ePxT=-99,cloudy=null,mChunks=null,mCaps=null,bPx=null,bTex=null,capIdx=null,earthX=W/2,burns=[],mSeen=new WeakMap();
const smo=(x,y)=>{const a=Math.floor(x),b=Math.floor(y),u=x-a,v=y-b;return(noi(a,b)*(1-u)+noi(a+1,b)*u)*(1-v)+(noi(a,b+1)*(1-u)+noi(a+1,b+1)*u)*v};
const ballN=(X,Y,Z,k)=>(smo(X*k+391,Y*k+317)+smo(Y*k+343,Z*k+371)+smo(Z*k+305,X*k+433))/3; // cloudy noise that has no seam anywhere on a ball
// slow work is done a little every frame
const jobs=[];function busy(ms){if(!jobs.length)return;const t=performance.now();while(jobs.length&&performance.now()-t<ms)if(jobs[0].next().done)jobs.shift()}
const row=(y,n)=>{const u=((y+.5)/n*H-HH)/RAD,s=1/Math.cosh(u);return[s,Math.tanh(u)]};
// the poles past the edge of the map: how far the edge is from the pole, and the sheet of ground that covers it
const TEDGE=Math.tanh(HH/RAD),RIMD=Math.acos(TEDGE)*RAD,CS=.46,CM=Math.ceil(RIMD/CS)+4,CN=CM*2+1;
const pit=(d,dep,rim,r)=>{if(d>=1.75)return 0;let v=d<1?-dep+(dep+rim)*sstep(.55,1,d):rim*(1-(d-1)/.75)*(1-(d-1)/.75);if(r>13&&d<.2)v+=dep*.55*(1-d/.2);return v};
function* makeMoon(){
  const F=new Float32Array(VW*VH);let s=4242;const R=()=>{s=(s*1103515245+12345)&0x7fffffff;return s/0x7fffffff};
  for(let y=0;y<=H;y+=2){const u=(y-HH)/RAD,c=1/Math.cosh(u),Z=Math.tanh(u);for(let x=0;x<=W;x+=2){const l=x/RAD;F[y*2*VW+x*2]=MB+(ballN(Math.cos(l)*c,Math.sin(l)*c,Z,22)-.5)*2.2+(ballN(Math.cos(l)*c,Math.sin(l)*c,Z,70)-.5)*.7}if(!(y&7))yield}
  for(let b=0;b<VH;b+=4){for(let a=0;a<VW-1;a++)if(a&3){const k=b*VW+(a&~3),t=(a&3)/4;F[b*VW+a]=F[k]*(1-t)+F[k+4]*t}if(!(b&31))yield}
  for(let b=0;b<VH;b++)if(b&3){const k=(b&~3)*VW,t=(b&3)/4;for(let a=0;a<VW;a++)F[b*VW+a]=F[k+a]*(1-t)+F[k+4*VW+a]*t;if(!(b&31))yield}
  // craters, the big old ones first and the small new ones on top of them
  const young=[],pits=[],caps=[[],[]];
  for(const[n,r0,r1]of[[26,9,21],[110,4.5,9],[330,2.4,4.6],[900,1.1,2.4]])for(let k=0;k<n;k++){const t=(R()*2-1)*.85,y=HH+Math.atanh(t)*RAD,x=R()*W,r=(r0+(r1-r0)*R()*R())*Math.cosh((y-HH)/RAD),old=r0>5?R():R()*.6;
    if(MSP.some(p=>Math.hypot(wd(p[0]-x),p[1]-y)<r*1.25+5.5))continue;if(r0>4&&old<.16)young.push([x,y,r]);const dep=Math.min(1.5,.17*r+.06)*(1-old*.55),rim=dep*.42,q=r*1.75;if(y-q<0||y+q>H)pits.push([x,y,r,dep,rim]);
    for(let b=Math.max(0,Math.ceil((y-q)*2));b<=Math.min(VH-1,(y+q)*2);b++)for(let a=Math.ceil((x-q)*2);a<=(x+q)*2;a++){const d=Math.hypot(a/2-x,b/2-y)/r;if(d>1.75)continue;const i=b*VW+((a%(2*W)+2*W)%(2*W));
      let v=d<1?-dep+(dep+rim)*sstep(.55,1,d):rim*(1-(d-1)/.75)*(1-(d-1)/.75);if(r>13&&d<.2)v+=dep*.55*(1-d/.2);F[i]+=v}
    if(!(k&(r0>4?0:15)))yield}
  // the poles have craters of their own, just as many for their size. The ones by the edge reach over it
  for(const d of[0,1])for(const[n,r0,r1]of[[3,8,17],[10,4.5,9],[30,2.4,4.6],[84,1.2,2.4]])for(let k=0;k<n;k++){const old=r0>5?R():R()*.6,r=r0+(r1-r0)*R()*R(),D=RAD*Math.acos(1-R()*(1-TEDGE)),l=R()*6.2832,m=r/SEDGE,dep=Math.min(1.5,.17*m+.06)*(1-old*.55),z=Math.cos(D/RAD)*(d?1:-1),c=Math.sin(D/RAD),q=[Math.cos(l)*c*RAD,Math.sin(l)*c*RAD,z*RAD,r,dep,dep*.42];caps[d].push(q);
    if(D+r*1.75<RIMD)continue;const n0=Math.ceil((RAD*(Math.acos(TEDGE)+1.75*r/RAD)-RIMD)/SEDGE*2)+3;
    for(let e=0;e<n0;e++){const b=d?VH-1-e:e,u=(b/2-HH)/RAD,c=1/Math.cosh(u)*RAD,Z=Math.tanh(u)*RAD;for(let a=0;a<VW-1;a++){const l=a/2/RAD,h=pit(Math.hypot(Math.cos(l)*c-q[0],Math.sin(l)*c-q[1],Z-q[2])/r,q[4],q[5],r);if(h)F[b*VW+a]+=h}if(!(e&7))yield}}
  for(let b=0;b<VH;b++){for(let a=0;a<VW;a++){const i=b*VW+a;F[i]=Math.max(.08,F[i])}F[b*VW+VW-1]=F[b*VW];if(!(b&63))yield}
  for(const p of MSP)for(let b=(p[1]-10)*2;b<=(p[1]+10)*2;b++)for(let a=(p[0]-10)*2;a<=(p[0]+10)*2;a++){const i=b*VW+a;F[i]=mix(MB,F[i],sstep(6,9.5,Math.hypot(a/2-p[0],b/2-p[1])))}
  // its colours: pale highlands, dark old seas of lava, and bright dust thrown out by the youngest craters. The last number is the height
  const px=new Uint8Array(OW*OH*4),Y9=young.slice(0,11),hue=[0,0,0];
  const dust=(X,Y,Z,tx,ty)=>{const m=sstep(.49,.565,ballN(X,Y,Z,19)),n=ballN(X,Y,Z,120)-.5;let g=mix(174,104,m)*(1+n*.5),w=0;
      for(const q of Y9){const dx=wd(tx-q[0]),dy=ty-q[1],s=dx*dx+dy*dy;if(s>49*q[2]*q[2])continue;const d=Math.sqrt(s)/q[2],a=Math.atan2(dy,dx);w=Math.max(w,d<1.15?.75:Math.pow(Math.abs(Math.sin(a*3.5+q[0])*Math.sin(a*5+q[1])),3)*(1-d/7)*.9)}
      g=mix(g,226,clamp(w,0,1)*.8);hue[0]=g;hue[1]=g*.985;hue[2]=g*(.955+.05*m)};
  for(let y=0;y<OH;y++){const[c,Z]=row(y,OH);for(let x=0;x<OW;x++){const l=(x+.5)/OW*6.2831853;dust(Math.cos(l)*c,Math.sin(l)*c,Z,(x+.5)/OW*W,(y+.5)/OH*H);
      const o=(y*OW+x)*4,h=F[Math.min(VH-1,y*2+1)*VW+Math.min(VW-1,Math.round((x+.5)/OW*2*W))];px[o]=hue[0];px[o+1]=hue[1];px[o+2]=hue[2];px[o+3]=clamp(h/3.2,0,1)*255}if(!(y&3))yield}
  mh=F;mPx=px;mFresh=true;
  // now the ground at the poles, a square sheet over each one that runs a little way under the edge of the map
  const G=[],big=RIMD+CS*3,NN=CN*CN,far=new Float32Array(NN),lon=new Float32Array(NN),sn=new Float32Array(NN),cs=new Float32Array(NN),lat=new Float32Array(NN); // for each spot: how far from the pole, which way, and where that is on the ball
  for(let b=0;b<CN;b++){const q=(b-CM)*CS;for(let a=0;a<CN;a++){const p=(a-CM)*CS,D=Math.sqrt(p*p+q*q),i=b*CN+a;far[i]=D;if(D>big)continue;lon[i]=Math.atan2(q,p)*RAD;sn[i]=D?Math.sin(D/RAD)/D:1/RAD;cs[i]=Math.cos(D/RAD);lat[i]=D<.01?999:Math.atanh(cs[i])*RAD}if(!(b&15))yield}
  for(const d of[0,1]){const e=d?1:-1,h=new Float32Array(NN).fill(MB),v=new ArrayBuffer(NN*20),vf=new Float32Array(v),vb=new Uint8Array(v),vs=new Int8Array(v),near=pits.filter(q=>d?q[1]+q[2]*1.75>H:q[1]-q[2]*1.75<0);yield;
    for(let b=0;b<CN;b++){for(let a=0;a<CN;a++){const i=b*CN+a;if(far[i]>big)continue;const X=(a-CM)*CS*sn[i],Y=(b-CM)*CS*sn[i],Z=cs[i]*e;h[i]+=(ballN(X,Y,Z,22)-.5)*2.2+(ballN(X,Y,Z,70)-.5)*.7}if(!(b&3))yield}
    for(const q of near){const r=q[2]*1.75,r2=r*r;for(let b=0;b<CN;b++){for(let a=0;a<CN;a++){const i=b*CN+a;if(far[i]>big)continue;const dy=HH+e*lat[i]-q[1];if(dy>r||dy<-r)continue;const dx=wd(lon[i]-q[0]),k=dx*dx+dy*dy;if(k<r2)h[i]+=pit(Math.sqrt(k)/q[2],q[3],q[4],q[2])}if((b&63)===63)yield}}
    for(const q of caps[d]){const D=Math.acos(clamp(q[2]/RAD*e,-1,1))*RAD,s=D/(Math.sqrt(q[0]*q[0]+q[1]*q[1])||1),x=q[0]*s,y=q[1]*s,w=q[3]*2.1;for(let b=Math.max(0,Math.ceil((y-w)/CS+CM));b<=Math.min(CN-1,(y+w)/CS+CM);b++)for(let a=Math.max(0,Math.ceil((x-w)/CS+CM));a<=Math.min(CN-1,(x+w)/CS+CM);a++){
        const i=b*CN+a;if(far[i]>big)continue;const k=sn[i]*RAD,X=(a-CM)*CS*k-q[0],Y=(b-CM)*CS*k-q[1],Z=cs[i]*RAD*e-q[2];h[i]+=pit(Math.sqrt(X*X+Y*Y+Z*Z)/q[3],q[4],q[5],q[3])}if(q[3]>4)yield}
    for(let i=0;i<NN;i++)if(h[i]<.08)h[i]=.08;yield;
    for(let b=1;b<CN-1;b++){for(let a=1;a<CN-1;a++){const i=b*CN+a,D=far[i];if(D>big)continue;const p=(a-CM)*CS,q=(b-CM)*CS,nx=(h[i-1]-h[i+1])*SEDGE,nz=(h[i-CN]-h[i+CN])*SEDGE,l=127/Math.sqrt(nx*nx+4*CS*CS+nz*nz),o=i*20;
        vf[i*5]=p;vf[i*5+1]=h[i]*SEDGE-(D>RIMD?.03+(D-RIMD)*.12:0);vf[i*5+2]=q;vs[o+12]=nx*l;vs[o+13]=2*CS*l;vs[o+14]=nz*l;dust(p*sn[i],q*sn[i],cs[i]*e,(lon[i]+W)%W,HH+e*lat[i]);vb[o+16]=hue[0];vb[o+17]=hue[1];vb[o+18]=hue[2];vb[o+19]=clamp(h[i]/3.2,0,1)*255}if(b&1)yield}
    G.push({v,vb,d:e,b:null})}
  // and the picture of the whole ball, as it hangs in the sky
  const bp=new Uint8Array(OW*OH*4);
  for(let y=0;y<OH;y++){const A=(y+.5)/OH*Math.PI,D=Math.min(A,Math.PI-A)*RAD,g=G[y*2<OH?0:1].vb,ty=Math.round((HH+Math.atanh(-Math.cos(A))*RAD)/H*OH-.5);for(let x=0;x<OW;x++){const o=(y*OW+x)*4;let s=px,k;
      if(D<RIMD){const l=(x+.5)/OW*6.2831853;s=g;k=(Math.round(Math.sin(l)*D/CS+CM)*CN+Math.round(Math.cos(l)*D/CS+CM))*20+16}else k=(clamp(ty,0,OH-1)*OW+x)*4;bp[o]=s[k];bp[o+1]=s[k+1];bp[o+2]=s[k+2];bp[o+3]=s[k+3]}if(!(y&15))yield}
  mCaps=G;bPx=bp;mFresh=true}
const deepOf=L=>L===LOOKS[0]?[26,78,132]:L.sea[1].map((v,q)=>255*(v*.75+L.sea[0][q]*.12));
function* makeEarth(){const DEEP=deepOf(SKIN);  // how the Earth looks from out there: today's land and sea, clouds, and the lights of its cities
  const px=new Uint8Array(OW*OH*4);if(!cloudy){const c=new Uint8Array(OW*OH);for(let y=0;y<OH;y++){const[q,Z]=row(y,OH);for(let x=0;x<OW;x++){const l=(x+.5)/OW*6.2831853,X=Math.cos(l)*q,Y=Math.sin(l)*q;c[y*OW+x]=sstep(.51,.60,ballN(X,Y,Z*1.7,30)*.75+ballN(X,Y,Z,90)*.25)*210}if(!(y&3))yield}cloudy=c}
  for(let y=0;y<OH;y++){const Y=Math.min(H-1,((y+.5)/OH*H)|0),pole=sstep(16,5,Math.min(Y,H-Y)+4*Math.sin(y*3))*(1-.85*A.doom.melt);for(let x=0;x<OW;x++){const i=Y*W+(((x+.5)/OW*W)|0),q=isW(A.ter[i])?DEEP:A.burn[i]>0?[44,36,30]:PAL[A.ter[i]],o=(y*OW+x)*4,c=cloudy[y*OW+x]/255,k=isW(A.ter[i])?1:.92;for(let e=0;e<3;e++)px[o+e]=mix(mix(q[e]*k,238,pole),250,c);px[o+3]=255}if(!(y&15))yield}
  for(const t of A.towns){if(!t.founded||!A.ages.lit(t))continue;const X=(t.c%W+.5)/W*OW,Y=((t.c/W|0)+.5)/H*OH,r=t.stage===2?3:2;for(let b=-r;b<=r;b++)for(let a=-r;a<=r;a++){const y=(Y|0)+b,o=(y*OW+(((X|0)+a)%OW+OW)%OW)*4+3;if(y<0||y>=OH)continue;px[o]=Math.min(px[o],255-230*clamp(1.2-Math.hypot(a,b)/r,0,1))}}
  ePx=px;eFresh=true}
function afar(rdt){ // keeps both pictures ready, and moves a trip along
  if(!mh&&!jobs.length&&frameNo>40)jobs.push(makeMoon());if((moonOn||trip)&&!jobs.length&&A.time()-ePxT>12){ePxT=A.time();jobs.push(makeEarth())}
  busy(moonOn&&!mCaps?16:trip||moonOn?9:3);
  if(!mTex){const mk=(q)=>{const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);groundPar();gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.REPEAT);picture(t,1,1,new Uint8Array(q));return t};mTex=mk([150,148,144,100]);bTex=mk([150,148,144,100]);eTex=mk([40,92,140,255])}
  if(mFresh&&mPx){picture(mTex,OW,OH,mPx);if(bPx)picture(bTex,OW,OH,bPx);mFresh=false}if(eFresh&&ePx){picture(eTex,OW,OH,ePx);eFresh=false}
  if(mh&&trip&&trip.on&&!moonOn)moonLand(4);
  if(!trip)return;if(!trip.done){trip.q=Math.min(1,trip.q+rdt/1.05);if(trip.q>=1){trip.done=true;trip.fade=1;if(trip.on!==moonOn){while(!mh&&jobs.length)busy(50);moonOn=trip.on;FL=moonOn?mh:vh;C.first=true;frozen=null;if(moonOn)moonLand(40);else freeMoon()}const f=trip.swap;if(f)f()}}
  else{trip.fade-=rdt/.45;if(trip.fade<=0)trip=null}}
// fly to the Moon or back. swap runs at the moment the other world fills the view. With now set, there is no flight
function travel(on,swap,now){earthX=on?cam.x:earthX;if(on===moonOn&&!now){if(swap)swap();return}if(!mh&&!jobs.length)jobs.push(makeMoon());trip={on,swap,q:now?1:0,done:false,fade:0};if(now){afar(0);trip=null}}
function moonLand(n){ // the ground of the Moon, piece by piece, the nearest first
  if(!mChunks){mChunks=[];for(let cy=0;cy<NCY;cy++)for(let cx=0;cx<NCX;cx++)mChunks.push({cx,cy,x0:cx*CX,y0:cy*CY,x1:(cx+1)*CX,y1:(cy+1)*CY,land:null,hi:3})}
  const mx=moonOn?cam.x:320,my=moonOn?cam.y:HH,L=mChunks.filter(c=>!c.land);if(!L.length)return;const D=c=>hyp(c.x0+CX/2-mx,c.y0+CY/2-my);L.sort((a,b)=>D(a)-D(b));for(const c of L.slice(0,n)){c.land=gl.createBuffer();buildLand(c,mh)}}
function freeMoon(){if(!mChunks)return;for(const c of mChunks)if(c.land)gl.deleteBuffer(c.land);for(const c of mCaps||[])if(c.b){gl.deleteBuffer(c.b);c.b=null}mChunks=null}
// the ground at the poles, when it is in view
let capN=0,capN2=0;
function capIndex(){const mk=s=>{const id=[],r=RIMD+CS*2.9*s,D=(a,b)=>Math.hypot(a-CM,b-CM)*CS<r;for(let b=CM%s;b<CN-s;b+=s)for(let a=CM%s;a<CN-s;a+=s){const i=b*CN+a;if(D(a,b)&&D(a+s,b)&&D(a,b+s)&&D(a+s,b+s))id.push(i,i+s*CN,i+s,i+s,i+s*CN,i+s*CN+s)}return new Uint16Array(id)},a=mk(1),b=mk(2);capN=a.length;capN2=b.length;const all=new Uint16Array(capN+capN2);all.set(a);all.set(b,capN);capIdx=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,capIdx);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,all,gl.STATIC_DRAW)}
function capSeen(c){const e=c.d*RAD/B.s,p=[0,B.t*e-B.r,B.s*e],r=(RIMD+3)/B.s,b=p[1]-C.py,d=p[2]-C.pz,a=-C.px,q=a*C.f[0]+b*C.f[1]+d*C.f[2],ey=C.py+B.r,E=Math.hypot(C.px,ey,C.pz);if(q<-r)return false;
  if(Math.acos(clamp(c.d*(B.t*ey+B.s*C.pz)/E,-1,1))-RIMD/RAD>Math.acos(Math.min(1,B.r/E))+.2)return false;
  const X=Math.abs(a*C.r[0]+d*C.r[2]),Y=Math.abs(a*C.u[0]+b*C.u[1]+d*C.u[2]),kx=CWp/2/C.F,ky=CHp/2/C.F;return X<q*kx+r*Math.sqrt(1+kx*kx)&&Y<q*ky+r*Math.sqrt(1+ky*ky)}
function drawCaps(P){const L=(mCaps||[]).filter(capSeen);if(!L.length)return;const p=use(P);common(p);if(!capIdx)capIndex();gl.disable(gl.CULL_FACE);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,capIdx);const lo=cam.z<9,l=B.x/RAD,s=Math.sin(l),c=Math.cos(l);
  for(const q of L){if(!q.b){q.b=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,q.b);gl.bufferData(gl.ARRAY_BUFFER,q.v,gl.STATIC_DRAW)}gl.uniformMatrix3fv(p.u.uM,false,[-s,B.s*c,-B.t*c,0,q.d*B.t,q.d*B.s,c,B.s*s,-B.t*s]);
    const at={aP:[q.b,3,5126,false,20,0,0]};if('aC'in p.a){at.aN=[q.b,4,5120,true,20,12,0];at.aC=[q.b,4,5121,true,20,16,0]}attrs(p,at);const n=lo?capN2:capN;gl.drawElements(gl.TRIANGLES,n,gl.UNSIGNED_SHORT,lo?capN*2:0);calls++;tris+=n/3}
  gl.enable(gl.CULL_FACE)}
// where the other ball hangs on the screen: up and to the right of this one, moving off as you come closer
function orbSpot(){const a=Math.min(CWp*.44,CHp*.33),r=clamp(a*(moonOn?.3:.24),20,moonOn?64:52),s=a+r+30,top=CHp/2-104-r,zr=cam.z/out();let x=Math.max(0,Math.min(CWp/2-r-20,s*.62)),y=Math.sqrt(s*s-x*x);if(y>top){y=Math.max(0,top);x=Math.min(CWp/2-r-16,Math.sqrt(Math.max(0,s*s-y*y)))}return[x*zr,y*zr,r*Math.sqrt(zr),a]}
function orb(){
  let[x,y,r,a]=orbSpot(),al=C.sp;const toMoon=!moonOn;if(moonOn)al=sstep(3.4,1.7,cam.z/out());let earth=moonOn,fly=0;
  if(trip){const q=trip.q,e=q*q*(3-2*q);fly=e;x*=1-e;y*=1-e;r=mix(r,a,e*e*.6+e*.4);al=trip.done?trip.fade:1;earth=!trip.on}
  if(al<=.01)return;const p=use(P.orb),u=p.u,t=earth?-.12:.1,l=earth?mix(A.time()*.004,earthX/W,trip?1:0):.5;
  gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.disable(gl.DEPTH_TEST);gl.disable(gl.CULL_FACE);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,earth?eTex:bTex);gl.uniform1i(u.uMap,0);
  gl.uniform4f(u.uO,x/(CWp/2),y/(CHp/2),r/(CWp/2),r/(CHp/2));gl.uniform4f(u.uTurn,l,Math.cos(t),Math.sin(t),0);const L=[.62,.42,.66];gl.uniform3f(u.uL,L[0],L[1],L[2]);gl.uniform1f(u.uPx,r*canvas.width/CWp);gl.uniform1f(u.uA,al);gl.uniform1f(u.uAir,earth?1:0);
  attrs(p,{aQ:[quad,2,5126,false,0,0,0]});gl.drawArrays(gl.TRIANGLES,0,6);gl.enable(gl.DEPTH_TEST);gl.disable(gl.BLEND)}
// ---------- the other planet, once somebody has found it ----------
let fTex=null,fKey='',hopping=false,hop=0,farAt=null;
const farSpot=()=>{const[x,y,r,a]=orbSpot();return[-x*.98,y+r*.35,r*.62,a]};
function farPic(){ // its land as it was when they left, or a guess at one that nobody has been to
  const q=A.planet.other;if(!q)return false;const k=q.name+q.look+(q.map?q.map.length+q.info.day:'?');if(k===fKey)return true;fKey=k;const w=A.planet.MW,h=A.planet.MH,L=LOOKS[q.look]||LOOKS[0],D=deepOf(L),px=new Uint8Array(w*h*4);let land=1,burnt=0;for(const t of q.map||'')if(t==='x'){land++;burnt++}else if(+t!==4)land++;const left=1-.85*sstep(.3,.8,burnt/land); // a burnt planet has little ice left
  for(let y=0;y<h;y++){const[c,Z]=row(y,h),pole=sstep(5,1,Math.min(y,h-1-y))*left;for(let x=0;x<w;x++){const l=(x+.5)/w*6.2831853,X=Math.cos(l)*c,Y=Math.sin(l)*c,o=(y*w+x)*4,t=q.map?q.map[y*w+x]:ballN(X,Y,Z,14)>.52?ballN(X,Y,Z,33)>.52?'1':'0':'4',C=t==='x'?[44,36,30]:+t===4||+t===7?D:L.pal[+t]||L.pal[0],m=sstep(.52,.62,ballN(X,Y,Z*1.7,26))*.75;for(let e=0;e<3;e++)px[o+e]=mix(mix(C[e],238,pole),250,m);px[o+3]=255}}
  if(!fTex){fTex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,fTex);groundPar();gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.REPEAT)}picture(fTex,w,h,px);return true}
function farOrb(rdt){
  hop=hopping?Math.min(1,hop+rdt/.95):0;if(trip||C.sp<=.01&&!hop||!farPic())return;let[x,y,r,a]=farSpot(),al=C.sp;if(hop){const e=hop*hop*(3-2*hop);x*=1-e;y*=1-e;r=mix(r,a,e*e*.6+e*.4);al=1}
  const p=use(P.orb),u=p.u;gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.disable(gl.DEPTH_TEST);gl.disable(gl.CULL_FACE);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,fTex);gl.uniform1i(u.uMap,0);
  gl.uniform4f(u.uO,x/(CWp/2),y/(CHp/2),r/(CWp/2),r/(CHp/2));gl.uniform4f(u.uTurn,A.time()*.006,Math.cos(.15),Math.sin(.15),0);gl.uniform3f(u.uL,.62,.42,.66);gl.uniform1f(u.uPx,r*canvas.width/CWp);gl.uniform1f(u.uA,al);gl.uniform1f(u.uAir,1);
  attrs(p,{aQ:[quad,2,5126,false,0,0,0]});gl.drawArrays(gl.TRIANGLES,0,6);gl.enable(gl.DEPTH_TEST);gl.disable(gl.BLEND)}
function dot(x,y,c,al){ctx.save();ctx.globalAlpha=al;for(const[r,f]of[[10,'rgba(255,220,140,.35)'],[4,'#fff'],[2.3,c]]){ctx.fillStyle=f;ctx.beginPath();ctx.arc(x,y,r,0,7);ctx.fill()}ctx.restore()}
function farLabel(){ // its name, and a starship on its way there from the Moon
  farAt=null;if(trip||hop||moonOn||A.doom.boom)return;const al=C.sp,q=A.planet.other,o=A.planet.star;if(al<.35)return;const[x,y,r]=farSpot(),X=CWp/2+x,Y=CHp/2-y;
  if(q&&X+r>0&&Y+r>0){farAt=[X,Y,r];tag(q.name,X,Y+r+5,null,al)}
  if(o&&o.st==='go'&&orbAt){const e=clamp(o.t/A.planet.WAY,0,1),p0=[orbAt[0]-orbAt[2],orbAt[1]-orbAt[2]*.4],p1=q?[X+r*.8,Y-r*.4]:[-12,Y-40],m=[(p0[0]+p1[0])/2,Math.min(p0[1],p1[1])-34],f=i=>(1-e)*(1-e)*p0[i]+2*e*(1-e)*m[i]+e*e*p1[i];
    ctx.save();ctx.globalAlpha=al*.55;ctx.setLineDash([3,7]);ctx.lineCap='round';ctx.lineWidth=2;ctx.strokeStyle='#ffe2a0';ctx.beginPath();ctx.moveTo(...p0);ctx.quadraticCurveTo(...m,...p1);ctx.stroke();ctx.restore();dot(f(0),f(1),'#ffb547',al)}}
const GOLD=[1,.71,.28];
function starDust(x,g,y,R0,k,al,c,T){for(let a=0;a<26;a++){const b=a/26*6.283+.2,R=(.6+((T*.8+hash(a))%1)*R0)*k;sprite(x+Math.cos(b)*R,g+.3*k,y+Math.sin(b)*R,(.8+R*.28)*k,c,al*(1-R/(R0+.7)/k),0,0)}}
function shipHere(T,lod){ // the ship that brought the first settlers stands where it landed
  const P=A.planet,l=P.landing,c=l?l.c:P.ship;if(!(c>=0))return;const x=c%W+.5,y=((c/W)|0)+.5;if(!nearBy(x,y,10)||!l&&(A.struct[c]||isW(A.ter[c])))return;const q=l?clamp(l.t/l.T,0,1):1,h=l?52*Math.pow(1-q,1.9):0,k=Math.min(lod,1.35)*.95,g=gy(x,y);
  put(lists,'star',x,g+h,y,.5,k,k,k,0,GOLD,1);if(!l)return;if(q<.97){flameAt(x,g+h-.05,y,1.5*k,T,1,g);if(burns.length<2)burns.push([x,Math.max(.8,Math.min(4,g+h)),y,2.6])}if(h<7)starDust(x,g,y,3.4,k,.6*(1-h/7),[.86,.82,.74],T)}
function starMoon(T,lod){ // built beside a finished base on the Moon, inside a tall frame
  const P=A.planet,o=P.star;if(!o||o.st==='go')return;const s=A.moon.sites.find(s=>s.key===o.key);if(!s)return;const x=s.x+.5+P.SPOT[0],y=s.y+.5+P.SPOT[1];if(!nearBy(x,y,10))return;const k=Math.min(1.2,lod),g=gy(x,y);
  if(o.st==='build'){add('scaf',x,y,.5,k,0,GOLD);const e=.12+.88*o.q;put(lists,'star',x,g+.06*k,y,.5,k,k*e,k,0,GOLD,1);glows.push([x,2.2,y+1.4,.9]);if(cam.z>8&&T%1.7<.22)sprite(x+Math.sin(T*7)*.4,g+2.8*e*k,y+.5,.5,[1,.9,.6],.9,0,1);return}
  const q=clamp(o.t/P.UP,0,1),h=70*Math.pow(q,2.3);add('scaf',x-1.25*k,y-.3,.5,k,0,GOLD);put(lists,'star',x+h*.04,g+h,y,.5+q,k,k,k,0,GOLD,1);flameAt(x+h*.04,g+h-.05,y,1.6*k,T,1,g);glows.push([x,g+Math.min(5,h+2.4),y,2.3*(1-q*.6)]);if(q<.6)starDust(x,g,y,4.4,k,.6*(1-q/.6),[.68,.67,.64],T)}
const spaceBar=(x0,y0,x1,y1,al)=>{ctx.save();ctx.globalAlpha=al;ctx.setLineDash([3,7]);ctx.lineCap='round';ctx.lineWidth=2;ctx.strokeStyle='#cfe4ff';ctx.beginPath();ctx.moveTo(x0,y0);ctx.quadraticCurveTo(...bow(x0,y0,x1,y1),x1,y1);ctx.stroke();ctx.restore()};
const bow=(x0,y0,x1,y1)=>[(x0+x1)/2+(y1-y0)*.22,(y0+y1)/2-(x1-x0)*.22];
function tag(txt,x,y,c,al=1){ctx.save();ctx.globalAlpha=al;ctx.font='600 13px Fredoka, system-ui, sans-serif';ctx.textAlign='center';const w=ctx.measureText(txt).width+16;x=clamp(x,w/2+4,CWp-w/2-4);ctx.fillStyle='rgba(20,30,48,.78)';A.rr(ctx,x-w/2,y,w,20,8);ctx.fill();if(c){ctx.fillStyle=c;ctx.fillRect(x-w/2+7,y+17,w-14,1.5)}ctx.fillStyle='#fff';ctx.fillText(txt,x,y+14.5);ctx.restore();return{x:x-w/2,y,w,h:20}}
function orbLabel(){ // its name and how many live there, and any rocket on its way across
  orbAt=null;if(trip||A.doom.boom)return;const[x,y,r,a]=orbSpot(),al=moonOn?sstep(3.4,1.7,cam.z/out()):C.sp,X=CWp/2+x,Y=CHp/2-y;if(!moonOn&&al>.35)A.hard.orbitRound(ctx,CWp/2,CHp/2,a*cam.z/out(),al,A.time());if(al<.35||X-r>CWp||Y+r<0)return;orbAt=[X,Y,r];
  const n=A.moon.all();if(X<CWp&&Y>0)tag(moonOn?A.planet.here:n?'Moon: '+n:'Moon',X,Y+r+5,null,al);
  for(const o of A.moon.shots)if(o.st==='go'){const q=clamp(o.t/A.moon.WAY,0,1),e=q*q*(3-2*q),d=Math.hypot(x,y)||1,k=Math.min(1,cam.z/out()),rim=a*k*(cam.z/out()>1.02?1:1);let p0=[CWp/2+x/d*rim*.96,CHp/2-y/d*rim*.96],p1=[X-x/d*r*.6,Y+y/d*r*.6];if(moonOn)[p0,p1]=[p1,p0];const b=bow(...p0,...p1);spaceBar(...p0,...p1,al*.55);
    const f=(i)=>(1-e)*(1-e)*p0[i]+2*e*(1-e)*b[i]+e*e*p1[i];ctx.save();ctx.globalAlpha=al;ctx.fillStyle='rgba(255,220,140,.35)';ctx.beginPath();ctx.arc(f(0),f(1),9,0,7);ctx.fill();ctx.fillStyle='#fff';ctx.beginPath();ctx.arc(f(0),f(1),3.6,0,7);ctx.fill();ctx.fillStyle=o.col;ctx.beginPath();ctx.arc(f(0),f(1),2,0,7);ctx.fill();ctx.restore()}}
function flameAt(x,h,y,s,T,k,g=-99){for(let q=0;q<5;q++)sprite(x,h-q*.24*s,y,(.62-q*.07)*s*(1+.12*Math.sin(T*31+q*2)),q<2?[1,.95,.7]:[1,.55,.18],.95-q*.13,0,1);sprite(x,Math.max(h-.2*s,g+2.6*s),y,3.4*s,[1,.62,.25],.5*k,0,1)}
function rockets(rdt,T,lod){ // from the ground up, on a pillar of smoke
  burns.length=0;const M=A.moon;for(const o of M.shots){if(o.st!=='up')continue;const k=Math.min(lod,1.25),x=o.i%W+1+.2*k,y=((o.i/W)|0)+1+.2*k,q=o.t/M.UP,h=60*Math.pow(q,2.4),g=gy(x,y)+.1*k;if(!nearBy(x,y,8))continue;const lean=h*.05,X=x+lean,s=k*(1+h*.012);
    put(lists,'rocket',X,g+h,y,.4+q*2,s*1.2,s*1.32,s*1.2,0,col(o.col),1);flameAt(X,g+h-.1,y,s*1.1,T,1,g);if(burns.length<2)burns.push([X,Math.max(.8,Math.min(4,g+h)),y,3.2*clamp(1.4-h*.12,0,1)]);
    const S0=k*2,fade=clamp(1.9-q*1.5,0,1);for(let j=0;j<34;j++){const v=j/34,H0=h*v*v;if(H0<.3&&j)continue;const w=(.7+1.1*(1-v)*Math.min(1,q*2.4)+.35*hash(j))*k,g0=.80+.12*hash(j+5);sprite(x+H0*.05+.22*Math.sin(j*2.1+T*.5)*k,g+H0+w*.3,y+.2*Math.cos(j*3.3)*k,w,[g0,g0,g0*.99],.8*fade,0,0)}
    for(let j=0;j<30;j++){const a=j/30*6.283*2+.3,R=(.4+Math.min(3.4,q*10)*(.45+.6*hash(j)))*k,w=(.9+Math.min(1.5,q*4.5)*(.7+.5*hash(j+9)))*k,g0=.78+.14*hash(j+3);sprite(x+Math.cos(a)*R,g+w*.36,y+Math.sin(a)*R,w,[g0,g0*.99,g0*.96],.62*clamp(1.5-q*1.9,0,1)*Math.min(1,q*9),0,0)}}}
const siteOff=(s,p)=>[s.x+.5+p[0],s.y+.5+p[1]];
function base(s,rdt,T,lod,near){ // what stands in one base. Every rocket adds something
  const M=A.moon,K=M.PARTS,n=s.n,q=col(s.col),k=Math.min(1.15,lod),at=(m,p,yaw=0,z=k,dy=0,t=q)=>{const[x,y]=siteOff(s,p);add(m,x,y,yaw,z,0,t,dy);return[x,y]};
  const dn=M.shots.find(o=>o.st==='down'&&o.key===s.key),L=dn?n%M.LAND.length:-1;for(let j=0;j<Math.min(n,M.LAND.length);j++)if(j!==L)at('lander',M.LAND[j],j*1.1);
  at('mflag',K.flag,-.35,k*1.15);if(n>=2){const[x,y]=at('dome',K.dome);glows.push([x,1.7,y+1.5,.7])}
  if(n>=3){for(const p of K.sun)at('sunpan',p,.12);const a=T*.16+s.p*2,r=4.75+.5*Math.sin(a*3),x=s.x+.5+Math.cos(a)*r,y=s.y+.5+Math.sin(a)*r;add('rover',x,y,-a+(r>0?0:3.14),k,0,q);if(near)for(let j=1;j<5;j++){const b=a-j*.05;sprite(s.x+.5+Math.cos(b)*r,gy(x,y)+.08+j*.02,s.y+.5+Math.sin(b)*r,.2+j*.05,[.6,.59,.57],.28-j*.05,0,0)}}
  if(n>=4){const[x,y]=at('greenh',K.green,1.571);put(ghosts,'glassg',x,gy(x,y),y,1.571,k,k,k,0,[.75,.92,1],.2);sprite(x,gy(x,y)+.62,y,1.3,[.8,1,.6],.2,0,1)}
  if(n>=5)at('dish',K.dish,.5+.5*Math.sin(T*.05));
  if(n>=6){const[x,y]=at('garden',K.big);put(ghosts,'glass',x,gy(x,y)+.08,y,0,1.66*k,1.42*k,1.66*k,0,[.78,.92,1],.16);glows.push([x,1.9,y,.7])}}
function gatherMoon(rdt){
  for(const k in lists)lists[k].n=0;for(const k in ghosts)ghosts[k].n=0;for(const k in bodies)bodies[k].n=0;sprN=0;lineN=0;bubbles.length=0;glows.length=0;
  const M=A.moon,z=cam.z,T=A.time(),lod=clamp(9/z,1,1.7),big=clamp(10/(z*.64),1,2.2)*1.05,near=z>=8;sight(viewRadius()+3);
  if(z>=9){const R=Math.min(22,viewRadius()+2)|0,X=Math.floor(cam.x),Y=Math.floor(cam.y);for(let b=-R;b<=R;b++)for(let a=-R;a<=R;a++){const y=Y+b,x=wx(X+a);if(y<2||y>H-3)continue;const q=hash(x*7+y*1313);if(q>.05)continue;const u=x+hash(y*31+x),v=y+hash(x*17+y*5);if(M.sites.some(s=>hyp(s.x+.5-u,s.y+.5-v)<6.4||s.n>=M.TOP&&hyp(s.x+.5+A.planet.SPOT[0]-u,s.y+.5+A.planet.SPOT[1]-v)<2.6))continue;const k=.3+q*22*hash(x+y*9);add('boulder',u,v,q*300,k,0,ONE,-.05*k)}}
  for(const s of M.sites){if(!nearBy(s.x,s.y,10))continue;if(z>2)base(s,rdt,T,lod,near);if(z<3.4)continue;
    for(const f of s.folk){if(f.in){mSeen.delete(f);continue}let m=mSeen.get(f);const x=s.x+.5+f.x,y=s.y+.5+f.y;if(!m||Math.hypot(m.x-x,m.y-y)>3)mSeen.set(f,m={x,y,yaw:f.x*3,ph:0,amp:0,id:hash(f.life*977+f.name.length)*50});
      const k=1-Math.exp(-rdt*8),dx=(x-m.x)*k,dy=(y-m.y)*k,d=Math.hypot(dx,dy),go=rdt>0?d/rdt:0;m.x+=dx;m.y+=dy;if(go>.1){turn(m,Math.atan2(dx,dy),rdt,8);m.ph+=Math.min(d*5,.5)}m.amp+=((go>.1?1:0)-m.amp)*Math.min(1,rdt*6);
      const c=col(f.shirt),e=big*(f.age<5?.6:f.age<14?.8:1),w=!f.in&&go<.05&&((T*.13+m.id)%1)<.12?6:0;putBody('astro',[m.x,gy(m.x,m.y)+Math.abs(Math.sin(m.ph*.5))*.26*m.amp*e,m.y,m.yaw,e,Math.sin(m.ph)*m.amp*.8,w,m.id,c[0],c[1],c[2],0,.95,.96,.97,0,1,1,1,0])}}
  starMoon(T,lod);
  for(const o of M.shots){if(o.st!=='down')continue;const p=MSP[o.p]||MSP[0],s=M.sites.find(q=>q.key===o.key),j=(s?s.n:0)%M.LAND.length,[x,y]=siteOff(s||{x:p[0],y:p[1]},M.LAND[j]);if(!nearBy(x,y,10))continue;const q=clamp(o.t/M.DOWN,0,1),h=30*Math.pow(1-q,1.7),k=Math.min(1.15,lod),g=gy(x,y);
    put(lists,'lander',x,g+h,y,j*1.1,k,k,k,0,ONE,1);if(q<.97)flameAt(x,g+h+.02,y,.55*k,T,.7);if(h<4)for(let a=0;a<14;a++){const b=a/14*6.283,R=.5+((T*1.3+hash(a))%1)*2.6;sprite(x+Math.cos(b)*R,g+.12,y+Math.sin(b)*R,.5+R*.2,[.66,.65,.62],.5*(1-R/3.2)*(1-h/4),0,0)}glows.push([x,g+Math.min(3,h+.4),y,1.6*(1-q*.5)])}}
function moonAir(){ // no air, so a black sky and hard light. One sunrise to the next takes a month, and the side with the bases always has some sun
  const x=wx(W/2+70*Math.sin(S.day*2*Math.PI/29.5+S.time/24*.2)+46),u=(96-HH)/RAD,s=1/Math.cosh(u),t=Math.tanh(u),a=wd(x-B.x)/RAD/2,sa=Math.sin(a),ca=Math.cos(a),q=1-2*sa*sa,sun=[s*2*sa*ca,t*B.t+s*B.s*q,t*B.s-s*B.t*q];
  const pl=new Float32Array(LIGHTS*4);let n=0;for(const g of glows){if(n>=LIGHTS)break;const b=bend(g[0],g[1],g[2]);pl.set([b[0],b[1],b[2],g[3]],n*4);n++}
  Object.assign(E,{sun,sunC:[1.08,1.03,.95],sky:[.25,.26,.30],gnd:[.17,.17,.18],top:[.01,.014,.036],bot:[.01,.014,.036],haze:[0,0,0],pl,snow:0,night:.75,wind:0,cap:99,leaf:[1,1,1],shK:.92*sstep(-.02,.15,sun[1])})}
function frameMoon(rdt,w,h){
  aim(rdt);turnNo++;A.particles.length=0;gatherMoon(rdt);moonAir();upload();moonLand(6);const all=mChunks.filter(c=>c.land),seenC=all.filter(chunkSeen),R=Math.min(76,viewRadius());
  gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.depthMask(true);let p;
  if(Q.shadow){shadowTarget(Q.shadow);if(Q.shadow&&cam.z>3&&(frameNo%Q.skip===0||trip)){sunView();const near=all.filter(c=>{const q=chunkBall(c);return Math.hypot(q[0],q[2])<R+q[3]*.8&&q[1]>-B.r});
    gl.bindFramebuffer(gl.FRAMEBUFFER,shFb);gl.viewport(0,0,shSize,shSize);gl.clearColor(1,1,1,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.enable(gl.CULL_FACE);gl.cullFace(gl.BACK);
    p=use(P.landD);common(p);drawLand(p,near);drawCaps(P.capD);p=use(P.propD);common(p);drawLists(p,lists);p=use(P.bodyD);common(p);drawBodies(p,false);gl.bindFramebuffer(gl.FRAMEBUFFER,null)}}else if(!shTex)shadowTarget(16);
  gl.viewport(0,0,w,h);gl.clearColor(0,0,0,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.disable(gl.CULL_FACE);gl.depthMask(false);p=use(P.sky);gl.uniform3fv(p.u.uA,E.top);gl.uniform3fv(p.u.uBt,E.bot);space(p.u);attrs(p,{aQ:[quad,2,5126,false,0,0,0]});gl.drawArrays(gl.TRIANGLES,0,6);if(!trip)orb();
  gl.depthMask(true);gl.enable(gl.CULL_FACE);gl.cullFace(gl.BACK);p=use(P.moon);common(p);gl.bindTexture(gl.TEXTURE_2D,mTex);drawLand(p,seenC);drawCaps(P.cap);
  p=use(P.prop);common(p);drawLists(p,lists);p=use(P.body);common(p);drawBodies(p,false);
  gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);p=use(P.prop);common(p);drawLists(p,ghosts);gl.depthMask(false);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.disable(gl.CULL_FACE);
  if(sprN){p=use(P.spr);common(p);gl.bindBuffer(gl.ARRAY_BUFFER,sprBuf);gl.bufferData(gl.ARRAY_BUFFER,spr.subarray(0,sprN*12),gl.DYNAMIC_DRAW);attrs(p,iset({aQ:[quad,2,5126,false,0,0,0]},sprBuf,0));inst(6,sprN)}
  if(trip)orb();gl.depthMask(true);gl.disable(gl.BLEND);
  const dpr=A.dpr;ctx.setTransform(dpr,0,0,dpr,0,0);ctx.globalAlpha=1;ctx.clearRect(0,0,CWp,CHp);labelBox.length=0;if(trip)return;
  for(const s of A.moon.sites){const q=project(s.x+.5,gy(s.x,s.y)+2.1*clamp(9/cam.z,1,1.7),s.y+.5);if(!q||q[0]<-60||q[0]>CWp+60||q[1]<-20||q[1]>CHp+20)continue;let y=q[1]-22;if(cam.z<9)for(let e=0;e<6;e++){const o=labelBox.find(o=>Math.abs(o.x+o.w/2-q[0])<o.w&&Math.abs(o.y-y)<22);if(!o)break;y=o.y-23}labelBox.push({...tag(s.name+(s.folk.length?': '+s.folk.length:''),q[0],y,s.col),site:s})}
  orbLabel()}
function tapMoon(sx,sy){const on=m=>labelBox.find(q=>sx>=q.x-m&&sx<=q.x+q.w+m&&sy>=q.y-m&&sy<=q.y+q.h+m);let l=on(0);if(l)return{site:l.site};let b=null,bd=1e9;
  for(const s of A.moon.sites){const q=project(s.x+.5,gy(s.x,s.y)+.4,s.y+.5);if(!q)continue;const d=Math.hypot(q[0]-sx,q[1]-sy);if(d<bd){bd=d;b=s}}if(b&&bd<Math.max(34,cam.z*5.5))return{site:b};l=on(8);return l?{site:l.site}:null}
let lost=false;
function frame(rdt,na){
  if(lost||gl.isContextLost())return;
  frameNo++;calls=tris=0;CWp=A.CW;CHp=A.CH;E.T=A.time();
  const ratio=Math.min(Q.ratio,A.rawDpr),w=Math.max(1,Math.round(CWp*ratio)),h=Math.max(1,Math.round(CHp*ratio));if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h}
  syncWorld(rdt);afar(rdt);if(moonOn){frameMoon(rdt,w,h);return}
  let sx=0,sy=0;if(S.shake>0){S.shake-=rdt;sx=rnd(-1,1)*S.shake*.4;sy=rnd(-1,1)*S.shake*.4}
  aim(rdt,sx,sy);turnNo++;const fires=gather(rdt,na);air(rdt,na,fires);upload();
  const seenC=chunks.filter(chunkSeen),far=cam.z<4?0:cam.z<6?1:cam.z<11?2:3,R=Math.min(76,viewRadius());ensure(seenC,frameNo>3);paintLand(frameNo<3?60:5);
  gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.depthMask(true);
  if(Q.shadow){shadowTarget(Q.shadow);
    if(Q.shadow&&cam.z>3&&(frameNo%Q.skip===0||frameNo<3)){sunView();const near=chunks.filter(c=>{const p=chunkBall(c);return Math.hypot(p[0],p[2])<R+p[3]*.8&&p[1]>-B.r});ensure(near);
      gl.bindFramebuffer(gl.FRAMEBUFFER,shFb);gl.viewport(0,0,shSize,shSize);gl.clearColor(1,1,1,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.enable(gl.CULL_FACE);gl.cullFace(gl.BACK);
      let p=use(P.landD);common(p);drawLand(p,near.filter(c=>c.hi>.6));p=use(P.propD);common(p);drawStatic(p,near,cam.z>=9?['pine','leaf','bush','rock','stump','deck','arch']:['pine','leaf'],Math.min(far,cam.z<11?1:2));drawLists(p,lists,n=>n==='flame',cam.z<26);
      if(cam.z>=8){p=use(P.bodyD);common(p);drawBodies(p,cam.z<26)}gl.bindFramebuffer(gl.FRAMEBUFFER,null)}}
  else if(!shTex)shadowTarget(16);
  gl.viewport(0,0,w,h);gl.clearColor(0,0,0,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  gl.disable(gl.CULL_FACE);gl.depthMask(false);let p=use(P.sky);gl.uniform3fv(p.u.uA,E.top);gl.uniform3fv(p.u.uBt,E.bot);space(p.u);attrs(p,{aQ:[quad,2,5126,false,0,0,0]});gl.drawArrays(gl.TRIANGLES,0,6);if(!trip){orb();if(!hopping)farOrb(rdt)}gl.depthMask(true);
  gl.enable(gl.CULL_FACE);gl.cullFace(gl.BACK);
  p=use(P.land);common(p);drawLand(p,seenC);
  p=use(P.prop);common(p);
  const ruined=melted.r>0||melted.m>0;if(skirt.n&&ruined){p=use(P.pole);common(p);attrs(p,mset(skirt.b));gl.drawArrays(gl.TRIANGLES,0,skirt.n);calls++;tris+=skirt.n/3;p=use(P.prop);common(p)}
  else if(skirt.n){attrs(p,iset(mset(skirt.b),oneInst,0));if(p.u.uSnowP)gl.uniform1f(p.u.uSnowP,0);inst(skirt.n,1);if(p.u.uSnowP)gl.uniform1f(p.u.uSnowP,.85)}
  drawStatic(p,seenC,cam.z>=12?STATIC:STATIC.filter(n=>n!=='tuft'&&n!=='flower'&&(cam.z>=6||n!=='berry')&&(cam.z>=4||n!=='bush'&&n!=='rock'&&n!=='stump'&&n!=='junk')&&(cam.z>=1.9||n!=='pine'&&n!=='leaf')),far);drawLists(p,lists,null,cam.z<7);
  p=use(P.body);common(p);drawBodies(p,cam.z<16);
  gl.enable(gl.BLEND);gl.blendFuncSeparate(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA,gl.ONE,gl.ONE);
  p=use(P.water);common(p);const wide=cam.z<5;gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,wide?waterIdx3:waterIdx);for(const c of seenC)if(c.wn){const n=wide?waterN3:c.wn;attrs(p,{aP:[wide?c.wide:c.water,4,5126,false,16,0,0]});gl.drawElements(gl.TRIANGLES,n,gl.UNSIGNED_SHORT,0);calls++;tris+=n/3}
  gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.depthMask(false);
  if(lineN){gl.disable(gl.CULL_FACE);p=use(P.line);common(p);gl.bindBuffer(gl.ARRAY_BUFFER,lineBuf);gl.bufferData(gl.ARRAY_BUFFER,line.subarray(0,lineN*8),gl.DYNAMIC_DRAW);attrs(p,{aP:[lineBuf,3,5126,false,32,0,0],aC:[lineBuf,4,5126,false,32,12,0],aD:[lineBuf,1,5126,false,32,28,0]});gl.drawArrays(gl.TRIANGLES,0,lineN);calls++;gl.enable(gl.CULL_FACE)}
  gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);gl.depthMask(true);p=use(P.prop);common(p);drawLists(p,ghosts);gl.depthMask(false);
  gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.disable(gl.CULL_FACE);
  if(sprN){p=use(P.spr);common(p);gl.bindBuffer(gl.ARRAY_BUFFER,sprBuf);gl.bufferData(gl.ARRAY_BUFFER,spr.subarray(0,sprN*12),gl.DYNAMIC_DRAW);attrs(p,iset({aQ:[quad,2,5126,false,0,0,0]},sprBuf,0));inst(6,sprN)}
  falling();if(trip)orb();else if(hopping)farOrb(rdt);gl.depthMask(true);gl.disable(gl.BLEND);
  overlay(rdt,na);
}
function space(u){ // the stars belong to the world, so they slide by as it is spun
  gl.uniform1f(u.uSp,moonOn?1:C.sp);if(C.sp<=0&&!moonOn)return;const v=(n,a,k=1)=>gl.uniform3f(u[n],a[0]*k,a[1]*k,a[2]*k),l=B.x/RAD,cl=Math.cos(l),sl=Math.sin(l),h=moonOn?[0,0,0]:v3mix([.34,.60,1],[.16,.26,.62],E.night);
  v('uFw',C.f);v('uRx',C.r,CWp/2/C.F);v('uUy',C.u,CHp/2/C.F);v('uE',[-C.px,-B.r-C.py,-C.pz],1/B.r);v('uHaloC',h);v('uM0',[-sl,B.s*cl,-B.t*cl]);v('uM1',[cl,B.s*sl,-B.t*sl]);v('uM2',[0,B.t,B.s])}
function falling(){
  const wet=S.weather==='rain'||S.weather==='storm',snow=S.weather==='snow',vis=1-sstep(.05,.7,C.sp);if(!wet&&!snow&&!A.clouds.length)return;
  const p=use(P.fall),u=p.u;common(p);attrs(p,{aQ:[quad,2,5126,false,0,0,0],iA:[rainBuf,4,5126,false,16,0,1]});
  const k=Math.max(.5,C.dist/22),dim=1-E.night*.45;
  const go=(c,b,v,len,wid,sn,top,q,n)=>{gl.uniform3f(u.uC,...c);gl.uniform3f(u.uB,...b);gl.uniform3f(u.uV,...v);gl.uniform1f(u.uLen,len);gl.uniform1f(u.uWid,wid);gl.uniform1f(u.uSn,sn);gl.uniform1f(u.uRound,sn);gl.uniform1f(u.uNear,C.dist*.62);gl.uniform1f(u.uTop,top);gl.uniform4f(u.uCol,...q);inst(6,n)};
  if((wet||snow)&&vis>0){const b=[24*k,15*k,30*k],c=[-C.f[0]*3*k,5*k,-C.f[2]*3*k];
    if(snow)go(c,b,[.02,-.11,.015],0,.06*k,1,0,[.96*dim,.98*dim,dim,.95*vis],600);else go(c,b,[.05,S.weather==='storm'?-1.5:-1.2,.02],.75*k,.013*k,0,0,[.75*dim,.84*dim,dim,.5*vis],S.weather==='storm'?600:360)}
  for(const c of A.clouds)go([c.x,2.6,c.y],[c.r*1.9,5.2,c.r*1.9],[0,-1.6,0],.5,.016*Math.max(1,16/cam.z),0,1,[.72*dim,.84*dim,dim,.6*clamp(c.t/1.5,0,1)],150);
}

// ---------- names, thought bubbles and progress bars, drawn flat on top ----------
const labelBox=[];
function overlay(rdt,na){
  const dpr=A.dpr;ctx.setTransform(dpr,0,0,dpr,0,0);ctx.globalAlpha=1;ctx.clearRect(0,0,CWp,CHp);if(trip&&!A.doom.boom)return;const z=cam.z,T=A.time();
  for(const b of bubbles){const p=project(b.x,b.h,b.y);if(!p||p[0]<-20||p[1]<-20||p[0]>CWp+20||p[1]>CHp+20)continue;const k=C.F/p[2],X=p[0],Y=p[1];
    if(b.bar!==undefined){if(z<9)continue;const w=Math.max(14,k*.8);ctx.fillStyle='rgba(0,0,0,.55)';ctx.fillRect(X-w/2,Y-2,w,5);ctx.fillStyle='#ffd166';ctx.fillRect(X-w/2,Y-2,w*b.bar,5)}
    else if(b.ic==='end')A.drawDrop(X,Y,clamp(k*.2,5,11),'#3fa9f5');
    else if(b.ic==='z'){const q=(T*.8+b.id%3*.3)%1;ctx.globalAlpha=1-q;ctx.fillStyle='#fff';ctx.font=`600 ${Math.round(clamp(k*.32,10,22))}px Fredoka, sans-serif`;ctx.textAlign='center';ctx.fillText('z',X+k*.12,Y-q*k*.4);ctx.globalAlpha=1}
    else{const r=clamp(k*.16,6,15);ctx.fillStyle='rgba(255,255,255,.94)';ctx.beginPath();ctx.arc(X,Y-r,r,0,7);ctx.fill();ctx.beginPath();ctx.arc(X-r*.5,Y+r*.25,r*.28,0,7);ctx.fill();
      if(b.ic==='drop')A.drawDrop(X,Y-r+.5,r*.6,'#2f8fe0');else if(b.ic==='food'){ctx.fillStyle='#b5523b';ctx.beginPath();ctx.ellipse(X,Y-r,r*.55,r*.36,.5,0,7);ctx.fill()}else{ctx.strokeStyle='#5bb7ff';ctx.lineWidth=Math.max(1.4,r*.2);ctx.beginPath();for(let q=0;q<3;q++){const a=q*Math.PI/3;ctx.moveTo(X-Math.cos(a)*r*.55,Y-r-Math.sin(a)*r*.55);ctx.lineTo(X+Math.cos(a)*r*.55,Y-r+Math.sin(a)*r*.55)}ctx.stroke()}}}
  labelBox.length=0;ctx.font='600 14px Fredoka, system-ui, sans-serif';ctx.textAlign='center';
  if(z<8&&S.lands&&S.showLands!==false)for(const L of S.lands){const M=A.members(L);if(!M.length)continue;let x=0,y=0,k=0;const f0=M[0].c%W;for(const t of M){const w=1+t.stage*2;x+=(f0+wd(t.c%W-f0)+.5)*w;y+=(((t.c/W)|0)+.5)*w;k+=w}x=wx(x/k);y/=k;const p=project(x,Math.max(0,gy(x,y)),y);if(!p)continue;
    const s=Math.round(clamp(13+M.length*1.2+z,16,26));ctx.font=`600 ${s}px Fredoka, system-ui, sans-serif`;const w=ctx.measureText(L.name).width+8,X=p[0]-w/2,Y=p[1]-s*.6;if(X>CWp||X+w<0||Y>CHp||Y<-30)continue;
    labelBox.push({x:X,y:Y,w,h:s*1.2,t:A.townById(L.cap)||M[0],land:L});ctx.lineJoin='round';ctx.lineWidth=5;ctx.strokeStyle='rgba(12,26,22,.8)';ctx.strokeText(L.name,p[0],Y+s*.95);ctx.fillStyle=L.col;ctx.fillText(L.name,p[0],Y+s*.95);ctx.fillStyle='rgba(255,255,255,.35)';ctx.fillText(L.name,p[0],Y+s*.95)}
  const rank=t=>(A.isCapital(t)?1e4:0)+t.stage*1e3+t.pop;
  for(const t of A.towns.slice().sort((a,b)=>rank(b)-rank(a))){if(!t.founded)continue;const cap=A.isCapital(t);if(z<4&&!t.stage||z<2.4&&!cap&&S.lands&&S.lands.length)continue;const x=t.c%W+.5,y=((t.c/W)|0)+.5,p=project(x,gy(x,y)+1.75*clamp(9/z,1,1.7),y);if(!p)continue;
    const fs=t.stage===2?15:t.stage?14:13;ctx.font=`600 ${fs}px Fredoka, system-ui, sans-serif`;
    const e=cap?15:0,w=ctx.measureText(t.name).width+14+e,X=p[0]-w/2,Y=p[1]-22;if(X>CWp||X+w<0||Y>CHp||Y<-22)continue;if(z<9&&labelBox.some(q=>X<q.x+q.w+4&&X+w+4>q.x&&Y<q.y+q.h+2&&Y+22>q.y))continue;
    labelBox.push({x:X,y:Y,w,h:20,t});ctx.fillStyle='rgba(22,48,43,.82)';A.rr(ctx,X,Y,w,20,8);ctx.fill();ctx.fillStyle=A.flagCol(t);ctx.fillRect(X+7,Y+17,w-14,1.5);
    if(cap){ctx.fillStyle='#ffd84a';ctx.beginPath();const a=X+6,b=Y+5;ctx.moveTo(a,b+9);ctx.lineTo(a-1,b+1);ctx.lineTo(a+3,b+4.5);ctx.lineTo(a+6,b);ctx.lineTo(a+9,b+4.5);ctx.lineTo(a+13,b+1);ctx.lineTo(a+12,b+9);ctx.fill()}
    ctx.fillStyle='#fff';ctx.fillText(t.name,p[0]+e/2,Y+14.5);
    if(A.wf(t)[t.c]===Infinity)A.drawDropScreen(X+w+10,Y+10,Math.max(7,Math.min(12,z*.35)),'#ff6b5b',true);if(t.bulb>0)A.drawBulb(X-12,Y+10,9)}
  if(z>=11&&!A.doom.boom)for(const r of A.ruins.shown()){const x=r.c%W+.5,y=((r.c/W)|0)+.5,p=project(x,gy(x,y)+1.2,y);if(!p||p[0]<-60||p[0]>CWp+60||p[1]<-20||p[1]>CHp+20)continue;
    const n=A.ruins.title(r);ctx.font='500 13px Fredoka, system-ui, sans-serif';const w=ctx.measureText(n).width,X=p[0]-w/2,Y=p[1]-16;if(labelBox.some(q=>X<q.x+q.w+4&&X+w+4>q.x&&Y<q.y+q.h+2&&Y+18>q.y))continue;
    labelBox.push({x:X,y:Y,w,h:18,ruin:r});ctx.lineJoin='round';ctx.lineWidth=3.5;ctx.strokeStyle='rgba(20,32,26,.6)';ctx.strokeText(n,p[0],Y+13);ctx.fillStyle='rgba(228,232,214,.9)';ctx.fillText(n,p[0],Y+13)}
  if(S.showLands!==false&&z>=2.6&&!A.doom.boom)for(const r of A.borders.spots()){const x=r.spot%W+.5,y=((r.spot/W)|0)+.5,p=project(x,gy(x,y)+1.9*clamp(9/z,1,1.7),y);if(!p||p[0]<-20||p[0]>CWp+20||p[1]<-20||p[1]>CHp+20)continue;
    A.drawTieMark(p[0],p[1]-14,r.g&&r.g.k==='meet'?'':r.st,z<7?.85:1);labelBox.push({x:p[0]-15,y:p[1]-29,w:30,h:30,tie:r})}
  orbLabel();farLabel();
  if(S.flash>0){ctx.fillStyle=`rgba(255,255,240,${S.flash})`;ctx.fillRect(0,0,CWp,CHp);S.flash=Math.max(0,S.flash-rdt*2.2)}
}
function tap(sx,sy){ // what is under a finger: {person} or {town} or null
  if(orbAt&&Math.hypot(sx-orbAt[0],sy-orbAt[1])<orbAt[2]+12)return{orb:true};if(farAt&&!moonOn&&Math.hypot(sx-farAt[0],sy-farAt[1])<farAt[2]+13)return{far:true};if(moonOn)return tapMoon(sx,sy);
  const onLabel=m=>labelBox.find(q=>sx>=q.x-m&&sx<=q.x+q.w+m&&sy>=q.y-m*1.6&&sy<=q.y+q.h+m);let lab=onLabel(0);if(lab)return lab.tie?{tie:lab.tie}:lab.ruin?{ruin:lab.ruin}:{town:lab.t};
  const pr=cam.z<6?Math.max(8,cam.z*3):Math.max(26,cam.z*.5),vr=Math.max(30,cam.z*.9);let best=null,bd=pr;
  for(const p of A.people){if(p.act==='sleep'&&p.inHouse)continue;const m=seen.get(p.id);if(!m)continue;const q=project(m.x,m.h+.35,m.y);if(!q)continue;let d=Math.hypot(q[0]-sx,q[1]-sy);if(p.trip&&m.cart)for(const e of[m.mule,m.cart]){if(!e)continue;const c=project(e.x,walkY(e.x,e.y)+.3,e.y);if(c)d=Math.min(d,Math.hypot(c[0]-sx,c[1]-sy))}if(d<bd&&!hidden(m.x,m.h+.5,m.y)){bd=d;best=p}}
  lab=bd>14&&onLabel(7);if(lab)return lab.tie?{tie:lab.tie}:lab.ruin?{ruin:lab.ruin}:{town:lab.t};
  let vt=null,vd=vr;for(const t of A.towns){const x=t.c%W+.5,y=((t.c/W)|0)+.5,q=project(x,gy(x,y)+.3,y);if(!q)continue;const d=Math.hypot(q[0]-sx,q[1]-sy);if(d<vd&&!hidden(x,gy(x,y)+.8,y)){vd=d;vt=t}}
  if(best&&(!vt||bd<=vd))return{person:best};if(vt)return{town:vt};
  const g=pick(sx,sy),r=g[3]&&A.ruins.near(g[0],g[1]);return r?{ruin:r}:null;
}

// phones drop the 3D context when the app sleeps: build it again when it comes back
canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();lost=true});
function reset(){enabled.fill(0);div.fill(0);shTex=null;for(const s of[lists,ghosts,bodies])for(const n in s)s[n].b=null;mChunks=null;mTex=eTex=bTex=capIdx=null;for(const c of mCaps||[])c.b=null;mFresh=eFresh=true}
canvas.addEventListener('webglcontextrestored',()=>{if(getGL()){reset();build();lost=false}});
try{build();aim(0)}catch(e){if(globalThis.console)console.warn('3D view unavailable',e);return null}
return {travel,hop(v){hopping=v;hop=0},look(L){if(L===SKIN)return;SKIN=L;PAL=L.pal;ePxT=-99},get moon(){return moonOn},get trip(){return !!trip},whole:()=>{CWp=A.CW;CHp=A.CH;return out()},frame,pick,pan,hold,heightAt,depthAt,project,tap,clampCam,setLevel,pace,Q,DEF_YAW,DEF_PITCH,MIN_PITCH,MAX_PITCH,all(){topoAll=true;C.first=true;seen.clear();routeT=0},aim,
  freeze(on){frozen=on?vh.slice():null},gy:(x,y)=>gyFrom(vh,x,y),floor:walkY,labels:labelBox,stats:()=>({calls,tris,level:Q.level,sprites:sprN}),setSize(w,h){CWp=w;CHp=h},get lost(){return lost},snapLight(){snowK=S.weather==='snow'?1:0;wxK=S.weather==='storm'?1:S.weather==='rain'?.65:snowK*.35}};
};
