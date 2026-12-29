// Moving a world between the web page and the Android app, by copy and paste.
// A world code is the save itself, squeezed and written as plain text. game.js hands over what this needs (G).
globalThis.PVMove=G=>{
'use strict';
const APP=globalThis.PVApp||null; // only inside the Android app
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const to64=u=>{let s='';for(let i=0;i<u.length;i+=0x8000)s+=String.fromCharCode.apply(null,u.subarray(i,i+0x8000));return btoa(s)};
const from64=s=>{const b=atob(s),u=new Uint8Array(b.length);for(let i=0;i<b.length;i++)u[i]=b.charCodeAt(i);return u};
const pipe=async(u,through)=>new Uint8Array(await new Response(new Blob([u]).stream().pipeThrough(through)).arrayBuffer());

async function worldCode(){
  const raw=new TextEncoder().encode(JSON.stringify(G.serialize()));
  return globalThis.CompressionStream?'PV1:'+to64(await pipe(raw,new CompressionStream('gzip'))):'PV0:'+to64(raw);
}
async function readCode(text){
  const m=/PV([01]):([A-Za-z0-9+/=\s]+)/.exec(text||'');if(!m)return null;
  try{let u=from64(m[2].replace(/\s+/g,''));if(m[1]==='1')u=await pipe(u,new DecompressionStream('gzip'));
    const d=JSON.parse(new TextDecoder().decode(u));
    return d&&d.v&&d.S&&d.arr&&Array.isArray(d.towns)&&Array.isArray(d.people)&&Array.isArray(d.animals)?d:null}catch(_){return null}
}
// If the pasted world won't open, the world that was open goes back exactly as it was.
async function openWorld(d){
  const before=G.started()?JSON.stringify(G.serialize()):null;let ok=false;
  try{await G.prepare(d);ok=G.deserialize(d)}catch(_){}
  if(!ok){if(before){const b=JSON.parse(before);await G.prepare(b);G.deserialize(b)}return false}
  G.opened();return true;
}

let state=null; // what the panel shows: {text, box, ro, world}
function draw(el){
  if(!el)return;
  const m=state||{},show=s=>{state=s;draw(el)};
  el.innerHTML=`${G.started()?'<button data-mv="copy">Copy my world</button>':''}<button data-mv="bring">${G.started()?'Bring a world here':'Bring a World Here'}</button>
    ${m.text?`<p style="flex-basis:100%">${esc(m.text)}</p>`:''}
    ${m.box!==undefined?`<textarea id="mvBox" aria-label="World code" ${m.ro?'readonly':'placeholder="Paste your world here"'}></textarea>`:''}
    ${m.world?'<button data-mv="go" class="on">Open this world</button><button data-mv="no">Cancel</button>':''}`;
  const box=el.querySelector('#mvBox');if(box)box.value=m.box;
  const FAIL='That world could not be opened here.'+(APP?' The app may need an update first.':'')+(G.started()?' Yours is unchanged.':'');
  const got=async t=>{const d=await readCode(t);
    if(!d)return show({box:'',text:t?'That isn\'t a whole world code. Copy your world again, then paste it here.':'Paste your world below.'});
    if(!G.hasWorld())return await openWorld(d)?void(state=null):show({box:'',text:FAIL});
    show({world:d,text:`Found day ${(d.S.day|0)+1} with ${d.people.length} people. Opening it replaces the world you have here.`})};
  const act={
    async copy(){const code=await worldCode();let ok=false;
      try{if(APP)ok=APP.copy(code);else{await navigator.clipboard.writeText(code);ok=true}}catch(_){}
      if(ok)return show({text:APP?'Your world is copied. On the web version, open World and tap Bring a world here.':'Your world is copied. Now open the Pocket Valley app and tap Bring a world here.'});
      show({box:code,ro:true,text:'Select all of this and copy it, then paste it in the other Pocket Valley.'});const x=el.querySelector('#mvBox');x.focus();x.select()},
    bring:()=>APP?got(APP.paste()):show({box:'',text:'Paste your world below.'}),
    async go(){const d=state.world;if(await openWorld(d))state=null;else show({box:'',text:FAIL})},
    no:()=>show(null)};
  for(const b of el.querySelectorAll('[data-mv]'))b.onclick=()=>act[b.dataset.mv]();
  if(m.text&&el.lastElementChild.scrollIntoView)el.lastElementChild.scrollIntoView({block:'nearest'}); // on a small screen the answer can land below the edge
  if(box&&!m.ro)box.oninput=()=>{if(box.value.trim())got(box.value)};
}
return {APP,worldCode,readCode,openWorld,draw,get busy(){return !!state},reset(){state=null},
  sheet:()=>`<h4>Move this world</h4><p>Take this world to ${APP?'the web version':'the Android app'}, or bring one here.</p><div class="seg" id="mvW"></div>`};
};
