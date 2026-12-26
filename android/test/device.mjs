// Drives the real app on an emulator that has no connection: adb for taps and buttons, the WebView's debug port to look inside.
//   node android/test/device.mjs v1-debug.apk v2-debug.apk shots/
import {execFileSync as run} from 'node:child_process';
import fs from 'node:fs';import zlib from 'node:zlib';
const [v1,v2,shots]=process.argv.slice(2),PKG='com.pocketvalley.app';let bad=0;
const adb=(...a)=>run('adb',a,{maxBuffer:1e9}).toString(),sh=c=>adb('shell',c),wait=ms=>new Promise(r=>setTimeout(r,ms));
const ok=(n,v,x='')=>{console.log(v?'pass':'FAIL',n,x);if(!v&&++bad<5)try{shot('fail-'+bad)}catch(_){}};
const until=async(f,ms=30000)=>{const t=Date.now();for(;;){let v;try{v=await f()}catch(_){}if(v)return v;if(Date.now()-t>ms)return v;await wait(400)}};
const shot=n=>fs.writeFileSync(`${shots}/${n}.png`,run('adb',['exec-out','screencap','-p'],{maxBuffer:1e9}));
const pid=()=>{try{return sh(`pidof ${PKG}`).trim()}catch(_){return ''}};
const world=()=>{try{return JSON.parse(adb('exec-out','run-as',PKG,'cat','files/world.json'))}catch(_){return null}};
const front=()=>/ResumedActivity.*com\.pocketvalley\.app/.test(sh('dumpsys activity activities'));
let ws,seq=0,errs=[];const calls=new Map();
async function look(){ // connect to the page inside the app
  if(ws)try{ws.close()}catch(_){}
  const p=await until(pid);adb('forward','tcp:9333',`localabstract:webview_devtools_remote_${p}`);
  const t=await until(async()=>(await (await fetch('http://127.0.0.1:9333/json')).json()).find(t=>/index\.html/.test(t.url)),60000);
  if(!t)throw Error('no page in the app');
  ws=new WebSocket(t.webSocketDebuggerUrl);await new Promise((r,j)=>{ws.onopen=r;ws.onerror=j});
  ws.onmessage=m=>{const d=JSON.parse(m.data);if(d.id){calls.get(d.id)?.(d);calls.delete(d.id)}else if(d.method==='Runtime.exceptionThrown'){const x=d.params.exceptionDetails.exception?.description||d.params.exceptionDetails.text;errs.push(x);if(errs.length<4)console.log('Error in the page:',x)}};
  ws.onclose=e=>{if(e.target===ws){console.log('Error: the page closed its debug line, app is',pid()||'gone');for(const f of calls.values())f({error:{message:'page closed'}});calls.clear()}};
  await cdp('Runtime.enable');await until(()=>js('!!globalThis.__pv'),60000);await draw(false);
}
const cdp=(method,params={})=>new Promise((r,j)=>{const id=++seq;setTimeout(()=>j(Error('no answer from the page: '+(params.expression||method).slice(0,90))),45000).unref();calls.set(id,d=>d.error?j(Error(d.error.message)):r(d.result));ws.send(JSON.stringify({id,method,params}))});
const js=async e=>{const r=await cdp('Runtime.evaluate',{expression:e,awaitPromise:true,returnByValue:true});if(r.exceptionDetails)throw Error(r.exceptionDetails.exception?.description||r.exceptionDetails.text);return r.result.value};
async function tap(sel){ // a real touch on the screen, where the page says the thing is
  const at=await js(`(()=>{const e=document.querySelector(${JSON.stringify(sel)});if(!e)return null;e.scrollIntoView({block:'center'});const r=e.getBoundingClientRect();return [(r.left+r.width/2)*devicePixelRatio,(r.top+r.height/2)*devicePixelRatio]})()`);
  if(!at)throw Error('nothing to tap: '+sel);await wait(300);
  const o=await until(()=>{try{return offset()}catch(_){}});if(!o)throw Error('cannot see where the page is');if(process.env.SHOW)console.log('info: tap',sel,at,o);sh(`input tap ${Math.round(at[0]+o[0])} ${Math.round(at[1]+o[1])}`);await wait(900);
}
function offset(){ // where the page starts on the screen, below the status bar
  const m=/android\.webkit\.WebView\{[^}]*? (\d+),(\d+)-\d+,\d+/.exec(sh(`dumpsys activity ${PKG}/.MainActivity`));
  if(!m)throw Error('cannot see where the page is');return [+m[1],+m[2]]}
// what the page itself saw of the last taps, and how long one drawn frame takes
const listen=()=>js(`if(!window.seen){window.seen=[];for(const t of ['pointerdown','pointerup','pointercancel','contextmenu','click'])addEventListener(t,e=>{seen.push(t+' '+Math.round(performance.now()-e.timeStamp)+'ms late on '+(e.target.id||e.target.dataset?.s||e.target.tagName));if(seen.length>12)seen.shift()},true)}`);
const frameMs=()=>js('new Promise(r=>{let n=0,t=performance.now();const f=()=>{n++;const d=performance.now()-t;d<4000?requestAnimationFrame(f):r(Math.round(d/n))};requestAnimationFrame(f)})');
// The emulator draws with its processor, near a second a frame, which leaves no time to answer taps. So drawing is
// switched off while the test taps around (the game itself runs as usual) and back on for every picture.
const draw=on=>js(`(()=>{const g=document.getElementById('g').getContext('webgl'),x=g&&g.getExtension('ANGLE_instanced_arrays');if(!g)return;
  for(const [o,n] of [[g,'drawElements'],[g,'drawArrays'],[x,'drawArraysInstancedANGLE'],[x,'drawElementsInstancedANGLE']])if(o)${on}?delete o[n]:o[n]=()=>{}})()`);
const pic=async(n,ms=5000)=>{await draw(true);await wait(ms);shot(n);await draw(false);await wait(1500)};
const start=()=>{sh(`am start -W -n ${PKG}/.MainActivity`)},key=k=>{sh(`input keyevent ${k}`)};
const day=()=>js('__pv.S.day*24+__pv.S.time');
function stuck(){ // what the phone's clipboard is doing when it never answers
  try{adb('root');adb('wait-for-device');for(const p of ['system_server',PKG]){const t=sh(`debuggerd -j $(pidof ${p})`);
    for(const b of t.split(/\n\n/))if(/lipboard/.test(b))console.log('info: stuck in '+p+'\n'+b.split('\n').slice(0,16).map(l=>'info:  '+l.trim()).join('\n'))}}catch(e){console.log('info: no trace',e.message)}}
// a phone drawn in software answers taps late, so checks wait for things to happen
const soon=e=>until(()=>js(e),25000),away=()=>until(()=>!front(),25000);

adb('install','-r',v1);sh('logcat -c');
ok('asks for no permissions',!/android\.permission\.INTERNET/.test(sh(`dumpsys package ${PKG}`)));
let online=true;try{sh('ping -c1 -W2 8.8.8.8')}catch(_){online=false}ok('phone is offline',!online);
start();await look();await pic('1-start',8000);
ok('opens offline',await js('document.getElementById("start").style.display!=="none"'));
ok('draws in 3D',await js('__pv.in3()'),await js('navigator.userAgent.match(/Chrome.[0-9.]+/)[0]'));
ok('has its own font',await js('document.fonts.load("600 16px Fredoka").then(f=>f.length>0&&f[0].status==="loaded")'));
ok('offers to bring a world',await js('!!document.querySelector("#mvS [data-mv=bring]")'));

await listen();await draw(true);console.log('info: one frame on the start screen takes',await frameMs(),'ms');await draw(false);await wait(1500);console.log('info: and without drawing',await frameMs(),'ms');
await tap('#scen [data-s=valley]');await wait(3000);console.log('info: the page saw',await js('seen.join(", ")')||'nothing');ok('a world starts',await soon('__pv.people.length>0&&document.getElementById("start").style.display==="none"'));
const t0=await day();ok('time moves',await until(async()=>await day()>t0));await pic('2-valley',8000);
await js('window.samepage=1');

await tap('#bMenu');ok('World sheet opens',await soon('document.getElementById("sheet").classList.contains("open")'));await pic('3-world-sheet');
key(4);ok('back closes the sheet',await soon('!document.getElementById("sheet").classList.contains("open")')&&front());
await tap('[data-cat=land]');ok('tool row opens',await soon('document.getElementById("tray").classList.contains("open")'));key(4);ok('back closes the tool row',await soon('!document.getElementById("tray").classList.contains("open")')&&front());
key(4);ok('back then leaves the game',await away());
let w=await until(world);ok('leaving saves the world',w&&w.people.length>0,w?JSON.stringify(w).length+' bytes':'');
start();ok('coming back carries on where it was',await soon('window.samepage===1&&document.getElementById("start").style.display==="none"'));

sh('settings put system accelerometer_rotation 0');sh('settings put system user_rotation 1');await soon('innerWidth>innerHeight');await pic('4-sideways');
ok('turns sideways without restarting',await js('innerWidth>innerHeight&&window.samepage===1'),await js('innerWidth+"x"+innerHeight'));
ok('everything still fits',await js('[...document.querySelectorAll("#top button,#tools button")].every(b=>{const r=b.getBoundingClientRect();return r.left>=0&&r.right<=innerWidth+1&&r.top>=0&&r.bottom<=innerHeight+1})'));
sh('settings put system user_rotation 0');await soon('innerWidth<innerHeight');await pic('5-upright');
ok('and turns back',await js('innerWidth<innerHeight&&window.samepage===1'));

// stopped by Android while it was in the background
key(3);await wait(2500);w=world();sh(`am force-stop ${PKG}`);await wait(800);start();await look();await soon('!!document.querySelector("#cont")');
await tap('#cont');await soon('document.getElementById("start").style.display==="none"');const p1=await js('__pv.people.length'),d1=await day();
ok('Continue brings the world back',p1===w.people.length&&Math.abs(d1-(w.S.day*24+w.S.time))<8,`${p1} people`);
// killed while playing: at most the last 20 seconds or so are lost
await wait(24000);sh(`am force-stop ${PKG}`);await wait(500);ok('a sudden stop leaves a whole save',!!world()?.people.length&&world().S.day*24+world().S.time>=d1-1);

// a grown world from the web page, through the phone's clipboard
start();await look();await wait(1500);
let want;
// The Android 11 emulator hands every copied text on to the computer it runs on, and stalls for good on the
// second long one. Phones have no such link. There worlds go in through the paste box, and only one is copied out.
const shortClip=+sh('getprop ro.build.version.sdk')<31;
async function copyOut(){await tap('#bMenu');await soon('!!document.querySelector("#mvW [data-mv=copy]")');await tap('#mvW [data-mv=copy]');
  ok('copies a world out',await until(()=>js('/is copied/.test(document.querySelector("#mvW").textContent)'),25000)&&await js('PVApp.paste().startsWith("PV1:")&&PVApp.paste().length>50000'));
  ok('  and it reads back',await js('__pv.M.readCode(PVApp.paste()).then(d=>Math.abs(d.people.length-__pv.people.length)<8)'));key(4);await wait(1500);key(4);await soon('!document.getElementById("sheet").classList.contains("open")')}
const files=shortClip?['big-world','old-world']:['old-world','big-world'];
for(const f of files){const n=f===files[0]?7:9; // one from before the map grew, then a crowded one with countries
  const old=zlib.gunzipSync(fs.readFileSync(new URL(`./${f}.json.gz`,import.meta.url)));want=JSON.parse(old);const code='PV1:'+zlib.gzipSync(old).toString('base64');
  await js('window.code=""');for(let i=0;i<code.length;i+=50000)await js(`void(window.code+=${JSON.stringify(code.slice(i,i+50000))})`);
  const box=shortClip;let took;try{took=await js(box?'PVApp.copy("hello")':'PVApp.copy(window.code)')}catch(e){stuck();throw e}ok(box?'clipboard takes something else':'clipboard takes a world',took,box?'':code.length+' characters');
  if(n===9){await tap('#bMenu');await soon('!!document.querySelector("#mvW [data-mv=bring]")')}
  await tap(`${n===7?'#mvS':'#mvW'} [data-mv=bring]`);
  if(box){ok('offers a box to paste into',await soon('/isn.t a whole world code/.test(document.getElementById("mvBox")?.parentNode.textContent)'));
    await js('(()=>{const b=document.getElementById("mvBox");b.value=window.code;b.dispatchEvent(new Event("input"))})()')}
  ok('asks before replacing',await soon('!!document.querySelector("[data-mv=go]")'),await js('document.querySelector("[data-mv=go]")?.parentNode.querySelector("p").textContent'));await pic(n-1+'-bring');
  await tap('[data-mv=go]');
  ok('the web world opens',await soon(`__pv.S.day>=${want.S.day}&&__pv.S.day<${want.S.day+3}&&__pv.people.length>=${want.people.length-6}`),`${want.people.length} people, day ${want.S.day+1}, ${(want.S.lands||[]).length} countries`);await pic(n+'-brought-world',9000);
}
await js('__pvSave()');await wait(1500);ok('and is saved in the app',world()?.S.day>=want.S.day);
await copyOut();
// frame time on a software-drawn emulator says little about a phone, so this is only noted
await draw(true);console.log('info: frames in 5 s',await js('new Promise(r=>{let n=0,t=performance.now();const f=()=>{n++;performance.now()-t<5000?requestAnimationFrame(f):r(n)};f()})'));await draw(false);

// a newer version over the old one
key(3);await wait(2500);const b=world();adb('install','-r',v2);await wait(1000);ok('updates over the old version',/versionCode=2\b/.test(sh(`dumpsys package ${PKG}`)));
start();await look();await soon('!!document.querySelector("#cont")');await tap('#cont');await soon('document.getElementById("start").style.display==="none"');ok('and the world is still there',Math.abs(await js('__pv.people.length')-b.people.length)<8&&await js('__pv.S.day')>=b.S.day,`${b.people.length} people`);
ok('no errors in the page',!errs.length,errs.slice(0,3).join(' | '));
ok('no crash',!/FATAL EXCEPTION|ANR in com\.pocketvalley/.test(sh('logcat -d')));
// the finished app itself, which nothing can look inside: it has to install, open and stay open
if(fs.existsSync('app/Pocket-Valley.apk')){sh('logcat -c');adb('uninstall',PKG);adb('install','app/Pocket-Valley.apk');start();await wait(20000);shot('10-finished-app');
  ok('the signed app opens',front()&&!!pid());ok('  can\'t be looked inside',!/DEBUGGABLE/.test(sh(`dumpsys package ${PKG}`)));ok('  and doesn\'t crash',!/FATAL EXCEPTION/.test(sh('logcat -d')))}
console.log(bad?`${bad} failed`:'all passed');process.exit(bad?1:0);
