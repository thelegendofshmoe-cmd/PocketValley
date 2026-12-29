// Drives the real app on an emulator that has no connection: adb for taps and buttons, the WebView's debug port to look inside.
//   node android/test/device.mjs v1-debug.apk v2-debug.apk shots/     (test-key.pem and www/ sit beside the apks)
import {execFileSync as run} from 'node:child_process';
import fs from 'node:fs';import http from 'node:http';import zlib from 'node:zlib';import {pack} from '../pack-update.mjs';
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
  const o=await until(()=>{try{return offset()}catch(_){}});if(!o)throw Error('cannot see where the page is');if(process.env.SHOW)console.log('info: tap',sel,at,o);const xy=[Math.round(at[0]+o[0]),Math.round(at[1]+o[1])];sh(`input tap ${xy[0]} ${xy[1]}`);await wait(900);return xy;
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
{const p=[...new Set(sh(`dumpsys package ${PKG}`).split('requested permissions:')[1].split(/install permissions|User 0/)[0].match(/[\w.]+\.permission\.\w+/g))];ok('asks for the internet and nothing else',p.join()==='android.permission.INTERNET',p.join())}
let online=true;try{sh('ping -c1 -W2 8.8.8.8')}catch(_){online=false}ok('phone is offline',!online);
start();await look();await pic('1-start',8000);
ok('opens offline',await js('document.getElementById("start").style.display!=="none"'));
ok('draws in 3D',await js('__pv.in3()'),await js('navigator.userAgent.match(/Chrome.[0-9.]+/)[0]'));
ok('has its own font',await js('document.fonts.load("600 16px Fredoka").then(f=>f.length>0&&f[0].status==="loaded")'));
ok('offers to bring a world',await js('!!document.querySelector("#mvS [data-mv=bring]")'));

await listen();await draw(true);console.log('info: one frame on the start screen takes',await frameMs(),'ms');await draw(false);await wait(1500);console.log('info: and without drawing',await frameMs(),'ms');
await tap('#ttNew');await soon('!document.getElementById("newW").hidden');await tap('#scen [data-s=valley]');await wait(3000);console.log('info: the page saw',await js('seen.join(", ")')||'nothing');ok('a world starts',await soon('__pv.people.length>0&&document.getElementById("start").style.display==="none"'));
const t0=await day();ok('time moves',await until(async()=>await day()>t0));await pic('2-valley',8000);
await tap('#bGlobe');ok('the globe button shows the whole world',await soon('__pv.cam.z<__pv.V.whole()*1.1'),await js('__pv.cam.z'));await pic('2b-globe',8000);await tap('#bGlobe');ok('and comes back down',await soon('__pv.cam.z>__pv.V.whole()*1.5'));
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
  const bring=`${n===7?'#mvS':'#mvW'} [data-mv=bring]`;await tap(bring);
  // on a slow day the emulator turns the odd tap into a long press
  if(!await soon('!!document.querySelector("[data-mv=go],#mvBox")')){console.log('info: tapped twice, the page saw',await js('window.seen?seen.join(", "):""'));await tap(bring)}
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
start();await look();await soon('!!document.querySelector("#cont")');const contAt=await tap('#cont');await soon('document.getElementById("start").style.display==="none"');ok('and the world is still there',Math.abs(await js('__pv.people.length')-b.people.length)<40&&await js('__pv.S.day')>=b.S.day,`${b.people.length} people`);
// updates that the app fetches by itself, served from this computer over the debug cable; the phone is still offline
{const dir=v1.replace(/[^/]*$/,''),www=dir+'www',base=+fs.readFileSync(www+'/version.txt'),up='updates';
const ours=fs.readFileSync(dir+'test-key.pem');let hold=null,asked=[];
const make=(k,game,sign=ours,shell)=>{fs.rmSync('upw',{recursive:true,force:true});fs.cpSync(www,'upw',{recursive:true});const g='upw/game.js';fs.writeFileSync(g,game?game:fs.readFileSync(g)+`\nglobalThis.gameTest=${k};`);
  fs.writeFileSync('upw/version.txt',base+k+'\n');fs.rmSync(up,{recursive:true,force:true});return pack('upw',sign,up,shell)};
const server=http.createServer(async(q,a)=>{asked.push(q.url);await hold;fs.readFile(up+q.url,(e,b)=>{a.writeHead(e?404:200);a.end(b)})});await new Promise(f=>server.listen(9444,'127.0.0.1',f));
adb('reverse','tcp:9444','tcp:9444');adb('shell',`run-as ${PKG} sh -c 'echo http://127.0.0.1:9444 > files/update-address'`);
const log=()=>sh('logcat -d -s PocketValley:*'),again=()=>{sh(`am force-stop ${PKG}`);sh('logcat -c');start()},said=async t=>{const v=await until(()=>log().includes(t),60000);if(!v)console.log('info: instead of "'+t+'":',log().split('\n').slice(-6).join(' | '));return v};
const kept=()=>sh(`run-as ${PKG} ls no_backup/game`).split(/\s+/).filter(x=>/^\d+$/.test(x)).map(x=>x-base).join();
const same=async n=>{const w=world();await soon('!!document.querySelector("#cont")');await tap('#cont');await soon('document.getElementById("start").style.display==="none"');const p=await js('__pv.people.length');/* a crowded world has a dozen births at once each morning */ok(n,Math.abs(p-w.people.length)<40&&p>100&&await js('__pv.S.day')>=w.S.day,`${w.people.length} -> ${p} people`)};
key(3);await wait(2500);again();ok('no update to be had: the game opens anyway',await said('No update'));await look();await same('  with the world');
key(3);await wait(2500);make(1);again();ok('a new version is fetched and opens by itself',await said('Opened update '+(base+1)));await look();ok('  it is the new one',await js('window.gameTest')===1);await same('  and the world is still there');
key(3);await wait(2500);let go;hold=new Promise(f=>go=f);make(2);again();await look();await same('one that comes while playing');go();hold=null;
ok('  waits',await said('is ready')&&await until(kept)==='1,2'&&await js('window.gameTest')===1,kept());await pic('9b-new-version-ready',500);
key(3);await wait(2500);again();ok('  and opens next time',await said('Opened update '+(base+2)));await look();ok('  as the new one',await js('window.gameTest')===2,kept());await same('  with the world');
const k2=(await import('node:crypto')).generateKeyPairSync('ec',{namedCurve:'prime256v1'}).privateKey;
for(const [n,f,why] of [['signed by someone else',()=>make(3,null,k2),'not signed by us'],
  ['with a changed note',()=>{make(3);const t=up+'/latest.txt';fs.writeFileSync(t,fs.readFileSync(t,'utf8').replace('shell=1','shell=0'))},'not signed by us'],
  ['cut short',()=>{const x=make(3);fs.truncateSync(`${up}/game-${x}.zip`,50000)},'whole'],
  ['with one byte changed',()=>{const x=`${up}/game-${make(3)}.zip`,b=fs.readFileSync(x);b[999]^=1;fs.writeFileSync(x,b)},'whole'],
  ['that is missing its file',()=>{fs.rmSync(`${up}/game-${make(3)}.zip`)},'answer 404'],
  ['that needs a newer app',()=>make(3,null,ours,99),'needs a newer app']]){f();again();ok('turns down one '+n,await said(why)&&kept()==='2',kept())}
make(1);asked=[];again();await until(()=>asked.length);await wait(6000);ok('leaves an older one alone',asked.join()==='/latest.txt'&&kept()==='2',asked.join());
make(4,'throw Error("broken on purpose")');again();ok('drops one that doesn\'t work',await said('Dropped update '+(base+4)));await look();ok('  and goes back to the last good one',await js('window.gameTest')===2,kept());
asked=[];again();await until(()=>asked.length);await wait(6000);ok('  and doesn\'t fetch it again',asked.join()==='/latest.txt'&&kept()==='2',asked.join());await look();await same('  with the world');
server.closeAllConnections();server.close();key(3);await wait(2500);again();await look();ok('still opens with nothing to reach',await js('window.gameTest')===2);await same('  with the world');
errs=errs.filter(e=>!/broken on purpose/.test(e))}
ok('no errors in the page',!errs.length,errs.slice(0,3).join(' | '));
ok('no crash',!/FATAL EXCEPTION|ANR in com\.pocketvalley/.test(sh('logcat -d')));
// The finished app itself, which the page checks can't look inside: put over the real version 1.0 with a big world in it.
if(fs.existsSync('app/Pocket-Valley.apk')){const F=`/data/data/${PKG}/files/world.json`,code=()=>+/versionCode=(\d+)/.exec(sh(`dumpsys package ${PKG}`))[1];
  const w=zlib.gunzipSync(fs.readFileSync(new URL('./big-world.json.gz',import.meta.url))),n=JSON.parse(w);fs.writeFileSync('big.json',w);
  sh('logcat -c');adb('uninstall',PKG);adb('install',new URL('./Pocket-Valley-1.0.apk',import.meta.url).pathname);start();await wait(12000);sh(`am force-stop ${PKG}`);
  await until(()=>{adb('root');return true});await wait(3000);adb('wait-for-device');await until(()=>sh('id').includes('uid=0'));adb('push','big.json','/data/local/tmp/w.json');
  const own=sh(`stat -c %u:%g /data/data/${PKG}`).trim();sh(`mkdir -p /data/data/${PKG}/files && cp /data/local/tmp/w.json ${F} && chown -R ${own} /data/data/${PKG}/files && restorecon -R /data/data/${PKG}/files`);
  const sum=()=>sh(`sha256sum ${F}`).split(' ')[0],before=sum();start();await wait(15000);shot('10-version-1.0');sh(`am force-stop ${PKG}`);
  ok('version 1.0 is on the phone',code()===1);adb('install','-r','app/Pocket-Valley.apk');ok('the signed app installs over it',code()>1,'code '+code());ok('  and leaves the world as it was',sum()===before);
  start();await wait(20000);shot('11-finished-app');ok('the signed app opens',front()&&!!pid());
  sh(`input tap ${contAt[0]} ${contAt[1]}`);await wait(12000);shot('12-finished-app-continued');key(3);await wait(6000);let g;
  // drawing can't be switched off in this one, so on a slow machine the tap may still be waiting its turn
  for(let k=0;k<3&&sum()===before;k++){start();await wait(15000);if(k)sh(`input tap ${contAt[0]} ${contAt[1]}`);await wait(12000);shot('12-finished-app-continued');key(3);await wait(6000)}
 try{g=JSON.parse(adb('exec-out','cat',F))}catch(_){}
  ok('  and Continue carries on with that world',sum()!==before&&g.S.day>=n.S.day&&Math.abs(g.people.length-n.people.length)<40,g?`${g.people.length} people, day ${g.S.day+1}`:'');
  const at=/<string name="update_address"[^>]*>(.*?)</.exec(fs.readFileSync(new URL('../res/values/update.xml',import.meta.url),'utf8'))[1];
  ok(at?'  looks for updates':'  looks for no updates while it has no address',/No update/.test(sh('logcat -d -s PocketValley:*'))===!!at);
  ok('  can\'t be looked inside',!/DEBUGGABLE/.test(sh(`dumpsys package ${PKG}`)));ok('  and doesn\'t crash',!/FATAL EXCEPTION/.test(sh('logcat -d')))}
console.log(bad?`${bad} failed`:'all passed');process.exit(bad?1:0);
