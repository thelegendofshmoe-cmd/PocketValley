// Checks the web version's Copy my world and paste box in real Chrome.   node android/test/web.mjs shots/
import {spawn} from 'node:child_process';import http from 'node:http';import fs from 'node:fs';import path from 'node:path';import zlib from 'node:zlib';
const root=path.resolve(import.meta.dirname,'../..'),shots=process.argv[2];let bad=0;const ok=(n,v,x='')=>{if(!v)bad++;console.log(v?'pass':'FAIL',n,x)},wait=ms=>new Promise(r=>setTimeout(r,ms));
const T={'.html':'text/html','.js':'text/javascript'};
http.createServer((q,r)=>{const f=path.join(root,q.url==='/'?'index.html':path.basename(q.url));fs.existsSync(f)?r.writeHead(200,{'content-type':T[path.extname(f)]||'text/plain'}).end(fs.readFileSync(f)):r.writeHead(404).end()}).listen(8123);
const c=spawn('google-chrome',['--headless=new','--no-sandbox','--remote-debugging-port=9444','--window-size=390,844','--use-angle=swiftshader','--enable-unsafe-swiftshader','--user-data-dir=/tmp/webprofile','http://localhost:8123/'],{stdio:'ignore'});
let t;for(let i=0;i<60&&!t;i++){await wait(500);try{t=(await (await fetch('http://127.0.0.1:9444/json')).json()).find(x=>x.url.includes('8123'))}catch(_){}}
const ws=new WebSocket(t.webSocketDebuggerUrl);await new Promise(r=>ws.onopen=r);let seq=0;const calls=new Map(),errs=[];
ws.onmessage=m=>{const d=JSON.parse(m.data);if(d.id)calls.get(d.id)(d);else if(d.method==='Runtime.exceptionThrown')errs.push(d.params.exceptionDetails.exception?.description)};
const cdp=(method,params={})=>new Promise((r,j)=>{const id=++seq;calls.set(id,d=>d.error?j(Error(d.error.message)):r(d.result));ws.send(JSON.stringify({id,method,params}))});
const js=async e=>{const r=await cdp('Runtime.evaluate',{expression:e,awaitPromise:true,returnByValue:true,userGesture:true});if(r.exceptionDetails)throw Error(r.exceptionDetails.exception?.description);return r.result.value};
const until=async e=>{for(let i=0;i<80;i++){try{if(await js(e))return true}catch(_){}await wait(250)}throw Error('waited 20 s for '+e)};
await cdp('Runtime.enable');await cdp('Page.enable');await cdp('Emulation.setDeviceMetricsOverride',{width:390,height:844,deviceScaleFactor:2,mobile:true});await cdp('Browser.grantPermissions',{permissions:['clipboardReadWrite','clipboardSanitizedWrite']});await until('!!document.querySelector("#mvS button")');
const shot=async n=>fs.writeFileSync(`${shots}/${process.argv[3]||'old-world'}-${n}.png`,Buffer.from((await cdp('Page.captureScreenshot')).data,'base64'));await shot('web-1-start');
const old=zlib.gunzipSync(fs.readFileSync(new URL(`./${process.argv[3]||'old-world'}.json.gz`,import.meta.url))).toString(),want=JSON.parse(old);
await js(`localStorage.setItem('pocket-valley-v1',${JSON.stringify(old)})`);await js('window.old=1');await cdp('Page.reload');await until('!window.old&&!!document.getElementById("cont")');
await js(`document.getElementById('cont').click()`);await until('__pv.people.length>0&&document.getElementById("start").style.display==="none"');{const here=await js('__pv.people.map(p=>p.id)'),n=want.people.filter(p=>here.includes(p.id)).length;/* the save opens at seven in the morning, and babies come at eight */ok('an existing save still opens',n>=want.people.length-2,`${n} of ${want.people.length} people, ${here.length-n} born since`)}
// real touches on the Size and compass buttons
{await js('__pv.S.paused=true');const at=q=>js(`(()=>{const r=document.querySelector('${q}').getBoundingClientRect();return[r.left+r.width/2,r.top+r.height/2]})()`),down=async q=>{const[x,y]=await at(q);await cdp('Input.dispatchTouchEvent',{type:'touchStart',touchPoints:[{x,y}]})},up=()=>cdp('Input.dispatchTouchEvent',{type:'touchEnd',touchPoints:[]}),
    tap=async q=>{const[x,y]=await at(q),t=Date.now()/1000;await Promise.all([cdp('Input.dispatchTouchEvent',{type:'touchStart',touchPoints:[{x,y}],timestamp:t}),cdp('Input.dispatchTouchEvent',{type:'touchEnd',touchPoints:[],timestamp:t+.08})])}; // drawing is slow here, so the lift doesn't wait for it
  const size=()=>js('__pv.S.brush'),yaw=()=>js('__pv.cam.yaw'),s0=await size();await tap('[data-k=size]');for(let i=0;i<24&&await size()===s0;i++)await wait(250);await shot('web-size');ok('a touch on Size changes it',await size()!==s0,`${s0} to ${await size()}`);
  if(await js(`document.getElementById('orbit').style.display!=='none'`)){const y0=await yaw(),q=Math.PI/2;await tap('#orbit');await until(`Math.abs(__pv.cam.yaw-${y0+q})<.001`);ok('a touch on the compass turns a quarter',true);await shot('web-turned');
    await down('#orbit');await wait(900);await up();await until('Math.abs(Math.sin((__pv.cam.yaw-.42)/2))<.001');await wait(500);ok('holding it straightens the view',Math.abs(Math.sin((await yaw()-.42)/2))<.001)}else ok('3D is on',false)}
// the globe button goes up to see the whole world, and back down
{const z=()=>js('__pv.cam.z'),z0=await z();await js(`document.getElementById('bGlobe').click()`);await until('__pv.cam.z<__pv.V.whole()*1.1');ok('the globe button shows the whole world',await z()<z0,`${z0} to ${await z()}`);await wait(3000);await shot('web-globe');
  await js(`document.getElementById('bGlobe').click()`);await until(`Math.abs(__pv.cam.z-${z0})<${z0}*.05`);ok('and comes back down',Math.abs(await z()-z0)<z0*.06,`${await z()}`)}
await js(`document.getElementById('bMenu').click()`);await js(`document.querySelector('#mvW [data-mv=copy]').click()`);await until(`document.querySelector('#mvW p')`);
ok('Copy my world works',/copied/.test(await js(`document.getElementById('mvW').textContent`)));const code=await js('navigator.clipboard.readText()');ok('and the code is on the clipboard',code.startsWith('PV1:'),code.length+' characters');
await js(`document.getElementById('mvW').scrollIntoView({block:'end'})`);await wait(400);await shot('web-2-copy');
await js(`localStorage.clear()`);await js('__pv.S.paused=true;document.getElementById("shClose").click()');
await js(`document.getElementById('bMenu').click()`);await js(`document.querySelector('#mvW [data-mv=bring]').click()`);await js(`document.getElementById('mvBox').focus()`);await cdp('Input.insertText',{text:code});await until(`document.querySelector('[data-mv=go]')||/whole/.test(document.getElementById('mvW').textContent)`);
ok('the paste box reads it',await js('!!document.querySelector("[data-mv=go]")'),await js(`document.querySelector('#mvW p').textContent`));
await js(`document.querySelector('[data-mv=go]').click()`);await wait(1000);ok('and opens it',await js('__pv.people.length')>=want.people.length-3&&await js(`!!localStorage.getItem('pocket-valley-v1')`));await shot('web-3-opened');
ok('no errors',!errs.length,errs.join(' | '));console.log(bad?`${bad} failed`:'all passed');c.kill();process.exit(bad?1:0);
