// The whole path for real: the signed app from an earlier run, a phone with a connection, and the newest game online.
//   node android/test/live.mjs folder-with-the-app shots/
import {execFileSync as run} from 'node:child_process';
import fs from 'node:fs';import zlib from 'node:zlib';
const [app,shots]=process.argv.slice(2),PKG='com.pocketvalley.app',D=`/data/data/${PKG}`,F=D+'/files/world.json';let bad=0;
const adb=(...a)=>run('adb',a,{maxBuffer:1e9}).toString(),sh=c=>adb('shell',c),wait=ms=>new Promise(r=>setTimeout(r,ms));
const ok=(n,v,x='')=>{console.log(v?'pass':'FAIL',n,x);if(!v)bad++},shot=n=>fs.writeFileSync(`${shots}/${n}.png`,run('adb',['exec-out','screencap','-p'],{maxBuffer:1e9}));
const until=async(f,ms=90000)=>{const t=Date.now();for(;;){let v;try{v=await f()}catch(_){}if(v||Date.now()-t>ms)return v;await wait(1000)}};
const start=()=>sh(`am start -W -n ${PKG}/.MainActivity`),stop=()=>sh(`am force-stop ${PKG}`),log=()=>sh('logcat -d -s PocketValley:*'),num=t=>+/^game=(\d+)/m.exec(t)[1];
const at=/<string name="update_address"[^>]*>(.*?)</.exec(fs.readFileSync(new URL('../res/values/update.xml',import.meta.url),'utf8'))[1];
const had=num(fs.readFileSync(app+'/update/latest.txt','utf8')),now=num(await (await fetch(at+'latest.txt')).text());
ok('there is a newer game online than in this app',now>had,`${had} -> ${now}`);
await until(()=>{adb('root');return true});await wait(3000);adb('wait-for-device');await until(()=>sh('id').includes('uid=0'));
adb('install',app+'/Pocket-Valley.apk');start();await wait(12000);stop();
const w=zlib.gunzipSync(fs.readFileSync(new URL('./big-world.json.gz',import.meta.url))),n=JSON.parse(w);fs.writeFileSync('big.json',w);adb('push','big.json','/data/local/tmp/w.json');
const own=sh(`stat -c %u:%g ${D}`).trim();sh(`mkdir -p ${D}/files && cp /data/local/tmp/w.json ${F} && chown -R ${own} ${D}/files && restorecon -R ${D}/files`);
const sum=()=>sh(`sha256sum ${F}`).split(' ')[0],before=sum(),kept=()=>sh(`ls ${D}/no_backup/game`);
ok('without a connection it has only its own game',!kept().includes(now));
sh('svc wifi enable');sh('svc data enable');ok('phone is online',await until(()=>/VALIDATED/.test(sh('dumpsys connectivity | grep NetworkAgentInfo'))));await wait(5000);
sh('logcat -c');start();ok('fetches the new game from the real address and opens it',await until(()=>log().includes('Opened update '+now)),log().split('\n').slice(-3).join(' | '));
await wait(9000);shot('1-updated');ok('  and leaves the world as it was',sum()===before);
const got=JSON.stringify(sh(`sha256sum ${D}/no_backup/game/${now}/game.js`).split(' ')[0]);console.log('info: game.js on the phone',got);
sh('svc wifi disable');sh('svc data disable');stop();await wait(2000);sh('logcat -c');start();await wait(15000);shot('2-offline');
ok('and it still opens offline',/ResumedActivity.*pocketvalley/.test(sh('dumpsys activity activities'))&&kept().includes(now));
sh('input tap 226 1075');await wait(14000);shot('3-continued');sh('input keyevent 3');await wait(6000);
for(let k=0;k<3&&sum()===before;k++){start();await wait(15000);if(k)sh('input tap 226 1075');await wait(12000);shot('3-continued');sh('input keyevent 3');await wait(6000)}
let g;try{g=JSON.parse(adb('exec-out','cat',F))}catch(_){}
ok('  with the world going on',sum()!==before&&g.S.day>=n.S.day&&Math.abs(g.people.length-n.people.length)<40,g?`${g.people.length} people, day ${g.S.day+1}`:'');
ok('no crash',!/FATAL EXCEPTION/.test(sh('logcat -d')));
console.log(bad?`${bad} failed`:'all passed');process.exit(bad?1:0);
