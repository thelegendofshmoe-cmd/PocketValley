// Makes the two files the app fetches to update itself: latest.txt (a signed note) and game-<version>.bin (the game).
//   node android/pack-update.mjs www-folder key.pem cert.pem out-folder
// Android's side is Updates.java. The .bin is a zip locked with a key worked out from the app's certificate, so the
// certificate stays out of public places: it isn't a signing secret, but whoever has it can read the .bin.
import {execFileSync as run} from 'node:child_process';
import crypto from 'node:crypto';import fs from 'node:fs';import os from 'node:os';import path from 'node:path';import {pathToFileURL} from 'node:url';
const SHELL=1; // the oldest app (SHELL in Updates.java) that can run this game version
const fileKey=cert=>crypto.createHash('sha256').update('pocket-valley-update file\n').update(new crypto.X509Certificate(cert).raw).digest();
export function pack(www,key,cert,out,shell=SHELL){
  const n=fs.readFileSync(www+'/version.txt','utf8').trim(),tmp=fs.mkdtempSync(path.join(os.tmpdir(),'pv-'));
  run('zip',['-q','-X','-9','-r',tmp+'/g.zip','.'],{cwd:www});const zip=fs.readFileSync(tmp+'/g.zip');fs.rmSync(tmp,{recursive:true});
  const iv=crypto.randomBytes(12),c=crypto.createCipheriv('aes-256-gcm',fileKey(cert),iv),bin=Buffer.concat([iv,c.update(zip),c.final(),c.getAuthTag()]);
  const note=`pocket-valley-update 1\ngame=${n}\nshell=${shell}\nsize=${bin.length}\nsha256=${crypto.createHash('sha256').update(bin).digest('hex')}\n`;
  fs.mkdirSync(out,{recursive:true});fs.writeFileSync(`${out}/game-${n}.bin`,bin);
  fs.writeFileSync(out+'/latest.txt',note+'signature='+crypto.sign('sha256',Buffer.from(note),key).toString('base64')+'\n');return n;
}
// Checks an update the way the app does, and returns its files.
export function open(dir,cert){
  const t=fs.readFileSync(dir+'/latest.txt','utf8'),cut=t.lastIndexOf('signature='),v=k=>new RegExp('^'+k+'=(.*)$','m').exec(t)[1];
  if(!crypto.verify('sha256',Buffer.from(t.slice(0,cut)),new crypto.X509Certificate(cert).publicKey,Buffer.from(t.slice(cut+10),'base64')))throw Error('not signed by the app\'s key');
  const bin=fs.readFileSync(`${dir}/game-${v('game')}.bin`);if(bin.length!=v('size')||crypto.createHash('sha256').update(bin).digest('hex')!==v('sha256'))throw Error('the file isn\'t whole');
  const d=crypto.createDecipheriv('aes-256-gcm',fileKey(cert),bin.subarray(0,12));d.setAuthTag(bin.subarray(-16));
  return {game:v('game'),zip:Buffer.concat([d.update(bin.subarray(12,-16)),d.final()])};
}
if(import.meta.url===pathToFileURL(process.argv[1]).href){
  const [www,key,cert,out]=process.argv.slice(2),n=pack(www,fs.readFileSync(key),fs.readFileSync(cert),out);open(out,fs.readFileSync(cert));console.log(`Packed game ${n} for the app`);
}
