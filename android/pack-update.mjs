// Makes the two files the app fetches to update itself: latest.txt (a signed note) and game-<version>.zip (the game).
//   node android/pack-update.mjs www-folder key.pem cert.pem out-folder
// Android's side is Updates.java.
import {execFileSync as run} from 'node:child_process';
import crypto from 'node:crypto';import fs from 'node:fs';import path from 'node:path';import {pathToFileURL} from 'node:url';
const SHELL=1; // the oldest app (SHELL in Updates.java) that can run this game version
export function pack(www,key,out,shell=SHELL){
  const n=fs.readFileSync(www+'/version.txt','utf8').trim(),file=path.resolve(out,`game-${n}.zip`);
  fs.mkdirSync(out,{recursive:true});fs.rmSync(file,{force:true});run('zip',['-q','-X','-9','-r',file,'.'],{cwd:www});const zip=fs.readFileSync(file);
  const note=`pocket-valley-update 1\ngame=${n}\nshell=${shell}\nsize=${zip.length}\nsha256=${crypto.createHash('sha256').update(zip).digest('hex')}\n`;
  fs.writeFileSync(out+'/latest.txt',note+'signature='+crypto.sign('sha256',Buffer.from(note),key).toString('base64')+'\n');return n;
}
if(import.meta.url===pathToFileURL(process.argv[1]).href){
  const [www,key,cert,out]=process.argv.slice(2),n=pack(www,fs.readFileSync(key),out),t=fs.readFileSync(out+'/latest.txt','utf8'),cut=t.indexOf('signature=');
  if(!crypto.verify('sha256',Buffer.from(t.slice(0,cut)),new crypto.X509Certificate(fs.readFileSync(cert)).publicKey,Buffer.from(t.slice(cut+10),'base64')))throw Error('the key and the certificate don\'t belong together');
  console.log(`Packed game ${n} for the app`);
}
