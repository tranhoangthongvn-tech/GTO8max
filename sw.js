/* Cho phép mở trang khi mất mạng (bản GitHub).
   Có mạng: luôn lấy bản mới nhất rồi cất lại, nên cập nhật trang không cần sửa file này. Mất mạng hoặc mạng quá chậm: dùng bản đã cất.
   Kho lời giải (lib/) đã tải thì dùng ngay bản đã cất; mục lục lib/index.js đổi thì bỏ hết để tải lại cho khớp. */
const CORE='gto-core-v1',LIB='gto-lib-v1',FONT='gto-font-v1',WAIT=4000;
const FILES=['./','engine.js','hand.js','bot.js','lib/index.js','manifest.json','icons/preflop.webp','icons/flop.webp','icons/hand.webp','icons/train.webp','icons/bot.webp','icons/stats.webp','icons/app-192.png'];
const ROOT=new URL('./',self.location).href;
self.addEventListener('install',e=>{e.waitUntil(caches.open(CORE).then(c=>Promise.all(FILES.map(f=>fetch(ROOT+f.replace('./',''),{cache:'no-cache'}).then(r=>{if(!r.ok)throw new Error(f);return c.put(ROOT+f.replace('./',''),r);})))).then(()=>self.skipWaiting()));});
self.addEventListener('activate',e=>{e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x.startsWith('gto-')&&![CORE,LIB,FONT].includes(x)).map(x=>caches.delete(x)))).then(()=>self.clients.claim()));});
async function fresh(key,ev){ // mạng trước, bản đã cất là dự phòng
  const c=await caches.open(CORE),old=c.match(key);
  const net=fetch(key,{cache:'no-cache'}).then(async r=>{
    if(!r.ok){const o=await old;return o||r;}
    if(key.endsWith('/lib/index.js')){const o=await old;if(o){const[a,b]=await Promise.all([o.clone().text(),r.clone().text()]);if(a!==b)await caches.delete(LIB);}}
    await c.put(key,r.clone());return r;});
  net.catch(()=>{});if(ev)ev.waitUntil(net.catch(()=>{}));
  const late=new Promise(res=>setTimeout(async()=>{const o=await old;if(o)res(o);},WAIT));
  try{return await Promise.race([net,late]);}catch(_){const o=await old;if(o)return o;throw _;}
}
async function kept(name,key,req){ // đã cất thì dùng luôn
  const c=await caches.open(name),o=await c.match(key);if(o)return o.clone();
  const r=await fetch(req);if(r.ok)await c.put(key,r.clone());return r;
}
self.addEventListener('fetch',e=>{
  const q=e.request;if(q.method!=='GET')return;const u=new URL(q.url);
  if(/^fonts\.(googleapis|gstatic)\.com$/.test(u.hostname)){e.respondWith(kept(FONT,u.href,new Request(u.href,{mode:'cors',credentials:'omit'})).catch(()=>new Response('',{status:504})));return;}
  const key=u.origin+u.pathname;if(!key.startsWith(ROOT))return;const p=key.slice(ROOT.length);
  if(q.mode==='navigate'){if(p===''||p==='index.html')e.respondWith(fresh(ROOT,e));return;}
  if(/^lib\/.+\.js$/.test(p)&&p!=='lib/index.js'){e.respondWith(kept(LIB,key,key));return;}
  if(p&&(FILES.includes(p)||/^icons\//.test(p)))e.respondWith(fresh(key,e));
});
