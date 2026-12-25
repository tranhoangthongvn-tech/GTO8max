/* Giải lại toàn bộ kho lời giải sẵn (lib/) bằng solver hiện tại. Danh sách spot, cây cược và mức mẫu lấy từ lib/index.js; range lấy từ bảng preflop trong index.html.
   Chạy (được phép chạy nhiều tiến trình song song trên cùng thư mục tạm, dừng rồi chạy tiếp cũng được):
     node src/solve-lib.js <thư mục tạm>
   Xong thì ghép: node src/solve-lib.js <thư mục tạm> pack   -> ghi <thư mục tạm>/library.js và library-full.js, rồi dùng src/split-lib.js để chia nhỏ */
const fs=require('fs'),path=require('path'),R0=path.join(__dirname,'..'),tmp=process.argv[2],pack=process.argv[3]==='pack';fs.mkdirSync(tmp,{recursive:true});
const E=(()=>{const m={exports:{}},s=fs.readFileSync(path.join(R0,'engine.js'),'utf8').replace(/workerMain\(self\);\s*$/,'');new Function('module',s)(m);return m.exports;})();
const h=fs.readFileSync(path.join(R0,'index.html'),'utf8').split('\n'),i0=h.findIndex(l=>l.trim()==='<script>'),i1=h.findIndex((l,i)=>i>i0&&l.includes('</script>'));
const C=new Function(h.slice(i0+1,i1).join('\n')+'\nreturn{setFormat,scenario,getFormat};')();
const self={};new Function('self',fs.readFileSync(path.join(R0,'lib/index.js'),'utf8'))(self);
const jobs=[];for(const id in self.GTO_LIB.files)for(const m of self.GTO_LIB.files[id])jobs.push({m,full:id.startsWith('full')});
const cell=(a,b)=>{const ra=a>>2,rb=b>>2,x=12-Math.max(ra,rb),y=12-Math.min(ra,rb);return ra===rb?x*14:(a&3)===(b&3)?x*13+y:y*13+x;};
const combos=w=>{const o=[];for(let a=0;a<52;a++)for(let b=a+1;b<52;b++){const v=w[cell(a,b)];if(v>0)o.push(a,b,v);}return o;};
const file=j=>path.join(tmp,(j.full?'full-':'std-')+require('crypto').createHash('md5').update(j.m.key).digest('hex')+'.json');
function config(m){const k=m.key.split('|'),[fmt,a,,b,type]=m.label.split(' ');C.setFormat(fmt);const O=C.getFormat().order,ab=O.indexOf(a)<O.indexOf(b),s=C.scenario(ab?a:b,ab?b:a,type),rs=k[5].split('/').map(Number),
  c={board:k[1].split('.').map(Number),pot:+k[2],stack:+k[3],bets:k[4].split(';').map(x=>x.split('/').map(Number)),raises:[rs,rs,rs],donk:k[6]==='1',maxRaise:+k[7],rake:+k[8],rakeCap:+k[9]};
  if(E.solKey(Object.assign({rOOP:s.rOOP,rIP:s.rIP},c))!==m.key)throw new Error('range hoặc cây không khớp khoá: '+m.label);
  return Object.assign(c,{ranges:[combos(s.rOOP),combos(s.rIP)],T:m.T,R:m.R});}
if(pack){for(const full of[false,true]){const spots={};for(const j of jobs)if(j.full===full){const x=JSON.parse(fs.readFileSync(file(j),'utf8'));if(x.meta.key!==j.m.key)throw new Error('sai khoá');spots[j.m.key]=x;}
    fs.writeFileSync(path.join(tmp,full?'library-full.js':'library.js'),'self.'+(full?'GTO_LIB_FULL':'GTO_LIB')+'='+JSON.stringify({v:1,built:new Date().toISOString().slice(0,10),spots})+';\n');console.log(full?'full':'std',Object.keys(spots).length);}
}else{jobs.forEach(j=>config(j.m));
  for(const j of jobs.sort((a,b)=>a.m.mem-b.m.mem)){const f=file(j);if(fs.existsSync(f))continue;try{fs.closeSync(fs.openSync(f+'.lock','wx'));}catch(_){continue;}
    const m=j.m,s=E.SolverCore(),t0=Date.now(),info=s.setup(config(m)),goal=j.full?0.4:0.3;let i=0,e=9;while(e>goal&&i<500){for(let k=0;k<(e<1?5:10);k++)i=s.iterate();if(i>=30||i===10)e=s.exploit();}
    const snap=E.snapToJSON(E.packSnap(s.snapshot()));s.free();
    fs.writeFileSync(f+'.part',JSON.stringify({meta:{key:m.key,T:m.T,R:m.R,expl:e,iter:i,ms:Date.now()-t0,mem:info.mem,nodes:info.nodes,nH:info.nH,when:Date.now(),board:m.board,lib:true,ev2:1,ac:1,label:m.label},snap}));
    fs.renameSync(f+'.part',f);fs.unlinkSync(f+'.lock');console.log(m.label,m.board.join('.'),j.full?'full':'std',i,e.toFixed(3),((Date.now()-t0)/1000).toFixed(0)+'s',info.wasm);}
}
