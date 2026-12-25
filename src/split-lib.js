/* Chia kho lời giải sẵn thành nhiều file nhỏ để trang chỉ tải đúng cặp ghế đang xem.
   Vào: library.js (cây Cơ bản) và library-full.js (cây Đầy đủ), dạng self.X={"v":1,"built":..,"spots":{key:{meta,snap}}}
   Ra:  lib/index.js (thông tin của mọi spot, trang tải trước) và lib/<cây>-<cặp ghế>-<phần>.js (tối đa 6 lời giải cùng cặp ghế và kiểu pot)
   Chạy: node src/split-lib.js library.js library-full.js */
const fs=require('fs'),path=require('path'),out=path.join(__dirname,'..','lib');
const read=f=>{const s=fs.readFileSync(f,'utf8');return JSON.parse(s.slice(s.indexOf('{')).trim().replace(/;$/,''));};
fs.rmSync(out,{recursive:true,force:true});fs.mkdirSync(out);
const PER=6; // số spot tối đa trong một file
const files={};let built='',n=0;
process.argv.slice(2).forEach((f,i)=>{const L=read(f),pre=i?'full':'std',ids={};built=L.built;
  for(const k in L.spots){const sp=L.spots[k],lb=sp.meta.label;if(sp.meta.key!==k)throw new Error('sai khoá '+k);
    const g=ids[lb]||(ids[lb]={n:Object.keys(ids).length+1,c:0}),id=pre+'-'+g.n+'-'+(Math.floor(g.c++/PER)+1);(files[id]=files[id]||{})[k]=sp;n++;}});
const idx={};
for(const id in files){const s={};idx[id]=[];for(const k in files[id]){idx[id].push(files[id][k].meta);s[k]=files[id][k].snap;}
  fs.writeFileSync(path.join(out,id+'.js'),'self.gtoLib('+JSON.stringify(id)+','+JSON.stringify(s)+');\n');}
fs.writeFileSync(path.join(out,'index.js'),'self.GTO_LIB='+JSON.stringify({v:2,built,files:idx})+';\n');
console.log(n+' spot, '+Object.keys(files).length+' file');
