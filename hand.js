/* Tab "Xem lại ván": bấm lại một ván đã chơi trên thanh hành động, phát lại từng bước,
   rồi kiểm kê từng quyết định của bạn theo chart preflop và lời giải sau flop.
   Dùng chung chart, solver, kho lời giải và cách vẽ với phần còn lại của trang qua window.GTOLAB. */
(function(){
'use strict';
const G=window.GTOLAB;if(!G||!document.getElementById('view-hand'))return;
const {$,fmt,pc,esc,tipA,card,cardHTML,RANK_CH,SUIT_SYM,SUIT_CLS,COL,comboCell,VERD,TAG}=G;
const STN=['Flop','Turn','River'],EPS=1e-9,F=()=>getFormat(),ONE=new Float32Array(169).fill(1);
const cTxt=c=>RANK_CH[c>>2]+SUIT_SYM[c&3],low=t=>t.charAt(0).toLowerCase()+t.slice(1),cp=o=>JSON.parse(JSON.stringify(o)),bb=x=>fmt(x,1)+'bb',half=x=>Math.round(x*2)/2,sumV=o=>{let t=0;for(const k in o)t+=o[k];return t;};
const cls=c=>comboCell(c[0],c[1]);

/* ================= 1. PREFLOP: thứ tự hành động, cỡ mặc định theo chart ================= */
function preStart(S){
  const f=F(),s={S,put:{},out:{},done:{},cur:0,nR:0,opener:null,three:null,raiser:null,callers:[],ptr:0};
  f.order.forEach(p=>{s.put[p]=Math.min(S,f.blinds[p]||0);s.cur=Math.max(s.cur,s.put[p]);});return s;
}
const preAlive=s=>F().order.filter(p=>!s.out[p]);
function preNext(s){ // ghế tiếp theo phải hành động, null nếu vòng preflop đã xong
  const O=F().order;if(preAlive(s).length<2)return null;
  for(let k=0;k<O.length;k++){const p=O[(s.ptr+k)%O.length];if(s.out[p]||s.put[p]>=s.S-EPS)continue;if(!s.done[p]||s.put[p]<s.cur-EPS)return p;}
  return null;
}
function preSit(s,p){ // tình huống tương ứng trong bộ chart; null = chart chưa có
  if(s.limp)return null; // có người limp: bộ chart không có
  if(s.nR===0)return{kind:'rfi'};
  if(s.nR===1)return s.callers.length?{kind:'vsopen',vs:s.opener,caller:s.callers[0]}:{kind:'vsopen',vs:s.opener};
  if(s.nR===2){
    if(p===s.opener)return s.callers.length?{kind:'vs3',vs:s.raiser,caller:s.callers[0]}:{kind:'vs3',vs:s.raiser};
    return s.callers.includes(p)?{kind:'vssq',vs:s.opener,sq:s.raiser}:null;}
  return s.nR===3&&p===s.three&&s.raiser===s.opener?{kind:'vs4',vs:s.opener}:null;
}
function preSize(s,p){ // cỡ raise mặc định: đúng cỡ của chart, co giãn theo cỡ người trước đã raise thật
  if(s.nR===0)return Math.min(s.S,openSize(p)+(s.limp||0)*F().unit);
  const f=F(),u=f.unit,bl=isBlind(s.opener),base=openSize(s.opener),ip=(a,b)=>postIdx(a)>postIdx(b),three=t=>(ip(t,s.opener)?(bl?9:7.5):11)*u;let to;
  if(s.nR===1)to=(s.callers.length?squeezeSize(s.opener,p)+(s.callers.length-1)*base:three(p))*s.cur/base;
  else if(s.nR===2)to=p===s.opener&&!s.callers.length?(ip(s.raiser,p)?(bl?22:20):24)*u*s.cur/three(s.raiser):2.3*s.cur;
  else if(s.nR===3&&f.deep)to=2.25*s.cur;
  else return s.S;
  to=half(to);return to>=0.5*s.S?s.S:to;
}
const RL=['Open','3-bet','4-bet','5-bet'];
function preOpts(s,p){
  const o=[{k:'f',lab:'Fold'}],to=Math.min(s.cur,s.S);
  if(s.nR>0)o.push({k:'c',lab:to>=s.S-EPS?'Call all-in':'Call',to});else if(s.limp)o.push({k:'c',lab:s.put[p]>=s.cur-EPS?'Check':'Limp',to});
  if(s.cur<s.S-EPS){const z=preSize(s,p);if(z>s.cur+EPS)o.push({k:'r',lab:z>=s.S-EPS?'All-in':raiseName(s),to:z});}
  return o;
}
const raiseName=s=>s.nR===1&&s.callers.length?'Squeeze':RL[s.nR]||'Raise';
function preApply(s,p,k,to){
  const O=F().order;s.done[p]=1;s.ptr=O.indexOf(p)+1;
  if(k==='f'){s.out[p]=1;return;}
  if(k==='c'){if(s.nR===0&&s.put[p]<s.cur-EPS)s.limp=(s.limp||0)+1;s.put[p]=Math.min(s.cur,s.S);if(s.nR===1)s.callers.push(p);return;}
  s.cur=s.put[p]=Math.min(to,s.S);s.nR++;s.raiser=p;if(s.nR===1)s.opener=p;else if(s.nR===2)s.three=p;
  for(const q of O)if(q!==p)s.done[q]=0;
}
function preCands(s0){ // người đang tới lượt và những người sau đó, coi như người đứng giữa fold
  const s=cp(s0),o=[];for(let n=0;n<8;n++){const p=preNext(s);if(!p)break;o.push({s:p,opts:preOpts(s,p),left:s.S-s.put[p]});preApply(s,p,'f');}
  return o;
}
// range ước lượng khi chart không có, hoặc có nhưng gần như trống (ví dụ SB call open)
const GUESS={'1r':'QQ+,JJ:0.5,AKs,AKo,AQs:0.5,A5s:0.5','2c':'TT:0.5,JJ,QQ:0.75,KK:0.25,AKs:0.5,AKo:0.5,AQs:0.75,AJs:0.25,KQs:0.5','2r':'KK+,QQ:0.5,AKs,AKo:0.5,A5s:0.25','3c':'JJ:0.5,QQ,KK:0.75,AA:0.25,AKs,AKo:0.5','3r':'KK+,QQ:0.25,AKs:0.5'};
const LIMP='99-22,A9s-A2s,KTs-K2s,QTs-Q5s,J7s+,T7s+,96s+,85s+,75s+,64s+,54s,AJo-A2o,KJo-K7o,Q9o+,J9o+,T8o+,98o,87o',BBCHK='99:0.5,88-22,A9s-A2s,KJs-K2s,QJs-Q2s,J2s+,T2s+,92s+,82s+,72s+,62s+,52s+,42s+,32s,AJo-A2o,KQo-K2o,QJo-Q2o,JTo-J2o,T9o-T2o,98o-92o,87o-82o,76o-72o,65o-62o,54o-52o,43o-42o,32o'; // ước lượng cho pot có người limp
function guess(s,k,p){
  if(s.nR===0){if(k==='c')return parseRange(s.put[p]>=s.cur-EPS?BBCHK:LIMP);const w=p==='BB'?null:rfi(p);return w&&rangePct(w)>1?w:parseRange('TT+,AJs+,KQs,AQo+');}
  if(s.nR===1&&k==='c'){const o=VS_OPEN.BTN[F().tier[s.opener]]||VS_OPEN.BTN.CO;return pair({r:'',c:o.c}).c;}
  return parseRange(GUESS[Math.min(s.nR,3)+k]||GUESS['3r']);
}

/* ================= 2. SAU FLOP: đúng luật của cây cược mà solver dùng ================= */
const sizeB=(f,a)=>{const v=f*a.pot0;return v>=0.67*a.stk?a.stk:v;};
const sizeR=(f,a)=>{const i=a.inv[1-a.p],v=i+f*(a.pot0+2*i);return v>=0.67*a.stk?a.stk:v;};
const stNew=(pot0,stk)=>({pot0,stk,inv:[0,0],nR:0,p:0});
function treeOpts(a,bets,raises,maxRaise,noDonk){ // các nhánh tại một điểm, cùng thứ tự với cây của solver
  const q=1-a.p,call=a.inv[q]-a.inv[a.p],o=[],seen={},key=v=>Math.round(v*1000);
  if(call<=EPS){o.push({k:'x'});
    if(!(noDonk&&a.p===0))for(const f of bets){const v=sizeB(f,a);if(seen[key(v)])continue;seen[key(v)]=1;o.push({k:'b',to:v,amt:v,f,allin:v>=a.stk-EPS,pct:Math.round(v/a.pot0*100)});}}
  else{const iq=a.inv[q],pa=a.pot0+2*iq;o.push({k:'f'},{k:'c',to:iq,amt:call,allin:iq>=a.stk-EPS});
    if(iq<a.stk-EPS){const add=(to,f)=>{to=Math.min(to,a.stk);if(to<=iq+EPS||seen[key(to)])return;seen[key(to)]=1;o.push({k:'r',to,amt:to,f,ai:f===undefined,allin:to>=a.stk-EPS,pct:Math.round((to-iq)/pa*100)});};
      if(a.nR<maxRaise)raises.forEach(f=>add(sizeR(f,a),f));else if(a.stk-iq<=1.5*pa)add(a.stk);}}
  return o;
}
function resolve(x,a){ // hành động đã ghi → số tiền thật ở đúng điểm này; null nếu không còn hợp lệ
  const q=1-a.p,iq=a.inv[q],call=iq-a.inv[a.p],face=call>EPS;
  if(x.k==='x')return face?null:{k:'x'};
  if(x.k==='f')return face?{k:'f'}:null;
  if(x.k==='c')return face?{k:'c',to:iq,amt:call,allin:iq>=a.stk-EPS}:null;
  if(x.k==='b'){if(face||a.stk<=EPS)return null;const v=x.ai?a.stk:x.ra>0?Math.min(x.ra,a.stk):sizeB(x.f,a);return v>EPS?{k:'b',to:v,amt:v,allin:v>=a.stk-EPS,pct:Math.round(v/a.pot0*100)}:null;}
  if(!face||iq>=a.stk-EPS)return null;const v=x.ai?a.stk:x.ra>0?Math.min(x.ra,a.stk):sizeR(x.f,a);
  return v>iq+EPS?{k:'r',to:v,amt:v,allin:v>=a.stk-EPS,pct:Math.round((v-iq)/(a.pot0+2*iq)*100)}:null;
}
function postApply(a,o){ // trả về null nếu street còn tiếp, 'next' | 'fold' | 'allin' nếu xong
  const p=a.p,q=1-p;
  if(o.k==='f')return'fold';
  if(o.k==='x'){if(p===1)return'next';a.p=1;return null;}
  if(o.k==='c'){a.inv[p]=a.inv[q];return a.inv[q]>=a.stk-EPS?'allin':'next';}
  a.inv[p]=o.to;if(o.k==='r')a.nR++;a.p=q;return null;
}

// tab Chơi bot dùng lại đúng các luật này để giải và chấm ván đang chơi
G.tree={stNew,postApply,walkFlop:(s,x)=>walkFlop(s,x),findHand:(H,c)=>findHand(H,c)};
/* ================= 3. DỰNG VÁN: từ dữ liệu đã bấm ra danh sách bước ================= */
const U={H:null,R:null,cur:-1,pick:null,size:null,open:{},timer:0,undo:[],side:0,drafts:{},id:null,ask:null,inited:false,msg:'',tip:''};
const blank=(hero)=>({v:1,f:F().id,hero:hero&&F().order.includes(hero)?hero:'CO',cards:null,stack:null,tree:'std',pre:[],board:[],post:[[],[],[]],opp:null});
function demo(){ // ván mẫu: CO open, BTN 3-bet, CO call; flop có sẵn lời giải nên hiện ngay
  const O=F().order,H=blank('CO');H.cards=[card('Js'),card('Jh')];
  O.slice(0,O.indexOf('CO')).forEach(p=>H.pre.push({s:p,k:'f',n:0,auto:1}));H.pre.push({s:'CO',k:'r',n:0},{s:'BTN',k:'r',n:1});
  O.slice(O.indexOf('BTN')+1).forEach(p=>H.pre.push({s:p,k:'f',n:2,auto:1}));H.pre.push({s:'CO',k:'c',n:2});
  H.board=['Ks','8h','3d','5c','2h'].map(card);H.post=[[{k:'x'},{k:'b',f:0.33},{k:'c'}],[{k:'x'},{k:'b',f:0.66},{k:'c'}],[{k:'x'},{k:'b',f:0.66},{k:'c'}]];return H;
}
function treeBase(H){const T=G.TREES[H.tree]||G.TREES.std;return G.treeCfgOf(Object.assign(G.getInputs(),{bF:T.bF,bT:T.bT,bR:T.bR}));}
function build(H){
  const f=F(),O=f.order,S=H.stack>0?H.stack:f.stack,s=preStart(S),R={S,steps:[],rg:{},est:{},pre:s,tree:treeBase(H),next:null,end:null,pl:null,root:[],first:[],deal:[],multi:null};
  O.forEach(p=>{R.rg[p]=ONE;});
  const snap=()=>({pot:sumV(s.put),left:Object.fromEntries(O.map(p=>[p,S-s.put[p]])),out:Object.assign({},s.out)});
  R.start=snap();let n=0;
  for(const x of H.pre){
    const p=preNext(s);if(p!==x.s)break;const opts=preOpts(s,p);if(x.k==='c'&&s.nR===0&&!s.limp)opts.push({k:'c',lab:'Limp',to:s.cur});const o=opts.find(y=>y.k===x.k);
    if(!(o||(x.k==='r'&&x.amt>0&&s.cur<S))||(x.k!=='f'&&x.n!==s.nR))break;
    const to=x.k==='r'?(x.amt>0?Math.min(x.amt,S):o.to):x.k==='c'?o.to:0;if(x.k==='r'&&!(to>s.cur+EPS))break;
    const sit=preSit(s,p),st={t:'a',st:-1,seat:p,k:x.k,x,j:n,hero:p===H.hero,sit,opts,to,nR:s.nR,cap:s.S,cur:s.cur,pot:sumV(s.put),toCall:Math.min(s.cur,S)-s.put[p],left:S-s.put[p],lab:x.k==='f'?'Fold':x.k==='c'?o.lab:to>=S-EPS?'All-in':raiseName(s)};
    if(x.k!=='f'){ // range của ghế này sau hành động vừa rồi
      const d=sit?G.preData(p,sit):null;let g=d?(x.k==='r'?d.r:d.c):null;if(!g||rangePct(g)<0.3){g=guess(s,x.k,p);R.est[p]=1;}
      let w=mul(R.rg[p],g);if(rangePct(w)<0.05){w=g;R.est[p]=1;}R.rg[p]=w;}
    preApply(s,p,x.k,to);st.after=snap();R.steps.push(st);n++;
  }
  H.pre.length=n; // sửa một bước làm các bước sau không còn hợp lệ thì bỏ phần sau
  const al=preAlive(s);
  if(preNext(s)){const c=preCands(s);R.next={t:'pre',cands:c,rest:al.filter(p=>!c.some(y=>y.s===p))};return R;}
  R.pot=sumV(s.put);R.stk=S-s.cur;R.nR=s.nR;R.aggr=s.raiser;
  if(al.length<2){R.end={t:'walk',win:al[0],pot:R.pot};return R;}
  if(!al.includes(H.hero)){R.end={t:'out',pot:R.pot};return R;}
  if(R.stk<=0.01){R.end={t:'allin',pot:R.pot};return R;}
  let A=al.slice().sort((a,b)=>postIdx(a)-postIdx(b));
  if(A.length>2){R.multi=A.filter(p=>p!==H.hero);R.opp=R.multi.includes(H.opp)?H.opp:R.multi.includes(s.raiser)?s.raiser:R.multi[R.multi.length-1];A=A.filter(p=>p===H.hero||p===R.opp);}
  R.pl=A;R.hp=A.indexOf(H.hero);R.std=!R.multi&&s.nR<=3&&!R.est[A[0]]&&!R.est[A[1]]&&R.steps.every(y=>y.k==='f'||A.includes(y.seat));
  let pot=R.pot,stk=R.stk;const left=Object.fromEntries(O.map(p=>[p,S-s.put[p]])),out=Object.assign({},s.out);O.forEach(p=>{if(!A.includes(p))out[p]=1;});
  const psnap=a=>{const l=Object.assign({},left);A.forEach((p,k)=>{l[p]=a.stk-a.inv[k];});return{pot:a.pot0+a.inv[0]+a.inv[1],left:l,out:Object.assign({},out)};};
  for(let st=0;st<3;st++){
    const need=st+3;if(H.board.length<need){R.next={t:'board',st,n:need-H.board.length};return R;}
    const a=stNew(pot,stk);R.root[st]={pot,stk};R.deal[st]=R.steps.length;R.steps.push({t:'d',st,cards:st===0?H.board.slice(0,3):[H.board[st+2]],pot,stk,after:psnap(a)});R.first[st]=R.steps.length;
    const L=H.post[st];let over=null,g=0;
    while(!over){
      const o=L[g]?resolve(L[g],a):null;
      if(!o){L.length=g;R.next={t:'post',st,seat:A[a.p],p:a.p,a:cp(a)};return R;}
      const a0=cp(a),x={t:'a',st,seat:A[a.p],p:a.p,k:o.k,x:L[g],j:g,hero:a.p===R.hp,o,to:o.to||0,a0,pot:a.pot0+a.inv[0]+a.inv[1],toCall:Math.max(0,a.inv[1-a.p]-a.inv[a.p]),left:a.stk-a.inv[a.p]};
      over=postApply(a,o);if(o.k==='f')out[x.seat]=1;x.after=psnap(a);R.steps.push(x);g++;
    }
    L.length=g;const iv=Math.min(a.inv[0],a.inv[1]);
    if(over==='fold'){const x=R.steps[R.steps.length-1];R.end={t:'fold',who:x.seat,win:A[1-x.p],pot:x.pot};return R;}
    pot=a.pot0+2*iv;stk=a.stk-iv;
    if(over==='allin'||stk<=1e-6){R.end={t:'allin',pot};return R;}
  }
  R.end={t:'show',pot};return R;
}

/* ================= 4. PHÂN TÍCH: chart preflop, lời giải flop trong kho hoặc giải ngay, turn và river giải riêng ================= */
const AN={W:null,fl:null,req:null,v:[null,null,null],live:[null,null,null],res:[],n:0,sp:null,note:null};
const pctList=b=>b.map(x=>+(x*100).toFixed(1)).join(', '),r1=x=>parseFloat((x*100).toFixed(1))/100;
/* cỡ cược của một street = cỡ có sẵn + những cỡ thật khác hẳn trong ván này */
function streetCfg(R,st){
  const t=R.tree,lo=st===0?0.75:0.92,near=(v,x)=>x/v>=lo&&x/v<=1/lo,eb=[],er=[];
  for(const s of R.steps){if(s.t!=='a'||s.st!==st||(s.k!=='b'&&s.k!=='r'))continue;
    const a=s.a0,all=s.to>=a.stk-EPS,have=(s.k==='b'?t.bets[st].map(f=>sizeB(f,a)):treeOpts(a,[],t.raises[st],t.maxRaise).filter(o=>o.k==='r').map(o=>o.to));
    if(have.some(v=>all?v>=a.stk-EPS:v<a.stk-EPS&&near(v,s.to)))continue;
    if(s.k==='b')eb.push(r1(s.to/a.pot0));else if(a.nR<t.maxRaise)er.push(r1((s.to-a.inv[1-a.p])/(a.pot0+2*a.inv[1-a.p])));}
  const uniq=(b,e)=>b.concat(e.filter((x,i)=>x>0&&!b.includes(x)&&e.indexOf(x)===i)).sort((x,y)=>x-y);
  return{bets:t.bets.map((b,k)=>k===st&&eb.length?uniq(b,eb):b),raises:t.raises.map((b,k)=>k===st&&er.length?uniq(b,er):b),extra:eb.length+er.length>0,er:er.length>0};
}
/* đường đánh thật → chỉ số nhánh trong cây; cỡ thật gần cỡ có sẵn thì khớp vào cỡ gần nhất */
function mapStreet(R,st,cfg,pot,stk,noDonk){
  const a=stNew(pot,stk),idx=[],far=[],n=R.steps.filter(s=>s.t==='a'&&s.st===st).length;let same=true;
  for(const s of R.steps){if(s.t!=='a'||s.st!==st)continue;
    const o=treeOpts(a,cfg.bets[st],cfg.raises[st],R.tree.maxRaise,noDonk);let b=-1;
    if(s.k==='b'||s.k==='r'){let d=1e9;o.forEach((y,i)=>{if(y.k!==s.k)return;const e=Math.abs(Math.log(y.to/s.to));if(e<d){d=e;b=i;}});if(b>=0&&d>0.004){same=false;far[idx.length]=G.actLong(o[b]);}}
    else b=o.findIndex(y=>y.k===s.k);
    if(b<0)return{idx,far,same:false,bad:true};
    idx.push(b);if(postApply(a,o[b]))break;}
  return{idx,far,same,bad:idx.length<n};
}
function spec(H,R){ // toàn bộ thông tin để giải flop của ván này
  if(!R.pl||H.board.length<3)return null;
  const f=F(),O=f.order,o=R.pl[0],i=R.pl[1],board=H.board.slice(0,3),ab=O.indexOf(o)<O.indexOf(i),op=ab?o:i,df=ab?i:o,type=R.nR<=1?'SRP':R.nR===2?'3BP':'4BP',sc=scenario(op,df,type);
  let rO=R.rg[o],rI=R.rg[i],custom=null,added=false;
  const sv=R.std?G.savedRange(f.id+'|'+op+'|'+df+'|'+type):null;
  if(sv)custom={oop:sv.oop,ip:sv.ip};else if(!R.std)custom={oop:rangeToString(rO),ip:rangeToString(rI)};
  if(custom){rO=parseRange(custom.oop);rI=parseRange(custom.ip);}
  if(H.cards){const c=cls(H.cards),r=R.hp?rI:rO;
    if(!(r[c]>=0.01)){const w=Float32Array.from(r);w[c]=0.02;added=true;custom={oop:rangeToString(R.hp?rO:w),ip:rangeToString(R.hp?w:rI)};rO=parseRange(custom.oop);rI=parseRange(custom.ip);}}
  const x0=H.post[0][0],donk0=sc.aggressor===o,donk=donk0||R.aggr===o||!R.pl.includes(R.aggr)||!!(x0&&x0.k==='b'),sz=streetCfg(R,0),t=R.tree,pot=+fmt(R.pot,2),stack=+fmt(R.stk,2);
  const tc={bets:sz.bets,raises:sz.raises,maxRaise:t.maxRaise,rake:t.rake,rakeCap:t.rakeCap},cb=canonBoard(board);
  const key=solKey({board:cb.board,pot,stack,bets:tc.bets,raises:tc.raises,donk,maxRaise:tc.maxRaise,rake:tc.rake,rakeCap:tc.rakeCap,rOOP:rO,rIP:rI});
  const set=Object.assign(G.getInputs(),{bF:pctList(sz.bets[0]),bT:pctList(sz.bets[1]),bR:pctList(sz.bets[2]),donk:donk&&!donk0});
  return{key,cb,board,pot,stack,donk,tc,sz,rO,rI,added,label:f.id+' '+o+' vs '+i+' '+type,can:sz.bets[0].length<=3&&!sz.er,
    spot:{f:f.id,picks:[o,i],type,board,custom,pot:String(pot),stack:String(stack),set},
    cfg:q=>Object.assign({board,ranges:[G.toCombos(rO),G.toCombos(rI)],pot,stack,T:q[0],R:q[1],donk,memLimit:G.memCap()},tc)};
}
function killEng(){if(AN.W){AN.W.terminate();AN.W=null;}AN.req=null;}
function eng(){
  if(AN.W)return AN.W;const w=AN.W=new G.Engine();
  w.onerror=()=>{if(AN.W!==w)return;const fl=AN.fl;killEng();if(fl&&!fl.snap)fl.err='Solver gặp lỗi trên trình duyệt này.';pump();};
  w.onmessage=e=>{if(AN.W===w)onMsg(e.data);};return w;
}
function onMsg(m){
  const fl=AN.fl;
  if(m.type==='init'){if(fl)fl.run.info=m.info;}
  else if(m.type==='progress'){if(!fl||fl.snap)return;if(m.expl!=null){fl.expl=m.expl;if(fl.expl<=4&&(!fl.pq||fl.expl<=fl.pq.at/2))peek(fl);}
    const ex=m.expl!=null?m.expl:m.est!=null?m.est:fl.expl;let f=m.iter/500;if(ex>0)f=Math.max(f,Math.min(0.99,Math.log(100/ex)/Math.log(100/fl.tgt)));
    fl.pct=Math.max(fl.pct||3,Math.min(100,f*100));fl.txt='Đang giải flop · vòng '+m.iter+(ex!=null?' · còn lệch '+fmt(ex,1)+'% pot':'')+' · '+fmt(m.ms/1000,0)+' giây';prog(fl.pct,fl.txt);}
  else if(m.type==='peek'){if(fl&&!fl.snap&&fl.pq&&fl.pq.n===m.id){fl.prov=m.snap;pump();}}
  else if(m.type==='done'){if(!fl)return;fl.snap=m.snap;fl.prov=fl.pq=null;fl.meta={T:fl.run.info?fl.run.info.T:13,R:fl.run.info?fl.run.info.R:7,expl:m.expl,iter:m.iter,ev2:1,ac:1};G.storeOffer(fl.job,fl.run,m);pump();}
  else if(m.type==='error'){if(fl&&!fl.snap){fl.err=m.msg;killEng();pump();}}
  else if(m.type==='subprog2'){const q=AN.req;if(q&&q.id===m.id){q.pct=Math.max(3,Math.min(100,Math.log(100/Math.max(0.01,m.expl))/Math.log(100/0.3)*100));q.txt='Đang giải '+STN[q.st].toLowerCase()+' '+cTxt(q.card)+' · vòng '+m.iter+' · còn lệch '+fmt(m.expl,1)+'% pot';prog(q.pct,q.txt);}}
  else if(m.type==='sub'){const q=AN.req;if(q&&q.id===m.id){if(!m.part)AN.req=null;m.views.forEach(v=>{v.hands=m.hands;});AN.v[q.st]=Object.assign({},q,{views:m.views,hands:m.hands,expl:m.expl,iter:m.iter,ms:m.ms,part:!!m.part});pump();}}
  else if(m.type==='suberr'){const q=AN.req;if(q&&q.id===m.id){AN.req=null;AN.v[q.st]=Object.assign({},q,{views:null,err:m.msg});pump();}}
}
function peek(fl){if(!AN.W||!fl.run.info)return;fl.pq={n:++AN.n,at:fl.expl};AN.W.postMessage({type:'peek',id:fl.pq.n});} // flop còn đang giải: xin ảnh chụp tạm để chấm thử
function ensureFlop(sp,hi){
  let fl=AN.fl;if(fl&&fl.key===sp.key&&!hi)return fl;
  killEng();AN.v=[null,null,null];
  fl=AN.fl={key:sp.key,snap:null,meta:null,err:null,expl:null,tgt:hi?0.5:1,pct:3,txt:hi?'Đang giải kỹ hơn':'Đang tìm trong kho lời giải',run:{info:null},job:{key:sp.key,cb:sp.cb,label:sp.label}};
  const go=ent=>{if(AN.fl!==fl)return;
    if(ent&&G.metaFits(ent.meta,hi?16:9,hi?9:6,1)){try{fl.snap=mapSnapSuits(unpackSnap(ent.snap),sp.cb.inv);fl.meta=ent.meta;}catch(_){fl.snap=null;}}
    if(fl.snap){pump();return;}
    let a=0,b=0;for(let k=0;k<169;k++){a+=sp.rO[k];b+=sp.rI[k];}
    if(!(a>0)||!(b>0)){fl.err='Một bên không có range nào ở tình huống này nên không giải được.';pump();return;}
    fl.txt='Flop này chưa có trong kho, đang giải ngay trên máy bạn';prog(fl.pct,fl.txt);
    try{const q=hi?[16,9]:[13,7];eng().postMessage({type:'solve',cfg:sp.cfg(G.fitAcc(sp.cfg(q))||q),maxIter:500,every:10,target:fl.tgt});}catch(e){fl.err='Không khởi động được solver trên trình duyệt này.';pump();}};
  Promise.resolve(U.H.tree==='full'?G.libFull():null).then(()=>G.storeGet(sp.key)).then(go,()=>go(null));
  return fl;
}
function walkFlop(snap,idx,W0){ // đi theo đường đánh thật trên lời giải flop
  let node=snap.root;const H=snap.hands,hands=[{c1:H[0],c2:H[1]},{c1:H[2],c2:H[3]}],reach=[Float32Array.from(snap.W[0]),Float32Array.from(snap.W[1])],views=[],fr=[];
  for(let i=0;i<=idx.length;i++){
    views.push({kind:node.k,player:node.player,actions:node.actions,strat:node.strat,ev:node.ev,eq:node.eq,pot:node.pot,stk:node.stk,street:0,reach:[reach[0].slice(),reach[1].slice()],hands});
    if(i===idx.length||node.k!=='node'||!(idx[i]<node.actions.length))break;
    const p=node.player,r=reach[p],n=r.length,so=idx[i]*n;let t=0,u=0;for(let h=0;h<n;h++){t+=r[h];u+=r[h]*node.strat[so+h];}
    const f=t>0?u/t:0,fl=f<0.015?0.02:0;fr.push(f);for(let h=0;h<n;h++)r[h]*=Math.max(node.strat[so+h],fl);node=node.ch[idx[i]];}
  return{views,hands,fr};
}
const findHand=(H,c)=>{const a=Math.min(c[0],c[1]),b=Math.max(c[0],c[1]);for(let h=0;h<H.c1.length;h++)if(H.c1[h]===a&&H.c2[h]===b)return h;return -1;};
const hashR=r=>{let h=5381;for(let i=0;i<r.length;i++)h=(Math.imul(h,33)^Math.round(r[i]*1e5))>>>0;return h.toString(36);};
function subReq(H,R,sp,st){ // yêu cầu giải turn hoặc river
  const pv=AN.v[st-1],last=pv.views[pv.views.length-1],cd=H.board[st+2],hero=H.cards?[R.hp,H.cards[0],H.cards[1]]:null,sz=streetCfg(R,st),same=pv.map.same&&last.pot>0,pot=same?last.pot:R.root[st].pot,stk=same?last.stk:R.root[st].stk;
  let base=[],key,cfg,clean;
  if(st===2&&pv.clean&&same&&!sz.extra){base=pv.map.idx.concat(cd);key=pv.key;cfg=pv.cfg;clean=true;} // river nằm sẵn trong lời giải turn
  else{
    const ranges=[[],[]];let forced=false;
    for(let p=0;p<2;p++){const r=last.reach[p],X=pv.hands[p];let mx=0;for(let h=0;h<r.length;h++)if(r[h]>mx)mx=r[h];
      let hi=hero&&hero[0]===p?findHand(X,H.cards):-1;
      for(let h=0;h<r.length;h++){if(X.c1[h]===cd||X.c2[h]===cd)continue;let w=r[h];if(h===hi&&w<0.004*mx){w=0.004*mx;forced=true;}if(w>5e-4)ranges[p].push(X.c1[h],X.c2[h],w);}
      if(hero&&hero[0]===p&&hi<0){forced=true;ranges[p].push(Math.min(H.cards[0],H.cards[1]),Math.max(H.cards[0],H.cards[1]),0.004*(mx||1));}}
    cfg=Object.assign({},sp.tc,{board:H.board.slice(0,st+3),ranges,pot,stack:stk,T:1,R:st===1?48:1,donk:sp.donk,memLimit:1.5e9,bets:sz.bets,raises:sz.raises});
    key=[cfg.board.join('.'),fmt(pot,4),fmt(stk,4),JSON.stringify(sz.bets),JSON.stringify(sz.raises),hashR(ranges[0]),hashR(ranges[1])].join('|');
    clean=!forced&&!sz.extra&&same&&pv.good;
  }
  const map=mapStreet(R,st,sz,pot,stk,false),paths=[];for(let k=0;k<=map.idx.length;k++)paths.push(base.concat(map.idx.slice(0,k)));
  return{st,card:cd,key,cfg,paths,map,hero,open:!sz.extra,clean0:clean,empty:!cfg.ranges[0].length||!cfg.ranges[1].length,rid:key+'#'+paths.map(p=>p.join('.')).join(';')};
}
function streetGood(v){ // rare = có nước mà lời giải gần như không dùng; good = không có nước như vậy và hand của bạn vẫn còn trong range
  const last=v.views[v.views.length-1],fr=v.fr||(last.crumbs||[]).filter(c=>c.t==='a').map(c=>c.f);v.fr=fr;v.rare=fr.some(f=>f<0.015);
  if(v.rare)return false;
  if(v.hero){const h=findHand(v.hands[v.hero[0]],[v.hero[1],v.hero[2]]);if(h<0||!(last.reach[v.hero[0]][h]>5e-4))return false;}
  return true;
}
function pump(){ // chạy mỗi khi ván đổi hoặc có thêm lời giải
  const H=U.H,R=U.R;if(!H||!R||H.f!==F().id)return; // vừa đổi sang bàn khác (ví dụ từ tab Luyện tập): ván này thuộc bàn cũ, lúc mở lại tab sẽ dựng lại
  AN.res=[];AN.live=[null,null,null];AN.note=null;AN.wait=null;
  R.steps.forEach((s,i)=>{if(s.t==='a'&&s.st<0)AN.res[i]=resPre(s);});
  const sp=AN.sp=spec(H,R);if(sp)postRun(H,R,sp);
  draw();
}
function postRun(H,R,sp){
  const fl=ensureFlop(sp),hero=H.cards?[R.hp,H.cards[0],H.cards[1]]:null;
  if(fl.err){AN.note={err:fl.err};return;}
  if(!fl.snap){AN.wait={st:0,pct:fl.pct,txt:fl.txt};
    if(fl.prov){const mm=mapStreet(R,0,sp.sz,sp.pot,sp.stack,!sp.donk),q=Object.assign(walkFlop(fl.prov,mm.idx),{st:0,map:mm,hero,part:true});streetGood(q);fill(R,q);}
    return;}
  const m=mapStreet(R,0,sp.sz,sp.pot,sp.stack,!sp.donk),w=walkFlop(fl.snap,m.idx),v0=AN.v[0]=Object.assign(w,{st:0,map:m,hero,key:sp.key,open:sp.can,expl:fl.meta.expl,ev2:!!fl.meta.ev2});
  v0.good=streetGood(v0);v0.clean=v0.good&&m.same;fill(R,v0);
  for(let st=1;st<3;st++){
    if(R.deal[st]===undefined)return;
    const pv=AN.v[st-1];if(pv.map.bad){fillNone(R,st,'Đường đánh trước đó không có trong cây cược nên phần này chưa phân tích được.');return;}
    const q=subReq(H,R,sp,st),old=AN.v[st];
    if(q.empty){fillNone(R,st,'Trên lá này một bên không còn hand nào trong range.');return;}
    if(!old||old.rid!==q.rid||old.part){
      if(!AN.req||AN.req.rid!==q.rid){q.id=++AN.n;q.pct=3;q.txt='Đang giải '+STN[st].toLowerCase()+' '+cTxt(q.card);AN.req=q;
        eng().postMessage({type:'sub',id:q.id,key:q.key,cfg:q.cfg,paths:q.paths,target:st===1?0.3:0.1,maxIter:st===1?300:400,keep:G.isPhone()?2:3});}
      AN.wait={st,pct:AN.req.pct,txt:AN.req.txt};if(old&&old.views&&old.rid===q.rid){old.hero=q.hero;streetGood(old);fill(R,old);}return;}
    if(!old.views){AN.note={err:'Không giải được '+STN[st].toLowerCase()+' này: '+(old.err||'')};return;}
    old.map=q.map;old.hero=q.hero;old.open=q.open;old.good=streetGood(old);old.clean=old.good&&q.clean0&&q.map.same;fill(R,old);
  }
}
const fillNone=(R,st,t)=>{R.steps.forEach((s,i)=>{if(s.t==='a'&&s.st>=st)AN.res[i]={none:t};});};
function fill(R,V){
  let soft=false;AN.live[V.st]=V;
  V.map.idx.forEach((ix,k)=>{const i=R.first[V.st]+k,s=R.steps[i],v=V.views[k];if(!s||!v||v.kind!=='node')return;
    AN.res[i]=resPost(s,v,ix,V,soft);if(V.fr[k]<0.015&&!s.hero)soft=true;});
  if(V.map.bad){const i=R.first[V.st]+V.map.idx.length;for(let k=i;k<R.steps.length;k++)if(R.steps[k].t==='a')AN.res[k]={none:'Cây cược không có nước này (ví dụ raise lần thứ ba trên một street), nên từ đây chưa phân tích được.'};}
}
/* ---------- chấm một bước ---------- */
function resPre(s){
  const d=s.sit?G.preData(s.seat,s.sit):null;if(!d)return{none:'Chart chưa có tình huống này (ví dụ pot có người limp, cold call 3-bet hoặc đối mặt 5-bet), nên bước này không chấm điểm.'};
  let t=0,r=0,c=0;for(let i=0;i<169;i++){const w=d.prior[i]*cellCombos(i);t+=w;r+=w*d.r[i];c+=w*d.c[i];}
  const mk=(a,b)=>{const o=[{name:d.labels[0],color:COL.b2,freq:a,k:'r'}];if(s.sit.kind!=='rfi')o.push({name:d.labels[1],color:COL.p,freq:b,k:'c'});else if(s.k==='c')o.push({name:'Limp',color:COL.p,freq:0,k:'c'});o.push({name:'Fold',color:COL.f,freq:Math.max(0,1-a-b),k:'f'});return o;};
  const o={pre:true,d,all:mk(t?r/t:0,t?c/t:0)};o.fr=(o.all.find(x=>x.k===s.k)||{freq:0}).freq;
  if(s.hero&&U.H.cards){const k=cls(U.H.cards);o.items=mk(d.r[k],d.c[k]);o.ch=o.items.findIndex(x=>x.k===s.k);o.outside=!(d.prior[k]>=0.01);
    if(o.ch>=0){const top=Math.max(...o.items.map(x=>x.freq)),it=o.items[o.ch];o.best=o.items.reduce((a,b)=>b.freq>a.freq?b:a);o.g=G.grade(it.freq,top,null,1);o.tag=o.g.v>=2?G.tagOf(true,it.k,o.best.k,false):null;}}
  return o;
}
function rangeFreq(v,p){ // tần suất từng nhánh tính trên cả range, cùng con số với lưới và tab Giải flop
  const A=v.actions.length,X=v.hands[p],n=X.c1.length,r=v.reach[p],o=new Float64Array(A);let t=0;
  for(let h=0;h<n;h++){const w=r[h];if(!(w>1e-6))continue;t+=w;for(let a=0;a<A;a++)o[a]+=w*v.strat[a*n+h];}
  return Array.from(o,x=>t>0?x/t:0);
}
function resPost(s,v,ix,V,soft){
  const H=U.H,A=v.actions,nA=A.length,meta=G.actMeta(v),f=rangeFreq(v,s.p),o={v,ix,meta,V,soft,all:meta.order.map(a=>({a,name:G.actLong(A[a]),color:meta.col[a],freq:f[a],k:A[a].k})),fr:f[ix]};
  if(!s.hero||!H.cards)return o;
  const X=v.hands[s.p],n=X.c1.length,h=findHand(X,H.cards);if(h<0)return o;
  const it=meta.order.map(a=>({a,name:G.actLong(A[a]),color:meta.col[a],freq:v.strat[a*n+h],ev:v.ev?v.ev[a*n+h]:NaN,k:A[a].k}));
  o.items=it;o.ch=it.findIndex(x=>x.a===ix);const e=v.eq&&v.eq[s.p]?v.eq[s.p][h]:NaN;if(e===e)o.eq=e;
  if(nA<2){o.only=true;return o;}
  const evs=it.filter(x=>x.ev===x.ev),hasEv=evs.length===it.length,me=it[o.ch],best=hasEv?Math.max(...it.map(x=>x.ev)):0,top=Math.max(...it.map(x=>x.freq));o.hasEv=hasEv;
  let w0=0;for(let k=0;k<n;k++)w0=Math.max(w0,v.reach[s.p][k]);o.off=hasEv&&V.st===0&&!V.part&&!V.ev2&&!(v.reach[s.p][h]>0.004*w0);o.prov=!!V.part;o.old=V.st===0&&!V.part&&!V.ev2&&me.freq<0.2&&me.freq<top;
  let bi=it.reduce((a,b)=>b.freq>a.freq?b:a);
  if(o.off){ // hand này đã đi lệch lời giải ngay trên street này: chỉ còn dùng EV để chấm
    const L=Math.max(0,best-me.ev),lp=L/v.pot*100;bi=it.reduce((a,b)=>b.ev>a.ev?b:a);
    o.g=lp<0.5?{v:0,pts:100,loss:0}:lp<1.5?{v:1,pts:95,loss:L,lp}:G.grade(0,1,L,v.pot);}
  else{o.g=G.grade(me.freq,top,hasEv?best-me.ev:null,v.pot);if(hasEv)for(const x of it)if(x.freq>0.005&&x.ev>bi.ev+1e-9)bi=x;}
  o.best=bi;o.tag=o.g.v>=2?G.tagOf(false,me.k,bi.k,me===bi):null;return o;
}
/* tổng kết cả ván */
function total(){
  const o={n:0,pts:0,loss:0,worst:null,wait:0,none:0,tags:[]};
  U.R.steps.forEach((s,i)=>{if(s.t!=='a'||!s.hero)return;const r=AN.res[i];if(!r){o.wait++;return;}if(!r.g){o.none++;return;}
    o.n++;o.pts+=r.g.pts;o.loss+=r.g.loss||0;if(r.tag)o.tags.push(r.tag);if(r.g.v>=2&&(!o.worst||r.g.pts<AN.res[o.worst].g.pts||(r.g.pts===AN.res[o.worst].g.pts&&(r.g.loss||0)>(AN.res[o.worst].g.loss||0))))o.worst=i;});
  o.avg=o.n?Math.round(o.pts/o.n):0;return o;
}

/* ================= 5. THAO TÁC ================= */
function mark(){U.undo.push(JSON.stringify([U.H,U.cur]));if(U.undo.length>60)U.undo.shift();U.msg=U.tip='';}
function refresh(cur){ // sau khi ván đổi
  stopPlay();U.R=build(U.H);const n=U.R.steps.length;U.cur=cur===undefined?n-1:Math.max(-1,Math.min(n-1,cur));U.size=null;U.ask=null;U.side=0;
  if(U.pick){const p=U.pick;if(p.t==='b'&&U.R.deal[p.st]===undefined&&!(U.R.next&&U.R.next.t==='board'&&U.R.next.st===p.st))U.pick=null;}
  else autoPick();
  persist();pump();
}
function autoPick(){const x=U.R.next;if(x&&x.t==='board')U.pick={t:'b',st:x.st,auto:true};}
function doPre(p,k,amt){
  const c=U.R.next.cands,n=U.R.pre.nR;mark();for(const x of c){if(x.s===p)break;U.H.pre.push({s:x.s,k:'f',n,auto:1});}
  const x={s:p,k,n};if(amt>0)x.amt=amt;U.H.pre.push(x);G.sndAct({k:k==='r'?'b':k});refresh();
}
function doRest(){const c=U.R.next.cands,n=U.R.pre.nR;mark();c.forEach(x=>U.H.pre.push({s:x.s,k:'f',n,auto:1}));refresh();}
function doPost(x){mark();U.H.post[U.R.next.st].push(x);G.sndAct(x);refresh();}
function doEdit(i,x){ // sửa một bước đã ghi; các bước sau được giữ nếu vẫn còn hợp lệ
  const s=U.R.steps[i];mark();
  if(s.st<0){const y={s:s.seat,k:x.k,n:s.nR};if(x.amt>0)y.amt=x.amt;U.H.pre[s.j]=y;}else U.H.post[s.st][s.j]=x;
  G.sndAct({k:x.k==='r'?'b':x.k});refresh(i);
}
function setAmt(v,ai){ // cỡ thật gõ tay
  const z=U.size,R=U.R;if(!z)return;let s=z.i>=0?R.steps[z.i]:null;
  if(z.pre){const S=R.S,cur=s?s.cur:R.pre.cur,to=ai?S:Math.min(S,v);if(!(to>cur)){U.size.err='Phải lớn hơn '+bb(cur);drawStrip();return;}
    if(s)doEdit(z.i,{k:'r',amt:to});else doPre(z.seat,'r',to);return;}
  const a=s?s.a0:R.next.a,iq=a.inv[1-a.p],face=iq-a.inv[a.p]>EPS,to=ai?a.stk:Math.min(a.stk,v);
  if(!(to>(face?iq:0)+EPS)){U.size.err=face?'Phải lớn hơn '+bb(iq):'Hãy nhập số bb';drawStrip();return;}
  const x={k:face?'r':'b'};if(to>=a.stk-EPS)x.ai=1;else x.ra=to;if(s)doEdit(z.i,x);else doPost(x);
}
function newHand(H,keep){U.undo=keep?U.undo:[];U.H=H;U.id=null;U.open={};U.pick=H.cards?null:{t:'h'};refresh(H.pre.length?undefined:-1);}
function pickCard(c){
  const p=U.pick,H=U.H;if(!p)return;mark();
  if(p.t==='h'){let a=H.cards?H.cards.slice():(p.buf||[]);const k=a.indexOf(c);if(k>=0)a.splice(k,1);else{if(a.length>=2)a.shift();a.push(c);}
    if(a.length===2){H.cards=a;p.buf=null;if(!p.edit){U.pick=null;autoPick();}G.snd('deal');}else{H.cards=null;p.buf=a;}
    const keep=U.pick;refresh(U.cur);U.pick=keep;draw();if(!U.pick||U.pick.t!=='h')toStrip();return;}
  if(p.st===0){let a=H.board.slice(0,3);const rest=H.board.slice(3),k=a.indexOf(c);if(k>=0)a.splice(k,1);else{if(a.length>=3)a.shift();a.push(c);}
    H.board=a.length===3?a.concat(rest):a;if(a.length<3)p.hold=rest;else if(p.hold){H.board=a.concat(p.hold.filter(x=>!a.includes(x)));p.hold=null;}
    G.snd('deal');if(a.length===3)U.pick=null;refresh(a.length===3?undefined:U.cur);if(a.length===3&&U.R.deal[0]!==undefined&&!U.H.post[0].length)U.cur=U.R.deal[0];draw();if(!U.pick)toStrip();return;}
  H.board[p.st+2]=c;U.pick=null;G.snd('flip');refresh();toStrip();
}
function used(){const p=U.pick,H=U.H,o=new Set();if(p.t!=='h')(H.cards||[]).forEach(c=>o.add(c));H.board.forEach((c,i)=>{if(p.t==='h'||(p.st===0?i>2:i!==p.st+2))o.add(c);});return o;}
/* ---------- phát lại ---------- */
const frames=()=>{const S=U.R.steps;return S.map((s,i)=>i).filter(i=>{const s=S[i];return!(s.t==='a'&&s.st<0&&s.k==='f'&&!s.hero&&i<S.length-1);});};
function stopPlay(){if(U.timer){clearTimeout(U.timer);U.timer=0;}}
function step(d){const f=frames();let to;if(d>0){to=f.find(i=>i>U.cur);if(to===undefined)return false;}else{const b=f.filter(i=>i<U.cur);to=b.length?b[b.length-1]:-1;}
  U.cur=to;U.size=null;U.side=0;if(d>0&&to>=0){const s=U.R.steps[to];if(s.t==='d')G.snd(s.st?'flip':'deal');else G.sndAct({k:s.k==='r'?'b':s.k});}draw();return true;}
function play(){if(U.timer){stopPlay();draw();return;}const f=frames();if(!f.length)return;if(U.cur>=f[f.length-1])U.cur=-1;
  const tick=()=>{U.timer=0;if($('#view-hand').hidden)return;const more=step(1);if(more&&frames().some(i=>i>U.cur))U.timer=setTimeout(tick,1300);drawCtl();};U.timer=setTimeout(tick,U.cur<0?350:80);draw();}
function select(i){stopPlay();U.cur=i;U.size=null;U.side=0;draw();}

/* ================= 6. VẼ ================= */
let gridCells=null,anaKey='',stKey='';
function draw(){if($('#view-hand').hidden)return;drawSet();drawStrip();drawPick();drawStage();drawAna();drawGrid();drawInv();drawBook();drawCtl();}
function prog(p,t){const b=$('#hrProg'),x=$('#hrProgT');if(b)b.style.width=p.toFixed(0)+'%';if(x)x.textContent=t+'.';if(AN.wait){AN.wait.pct=p;AN.wait.txt=t;}}
function drawSet(){
  const H=U.H,O=F().order,sel=$('#hrHero');sel.innerHTML=O.map(p=>'<option value="'+p+'"'+(p===H.hero?' selected':'')+'>'+p+'</option>').join('');
  const b=$('#hrCards');b.innerHTML=H.cards?hi(H.cards).map(c=>cardHTML(c)).join(''):'Chọn 2 lá';b.classList.toggle('need',!H.cards);b.setAttribute('aria-label',H.cards?'Bài của tôi: '+H.cards.map(cTxt).join(' ')+'. Bấm để đổi':'Chọn 2 lá bài của tôi');
  const st=$('#hrStack');if(document.activeElement!==st)st.value=fmt(H.stack>0?H.stack:F().stack,1);
  $('#hrTree').querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',x.dataset.tree===H.tree));
  $('#hrUndo').disabled=!U.undo.length;$('#hrSave').textContent=U.id?'Lưu lại':'Lưu ván';
  const x=U.R.next,n=U.R.steps.length;
  {const q=U.H.cards;$('#hrSb').innerHTML='<b>'+esc(lineText(U.R))+'</b><small>'+esc(H.hero)+' · '+(U.tip?'Ván ví dụ':(U.bot&&U.bot.H===U.H?'Ván với bot · ':'')+'Stack '+fmt(H.stack>0?H.stack:F().stack,0)+'bb')+'</small>';$('#hrSc').innerHTML=q?hi(q).map(c=>cardHTML(c)).join(''):'';}
  $('#hrHint').innerHTML=U.tip?'<b>'+esc(U.tip)+'</b>':!x?'Ván đã xong. Bấm vào một ô để xem chấm điểm hoặc sửa lại bước đó.':x.t==='pre'?(n?'Tới lượt <b>'+x.cands[0].s+'</b>. ':'')+'Bấm đúng hành động từng ghế. Bấm thẳng vào ghế vào tiền kế tiếp, các ghế ở giữa tự fold.':x.t==='board'?'Chọn lá '+STN[x.st].toLowerCase()+' ở bảng bài bên dưới.':'Tới lượt <b>'+x.seat+'</b> trên '+STN[x.st].toLowerCase()+'. Cỡ cược khác thì bấm <b>Cỡ khác</b> rồi gõ số bb thật.';
}
const hi=c=>[Math.max(c[0],c[1]),Math.min(c[0],c[1])];
const actCol=(k,o)=>k==='f'?COL.f:k==='c'||k==='x'?COL.p:o&&o.allin?COL.b4:COL.b2;
function postCols(opts){return G.actMeta({actions:opts.map(o=>({k:o.k,amt:o.to||0,allin:o.allin}))}).col;}
const lab2=o=>o.k==='x'?['Check','']:o.k==='f'?['Fold','']:o.k==='c'?[o.allin?'Call all-in':'Call',bb(o.amt)]:o.allin?['All-in',bb(o.to)]:o.k==='b'?['Bet '+o.pct+'%',bb(o.to)]:['Raise',bb(o.to)];
const head=(p,me,left)=>'<span class="hbh"><span>'+p+(me?'<span class="me">BẠN</span>':'')+'</span><small>'+(left===undefined?'':fmt(left,1))+'</small></span>';
function badge(i){const r=AN.res[i],s=U.R.steps[i];if(!s.hero)return'';if(!r)return U.H.cards&&AN.wait?'<span class="hbg wait">…</span>':'';if(!r.g)return'';return'<span class="hbg'+(r.prov?' pv':'')+'" style="--vc:'+VERD[r.g.v].c+'"'+tipA(VERD[r.g.v].t+' · '+r.g.pts+' điểm'+(r.prov?' (tạm tính, đang giải tiếp)':''))+'>'+(r.prov?'~':'')+r.g.pts+'</span>';}
function optCard(o){ // o: {seat,me,left,opts:[{k,lab,sub,col,on,data}],i (bước đang sửa) hoặc -1,two,cls}
  const z=U.size,ed=z&&z.seat===o.seat&&z.i===o.i;let h='<div class="hbc '+o.cls+(o.two?' two':'')+'">'+head(o.seat,o.me,o.left)+(o.badge||'');
  if(ed)return h+'<div class="hbe"><label>Cỡ thật'+(z.pre?', tính cả blind':z.face?', raise lên tổng':'')+' (bb)<input id="hrAmt" inputmode="decimal" autocomplete="off" value="'+esc(z.val||'')+'"></label>'+(z.err?'<b style="color:#e5484d">'+esc(z.err)+'</b>':'')+'<div class="row"><button type="button" class="btn" data-amt="ok">OK</button><button type="button" class="btn" data-amt="ai">All-in</button></div><button type="button" class="hbx" data-amt="no">Thôi</button></div></div>';
  const btn=x=>'<button type="button" class="act hbo'+(x.on?' on':'')+'" style="background:'+x.col+'" data-k="'+x.k+'" data-seat="'+o.seat+'" data-e="'+o.i+'"'+(x.f!==undefined?' data-f="'+x.f+'"':'')+(x.ai?' data-ai="1"':'')+(x.ra?' data-ra="'+x.ra+'"':'')+'><b>'+esc(x.lab)+'</b>'+(x.sub?'<span>'+x.sub+'</span>':'')+'</button>',can=o.left>EPS&&!o.capped;
  h+='<div class="hbos'+(o.i>=0?' pick':'')+'">';
  if(o.two)h+=o.opts.map(btn).join('')+(can?'<button type="button" class="hbx" data-size="'+o.seat+'" data-e="'+o.i+'">Cỡ khác</button>':'');
  else h+=o.opts.map(x=>x.k==='r'&&can&&o.cls!=='soon'?'<div class="hbrow">'+btn(x)+'<button type="button" class="hbx" data-size="'+o.seat+'" data-e="'+o.i+'" aria-label="Nhập cỡ raise thật của '+o.seat+'"'+tipA('Nhập cỡ raise thật')+'>cỡ</button></div>':btn(x)).join('');
  return h+'</div></div>';
}
function preCard(c,cl,i){ // thẻ của một ghế ở preflop
  const s=i>=0?U.R.steps[i]:null,opts=(s?s.opts:c.opts).map(o=>{const on=!!s&&s.k===o.k,to=on&&o.k==='r'?s.to:o.to;return{k:o.k,lab:on&&o.k==='r'?s.lab:o.lab,sub:to?bb(to):'',col:actCol(o.k,{allin:o.k==='r'&&to>=U.R.S-EPS}),on};});
  if(s&&s.k==='r'&&!opts.some(o=>o.k==='r'))opts.push({k:'r',lab:s.lab,sub:bb(s.to),col:COL.b4,on:true});
  return optCard({seat:s?s.seat:c.s,me:(s?s.seat:c.s)===U.H.hero,left:s?s.left:c.left,opts,i,cls:cl,badge:s?badge(i):'',capped:s?s.cur>=s.cap-EPS:U.R.pre.cur>=U.R.S-EPS});
}
function postCard(a,seat,st,cl,i){
  const s=i>=0?U.R.steps[i]:null,t=U.R.tree,base=treeOpts(a,t.bets[st],t.raises[st],t.maxRaise,false);let hit=s?base.findIndex(o=>o.k===s.k&&(!o.to||Math.abs(o.to-s.to)<0.006*s.to)):-1;
  if(s&&hit<0){base.push(Object.assign({},s.o,{real:true}));hit=base.length-1;}
  const col=postCols(base),opts=base.map((o,k)=>{const l=lab2(o);return{k:o.k,lab:l[0],sub:l[1],col:col[k],on:k===hit,f:o.real?undefined:o.f,ai:o.ai||(o.real&&o.allin),ra:o.real&&!o.allin?o.to:0};});
  return optCard({seat,me:seat===U.H.hero,left:a.stk-a.inv[a.p],opts,i,two:true,cls:cl,badge:s?badge(i):'',capped:a.inv[1-a.p]>=a.stk-EPS});
}
function pastCard(s,i){
  const l=s.st<0?[s.lab,s.k==='f'?'':bb(s.to)]:lab2(s.o),col=s.st<0?actCol(s.k,{allin:s.k==='r'&&s.to>=U.R.S-EPS}):actCol(s.k,s.o);
  return'<button type="button" class="hbc" data-sel="'+i+'"'+tipA(s.seat+' '+l.join(' ')+'. Bấm để xem phân tích hoặc sửa bước này.')+'>'+head(s.seat,s.hero,s.left)+'<span class="hbp" style="background:'+col+'">'+esc(l[0])+(l[1]?'<span>'+l[1]+'</span>':'')+'</span>'+badge(i)+'</button>';
}
function dealCard(st,cards,i,now){
  const sel=i>=0&&i===U.cur;
  return'<'+(sel?'div':'button type="button"')+' class="hbc deal'+(sel?' sel':'')+(now?' now':'')+'"'+(sel?'':i>=0?' data-sel="'+i+'"':' data-board="'+st+'"')+'><span class="hbh">'+STN[st]+'</span>'+(cards.length?'<span class="cds">'+cards.map(c=>cardHTML(c)).join('')+'</span>':'<span class="hbp">Chọn '+(st?'lá':'3 lá')+'</span>')+(sel?'<button type="button" class="hbx" data-board="'+st+'">Đổi lá</button>':'')+'</'+(sel?'div':'button')+'>';
}
function endText(e){
  if(e.t==='walk')return'<b>'+e.win+' thắng</b>Mọi người fold, pot '+bb(e.pot)+'.';
  if(e.t==='out')return'<b>Bạn đã fold</b>Ván dừng ở đây với bạn. Muốn xem từ ghế khác thì đổi Ghế của tôi.';
  if(e.t==='allin')return'<b>All-in, lật bài</b>Pot '+bb(e.pot)+'.';
  if(e.t==='fold')return'<b>'+e.who+' fold</b>'+e.win+' ăn pot '+bb(e.pot)+'.';
  return'<b>Showdown</b>Pot '+bb(e.pot)+'.';
}
function drawStrip(){
  const R=U.R,S=R.steps,el=$('#hrStrip'),keep=el.scrollLeft;let h='';
  for(let i=0;i<S.length;){const s=S[i];
    if(s.t==='d'){h+=dealCard(s.st,s.cards,i);i++;if(s.st===0&&R.multi)h+=multiCard(R);continue;}
    if(s.st<0&&s.k==='f'&&!s.hero&&i!==U.cur){let j=i;const g=[];while(j<S.length&&S[j].t==='a'&&S[j].st<0&&S[j].k==='f'&&!S[j].hero&&j!==U.cur){g.push(j);j++;}
      if(!U.open[g[0]]){h+='<button type="button" class="hbc folds" data-grp="'+g[0]+'"'+tipA(g.map(k=>S[k].seat).join(', ')+' fold. Bấm để mở ra sửa.')+'><span class="hbh">'+(g.length>3?S[g[0]].seat+'<br>đến '+S[g[g.length-1]].seat:g.map(k=>S[k].seat).join('<br>'))+'</span><span class="hbp" style="background:'+COL.f+'">Fold</span></button>';i=j;continue;}
      for(const k of g)h+=pastCard(S[k],k);i=j;continue;}
    h+=i!==U.cur?pastCard(s,i):s.st<0?preCard(null,'sel',i):postCard(s.a0,s.seat,s.st,'sel',i);i++;}
  const x=R.next;
  if(x&&x.t==='pre'){x.cands.forEach((c,k)=>{h+=preCard(c,k?'soon':'now',-1);});
    if(R.pre.nR>0)h+='<button type="button" class="hbc close" data-rest="1">'+(x.rest.length>1?'Còn lại fold, sang flop':'Còn lại fold, '+x.rest[0]+' thắng')+'</button>';}
  else if(x&&x.t==='board')h+=(x.st===0&&R.multi?multiCard(R):'')+dealCard(x.st,x.st===0?U.H.board.slice(0,3):[],-1,true);
  else if(x)h+=postCard(x.a,x.seat,x.st,'now',-1);
  if(R.end)h+='<div class="hbc end">'+endText(R.end)+'</div>';
  el.innerHTML=h;el.scrollLeft=goal&&Date.now()-goal.t<900?goal.x:keep;
  const key=U.cur+'|'+S.length+'|'+(x?x.t+(x.st||''):'e')+'|'+(U.size?1:0);if(key!==stKey){stKey=key;toStrip(true);}
  if(U.size){const a=$('#hrAmt');if(a){a.focus({preventScroll:true});a.select();}}
}
function multiCard(R){return'<div class="hbc end"><b>'+(R.multi.length+1)+' người vào flop</b><span>Lời giải sau flop chỉ tính hai người. Phân tích đấu với:</span><span class="chips">'+R.multi.map(p=>'<button type="button" class="chip" data-opp="'+p+'" aria-pressed="'+(p===R.opp)+'">'+p+'</button>').join('')+'</span></div>';}
let goal=null;
function toStrip(quick){ // đưa ô đang làm vào giữa thanh, không cuộn cả trang
  const el=$('#hrStrip'),last=U.cur>=U.R.steps.length-1,t=(last&&!U.timer&&el.querySelector('.hbc.now'))||el.querySelector('.hbc.sel')||el.querySelector('.hbc.now');if(!t)return;
  const mx=el.scrollWidth-el.clientWidth,l=Math.max(0,Math.min(mx,t.offsetLeft-el.offsetLeft-(el.clientWidth-t.offsetWidth)/2));goal={x:l,t:Date.now()};try{el.scrollTo({left:l,behavior:G.motionOK()&&!(quick&&el.scrollLeft===0&&!U.inited)?'smooth':'auto'});}catch(_){el.scrollLeft=l;}
}
function drawPick(){
  const p=U.pick,el=$('#hrPick');if(!p){el.hidden=true;el.innerHTML='';return;}
  const H=U.H,on=p.t==='h'?(H.cards||p.buf||[]):p.st===0?H.board.slice(0,3):H.board[p.st+2]!==undefined?[H.board[p.st+2]]:[],bad=used(),n=p.t==='h'?2:p.st===0?3:1;
  let h='<div><div class="hr-pkh"><b>'+(p.t==='h'?'Chọn 2 lá bài của bạn':p.st===0?'Chọn 3 lá flop':'Chọn lá '+STN[p.st].toLowerCase())+(n>1?' <span class="note">'+on.length+'/'+n+'</span>':'')+'</b><button type="button" class="btn" id="hrPkX">'+(on.length===n?'Xong':'Để sau')+'</button></div><div class="picker xl">';
  for(const su of [3,2,1,0])for(let r=12;r>=0;r--){const c=r*4+su;h+='<button type="button" class="'+SUIT_CLS[su]+(on.includes(c)?' on':'')+'" data-c="'+c+'"'+(bad.has(c)?' disabled':'')+' aria-label="'+cTxt(c)+'"><b>'+RANK_CH[r]+'</b><i>'+SUIT_SYM[su]+'</i></button>';}
  el.innerHTML=h+'</div></div>';el.hidden=false;
}
const boardAt=i=>{const o=[];U.R.steps.forEach((s,k)=>{if(k<=i&&s.t==='d')o.push(...s.cards);});return o;};
function drawStage(){
  const H=U.H,R=U.R,S=R.steps,c=U.cur,s=c>=0?S[c]:null,a=s?s.after:R.start,cls={},tag={},bub={},st=s?s.st:-1,end=c>=S.length-1,bd=boardAt(c);
  F().order.forEach(p=>{cls[p]=(p===H.hero?'hero':'')+(a.out[p]?' out':'');tag[p]=a.out[p]?'fold':(p===H.hero?'BẠN · ':'')+fmt(a.left[p],1);});
  for(let i=c;i>=0;i--){const y=S[i];if(y.t==='d'||y.st!==st)break;if(!bub[y.seat]&&y.k!=='f')bub[y.seat]=y.st<0?y.lab+' '+fmt(y.to,1):y.k==='x'?'Check':(y.o.allin?'All-in':y.k==='b'?'Bet':y.k==='r'?'Raise':'Call')+' '+fmt(y.k==='c'?y.o.amt:y.o.to,1);}
  S.forEach((y,i)=>{if(i<=c&&y.t==='a'&&y.k!=='f'&&y.seat!==H.hero&&!a.out[y.seat])cls[y.seat]='vill';});
  const nx=c+1<S.length?(S[c+1].t==='a'?S[c+1].seat:null):R.next?(R.next.t==='pre'?R.next.cands[0].s:R.next.t==='post'?R.next.seat:null):null;if(nx)cls[nx]=(cls[nx]||'')+' turn';
  const isNew=stage.b!==bd.join()&&bd.length,tb=bd.length?'<div class="board tb" aria-label="Bài chung">'+bd.map((x,i)=>'<span class="cd big '+SUIT_CLS[x&3]+(isNew&&i>=bd.length-(st===0?3:1)&&s&&s.t==='d'?(st?' flip':' deal'):'')+'">'+RANK_CH[x>>2]+'<i>'+SUIT_SYM[x&3]+'</i></span>').join('')+'</div>':''; // bài chung nằm giữa bàn
  G.drawTable($('#hrTable'),{cls,tag,bub,heroAt:H.hero,mid:'<b class="potv">Pot '+bb(a.pot)+'</b>'+(end&&R.end?({walk:'mọi người fold',out:'bạn đã fold',allin:'all-in',fold:'ván kết thúc',show:'showdown'})[R.end.t]:st<0?'preflop':STN[st].toLowerCase())+tb,pick:p=>{if(p===U.H.hero)return;mark();U.H.hero=p;refresh(U.cur);}});
  const g='<span class="cd big ghost">?</span>';
  const h='<div class="board hero" id="hrMine" style="cursor:pointer" aria-label="Bài của bạn">'+(H.cards?hi(H.cards).map(x=>cardHTML(x,true)).join(''):g+g)+'</div>'+(H.cards&&bd.length>=3?'<p class="hdesc">'+esc((G.handInfo(H.cards,bd)||{d:''}).d)+'</p>':'');
  stage.b=bd.join();$('#hrSide').innerHTML=h;
  const fr=frames(),pos=fr.filter(i=>i<=c).length;
  $('#hrCap').innerHTML=c<0?'Đầu ván, chưa ai hành động.':'Bước '+pos+'/'+fr.length+' · <b>'+(s.t==='d'?STN[s.st]+' '+s.cards.map(cTxt).join(' '):esc(s.seat+(s.hero?' (bạn)':'')+' '+(s.st<0?s.lab+(s.k==='f'?'':' '+bb(s.to)):lab2(s.o).filter(Boolean).join(' '))))+'</b>';
}
const stage={b:''};
function drawCtl(){const f=frames(),n=f.length;document.querySelectorAll('#hrStage .hr-ctl button').forEach(b=>{const g=b.dataset.go;b.disabled=!n||((g==='first'||g==='prev')&&U.cur<0)||((g==='next'||g==='last')&&!f.some(i=>i>U.cur));if(g==='play')b.textContent=U.timer?'Dừng':'Phát lại';});}
/* ---------- phân tích bước đang chọn ---------- */
const barHTML=(all,ch)=>'<div class="fbar" style="height:24px;margin:8px 0 6px">'+all.map(x=>x.freq>0.001?'<div style="width:'+(x.freq*100).toFixed(1)+'%;background:'+x.color+'"'+tipA(x.name+': '+pc(x.freq))+'>'+(x.freq>0.14?pc(x.freq):'')+'</div>':'').join('')+'</div><div class="legend" style="margin:0">'+all.map(x=>'<span><i style="background:'+x.color+'"></i>'+esc(x.name)+' <b class="num" style="color:var(--ink)">'+pc(x.freq)+'</b></span>').join('')+'</div>';
function waitHTML(){const w=AN.wait;return w?'<div class="solving hr-sv"><div class="prog"><i id="hrProg" style="width:'+w.pct.toFixed(0)+'%"></i></div><p class="note num" id="hrProgT">'+esc(w.txt)+'.</p><p class="note">Bạn cứ bấm tiếp các hành động sau, điểm sẽ tự hiện khi giải xong.</p></div>':AN.note?'<div class="err hr-sv">'+esc(AN.note.err)+'</div>':'';}
function solNote(s,r){ // nguồn của lời giải và những chỗ cần đọc dè dặt
  const n=[],R=U.R,fl=AN.fl,sp=AN.sp;if(s.st<0){if(F().deep||F().rk||F().id==='str')n.push('Chart của loại bàn này là chart xấp xỉ.');if(s.hero&&r.outside)n.push('Theo chart, hand này đáng lẽ đã bỏ từ bước trước.');if(s.k==='r'&&s.x.amt>0)n.push('Chart chấm hành động, không chấm cỡ '+bb(s.to)+'.');return n;}
  if(r.prov)n.push('Đây là kết quả tạm tính, solver đang giải tiếp cho chính xác hơn.');
  if(r.off)n.push('Hand của bạn vừa đi lệch lời giải ngay trên street này, nên bước này chấm theo EV và chỉ là ước lượng.');
  else if(r.soft)n.push('Đối thủ vừa đi một nước mà GTO gần như không dùng, nên lời giải ở đây chỉ để tham khảo.');
  if(sp&&sp.added)n.push('Hand này không có trong range preflop của bạn, trang đã thêm vào với tỷ trọng rất nhỏ để giải.');
  if(R.multi)n.push('Pot có '+(R.multi.length+1)+' người nhưng chỉ tính bạn đấu '+R.opp+'.');
  if(R.pl&&R.pl.some(p=>R.est[p]))n.push('Chart không có range cho '+R.pl.filter(p=>R.est[p]).join(' và ')+' ở đường đánh này, nên dùng range ước lượng.');
  if(r.old)n.push('Lời giải này lưu EV theo cách tính cũ, nên EV mất của nước hiếm có thể bị tính hơi nặng.');
  const V=r.V;if(V&&!V.part){if(V.map.far[s.j])n.push('Cỡ '+bb(s.to)+' được tính như cỡ gần nhất trong cây cược: '+low(V.map.far[s.j])+'.');
    n.push('Lời giải: flop '+(fl.meta.lib?'có sẵn trong kho':fl.meta.T+' × '+fl.meta.R)+', lệch '+fmt(fl.meta.expl,2)+'% pot'+(s.st>0?'; '+STN[s.st].toLowerCase()+' giải riêng, lệch '+fmt(V.expl,2)+'% pot':'')+'.');}
  return n;
}
function drawAna(){
  const el=$('#hrAna'),S=U.R.steps,s=U.cur>=0?S[U.cur]:null,r=s?AN.res[U.cur]:null;let h='';
  if(!s)h='<div class="lbl">Phân tích bước đang chọn</div>'+waitHTML()+'<p class="note">Bấm các hành động trên thanh theo đúng ván đã chơi. Mỗi quyết định của bạn được chấm ngay: preflop theo chart, sau flop theo lời giải của solver.</p>';
  else if(s.t==='d'){const v=AN.live[s.st]?AN.live[s.st].views[0]:null;h='<div class="lbl">'+STN[s.st]+' '+s.cards.map(cTxt).join(' ')+'</div>'+waitHTML()+'<p class="bestsub">Pot <b class="num">'+bb(s.pot)+'</b>, mỗi bên còn <b class="num">'+bb(s.stk)+'</b> phía sau, tức <b class="num">'+fmt(s.stk/s.pot,1)+'</b> lần pot.</p>';
    if(v&&v.kind==='node'&&U.H.cards&&v.eq){const p=U.R.hp,k=findHand(v.hands[p],U.H.cards),e=k>=0&&v.eq[p]?v.eq[p][k]:NaN;if(e===e)h+='<p class="hdesc">Equity của bạn <b class="num">'+pc(e)+'</b><span>trước range '+esc(U.R.pl[1-p])+' ở đầu '+STN[s.st].toLowerCase()+'</span></p>';}}
  else{
    const act=s.st<0?s.lab+(s.k==='f'?'':' '+bb(s.to)):lab2(s.o).filter(Boolean).join(' ');
    h='<div class="lbl">'+(s.st<0?'Preflop':STN[s.st])+' · '+s.seat+(s.hero?' (bạn)':'')+'</div>';
    if(s.st<0&&r&&r.d)h+='<p class="note" style="margin-bottom:8px">'+esc(r.d.title)+'.</p>';
    if(!r)h+=waitHTML()+(AN.wait||AN.note?'':'<p class="note">Chưa có lời giải cho bước này.</p>');
    else if(r.none)h+='<p class="bestsub"><b>'+esc(s.seat+' '+act)+'.</b></p><div class="empty">'+esc(r.none)+'</div>';
    else if(s.hero){
      if(!U.H.cards)h+='<div class="empty">Chọn 2 lá bài của bạn để chấm bước này. Dưới đây là cách cả range '+s.seat+' chơi.</div>'+barHTML(r.all);
      else if(r.g){const v=VERD[r.g.v],it=r.items[r.ch];
        h+='<div class="vd" style="--vc:'+V3(r.g.v)+'"><b>'+(r.g.v<=1?'Đúng':r.g.v===2?'Gần đúng':'Sai')+'</b><span>Bạn '+esc(act.split(' ')[0].toLowerCase())+(r.g.v>=2?', nên '+esc(low(r.best.name)):'')+((r.g.loss||0)>0.005?'. Mất '+fmt(r.g.loss,1)+'bb':'')+'.</span></div>';
        const ex='<p class="note" style="margin-top:8px">'+v.t+', '+r.g.pts+' điểm.'+(r.eq!==undefined?' Equity <b class="num">'+pc(r.eq)+'</b> trước range '+esc(U.R.pl[1-U.R.hp])+(s.toCall>EPS?'; call hoà vốn cần <b class="num">'+pc(Math.min(s.toCall,s.left)/(s.pot+Math.min(s.toCall,s.left)))+'</b>':'')+'.':'')+' '+solNote(s,r).map(esc).join(' ')+'</p>';
        h+=r.off?G.evHTML(r.items)+ex:G.bestHTML(r.items,r.hasEv,ex);
        if(r.tag)h+='<p class="fixnote"><b>'+esc(TAG[r.tag].t)+'.</b> '+esc(TAG[r.tag].adv)+'</p>';}
      else h+='<p class="bestsub"><b>'+esc(act)+'.</b> '+(r.only?'Trong cây cược này bạn chỉ có thể check, nên không chấm bước này.':'Không tìm thấy hand của bạn trong lời giải ở điểm này.')+'</p>'+(r.eq!==undefined?'<p class="hr-odds">Equity <b class="num">'+pc(r.eq)+'</b> trước range '+esc(U.R.pl[1-U.R.hp])+'.</p>':'');
    }else h+='<p class="bestsub"><b>'+esc(s.seat+' '+act)+'</b>: tính trên cả range, GTO chọn nước này <b class="num">'+pc(r.fr)+'</b> số lần.</p>'+barHTML(r.all)+(r.fr<0.015?'<p class="fixnote">GTO gần như không đi nước này, nên range của '+esc(s.seat)+' sau đó chỉ là ước lượng.</p>':'');
    if(r&&!r.none){const n=s.hero&&r.g?[]:solNote(s,r);if(n.length)h+='<p class="note" style="margin-top:10px">'+n.map(esc).join(' ')+'</p>';
      const b=[];if(s.st<0)b.push('<button type="button" class="btn" data-open="pre">Mở chart này</button>');else if(canOpen(s))b.push('<button type="button" class="btn" data-open="post">Mở trong Giải flop</button>');
      if(s.st===0&&AN.fl&&AN.fl.meta&&AN.fl.meta.T*AN.fl.meta.R<144&&!AN.wait)b.push('<button type="button" class="btn" data-open="hi">Giải kỹ hơn</button>');
      if(b.length)h+='<div class="row" style="margin-top:12px">'+b.join('')+'</div>';}
    if(r&&AN.wait&&s.st>=0)h+='<div style="margin-top:12px">'+waitHTML()+'</div>';
  }
  const k=U.cur+'|'+(r&&r.g?r.g.v+'.'+r.g.pts:'')+'|'+(s?s.seat+s.k:'');el.innerHTML=h;
  if(k!==anaKey){anaKey=k;const b=el.querySelector('.vbadge');if(b&&G.motionOK())b.style.animation='stamp .4s cubic-bezier(.2,.9,.3,1.2) both';}
}
/* điểm này có trong cây của tab Giải flop không: mọi cỡ cược đều là cỡ có sẵn và không đi qua nước quá hiếm. mine = hand của bạn cũng phải còn trong range (để đưa vào Ôn lỗi sai) */
function canOpen(s,mine){const V=AN.live[s.st];if(!V||V.part||!AN.sp||!AN.sp.can)return false;for(let k=0;k<=s.st;k++){const x=AN.live[k];if(!x||!x.views||!x.open)return false;if(k<s.st&&(!x.map.same||(mine?!x.clean:x.rare)))return false;}return s.j<=V.map.idx.length;}
function pathOf(s){let p=[];for(let k=0;k<=s.st;k++){if(k)p.push(U.H.board[k+2]);p=p.concat(k<s.st?AN.v[k].map.idx:AN.v[k].map.idx.slice(0,s.j));}return p;}
/* ---------- lưới 13×13 của bước đang chọn ---------- */
function drawGrid(){
  if(!gridCells)gridCells=G.makeGrid($('#hrGrid'),()=>{},()=>{});
  const s=U.cur>=0?U.R.steps[U.cur]:null,r=s&&s.t==='a'?AN.res[U.cur]:null,box=$('#hrGridBox'),seg=$('#hrSeg');let v=null,show=0,strat=true;
  if(s&&s.t==='d'&&AN.live[s.st]){v=AN.live[s.st].views[0];if(v.kind!=='node')v=null;else{show=U.side?1-U.R.hp:U.R.hp;strat=false;}}
  if(r&&r.v){v=r.v;show=U.side?1-s.p:s.p;strat=!U.side;}
  if(!v&&!(r&&r.d)){box.hidden=true;return;}box.hidden=false;const mine=U.H.cards&&(r&&r.d?s.hero:show===U.R.hp)?cls(U.H.cards):-1;
  if(r&&r.d){const d=r.d,data=[];seg.innerHTML='';seg.hidden=true;
    for(let i=0;i<169;i++){const p=d.prior[i],a=d.r[i],c=d.c[i],mix=(a>0.01&&a<0.99)||(c>0.01&&c<0.99);data.push(p<0.001?null:{fill:p,segs:[[COL.b2,a],[COL.p,c],[COL.f,1-a-c]],sub:mix?String(Math.round((a>0.01?a:c)*100)):'',tip:cellName(i)+': '+r.all.map(x=>x.name+' '+pc(x.k==='r'?a:x.k==='c'?c:Math.max(0,1-a-c))).join(', ')+'.'});}
    $('#hrGT').textContent='Chart của '+s.seat;$('#hrGS').textContent=d.title+'.';barInto(r.all);G.paint(gridCells,data);
  }else{
    const H=v.hands[show],n=H.c1.length,rc=v.reach[show],A=v.actions,nA=A.length,meta=G.actMeta(v),C=[],data=[],bd=boardAt(U.cur),al=new Float32Array(169);
    for(let a=0;a<52;a++)for(let b=a+1;b<52;b++)if(!bd.includes(a)&&!bd.includes(b))al[comboCell(a,b)]++;
    for(let i=0;i<169;i++)C.push({t:0,a:new Float64Array(nA),e:0});let T=0,E=0;const tot=new Float64Array(nA);
    for(let h=0;h<n;h++){const w=rc[h];if(!(w>1e-6))continue;const c=C[comboCell(H.c1[h],H.c2[h])];c.t+=w;T+=w;const e=v.eq&&v.eq[show]?v.eq[show][h]:NaN;if(e===e){c.e+=w*e;E+=w*e;}if(strat)for(let a=0;a<nA;a++){c.a[a]+=w*v.strat[a*n+h];tot[a]+=w*v.strat[a*n+h];}}
    let mxT=0;for(let i=0;i<169;i++)mxT=Math.max(mxT,C[i].t/Math.max(1,al[i]));const k=mxT>0&&mxT<0.5?1/mxT:1;
    for(let i=0;i<169;i++){const c=C[i];if(!(c.t>0)){data.push(null);continue;}const q=Math.round(c.e/c.t*100);
      data.push({fill:c.t/Math.max(1,al[i])*k,segs:strat?meta.order.map(a=>[meta.col[a],c.a[a]/c.t]):[[G.eqColor(c.e/c.t),1]],sub:strat?'':String(q),tip:cellName(i)+' · '+fmt(c.t,2)+' combo. '+(strat?meta.order.filter(a=>c.a[a]/c.t>0.005).map(a=>G.actShort(A[a])+' '+pc(c.a[a]/c.t)).join(' · '):'Equity '+q+'%.')});}
    const nm=U.R.pl[show],ot=U.R.pl[1-show];$('#hrGT').textContent=strat?nm+' chơi cả range thế nào':'Range của '+nm+' tại điểm này';$('#hrGS').textContent=strat?'Ô càng cao, hand đó càng nhiều trong range. Bề ngang mỗi màu là tần suất.':'Số trong ô là equity % trước range '+ot+'. Trung bình '+(T>0?pc(E/T):'–')+'.';
    const nmA=s.t==='d'?U.R.pl[U.R.hp]:s.seat,nmB=s.t==='d'?U.R.pl[1-U.R.hp]:U.R.pl[1-s.p];seg.hidden=false;seg.innerHTML='<button type="button" data-sd="0" aria-pressed="'+!U.side+'">'+nmA+'</button><button type="button" data-sd="1" aria-pressed="'+!!U.side+'">'+nmB+'</button>';
    barInto(strat?meta.order.map(a=>({name:G.actLong(A[a]),color:meta.col[a],freq:T>0?tot[a]/T:0})):null);G.paint(gridCells,data);
  }
  gridCells.forEach((c,i)=>c.classList.toggle('sel',i===mine));
}
function barInto(all){const b=$('#hrGB'),l=$('#hrGL');b.hidden=l.hidden=!all;if(!all)return;b.innerHTML=all.map(x=>x.freq>0.001?'<div style="width:'+(x.freq*100).toFixed(1)+'%;background:'+x.color+'"'+tipA(x.name+' '+pc(x.freq))+'>'+(x.freq>0.14?pc(x.freq):'')+'</div>':'').join('');l.innerHTML=all.map(x=>'<span><i style="background:'+x.color+'"></i>'+esc(x.name)+' <b class="num" style="color:var(--ink)">'+pc(x.freq)+'</b></span>').join('');}
/* ---------- kiểm kê ---------- */
function bads(){const o=[];U.R.steps.forEach((s,i)=>{const r=AN.res[i];if(s.t==='a'&&s.hero&&r&&r.g&&r.g.v>=2&&!r.off&&!r.prov&&(s.st<0||canOpen(s,true)))o.push(i);});return o;}
const V3=v=>v<=1?'#1f7f4c':v===2?'#96670f':'#b23a34',M3=v=>v<=1?'✓':v===2?'~':'✕';
function drawInv(){
  const S=U.R.steps,t=total(),me=S.map((s,i)=>i).filter(i=>S[i].t==='a'&&S[i].hero),el=$('#hrInv');
  if(!me.length||!U.H.cards){el.innerHTML='<p class="anssay" style="margin:0">'+(U.H.cards?'Ván này chưa có quyết định nào của bạn.':'Chọn hai lá bài của bạn để trang chấm ván.')+' Bấm <b>Nhập ván</b> ở trên.</p>';return;}
  let h='<div class="sum"><b>'+(t.n?t.avg:'–')+'<small>điểm</small></b>';
  if(t.worst!==null){const s=S[t.worst],r=AN.res[t.worst];h+='<h3>'+(s.st<0?'Preflop':STN[s.st])+': bạn '+esc((s.st<0?s.lab:lab2(s.o)[0]).toLowerCase())+', nên '+esc(low(r.best.name))+'</h3><p>Lỗi đắt nhất ván này'+(r.g.loss>0.005?', mất '+fmt(r.g.loss,1)+'bb':'')+'</p></div>';}
  else h+=t.n||t.wait?'<h3>'+(t.wait?'Đang chấm…':'Không có lỗi nào')+'</h3><p>'+t.n+' quyết định đã chấm</p></div>':'<h3>Chưa chấm được</h3><p>Bảng chưa có tình huống nào của ván này</p></div>';if(U.bot&&U.bot.H===U.H&&U.bot.why)h+='<p class="note" style="grid-column:1/-1;margin:8px 0 0">'+esc(U.bot.why)+'</p>';
  h+='<div class="tl">'+[-1,0,1,2].map(st=>{const L=me.filter(i=>S[i].st===st);return L.length?'<div><b>'+(st<0?'Preflop':STN[st])+'</b><div class="s">'+L.map(i=>{const s=S[i],r=AN.res[i],g=r&&r.g;return '<button type="button" data-sel="'+i+'" class="'+(i===U.cur?'on':'')+'" aria-label="'+esc((s.st<0?s.lab:lab2(s.o)[0])+(g?', '+VERD[g.v].t:''))+'"><i style="background:'+(g?V3(g.v):'var(--mute)')+'">'+(g?M3(g.v):r&&(r.only||r.none)?'–':'…')+'</i>'+esc(s.st<0?s.lab:lab2(s.o)[0])+'</button>';}).join('')+'</div></div>':'';}).join('')+'</div>';
  if(t.worst!==null&&!t.wait&&U.seen!==U.H){U.seen=U.H;const w=t.worst;setTimeout(()=>{if(U.seen===U.H)select(w);},0);} // mở sẵn đúng bước sai nặng nhất
  const b=bads();h+='<div class="row" style="margin-top:12px">'+(b.length?'<button type="button" class="btn" data-inv="rev">Luyện lại '+b.length+' lỗi này</button>':'')+'<button type="button" class="btn" data-inv="save">'+(U.id?'Lưu lại':'Lưu ván')+'</button></div>';
  el.innerHTML=h+(U.msg?'<p class="note" style="margin-top:8px;color:var(--ink)">'+esc(U.msg)+'</p>':'');
}
/* ---------- sổ ván ---------- */
const HKEY='gtolab.hands.v1',CKEY='gtolab.hand.cur.v1',HMAX=200;let HANDS=[];
const cOK=c=>Number.isInteger(c)&&c>=0&&c<52,nOK=(x,a,b)=>typeof x==='number'&&x>=a&&x<=b;
function handOK(h){try{const f=FORMATS[h.f];if(!f||!f.order.includes(h.hero)||!(h.cards===null||(Array.isArray(h.cards)&&h.cards.length===2&&h.cards.every(cOK)))||!(h.stack===null||nOK(h.stack,1,5000))||!['std','full'].includes(h.tree)||!(h.opp===null||f.order.includes(h.opp)))return false;
  if(!Array.isArray(h.board)||h.board.length>5||!h.board.every(cOK))return false;const all=h.board.concat(h.cards||[]);if(new Set(all).size!==all.length)return false;
  if(!Array.isArray(h.pre)||h.pre.length>40||!h.pre.every(x=>x&&f.order.includes(x.s)&&['f','c','r'].includes(x.k)&&nOK(x.n,0,12)&&(x.amt===undefined||nOK(x.amt,0,5000))))return false;
  return Array.isArray(h.post)&&h.post.length===3&&h.post.every(L=>Array.isArray(L)&&L.length<=16&&L.every(x=>x&&['x','f','c','b','r'].includes(x.k)&&(x.f===undefined||nOK(x.f,0,20))&&(x.ra===undefined||nOK(x.ra,0,5000))&&(!['b','r'].includes(x.k)||x.f>0||x.ra>0||!!x.ai)));}catch(_){return false;}}
const clean=h=>({v:1,f:h.f,hero:h.hero,cards:h.cards?h.cards.slice():null,stack:h.stack,tree:h.tree,opp:h.opp,board:h.board.slice(),pre:h.pre.map(x=>{const o={s:x.s,k:x.k,n:x.n};if(x.amt>0)o.amt=x.amt;if(x.auto)o.auto=1;return o;}),post:h.post.map(L=>L.map(x=>{const o={k:x.k};if(x.f>0)o.f=x.f;if(x.ra>0)o.ra=x.ra;if(x.ai)o.ai=1;return o;}))});
function recOK(r){return!!r&&typeof r.id==='string'&&r.id.length<40&&typeof r.t==='number'&&handOK(r.h)&&!!r.sum&&['n','p','l','w'].every(k=>typeof r.sum[k]==='number');}
const cleanRec=r=>({id:r.id,t:r.t,line:String(r.line||'').slice(0,120),note:String(r.note||'').slice(0,160),h:clean(r.h),sum:{n:r.sum.n|0,p:Math.max(0,Math.min(100,Math.round(r.sum.p))),l:Math.max(0,r.sum.l),w:Math.max(0,Math.min(4,r.sum.w|0)),tg:Array.isArray(r.sum.tg)?r.sum.tg.filter(x=>Object.prototype.hasOwnProperty.call(TAG,x)).slice(0,12):[]}});
function load(){try{const a=JSON.parse(localStorage.getItem(HKEY)||'null');if(Array.isArray(a))HANDS=a.filter(recOK).map(cleanRec);}catch(_){}
  try{const d=JSON.parse(localStorage.getItem(CKEY)||'null');if(d&&typeof d==='object')for(const k in d)if(FORMATS[k]&&handOK(d[k])&&d[k].f===k)U.drafts[k]=clean(d[k]);}catch(_){}}
function saveAll(){try{localStorage.setItem(HKEY,JSON.stringify(HANDS));}catch(_){}}
function persist(){U.drafts[U.H.f]=U.H;try{const o={};for(const k in U.drafts)o[k]=clean(U.drafts[k]);localStorage.setItem(CKEY,JSON.stringify(o));}catch(_){}}
function lineText(R){const o=R.steps.filter(s=>s.t==='a'&&s.st<0&&(s.k!=='f'||s.hero)).map(s=>s.seat+' '+s.lab.toLowerCase());return o.join(', ')||'Chưa có hành động';}
function saveHand(){
  if(!U.H.pre.length){U.msg='Chưa có hành động nào để lưu.';draw();return;}
  const t=total();let w=0;U.R.steps.forEach((s,i)=>{const r=AN.res[i];if(s.hero&&r&&r.g)w=Math.max(w,r.g.v);});
  const rec={id:U.id||'h'+Date.now().toString(36)+Math.floor(Math.random()*1296).toString(36),t:Date.now(),line:lineText(U.R),note:'',h:clean(U.H),sum:{n:t.n,p:t.avg,l:+t.loss.toFixed(3),w,tg:t.tags}},k=HANDS.findIndex(x=>x.id===rec.id);
  if(k>=0){rec.t=HANDS[k].t;HANDS[k]=rec;}else{HANDS.unshift(rec);if(HANDS.length>HMAX)HANDS.length=HMAX;}
  U.id=rec.id;saveAll();U.msg='Đã lưu vào sổ ván.'+(t.wait?' Một số bước còn đang giải, bấm Lưu lại khi giải xong để ghi điểm đầy đủ.':'');draw();
}
function drawBook(){
  const n=HANDS.length,g=HANDS.filter(x=>x.sum.n);let h='<div class="lbl" style="margin-bottom:8px">Sổ ván đã lưu'+(n?' · '+n:'')+'</div>';
  if(!n)h+='<p class="note">Chưa có ván nào. Lưu lại những ván bạn muốn xem lần sau, điểm và EV mất được ghi kèm.</p>';
  else{const p=g.length?Math.round(g.reduce((a,x)=>a+x.sum.p*x.sum.n,0)/g.reduce((a,x)=>a+x.sum.n,0)):0,l=HANDS.reduce((a,x)=>a+x.sum.l,0),tg={};HANDS.forEach(x=>x.sum.tg.forEach(k=>{tg[k]=(tg[k]||0)+1;}));const top=Object.keys(tg).sort((a,b)=>tg[b]-tg[a])[0];
    h+='<div class="stat" style="margin-bottom:8px"><div><b>'+n+'</b><span>ván</span></div><div><b>'+(g.length?p:'–')+'</b><span>điểm trung bình</span></div><div><b>'+fmt(l,1)+'</b><span>bb EV mất</span></div></div>'+(top?'<p class="note" style="margin-bottom:6px">Lỗi gặp nhiều nhất: <b>'+esc(TAG[top].t)+'</b> ('+tg[top]+' lần).</p>':'');
    h+=HANDS.slice(0,U.all?HMAX:12).map(x=>'<div class="bk"><div><div class="t">'+esc(x.h.hero)+(x.h.cards?' '+hi(x.h.cards).map(c=>cardHTML(c)).join(''):'')+(x.h.board.length?' · '+x.h.board.map(c=>cardHTML(c)).join(''):'')+'</div><div class="s">'+esc(x.line)+'<br>'+G.dayLabel(G.dayStr(x.t))+' · '+esc(FORMATS[x.h.f].label)+(x.sum.n?' · <b style="color:'+VERD[x.sum.w].c+'">'+x.sum.p+' điểm</b>'+(x.sum.l>0.005?', mất '+fmt(x.sum.l,2)+'bb':''):'')+'</div></div><div class="row"><button type="button" class="btn" data-bk="open" data-id="'+esc(x.id)+'">'+(x.id===U.id?'Đang mở':'Mở')+'</button><button type="button" class="btn" data-bk="del" data-id="'+esc(x.id)+'">'+(U.ask===x.id?'Xoá thật':'Xoá')+'</button></div></div>').join('');
    if(n>12&&!U.all)h+='<button type="button" class="btn" data-bk="all" style="margin-top:6px">Xem cả '+n+' ván</button>';}
  $('#hrBook').innerHTML=h;
}
function openHand(r){if(F().id!==r.h.f){U.skip=true;G.applyFormat(r.h.f,true);U.skip=false;}U.undo=[];U.H=clean(r.h);U.id=r.id;U.open={};U.pick=null;U.msg=U.tip='';refresh(-1);
  const i=U.R.steps.findIndex((s,k)=>s.t==='a'&&s.hero);if(i>=0){U.cur=i;draw();}$('#hrBar').scrollIntoView({behavior:G.motionOK()?'smooth':'auto',block:'start'});}

/* ================= 7. SỰ KIỆN ================= */
$('#hrStrip').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;const d=b.dataset;
  if(d.amt!==undefined){if(d.amt==='no'){U.size=null;drawStrip();}else setAmt(parseFloat(($('#hrAmt').value||'').replace(',','.')),d.amt==='ai');}
  else if(d.size!==undefined){const i=+d.e,s=i>=0?U.R.steps[i]:null,R=U.R,pre=s?s.st<0:R.next.t==='pre',a=pre?null:s?s.a0:R.next.a;
    let val='';if(pre){const o=(s?s.opts:R.next.cands.find(x=>x.s===d.size).opts).find(x=>x.k==='r');val=s&&s.k==='r'?fmt(s.to,2):o?fmt(o.to,2):'';}else if(s&&(s.k==='b'||s.k==='r'))val=fmt(s.to,2);
    U.size={seat:d.size,i,pre,val,face:!!a&&a.inv[1-a.p]-a.inv[a.p]>EPS};drawStrip();}
  else if(d.k!==undefined){const i=+d.e;
    if(i>=0){const s=U.R.steps[i];if(b.classList.contains('on'))return;if(s.st<0)doEdit(i,{k:d.k});else doEdit(i,mkPost(d));}
    else if(U.R.next.t==='pre')doPre(d.seat,d.k);else doPost(mkPost(d));}
  else if(d.board!==undefined){U.pick={t:'b',st:+d.board,edit:true};drawPick();G.mobNudge($('#hrPick'));}
  else if(d.sel!==undefined)select(+d.sel);
  else if(d.grp!==undefined){U.open[d.grp]=true;drawStrip();}
  else if(d.rest!==undefined)doRest();
  else if(d.opp!==undefined){mark();U.H.opp=d.opp;U.H.post=[[],[],[]];refresh();}
});
const mkPost=d=>{const x={k:d.k};if(d.ai)x.ai=1;else if(d.ra)x.ra=+d.ra;else if(d.f)x.f=+d.f;return x;};
$('#hrStrip').addEventListener('input',e=>{if(e.target.id==='hrAmt'&&U.size)U.size.val=e.target.value;});
$('#hrStrip').addEventListener('keydown',e=>{if(e.target.id!=='hrAmt')return;if(e.key==='Enter'){e.preventDefault();setAmt(parseFloat((e.target.value||'').replace(',','.')),false);}else if(e.key==='Escape'){U.size=null;drawStrip();}});
$('#hrPick').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;if(b.id==='hrPkX'){U.pick=null;if(U.H.cards||U.R.next&&U.R.next.t!=='board')autoPick();draw();return;}if(b.dataset.c!==undefined&&!b.disabled)pickCard(+b.dataset.c);});
$('#hrCards').addEventListener('click',()=>{U.pick=U.pick&&U.pick.t==='h'?null:{t:'h',edit:!!U.H.cards};draw();if(U.pick)G.mobNudge($('#hrPick'));});
$('#hrSide').addEventListener('click',e=>{if(e.target.closest('#hrMine')){U.pick={t:'h',edit:!!U.H.cards};draw();$('#hrPick').scrollIntoView({behavior:G.motionOK()?'smooth':'auto',block:'center'});}});
$('#hrHero').addEventListener('change',e=>{mark();U.H.hero=e.target.value;refresh(U.cur);});
$('#hrStack').addEventListener('change',e=>{const v=parseFloat(String(e.target.value).replace(',','.'));mark();U.H.stack=v>=2&&v<=5000&&Math.abs(v-F().stack)>0.001?v:null;refresh(U.cur);e.target.value=fmt(U.H.stack||F().stack,1);});
$('#hrTree').addEventListener('click',e=>{const b=e.target.closest('button');if(!b||b.dataset.tree===U.H.tree)return;mark();U.H.tree=b.dataset.tree;refresh(U.cur);});
$('#hrUndo').addEventListener('click',()=>{const x=U.undo.pop();if(!x)return;const y=JSON.parse(x);U.H=y[0];U.pick=null;U.msg=U.tip='';refresh(y[1]);});
$('#hrNew').addEventListener('click',()=>{hrSetup(true);const h=U.H.hero,t=U.H.tree,s=U.H.stack;mark();const H=blank(h);H.tree=t;H.stack=s;newHand(H,true);});
$('#hrSave').addEventListener('click',saveHand);
$('#hrStage').addEventListener('click',e=>{const b=e.target.closest('[data-go]');if(!b||b.disabled)return;const g=b.dataset.go;if(g==='play'){play();return;}stopPlay();const f=frames();
  if(g==='first'){U.cur=-1;draw();}else if(g==='last'){U.cur=f[f.length-1];draw();}else step(g==='next'?1:-1);drawCtl();});
$('#hrSeg').addEventListener('click',e=>{const b=e.target.closest('button');if(b){U.side=+b.dataset.sd;drawGrid();}});
$('#hrAna').addEventListener('click',e=>{const b=e.target.closest('[data-open]');if(!b)return;const s=U.R.steps[U.cur],c=U.H.cards?cls(U.H.cards):-1;stopPlay();
  if(b.dataset.open==='pre')G.openPre(s.seat,s.sit,c);
  else if(b.dataset.open==='hi'){const sp=AN.sp;if(sp){ensureFlop(sp,true);pump();}}
  else G.openSpot(AN.sp.spot,pathOf(s),c,true);});
$('#hrInv').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;
  if(b.dataset.sel!==undefined){select(+b.dataset.sel);G.mobNudge($('#hrAna'));}
  else if(b.dataset.inv==='save')saveHand();
  else if(b.dataset.inv==='rev'){let n=0;const f=F().id,H=U.H,k=G.spotKeyOf&&AN.sp?G.spotKeyOf(AN.sp.spot):'';
    bads().forEach(i=>{const s=U.R.steps[i],r=AN.res[i],pick=r.items[r.ch].name;
      if(s.st<0){const q=s.sit,c=cls(H.cards);G.revAdd({m:'pre',f,H:s.seat,s:q,cell:c,pick,sig:['pre',f,s.seat,q.kind,q.vs||'',q.caller||'',q.sq||'',c].join('|')});}
      else{const p=pathOf(s);G.revAdd({m:'post',spot:cp(AN.sp.spot),key:k,hero:U.R.hp,seat:s.seat,cards:H.cards.slice(),path:p,st:s.st,pick,sig:['post',k,H.cards.join('.'),p.join('.')].join('|')});}n++;});
    U.msg='Đã đưa '+n+' lỗi vào Luyện tập, mục Ôn lỗi sai.';drawInv();drawSet();}});
$('#hrBook').addEventListener('click',e=>{const b=e.target.closest('[data-bk]');if(!b)return;const k=b.dataset.bk,r=HANDS.find(x=>x.id===b.dataset.id);
  if(k==='all'){U.all=true;drawBook();}
  else if(k==='open'&&r)openHand(r);
  else if(k==='del'&&r){if(U.ask!==r.id){U.ask=r.id;drawBook();return;}HANDS.splice(HANDS.indexOf(r),1);if(U.id===r.id)U.id=null;U.ask=null;saveAll();draw();}});
document.addEventListener('keydown',e=>{if($('#view-hand').hidden||e.ctrlKey||e.metaKey||e.altKey||(e.key!=='ArrowLeft'&&e.key!=='ArrowRight'))return;const t=e.target;if(/^(INPUT|SELECT|TEXTAREA)$/.test(t.tagName)||(t.closest&&t.closest('.tabs')))return;e.preventDefault();stopPlay();step(e.key==='ArrowRight'?1:-1);drawCtl();});

/* ================= 8. NỐI VỚI TRANG ================= */
function start(){const f=F().id,d=U.drafts[f];U.inited=true;U.undo=[];U.id=null;U.open={};U.msg='';U.pick=null;U.H=d?d:F().deep?blank():demo();U.tip=d||F().deep?'':'Đây là ván ví dụ: CO open, BTN 3-bet, CO call. Bấm Ván mới để dựng ván của bạn.';U.R=build(U.H);
  const w=U.R.steps.findIndex(s=>s.t==='a'&&s.hero&&s.st>=0&&s.k!=='x');U.cur=d||w<0?U.R.steps.length-1:w;if(!U.H.pre.length&&!U.H.cards)U.pick={t:'h'};pump();setTimeout(()=>{if(!$('#view-hand').hidden)toStrip(true);},500);}
/* mở một ván vừa chơi với bot: tiền tính bằng bb, ghế đã đổi sang tên ghế của bàn 8-max.
   b = {hero, cards, stack, opp, seats:[ghế có người], pre:[{s,k,to}], board, post:[[{s,k,to,ai}]×3]} */
function fromBot(b){
  if(!U.inited)U.inited=true;if(U.H)U.undo=[JSON.stringify([U.H,U.cur])];
  if(F().id!=='std'){U.skip=true;G.applyFormat('std',true);U.skip=false;U.undo=[];}
  const H=blank(b.hero);H.cards=b.cards.slice();H.stack=b.stack;H.opp=b.opp||null;let why='';
  const s=preStart(b.stack),L=b.pre.slice();
  for(let g=0;g<60;g++){const p=preNext(s);if(!p)break;const away=!b.seats.includes(p);if(!away&&!L.length)break;
    if(!away&&L[0].s!==p){why='Có người all-in với ít chip hơn nên trang chỉ chép được tới bước này.';break;}
    const x=away?{k:'f'}:L.shift(),y={s:p,k:x.k,n:s.nR};if(away||(x.k==='f'&&p!==b.hero))y.auto=1;if(x.k==='r')y.amt=x.to;
    if(x.k==='r'&&!(x.to>s.cur+EPS))break;H.pre.push(y);preApply(s,p,x.k,x.to||0);}
  const al=preAlive(s);if(!why){H.board=b.board.slice();
    if(al.includes(b.hero)&&al.length>1){const op=al.length===2?al.find(p=>p!==b.hero):al.includes(b.opp)?b.opp:al.find(p=>p!==b.hero);H.opp=al.length>2?op:null;
      for(let st=0;st<3;st++){let cut=false;for(const x of b.post[st]){if(x.s!==b.hero&&x.s!==op){if(x.k==='x'||x.k==='f')continue;cut=true;break;}const y={k:x.k};if(x.k==='b'||x.k==='r'){if(x.ai)y.ai=1;else y.ra=x.to;}H.post[st].push(y);}
        if(cut){why='Từ '+STN[st].toLowerCase()+' có người thứ ba cược vào pot, mà mục này chỉ tính hai người, nên trang chép tới đây.';H.board.length=Math.min(H.board.length,st+3);H.post[st]=[];break;}}}}
  U.H=clean(H);U.id=null;U.open={};U.pick=null;U.msg=U.tip='';U.bot={H:U.H,why};$('#view-hand').classList.remove('setup');$('#hrGo').textContent='Nhập ván';G.showView('hand');try{location.hash='hand';}catch(_){}refresh(-1);if(U.R.next&&!why){U.bot.why='Có người all-in với ít chip hơn nên trang chỉ chép được tới bước này.';draw();}
  const i=U.R.steps.findIndex(x=>x.t==='a'&&x.hero);if(i>=0){U.cur=i;draw();}window.scrollTo(0,0);return U.R;}
window.HRTAB={
  fromBot,
  show(){if(!U.inited||!U.H||U.H.f!==F().id)start();else{U.R=build(U.H);U.cur=Math.min(U.cur,U.R.steps.length-1);pump();}},
  hide(){stopPlay();},
  format(){if(U.skip)return;stopPlay();if(!U.inited)return;U.inited=false;if(!$('#view-hand').hidden)start();},
  dump:()=>HANDS.map(cleanRec),
  merge(a){const has={};HANDS.forEach(x=>{has[x.id]=1;});let n=0;for(const x of a){if(!recOK(x)||has[x.id])continue;has[x.id]=1;HANDS.push(cleanRec(x));n++;}HANDS.sort((x,y)=>y.t-x.t);if(HANDS.length>HMAX)HANDS.length=HMAX;saveAll();if(U.inited)drawBook();return n;},
  _t:{treeOpts,postApply,stNew,build,spec,mapStreet,AN,U,total,streetCfg,refresh,pathOf}
};
/* khung gọn: thanh tình huống, kết quả, bàn và bước đang chọn, phần còn lại gập */
function hrSetup(on){const V=$('#view-hand');V.classList.toggle('setup',on);$('#hrGo').textContent=on?'Xem kết quả':'Nhập ván';window.scrollTo(0,0);if(on)toStrip(true);}
{const V=$('#view-hand'),b=document.createElement('div');b.className='sbar';b.innerHTML='<span class="a" id="hrSb"></span><span class="c" id="hrSc"></span><button type="button" class="g" id="hrGo">Nhập ván</button>';V.prepend(b);
 $('#hrGo').addEventListener('click',()=>hrSetup(!V.classList.contains('setup')));
 const t=$('#hrInv');t.id='hrInv';const w=document.createElement('div');w.id='hrTop';w.append(t);$('#hrBar').after(w);
 const m=document.createElement('div');m.id='hrMore';const D=(x,e)=>{const d=document.createElement('details');d.className='panel more';d.innerHTML='<summary>'+x+'</summary>';e.classList.remove('panel');d.append(e);return d;};m.append(D('Cả range ở bước này',$('#hrGridBox')),D('Sổ ván đã lưu',$('#hrBook')));V.append(m);
 $('#hrStage').querySelector('.lbl').remove();$('#hrStage').parentNode.classList.add('stg');$('#hrAna').parentNode.classList.add('ana');$('#hrBar').querySelectorAll('.lbl')[0].lastChild.textContent='Ghế và bài của bạn';$('#hrBar').querySelectorAll('.lbl')[1].lastChild.textContent='Bấm lại từng hành động của ván';}
load();
if(!$('#view-hand').hidden)window.HRTAB.show();
})();
