/* Chơi với bot: bàn Texas Hold'em 2-6 người, 50bb, có gợi ý bằng tiếng Việt.
   Chạy độc lập với solver và chart của lab: bảng range và mô hình EV riêng, đều là xấp xỉ. Mọi id trong trang bắt đầu bằng "bt-". */
(function(){
'use strict';
const $=id=>document.getElementById('bt-'+id),view=document.getElementById('view-bot');
if(!view)return;
const SB=10,BB=20,START=1000;
const SU=['♠','♥','♦','♣'],SC=['s','h','d','c'];
const KL={14:'A',13:'K',12:'Q',11:'J',10:'T'};const rl=r=>KL[r]||String(r),kl=rl;
const HN=['Bài cao','Một đôi','Hai đôi','Bộ ba','Sảnh','Thùng','Cù lũ','Tứ quý','Thùng phá sảnh'];
const RANK='AA KK QQ JJ TT 99 88 AKs AQs 77 66 AJs KQs ATs AKo 55 KJs A9s A8s A5s QJs AQo KTs A7s A4s ATo 44 KQo AJo A6s QTs K9s A3s K8s JTs KJo A2s Q9s K7s A8o A9o QJo Q8s KTo J9s T9s 33 A7o K6s K9o QTo K5s A6o K4s A5o JTo K3s Q7s Q9o J8s K8o Q6s A4o 22 K2s T8s A3o J7s 98s A2o Q5s Q3s Q4s J9o J6s K6o K7o T7s 97s Q2s Q8o K5o 87s T9o J4s J5s T6s J3s K4o Q7o T5s K3o K2o J2s 86s J8o Q6o 96s 76s T8o 98o Q4o T4s Q5o J7o Q3o T3s T2s J5o 95s 65s 75s 85s J6o 97o T7o Q2o 93s 54s 87o J4o T6o 94s 84s 92s T5o J3o 74s 64s J2o 96o 86o 83s 82s T4o 76o 53s 73s 63s 95o T3o 75o T2o 65o 85o 43s 72s 94o 93o 62s 52s 54o 84o 42s 92o 64o 32s 74o 83o 53o 73o 63o 82o 43o 72o 52o 62o 32o 42o'.split(' ');
const RS={};{let c=0;for(const k of RANK){RS[k]=c/1326;c+=k.length==2?6:k[2]=='s'?4:12}}
const keyOf=(a,b)=>{const h=Math.max(a.r,b.r),l=Math.min(a.r,b.r);return kl(h)+kl(l)+(h==l?'':a.s==b.s?'s':'o')};
const BLUFF3=new Set(['A5s','A4s','A3s','A2s','K9s','Q9s','J9s','T8s','98s','87s','76s','65s','54s']);
const RFI={UTG:.17,HJ:.21,CO:.28,BTN:.45,SB:.40};
/* pf: [hệ số range tố, hệ số range theo]; các tham số postflop: tần suất cược, bluff, phòng thủ (so với MDF), tố lại */
const PERS={
 nit:{n:'Nit',d:'Chặt chẽ, chỉ chơi bài mạnh',pf:[.7,.7],betF:.3,bluffF:.03,def:.75,rz:.6,size:[.5,.66]},
 shark:{n:'Shark',d:'Chơi sát GTO, cân bằng',pf:[1,1],betF:.45,bluffF:.12,def:1,rz:1,size:[.33,1]},
 fish:{n:'Fish',d:'Chơi lỏng, hay limp và theo',pf:[1.3,2.2],betF:.4,bluffF:.08,def:1.3,rz:.8,size:[.3,1.2]},
 station:{n:'Calling Station',d:'Theo gần như mọi thứ, hiếm khi tố',pf:[.5,3],betF:.2,bluffF:.03,def:1.6,rz:.3,size:[.4,.5]},
 maniac:{n:'Maniac',d:'Tố liên tục, bluff rất nhiều',pf:[2.2,1.5],betF:.75,bluffF:.4,def:1.15,rz:2.5,size:[.8,1.5]}
};
const GTO={betF:.45,bluffF:.12,def:1,rz:1};
const DIFF={easy:{n:'Dễ',nz:.22,pool:['fish','station','fish','maniac','station']},med:{n:'Vừa',nz:.1,pool:['fish','station','nit','maniac','shark']},hard:{n:'Khó',nz:.04,pool:['shark','nit','shark','maniac','nit']}};
const NAMES=['An','Bình','Châu','Dũng','Hải'];
const STREETS=['Preflop','Flop','Turn','River'];
let cfg={n:6,d:'med'},coachOn=true,G=null;

/* ---------- đánh giá bài ---------- */
function mk(c,a){let s=c;for(let i=0;i<5;i++)s=s*15+(a[i]||0);return s}
function sh(rs){const h=new Array(15).fill(false);for(const r of rs)h[r]=true;if(h[14])h[1]=true;for(let t=14;t>=5;t--){let ok=true;for(let k=0;k<5;k++)if(!h[t-k]){ok=false;break}if(ok)return t}return 0}
function evalHand(cards){
 const cnt=new Array(15).fill(0),bs=[[],[],[],[]];
 for(const c of cards){cnt[c.r]++;bs[c.s].push(c.r)}
 let fl=null;for(const s of bs)if(s.length>=5)fl=s.sort((a,b)=>b-a);
 if(fl){const t=sh(fl);if(t)return mk(8,[t])}
 const q=[],tr=[],pr=[],all=[];
 for(let r=14;r>=2;r--){if(cnt[r])all.push(r);if(cnt[r]==4)q.push(r);else if(cnt[r]==3)tr.push(r);else if(cnt[r]==2)pr.push(r)}
 const oth=ex=>all.filter(r=>!ex.includes(r));
 if(q.length)return mk(7,[q[0],oth([q[0]])[0]]);
 if(tr.length&&(tr.length>1||pr.length))return mk(6,[tr[0],Math.max(tr[1]||0,pr[0]||0)]);
 if(fl)return mk(5,fl.slice(0,5));
 const st=sh(all);if(st)return mk(4,[st]);
 if(tr.length)return mk(3,[tr[0],...oth([tr[0]]).slice(0,2)]);
 if(pr.length>1)return mk(2,[pr[0],pr[1],oth([pr[0],pr[1]])[0]]);
 if(pr.length)return mk(1,[pr[0],...oth([pr[0]]).slice(0,3)]);
 return mk(0,all.slice(0,5));
}
const cat=s=>Math.floor(s/759375);
const cid=c=>c.r*4+c.s;
const DECK=[];for(let r=2;r<=14;r++)for(let s=0;s<4;s++)DECK.push({r,s});
const COMBOS=[];for(let i=0;i<52;i++)for(let j=i+1;j<52;j++){const a=DECK[i],b=DECK[j];COMBOS.push({a,b,ia:cid(a),ib:cid(b),key:keyOf(a,b)})}

/* điểm cộng cho bài đang chờ (draw) */
function drawB(h,board){
 const m=board.length;if(m<3||m>=5)return 0;
 const flop=m==3,cards=h.concat(board);let b=0;
 const sc=[0,0,0,0];for(const c of cards)sc[c.s]++;
 for(let s=0;s<4;s++)if(sc[s]==4&&(h[0].s==s||h[1].s==s))b+=flop?.22:.12;
 const rs=cards.map(c=>c.r);
 if(!sh(rs)){let outs=0;for(let r=2;r<=14;r++){if(!rs.includes(r)&&sh(rs.concat(r)))outs++}
  if(outs>=2)b+=flop?.18:.1;else if(outs==1)b+=flop?.07:.04}
 return b;
}

/* range của người chơi i: mỗi combo có trọng số, độ mạnh (percentile trong range) và điểm draw */
function comboInfo(i){
 const w=G.ps[i].w,dead=new Set(G.board.map(cid));
 if(i!==0)for(const c of G.ps[0].hole)dead.add(cid(c));
 let mx=0;for(let k=0;k<1326;k++)if(w[k]>mx)mx=w[k];
 const L=[],pf=!G.board.length;
 for(let k=0;k<1326;k++){const C=COMBOS[k];if(w[k]<mx*1e-3||dead.has(C.ia)||dead.has(C.ib))continue;
  const h=[C.a,C.b];L.push({k,a:C.a,b:C.b,ia:C.ia,ib:C.ib,w:w[k],v:pf?1-RS[C.key]:evalHand(h.concat(G.board)),draw:pf?0:drawB(h,G.board)})}
 L.sort((x,y)=>x.v-y.v);let tot=0;for(const x of L)tot+=x.w;
 let cum=0;for(let j=0;j<L.length;){let e=j,sw=0;while(e<L.length&&L[e].v==L[j].v){sw+=L[e].w;e++}const p=(cum+sw/2)/tot;for(let q=j;q<e;q++)L[q].pct=p;cum+=sw;j=e}
 for(const x of L)x.power=Math.min(1,x.pct+x.draw);
 L.tot=tot;L.mx=mx;
 L.pctOf=v=>{let lo=0,eq=0;for(const x of L){if(x.v<v)lo+=x.w;else if(x.v==v)eq+=x.w}return(lo+eq/2)/tot};
 return L;
}
function mkDist(L,f){const cum=new Float64Array(L.length);let t=0;L.forEach((x,j)=>{t+=x.w*(f?f(x):1);cum[j]=t});return{L,cum,tot:t}}
function sample(d){const u=Math.random()*d.tot;let lo=0,hi=d.cum.length-1;while(lo<hi){const m=(lo+hi)>>1;if(d.cum[m]<u)lo=m+1;else hi=m}return d.L[lo]}
/* equity Monte Carlo so với range (có trọng số) của từng đối thủ */
function eqRange(hole,board,dists,sims){
 if(!dists.length)return 1;if(dists.some(d=>!(d.tot>0)))return 1;
 const base=hole.concat(board).map(cid);let w=0,cnt=0;
 for(let s=0;s<sims;s++){
  const used=new Set(base),hs=[];let ok=true;
  for(const d of dists){let x,t=0;do{x=sample(d);t++}while((used.has(x.ia)||used.has(x.ib))&&t<25);
   if(used.has(x.ia)||used.has(x.ib)){ok=false;break}used.add(x.ia);used.add(x.ib);hs.push([x.a,x.b])}
  if(!ok)continue;
  const b=board.slice();while(b.length<5){const c=DECK[Math.floor(Math.random()*52)];if(!used.has(cid(c))){used.add(cid(c));b.push(c)}}
  const me=evalHand(hole.concat(b));let best=0,ties=0;
  for(const h of hs){const v=evalHand(h.concat(b));if(v>best){best=v;ties=0}else if(v==best)ties++}
  cnt++;if(me>best)w++;else if(me==best)w+=1/(ties+2);
 }
 return cnt?w/cnt:.5;
}

/* mô hình phản ứng postflop: xác suất một combo chọn hành động */
function postP(pw,dr,kind,P,mdf){
 if(kind=='bet'||kind=='check'){const pb=pw>1-P.betF*.6?.9:dr>0?.5:P.bluffF;return kind=='bet'?pb:1-pb}
 const md=Math.min(.97,Math.max(.05,mdf*P.def));
 const cont=1/(1+Math.exp(-(pw-(1-md))/.07));
 const rz=pw>1-.12*P.rz?.6:.03;
 if(kind=='raise')return cont*rz+(1-cont)*P.bluffF*.3;
 if(kind=='call')return cont*(1-rz);
 if(kind=='cont')return cont+(1-cont)*P.bluffF*.3;
 return(1-cont)*(1-P.bluffF*.3);
}

/* ---------- bảng range preflop ---------- */
const rfi=pos=>n()==2?.8:(RFI[pos]||.4);
function pfCtx(i){const p=G.ps[i];return{pos:p.pos,nr:G.pfR,lim:G.lim,toCall:G.cb-p.bet,openW:rfi(G.pfOpPos),opPos:G.pfOpPos,isOpener:G.pfOp==i,cb:G.cb,ip:!['SB','BB'].includes(p.pos)}}
function pfDist(c,key,wr,wc){
 const r=RS[key],o={fold:0,call:0,raise:0,to:0,th:{}};
 const set=(f,ca,ra)=>{o.fold=f;o.call=ca;o.raise=ra;return o};
 if(c.nr==0){
  const w=rfi(c.pos);
  if(c.toCall==0){o.sit='bbopt';o.to=BB*(3+c.lim);o.th={raise:.12};return r<.12*wr?set(0,0,1):set(0,1,0)}
  if(c.lim>0){o.sit='limp';o.to=BB*(3+c.lim);o.th={raise:w*.55,call:w*(c.pos=='SB'?1.2:.9)};
   if(r<w*.55*wr)return set(0,0,1);if(r<w*wc*(c.pos=='SB'?1.2:.9))return set(0,1,0);return set(1,0,0)}
  o.sit='open';o.to=c.pos=='SB'&&n()>2?BB*3:BB*2.5;o.th={raise:w};
  if(r<w*wr)return set(0,0,1);if(wc>1.5&&r<w*wc*.8)return set(0,1,0);return set(1,0,0);
 }
 if(c.nr==1){
  const ow=c.openW,v=Math.max(.025,ow*.22),cw=ow*(c.pos=='BB'?1.5:c.pos=='SB'?.7:.9);
  o.sit='vsopen';o.to=Math.round(c.cb*(c.ip?3:3.8)/10)*10;o.th={raise:v,call:cw};
  if(r<v*wr)return set(0,0,1);if(r<cw*wc)return set(0,1,0);if(BLUFF3.has(key))return set(.5,0,.5);return set(1,0,0);
 }
 if(c.nr==2){
  const w3=c.isOpener?Math.max(.05,c.openW*.3):.04,v=Math.max(.02,w3*.3),cw=w3*(c.isOpener?1.3:.9);
  o.sit='vs3bet';o.to=Math.round(c.cb*2.3/10)*10;o.th={raise:v,call:cw};
  if(r<v*wr)return set(0,0,1);if(r<cw*wc)return set(0,1,0);return set(1,0,0);
 }
 o.sit='vs4bet';o.to=Infinity;o.th={raise:.02,call:.03};
 if(r<.02*wr)return set(0,0,1);if(r<.03*wc)return set(0,1,0);return set(1,0,0);
}
const pickPf=d=>{const u=Math.random();return u<d.raise?'raise':u<d.raise+d.call?'call':'fold'};

/* ---------- cài đặt ---------- */
function seg(id,items,key){const el=$(id),draw=()=>{el.innerHTML=items.map(([v,l])=>`<button type="button" data-v="${v}" aria-pressed="${cfg[key]==v}">${l}</button>`).join('')};draw();
 el.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;cfg[key]=key=='n'?+b.dataset.v:b.dataset.v;draw()})}
seg('segN',[2,3,4,5,6].map(v=>[v,v]),'n');
seg('segD',Object.entries(DIFF).map(([k,v])=>[k,v.n]),'d');
function showSetup(on){$('setup').hidden=!on;$('game').hidden=on;$('newBtn').hidden=on;$('back').hidden=!G}
$('newBtn').onclick=()=>showSetup(true);
$('back').onclick=()=>showSetup(false);
$('coachToggle').onclick=()=>{coachOn=!coachOn;$('coachToggle').textContent=coachOn?'Tắt gợi ý':'Bật gợi ý';
 if(!coachOn)$('coachBody').innerHTML='<p class="note">Gợi ý đang tắt. Quyết định của bạn vẫn được chấm sau mỗi ván.</p>';
 else if(heroTurn())coach();else $('coachBody').innerHTML='<p class="note">Gợi ý sẽ hiện khi đến lượt bạn.</p>'};
$('goBtn').onclick=()=>{newGame();showSetup(false)};
/* hẹn giờ gắn với đúng bước đi hiện tại: mở bàn mới giữa ván thì các hẹn cũ tự bỏ */
let step=0;
function later(f,ms){const s=++step;setTimeout(()=>{if(s===step)f()},ms)}
const heroTurn=()=>!!G&&!G.over&&G.ready;
function newGame(){
 const pool=DIFF[cfg.d].pool.slice().sort(()=>Math.random()-.5);
 const ps=[{name:'Bạn',hero:true,chips:START}];
 for(let i=1;i<cfg.n;i++)ps.push({name:NAMES[i-1],persona:pool[i-1],chips:START});
 step++;G={ps,dealer:Math.floor(Math.random()*cfg.n),hand:0};
 startHand();
}

/* ---------- luồng ván ---------- */
const n=()=>G.ps.length;
const nx=i=>(i+1)%n();
const live=()=>G.ps.filter(p=>!p.folded);
const potTotal=()=>G.ps.reduce((a,p)=>a+p.total,0);
const cur=()=>G.ps[G.turn];
const cs=c=>rl(c.r)+SU[c.s];
const pc=x=>Math.round(x*100)+'%';
const fm=x=>{const r=Math.round(x);return r>0?'+'+r:r<0?'−'+(-r):'0'};
function log(t){const li=document.createElement('li');li.textContent=t;$('log').appendChild(li);$('log').scrollTop=1e6}
function setPositions(){const N=n(),lab=new Array(N);
 if(N==2){lab[G.dealer]='BTN';lab[nx(G.dealer)]='BB'}
 else{const sb=nx(G.dealer),bb=nx(sb);lab[G.dealer]='BTN';lab[sb]='SB';lab[bb]='BB';let i=nx(bb);for(const l of['UTG','HJ','CO'].slice(6-N)){lab[i]=l;i=nx(i)}}
 G.ps.forEach((p,i)=>p.pos=lab[i])}

function startHand(){
 G.hand++;G.over=false;G.board=[];G.street=0;G.dec=[];G.msg='';G.lastAdv=null;
 G.pfR=0;G.lim=0;G.pfOp=-1;G.pfOpPos=null;
 $('log').innerHTML='';$('review').hidden=true;$('nextBtn').hidden=true;
 for(const p of G.ps){if(p.chips<=0){p.chips=START;if(p.hero)G.msg='Bạn được tặng 1.000 chip miễn phí!'}
  Object.assign(p,{hole:[],folded:false,allIn:false,bet:0,total:0,act:'',show:false});if(!p.hero)p.w=new Float32Array(1326).fill(1)}
 G.deck=DECK.slice().sort(()=>Math.random()-.5);
 G.dealer=nx(G.dealer);setPositions();
 for(const p of G.ps)p.hole=[G.deck.pop(),G.deck.pop()];
 const sb=n()==2?G.dealer:nx(G.dealer),bb=nx(sb);
 post(G.ps[sb],SB);G.ps[sb].act='SB';post(G.ps[bb],BB);G.ps[bb].act='BB';
 G.cb=BB;G.mr=BB;
 G.toAct=new Set(G.ps.map((p,i)=>i).filter(i=>!G.ps[i].allIn));
 G.turn=nx(bb);
 log(`Ván #${G.hand} — ${G.ps[G.dealer].name} cầm nút D`);
 proceed();
}
function post(p,a){a=Math.min(a,p.chips);p.chips-=a;p.bet+=a;p.total+=a;if(p.chips==0)p.allIn=true}
function nextActor(from){for(let k=0;k<n();k++){const i=(from+k)%n();if(G.toAct.has(i))return i}return -1}
function proceed(){
 G.ready=false;render();
 if(live().length==1)return winFold();
 if(G.toAct.size==0)return later(endStreet,550);
 G.turn=nextActor(G.turn);render();
 const p=cur();
 if(p.hero){G.ready=true;enableControls();if(coachOn)coach()}
 else{disableControls();later(()=>botAct(p),600+Math.random()*400)}
}

function act(i,type,to){
 const p=G.ps[i];
 const pre={toCall:G.cb-p.bet,chips:p.chips,pot:potTotal(),cb:G.cb,street:G.street,ctx:G.street==0?pfCtx(i):null};
 let kind;
 if(type=='fold'){p.folded=true;p.act='Bỏ bài';kind='fold';log(`${p.name} bỏ bài`)}
 else if(type=='call'){const c=Math.min(G.cb-p.bet,p.chips);post(p,c);kind=pre.toCall>0?'call':'check';p.act=c?(p.allIn?'All-in':'Theo '+c):'Check';log(c?`${p.name} theo ${c}`:`${p.name} check`)}
 else{const add=Math.min(to-p.bet,p.chips);post(p,add);
  if(p.bet>G.cb){const rs=p.bet-G.cb;if(rs>=G.mr)G.mr=rs;G.cb=p.bet;kind=pre.cb>0?'raise':'bet';
   G.toAct=new Set(G.ps.map((q,j)=>j).filter(j=>j!=i&&!G.ps[j].folded&&!G.ps[j].allIn))}
  else kind='call';
  p.act=p.allIn?'All-in '+p.bet:(pre.cb?'Tố lên ':'Cược ')+p.bet;log(`${p.name} ${p.act.toLowerCase()}`)}
 if(!p.hero&&kind!='fold')updateRange(i,kind,pre);
 if(pre.street==0){if(kind=='raise'){G.pfR++;if(G.pfR==1){G.pfOp=i;G.pfOpPos=p.pos}}else if(kind=='call'&&G.pfR==0)G.lim++}
 G.toAct.delete(i);
 G.turn=nx(i);
 proceed();
}
/* cập nhật range đối thủ theo hành động (Bayes) */
/* mức phòng thủ tối thiểu, chỉ tính phần cược mà người bị cược còn đủ chip để theo */
function mdfOf(pot,toCall,chips){const f=Math.min(toCall,chips),P=pot-(toCall-f);return(P-f)/P}
function updateRange(i,kind,pre){
 const p=G.ps[i],P=PERS[p.persona];
 if(pre.street==0){const cache={},[wr,wc]=P.pf;
  for(let k=0;k<1326;k++){const key=COMBOS[k].key;const d=cache[key]||(cache[key]=pfDist(pre.ctx,key,wr,wc));
   p.w[k]*=Math.max(.03,kind=='raise'?d.raise:d.call)}return}
 const L=comboInfo(i),mdf=pre.toCall>0?mdfOf(pre.pot,pre.toCall,pre.chips):1;
 for(const x of L)p.w[x.k]*=Math.max(.03,postP(x.power,x.draw,kind,P,mdf));
}

function endStreet(){
 for(const p of G.ps){p.bet=0;if(!p.folded)p.act=p.allIn?'All-in':''}
 G.cb=0;G.mr=BB;
 if(G.street==3)return showdown();
 G.street++;
 if(G.street==1)G.board.push(G.deck.pop(),G.deck.pop(),G.deck.pop());else G.board.push(G.deck.pop());
 log(`— ${STREETS[G.street]}: ${G.board.map(cs).join(' ')}`);
 const can=G.ps.map((p,i)=>i).filter(i=>!G.ps[i].folded&&!G.ps[i].allIn);
 G.toAct=new Set(can.length>1?can:[]);
 G.turn=nx(G.dealer);
 proceed();
}
function winFold(){
 const w=live()[0],pot=potTotal();w.chips+=pot;
 G.result=`${w.name} thắng ${pot} chip (mọi người bỏ bài)`;log(G.result);finish(w.hero?pot:0);
}
function showdown(){
 const L=live();for(const p of L){p.show=true;p.score=evalHand(p.hole.concat(G.board))}
 const levels=[...new Set(L.map(p=>p.total))].sort((a,b)=>a-b);
 let prev=0,heroWon=0;const lines=[];
 levels.forEach((lv,k)=>{
  let amt=G.ps.reduce((a,p)=>a+Math.min(p.total,lv)-Math.min(p.total,prev),0);
  if(k==levels.length-1)amt+=G.ps.reduce((a,p)=>a+Math.max(0,p.total-lv),0);
  const el=L.filter(p=>p.total>=lv),best=Math.max(...el.map(p=>p.score));
  const ws=el.filter(p=>p.score==best),share=Math.floor(amt/ws.length);
  ws.forEach((p,j)=>{const g=share+(j==0?amt-share*ws.length:0);p.chips+=g;if(p.hero)heroWon+=g});
  if(amt>0)lines.push(`${ws.map(p=>p.name).join(' & ')} thắng ${amt} với ${HN[cat(best)]}`);
  prev=lv;
 });
 for(const p of L)log(`${p.name}: ${p.hole.map(cs).join(' ')} → ${HN[cat(p.score)]}`);
 lines.forEach(log);G.result=lines.join('. ');finish(heroWon);
}
function finish(heroWon){
 G.over=true;G.ready=false;disableControls();render();
 const hero=G.ps[0];
 $('msg').textContent=G.result;
 reviewHand(heroWon-hero.total);
 $('nextBtn').hidden=false;
}
$('nextBtn').onclick=startHand;

/* ---------- bot ---------- */
function botAct(p){
 const i=G.ps.indexOf(p),P=PERS[p.persona],noisy=Math.random()<DIFF[cfg.d].nz;
 const toCall=G.cb-p.bet,pot=potTotal();
 if(G.street==0){
  const d=pfDist(pfCtx(i),keyOf(p.hole[0],p.hole[1]),...P.pf);
  let a=pickPf(d);
  if(noisy)a=toCall?(Math.random()<.5?'call':'fold'):(Math.random()<.7?'call':'raise');
  if(a=='raise')return act(i,'raise',Math.max(d.to||G.cb*3,G.cb+G.mr));
  return act(i,a=='fold'&&!toCall?'call':a);
 }
 const L=comboInfo(i),dr=drawB(p.hole,G.board),pw=Math.min(1,L.pctOf(evalHand(p.hole.concat(G.board)))+dr);
 const size=()=>{const f=P.size[0]+Math.random()*(P.size[1]-P.size[0]);return Math.round((G.cb+Math.max(G.mr,pot*f))/10)*10};
 if(!toCall){
  if(noisy)return Math.random()<.5?act(i,'call'):act(i,'raise',size());
  return Math.random()<postP(pw,dr,'bet',P)?act(i,'raise',size()):act(i,'call');
 }
 if(noisy)return act(i,Math.random()<.5?'call':'fold');
 const mdf=mdfOf(pot,toCall,p.chips),u=Math.random(),pr=postP(pw,dr,'raise',P,mdf),pcl=postP(pw,dr,'call',P,mdf);
 if(u<pr)return act(i,'raise',Math.round(Math.max(G.cb*3,G.cb+G.mr)/10)*10);
 if(u<pr+pcl)return act(i,'call');
 act(i,'fold');
}

/* ---------- điều khiển của bạn ---------- */
function heroLimits(){const p=G.ps[0],max=p.bet+p.chips;return{min:Math.min(max,G.cb?G.cb+G.mr:BB),max,toCall:Math.min(G.cb-p.bet,p.chips)}}
function enableControls(){
 const p=G.ps[0],{min,max,toCall}=heroLimits();
 $('controls').classList.remove('off');$('controls').querySelectorAll('button,input').forEach(b=>b.disabled=false);
 $('bCall').firstElementChild.textContent=toCall?(toCall>=p.chips?'All-in '+toCall:'Theo '+toCall):'Check';
 const can=p.chips>toCall;
 $('bRaise').disabled=!can;$('slider').disabled=!can;
 view.querySelectorAll('.bt-pre').forEach(b=>b.disabled=!can);
 const sl=$('slider');sl.min=min;sl.max=max;sl.step=10;sl.value=min;updRaise();
}
function setSlider(v){const{min,max}=heroLimits();$('slider').value=Math.max(min,Math.min(max,v));updRaise()}
function updRaise(){$('bRaise').firstElementChild.textContent=(G.cb?'Tố lên ':'Cược ')+$('slider').value}
function disableControls(){$('controls').classList.add('off');$('controls').querySelectorAll('button,input').forEach(b=>b.disabled=true)}
$('slider').oninput=updRaise;
view.querySelectorAll('.bt-pre').forEach(b=>b.onclick=()=>{const{max}=heroLimits(),f=b.dataset.f;
 setSlider(f=='all'?max:G.cb+Math.round((potTotal()+(G.cb-G.ps[0].bet))*+f/10)*10)});
function heroDo(type){if(!heroTurn())return;G.ready=false;const to=+$('slider').value;rec(type,to);disableControls();act(0,type,to)}
$('bFold').onclick=()=>heroDo('fold');$('bCall').onclick=()=>heroDo('call');$('bRaise').onclick=()=>heroDo('raise');

/* ---------- huấn luyện viên: range + EV ---------- */
function heroIP(){let last=-1;for(let k=1;k<=n();k++){const j=(G.dealer+k)%n();if(!G.ps[j].folded)last=j}return last==0}
function analyse(){
 const h=G.ps[0],opps=G.ps.map((p,i)=>i).filter(i=>i&&!G.ps[i].folded);
 const toCall=Math.min(G.cb-h.bet,h.chips),pot=potTotal();
 const infos=opps.map(i=>({i,L:comboInfo(i)}));
 const sims=Math.round(900/Math.max(1,infos.length*.7));
 const eq=eqRange(h.hole,G.board,infos.map(o=>mkDist(o.L)),sims);
 const r={eq,toCall,pot,po:toCall?toCall/(pot+toCall):0,infos,street:G.street,spr:Math.min(h.chips,Math.max(...opps.map(i=>G.ps[i].chips)))/Math.max(1,pot)};
 if(G.street==0){r.key=keyOf(h.hole[0],h.hole[1]);r.pf=pfDist(pfCtx(0),r.key,1,1);return r}
 const R=G.street==3?1:heroIP()?1:.88;r.R=R;
 const max=h.bet+h.chips,opts=[];
 if(toCall>0){opts.push({a:'fold',lbl:'Bỏ bài'});opts.push({a:'call',lbl:toCall>=h.chips?'Theo (all-in)':'Theo '+toCall})}
 else opts.push({a:'call',lbl:'Check'});
 if(h.chips>toCall){
  if(!G.cb){for(const f of[.33,.66,1]){const to=Math.max(BB,Math.round(pot*f/10)*10);if(to<max)opts.push({a:'raise',to,lbl:`Cược ${Math.round(f*100)}% pot (${to})`})}}
  else{const to=Math.max(G.cb+G.mr,Math.round(G.cb*3/10)*10);if(to<max)opts.push({a:'raise',to,lbl:'Tố lên '+to})}
  opts.push({a:'raise',to:max,lbl:'All-in '+max});
 }
 const es=Math.round(sims*.5);
 for(const o of opts)for(const m of['gto','exp'])o[m]=evOpt(o,m,infos,eq,R,pot,toCall,es);
 r.opts=opts;
 r.bestE=opts.reduce((a,b)=>b.exp.ev>a.exp.ev?b:a);
 r.bestG=opts.reduce((a,b)=>b.gto.ev>a.gto.ev?b:a);
 return r;
}
function evOpt(o,m,infos,eq,R,pot,toCall,sims){
 if(o.a=='fold')return{ev:0};
 if(o.a=='call')return{ev:toCall?R*eq*(pot+toCall)-toCall:R*eq*pot};
 const h=G.ps[0],to=Math.min(o.to,h.bet+h.chips,Math.max(...infos.map(({i})=>G.ps[i].bet+G.ps[i].chips))),add=Math.max(0,to-h.bet);
 let PF=1,money=0;const cd=[];
 for(const{i,L}of infos){const q=G.ps[i];
  if(q.allIn){cd.push(mkDist(L));PF=0;continue}
  const P=m=='gto'?GTO:PERS[q.persona],f=Math.max(0,Math.min(to-q.bet,q.chips)),mdf=mdfOf(pot+add,to-q.bet,q.chips);
  const d=mkDist(L,x=>postP(x.power,x.draw,'cont',P,mdf)),fe=1-d.tot/L.tot;
  PF*=fe;money+=(1-fe)*f;cd.push(d);
 }
 if(PF>.995)return{ev:pot,fe:PF,eqc:0};
 const eqc=eqRange(h.hole,G.board,cd,sims);
 return{ev:PF*pot+(1-PF)*(R*eqc*(pot+add+money/(1-PF))-add),fe:PF,eqc};
}
const PFL={fold:'bỏ bài',call:'theo',check:'check',raise:'tố'};
function pfMain(d){return['raise','call','fold'].reduce((a,b)=>d[b]>d[a]?b:a,'fold')}
function handDesc(p){
 if(G.board.length)return 'đang có <b>'+HN[cat(evalHand(p.hole.concat(G.board)))]+'</b>';
 const k=keyOf(p.hole[0],p.hole[1]);return `bài tẩy <b>${k}</b> (top ${pc(RS[k]+.001)} trong 169 loại bài)`;
}
function rangeLine(r){
 return r.infos.map(({i,L})=>{const q=G.ps[i];return`${q.name} (${PERS[q.persona].n}, ${q.pos}): ~${pc(Math.min(1,L.tot/L.mx/1326))} bài`}).join(' · ');
}
function pfWhy(r){
 const d=r.pf,t=d.th,h=G.ps[0],k=r.key,top=pc(RS[k]+.001),op=G.ps[G.pfOp];
 if(d.sit=='open')return`Range mở bài từ ${h.pos} khoảng ${pc(t.raise)} bài mạnh nhất. ${k} ở top ${top} nên ${RS[k]<t.raise?'nằm trong range: mở bài '+d.to+' chip.':'nằm ngoài range: bỏ bài.'}`;
 if(d.sit=='bbopt')return`Bạn ở BB và chưa ai tố. Chỉ tố với khoảng top 12% bài; còn lại check xem flop miễn phí.`;
 if(d.sit=='limp')return`Có ${G.lim} người limp. Tố cô lập (isolate) với top ${pc(t.raise)}, limp theo đến top ${pc(t.call)}, còn lại bỏ.`;
 if(d.sit=='vsopen')return`${op.name} mở từ ${op.pos} (range ~${pc(r.pf&&rfi(G.pfOpPos))}). Từ ${h.pos}: 3-bet top ${pc(t.raise)}, theo đến top ${pc(t.call)}${BLUFF3.has(k)?'. '+k+' là bài 3-bet bluff tốt (chặn bài mạnh, chơi được postflop): trộn 50% 3-bet / 50% bỏ':''}. ${k} ở top ${top}.`;
 if(d.sit=='vs3bet')return`Bạn bị 3-bet. ${G.pfOp==0?'Là người mở bài':'Chưa đầu tư'}: 4-bet top ${pc(t.raise)}, theo đến top ${pc(t.call)}. ${k} ở top ${top}.`;
 return`Đối mặt 4-bet trở lên: chỉ tiếp tục với nhóm bài mạnh nhất (QQ+, AK). ${k} ở top ${top}.`;
}
function postWhy(r){
 const b=r.bestE,e=b.exp;let s;
 if(b.a=='fold')s=`Equity so với range đối thủ chỉ ${pc(r.eq)}, thấp hơn pot odds ${pc(r.po)}. Theo sẽ lỗ khoảng ${Math.abs(Math.round(r.opts[1].exp.ev))} chip về dài hạn.`;
 else if(b.a=='call')s=r.toCall?`Equity ${pc(r.eq)} cao hơn pot odds ${pc(r.po)}. Theo có EV ${fm(e.ev)} chip; tố không tăng thêm giá trị vì range theo của đối thủ quá mạnh.`:`Bài chưa đủ mạnh để cược lấy giá trị, cũng không phải bài bluff tốt. Check giữ pot nhỏ.`;
 else s=`Đối thủ sẽ bỏ khoảng ${pc(e.fe)} số lần; nếu bị theo bạn còn ${pc(e.eqc)} equity. EV ${fm(e.ev)} chip, cao nhất trong các lựa chọn.`;
 if(b.a=='raise'&&G.street==3&&!r.toCall){const S=Math.min(b.to,Math.max(...r.infos.map(({i})=>G.ps[i].bet+G.ps[i].chips))),P=r.pot;s+=` Để cân bằng, với cỡ cược này khoảng ${pc(S/(P+2*S))} số lần cược nên là bluff.`}
 if(r.spr<2&&b.a!='fold')s+=` SPR thấp (${r.spr.toFixed(1)}): bài khá nên sẵn sàng all-in.`;
 return s;
}
function oppTip(){
 const ag=G.ps.filter(p=>!p.hero&&!p.folded&&p.bet>0&&p.bet==G.cb&&G.cb>BB).pop();
 if(!ag)return'';
 const t={nit:'hiếm khi tố, khi tố thì range rất mạnh.',shark:'chơi cân bằng, khó khai thác: bám sát cột EV chuẩn.',fish:'cược cả bài yếu: có thể theo rộng hơn với bài khá.',station:'hiếm khi bluff. Đừng bluff họ, hãy cược dày khi có bài.',maniac:'bluff rất nhiều: bài khá có thể theo xuống để bắt bluff.'}[ag.persona];
 return`<p class="note bt-gap"><b>${ag.name} (${PERS[ag.persona].n})</b> ${t}</p>`;
}
const ACOL={fold:'var(--fold)',call:'var(--call)',raise:'var(--b2)'};
function coach(){
 $('coachBody').innerHTML='<p class="note">Đang tính range và EV…</p>';
 const s=step;
 setTimeout(()=>{
  if(s!==step||!heroTurn()||!coachOn)return;
  const r=analyse();G.lastAdv=r;const h=G.ps[0];
  const pill=(a,t)=>`<div class="bestpill" style="background:${ACOL[a]}">${t}</div>`;
  let html=`<p class="bestsub">Ghế <b>${h.pos}</b>, ${handDesc(h)}.</p>`;
  if(r.street==0){
   const d=r.pf,m=pfMain(d),lbl=m=='call'&&!r.toCall?'Check':m=='raise'?(d.to==Infinity?'All-in':'Tố lên '+Math.min(d.to,h.bet+h.chips)):m=='call'?'Theo '+r.toCall:'Bỏ bài';
   const mix=['raise','call','fold'].filter(a=>d[a]>0&&d[a]<1).map(a=>`${PFL[a]} ${pc(d[a])}`).join(' / ');
   html+=pill(m,lbl)+(mix?`<p class="bestsub">Trộn: ${mix}</p>`:'')+`<p class="note bt-gap">${pfWhy(r)}</p>`;
   if(m=='raise')setSlider(d.to);
  }else{
   const b=r.bestE,o=r.bestG;
   html+=pill(b.a,b.lbl)+`<p class="note bt-gap">${postWhy(r)}</p>
   <table class="dtab bt-ev"><thead><tr><th>Lựa chọn</th><th>EV chuẩn</th><th>EV với bàn này</th></tr></thead><tbody>${r.opts.map(x=>`<tr class="${x===b?'on':''}"><td>${x.lbl}</td><td>${fm(x.gto.ev)}</td><td>${fm(x.exp.ev)}</td></tr>`).join('')}</tbody></table>
   <p class="note">EV tính bằng chip, fold = 0. <b>EV chuẩn</b> giả định đối thủ phòng thủ cân bằng${o===b?'':`, khi đó nên ${o.lbl.toLowerCase()}`}; <b>EV với bàn này</b> tính theo kiểu chơi của từng bot.</p>`;
   if(b.a=='raise')setSlider(b.to);
  }
  html+=`<div class="stat bt-gap"><div><b>${pc(r.eq)}</b><span>equity so với range đối thủ</span></div>${r.toCall?`<div><b>${pc(r.po)}</b><span>equity cần để theo</span></div>`:`<div><b>${r.spr.toFixed(1)}</b><span>stack / pot</span></div>`}</div>
  ${oppTip()}<p class="note bt-gap">Range ước tính: ${rangeLine(r)}</p>`;
  $('coachBody').innerHTML=html;
 },30);
}
function rec(type,to){
 const r=G.lastAdv||analyse();G.lastAdv=null;
 const t=type=='call'&&!r.toCall?'check':type;
 const d={st:STREETS[r.street],t,pre:r.street==0};
 if(d.pre){d.freq=r.pf[type=='raise'?'raise':type=='fold'?'fold':'call'];d.main=pfMain(r.pf);d.mainLbl=d.main=='call'&&!r.toCall?'check':PFL[d.main];d.why=pfWhy(r)}
 else{let ch=type=='raise'?r.opts.filter(o=>o.a=='raise').reduce((a,b)=>Math.abs(b.to-to)<Math.abs(a.to-to)?b:a,r.opts.find(o=>o.a=='raise')):r.opts.find(o=>o.a==type);
  if(!ch)ch=r.opts.find(o=>o.a=='call');
  d.ev=ch.exp.ev;d.best=r.bestE.exp.ev;d.bestLbl=r.bestE.lbl;d.chLbl=ch.lbl;d.gtoLbl=r.bestG.lbl}
 G.dec.push(d);
}
const VD=[['Tốt','#25a56c'],['Thiếu chính xác','#c69328'],['Sai','#c73f3a']];
function reviewHand(net){
 const T={fold:'bỏ bài',call:'theo',check:'check',raise:'tố'};
 let good=0,loss=0;
 const row=(v,st,did,note)=>`<div class="bt-rv"><span class="sev" style="color:${VD[v][1]}">${VD[v][0]}</span><div><b>${st}: ${did}</b><p class="note">${note}</p></div></div>`;
 const rows=G.dec.map(d=>{
  if(d.pre){
   if(d.freq>=.3){good++;return row(0,'Preflop',T[d.t],'Đúng bảng range.')}
   return row(2,'Preflop',T[d.t],`Bảng range khuyên ${d.mainLbl}. ${d.why}`);
  }
  const l=Math.max(0,d.best-d.ev);loss+=l;
  if(l<=5){good++;return row(0,d.st,d.chLbl.toLowerCase(),'EV cao nhất hoặc gần như vậy.')}
  return row(l<=25?1:2,d.st,d.chLbl.toLowerCase(),`Tốt nhất là ${d.bestLbl.toLowerCase()} (EV ${fm(d.best)}). Lựa chọn của bạn có EV ${fm(d.ev)}, mất khoảng ${Math.round(l)} chip.`);
 });
 const res=net>0?`Bạn lời ${net} chip`:net<0?`Bạn lỗ ${-net} chip`:'Bạn hoà vốn';
 $('reviewBody').innerHTML=`<h3>${res}</h3>`+(rows.length?`<p class="note bt-gap">Quyết định tốt <b>${good}/${rows.length}</b>, EV mất sau flop <b>${Math.round(loss)} chip</b> (${(loss/BB).toFixed(1)}bb).</p>`+rows.join(''):'<p class="note bt-gap">Ván này bạn không phải ra quyết định nào.</p>');
 $('review').hidden=false;
 if(coachOn)$('coachBody').innerHTML='<p class="note">Ván đã xong. Bấm <b>Ván tiếp theo</b> để chơi tiếp.</p>';
}

/* ---------- vẽ bàn ---------- */
const cardH=(c,sm)=>`<span class="cd ${SC[c.s]}${sm?'':' big'}">${rl(c.r)}<i>${SU[c.s]}</i></span>`;
function render(){
 if(!G)return;
 const N=n(),T=$('table');
 T.querySelectorAll('.bt-seat').forEach(e=>e.remove());
 G.ps.forEach((p,i)=>{
  const ang=Math.PI/2+i*2*Math.PI/N,x=50+40*Math.cos(ang),y=48+38*Math.sin(ang),d=document.createElement('div');
  d.className='bt-seat'+(p.hero?' me':'')+(!G.over&&i==G.turn&&G.toAct.has(i)?' turn':'')+(p.folded?' out':'');
  d.style.left=x+'%';d.style.top=y+'%';
  if(!p.hero)d.dataset.tip=PERS[p.persona].n+': '+PERS[p.persona].d+'.';
  const cards=p.folded&&!p.hero?'':p.hole.map(c=>p.hero||p.show?cardH(c,!p.hero):'<span class="bt-back"></span>').join('');
  d.innerHTML=`${i==G.dealer?'<span class="bt-d">D</span>':''}<b>${p.name}</b><small>${p.hero?p.pos:p.pos+' · '+PERS[p.persona].n}</small>
   <span class="bt-cards">${cards}</span><span class="num">${p.chips}</span><em>${p.act||''}</em>`;
  T.appendChild(d);
 });
 $('board').innerHTML=G.board.map(c=>cardH(c)).join('');
 $('pot').textContent='Pot '+potTotal();
 if(!G.over)$('msg').textContent=(G.msg?G.msg+' ':'')+(cur()?.hero&&G.toAct.has(0)?'Đến lượt bạn.':STREETS[G.street]);
}
})();
