/* Chơi với bot: bàn Texas Hold'em 2-6 người, 50bb, có gợi ý bằng tiếng Việt.
   Bot chơi theo mô hình riêng (range theo kiểu người chơi, xấp xỉ). Lời khuyên cho bạn thì dùng chung bảng Preflop và solver với các mục khác.
   Mọi id trong trang bắt đầu bằng "bt-". */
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
 station:{n:'Station',d:'Theo gần như mọi thứ, hiếm khi tố',pf:[.5,3],betF:.2,bluffF:.03,def:1.6,rz:.3,size:[.4,.5]},
 maniac:{n:'Maniac',d:'Tố liên tục, bluff rất nhiều',pf:[2.2,1.5],betF:.75,bluffF:.4,def:1.15,rz:2.5,size:[.8,1.5]}
};
const DIFF={easy:{n:'Dễ',nz:.22,pool:['fish','station','fish','maniac','station']},med:{n:'Vừa',nz:.1,pool:['fish','station','nit','maniac','shark']},hard:{n:'Khó',nz:.04,pool:['shark','nit','shark','maniac','nit']}};
const NAMES=['An','Bình','Châu','Dũng','Hải'];
const STREETS=['Preflop','Flop','Turn','River'];
let cfg={n:6,d:'med'},coachOn=false,G=null;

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

/* range có trọng số w trên board này: mỗi combo có trọng số, độ mạnh (percentile trong range) và điểm draw */
function comboInfo(w,board,hole){
 const dead=new Set(board.map(cid));for(const c of hole)dead.add(cid(c));
 let mx=0;for(let k=0;k<1326;k++)if(w[k]>mx)mx=w[k];
 const L=[],pf=!board.length;
 for(let k=0;k<1326;k++){const C=COMBOS[k];if(w[k]<mx*1e-3||dead.has(C.ia)||dead.has(C.ib))continue;
  const h=[C.a,C.b];L.push({k,a:C.a,b:C.b,ia:C.ia,ib:C.ib,w:w[k],v:pf?1-RS[C.key]:evalHand(h.concat(board)),draw:pf?0:drawB(h,board)})}
 L.sort((x,y)=>x.v-y.v);let tot=0;for(const x of L)tot+=x.w;
 let cum=0;for(let j=0;j<L.length;){let e=j,sw=0;while(e<L.length&&L[e].v==L[j].v){sw+=L[e].w;e++}const p=(cum+sw/2)/tot;for(let q=j;q<e;q++)L[q].pct=p;cum+=sw;j=e}
 for(const x of L)x.power=Math.min(1,x.pct+x.draw);
 L.tot=tot;L.mx=mx;
 L.pctOf=v=>{let lo=0,eq=0;for(const x of L){if(x.v<v)lo+=x.w;else if(x.v==v)eq+=x.w}return(lo+eq/2)/tot};
 return L;
}
function mkDist(L,f){const cum=new Float64Array(L.length);let t=0;L.forEach((x,j)=>{t+=x.w*(f?f(x):1);cum[j]=t});return{L,cum,tot:t}}
function sample(d,rn){const u=rn()*d.tot;let lo=0,hi=d.cum.length-1;while(lo<hi){const m=(lo+hi)>>1;if(d.cum[m]<u)lo=m+1;else hi=m}return d.L[lo]}
/* equity Monte Carlo so với range (có trọng số) của từng đối thủ */
function eqRange(hole,board,dists,sims,rn){
 if(!dists.length)return 1;if(dists.some(d=>!(d.tot>0)))return 1;
 const base=hole.concat(board).map(cid);let w=0,cnt=0;
 for(let s=0;s<sims;s++){
  const used=new Set(base),hs=[];let ok=true;
  for(const d of dists){let x,t=0;do{x=sample(d,rn);t++}while((used.has(x.ia)||used.has(x.ib))&&t<25);
   if(used.has(x.ia)||used.has(x.ib)){ok=false;break}used.add(x.ia);used.add(x.ib);hs.push([x.a,x.b])}
  if(!ok)continue;
  const b=board.slice();while(b.length<5){const c=DECK[Math.floor(rn()*52)];if(!used.has(cid(c))){used.add(cid(c));b.push(c)}}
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
$('coachToggle').onclick=()=>{coachOn=!coachOn;$('coachToggle').textContent=coachOn?'Ẩn gợi ý':'Xem gợi ý';$('coachP').classList.toggle('on',coachOn);
 if(!coachOn)$('coachBody').innerHTML='<p class="anssay" style="margin:0">Tự nghĩ trước, rồi bấm xem gợi ý.</p>';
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
 G.hand++;G.over=false;G.board=[];G.street=0;G.dec=[];G.msg='';G.C=null;G.root=null;G.sq=[];G.pf={r:[],c:[],l:[]};
 G.H={id:Date.now().toString(36)+G.hand,hr:new Float32Array(1326).fill(1),chain:Promise.resolve()};
 G.pfR=0;G.lim=0;G.pfOp=-1;G.pfOpPos=null;
 $('log').innerHTML='';$('review').hidden=true;$('nextBtn').hidden=true;
 for(const p of G.ps){if(p.chips<=0){p.chips=START;if(p.hero)G.msg='Bạn được tặng 1.000 chip miễn phí!'}
  Object.assign(p,{hole:[],folded:false,allIn:false,bet:0,total:0,act:'',show:false});if(!p.hero)p.w=new Float32Array(1326).fill(1)}
 G.deck=DECK.slice().sort(()=>Math.random()-.5);
 G.dealer=nx(G.dealer);setPositions();
 for(const p of G.ps)p.hole=[G.deck.pop(),G.deck.pop()];
 G.log={start:G.ps.map(p=>p.chips),acts:[]};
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
 if(p.hero){G.ready=true;enableControls();think();if(coachOn)coach()}
 else{disableControls();later(()=>botAct(p),600+Math.random()*400)}
}

function act(i,type,to){
 const p=G.ps[i];
 const pre={toCall:G.cb-p.bet,chips:p.chips,pot:potTotal(),cb:G.cb,street:G.street,ctx:G.street==0?pfCtx(i):null};
 let kind;
 if(type=='fold'){p.folded=true;p.act='Fold';kind='fold';log(`${p.name} fold`)}
 else if(type=='call'){const c=Math.min(G.cb-p.bet,p.chips);post(p,c);kind=pre.toCall>0?'call':'check';p.act=c?(p.allIn?'All-in':'Call '+c):'Check';log(c?`${p.name} call ${c}`:`${p.name} check`)}
 else{const add=Math.min(to-p.bet,p.chips);post(p,add);
  if(p.bet>G.cb){const rs=p.bet-G.cb;if(rs>=G.mr)G.mr=rs;G.cb=p.bet;kind=pre.cb>0?'raise':'bet';
   G.toAct=new Set(G.ps.map((q,j)=>j).filter(j=>j!=i&&!G.ps[j].folded&&!G.ps[j].allIn))}
  else kind='call';
  p.act=p.allIn?'All-in '+p.bet:(pre.cb?'Raise ':'Bet ')+p.bet;log(`${p.name} ${p.act.toLowerCase()}`)}
 G.log.acts.push({i,kind,to:p.bet,st:pre.street,ai:p.allIn});
 if(!p.hero&&kind!='fold')updateRange(i,kind,pre);
 if(pre.street==0){if(kind=='raise')G.pf.r.push(i);else if(kind=='call'&&G.pf.r.length<2)(G.pf.r.length?G.pf.c:G.pf.l).push(i);}else G.sq.push({i,kind,to:p.bet});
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
 const L=comboInfo(p.w,G.board,G.ps[0].hole),mdf=pre.toCall>0?mdfOf(pre.pot,pre.toCall,pre.chips):1;
 for(const x of L)p.w[x.k]*=Math.max(.03,postP(x.power,x.draw,kind,P,mdf));
}

function endStreet(){
 for(const p of G.ps){p.bet=0;if(!p.folded)p.act=p.allIn?'All-in':''}
 G.cb=0;G.mr=BB;
 if(G.street==3)return showdown();
 G.street++;
 if(G.street==1)G.board.push(G.deck.pop(),G.deck.pop(),G.deck.pop());else G.board.push(G.deck.pop());
 G.sq=[];G.root={st:G.street,pot:potTotal()};if(G.street==1)for(const p of G.ps)if(!p.hero&&!p.folded){let m=0;for(const x of p.w)if(x>m)m=x;for(let k=0;k<1326;k++)if(p.w[k]<.04*m)p.w[k]=0}
 log(`— ${STREETS[G.street]}: ${G.board.map(cs).join(' ')}`);
 const can=G.ps.map((p,i)=>i).filter(i=>!G.ps[i].folded&&!G.ps[i].allIn);
 G.toAct=new Set(can.length>1?can:[]);
 G.turn=nx(G.dealer);
 proceed();
}
function winFold(){
 const w=live()[0],pot=potTotal();w.chips+=pot;
 G.result=`${w.name} thắng ${pot} chip (mọi người fold)`;log(G.result);finish(w.hero?pot:0);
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
 const L=comboInfo(p.w,G.board,G.ps[0].hole),dr=drawB(p.hole,G.board),pw=Math.min(1,L.pctOf(evalHand(p.hole.concat(G.board)))+dr);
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
 $('bCall').firstElementChild.textContent=toCall?(toCall>=p.chips?'All-in '+toCall:'Call '+toCall):'Check';
 $('bFold').disabled=!toCall; // được check miễn phí thì không có lý do để fold
 const can=p.chips>toCall;
 $('bRaise').disabled=!can;$('slider').disabled=!can;
 view.querySelectorAll('.bt-pre').forEach(b=>b.disabled=!can);
 const sl=$('slider');sl.min=min;sl.max=max;sl.step=10;sl.value=min;updRaise();
}
function setSlider(v){const{min,max}=heroLimits();$('slider').value=Math.max(min,Math.min(max,v));updRaise()}
function updRaise(){$('bRaise').firstElementChild.textContent=(G.cb?'Raise ':'Bet ')+$('slider').value}
function disableControls(){$('controls').classList.add('off');$('controls').querySelectorAll('button,input').forEach(b=>b.disabled=true)}
$('slider').oninput=updRaise;
view.querySelectorAll('.bt-pre').forEach(b=>b.onclick=()=>{const{max}=heroLimits(),f=b.dataset.f;
 setSlider(f=='all'?max:G.cb+Math.round((potTotal()+(G.cb-G.ps[0].bet))*+f/10)*10)});
function heroDo(type){if(!heroTurn())return;if(coachOn&&!$('keep').checked){coachOn=false;$('coachP').classList.remove('on');$('coachToggle').textContent='Xem gợi ý';$('coachBody').innerHTML='<p class="anssay" style="margin:0">Tự nghĩ trước, rồi bấm xem gợi ý.</p>'}G.ready=false;const to=+$('slider').value;rec(type,to);disableControls();act(0,type,to)}
$('bFold').onclick=()=>heroDo('fold');$('bCall').onclick=()=>heroDo('call');$('bRaise').onclick=()=>heroDo('raise');

/* ---------- huấn luyện viên ----------
   Preflop: tra đúng bảng Preflop 100bb của trang. Sau flop còn hai người: giải ngay bằng solver của trang, đúng pot, stack và cỡ cược của ván này.
   Pot từ ba người, đối thủ đã all-in, hoặc tình huống bảng không có: tính EV theo mô hình, ghi rõ là ước lượng.
   Mọi phép thử ngẫu nhiên đều có hạt giống lấy từ chính tình huống, nên cùng một tình huống luôn ra cùng một lời khuyên. */
const LAB=window.GTOLAB,MAP={UTG:'LJ',HJ:'HJ',CO:'CO',BTN:'BTN',SB:'SB',BB:'BB'},SIZES=[.33,.75];
const labC=c=>(c.r-2)*4+3-c.s,cellOf=h=>LAB.comboCell(labC(h[0]),labC(h[1]));
const LA=COMBOS.map(C=>{const a=labC(C.a),b=labC(C.b);return[Math.min(a,b),Math.max(a,b)]}),LCELL=LA.map(x=>LAB.comboCell(x[0],x[1])),LIDX=new Map(LA.map((x,k)=>[x[0]*52+x[1],k]));
function std(f){const id=getFormat().id;setFormat('std');try{return f()}finally{setFormat(id)}} // bảng 100bb không straddle, trả lại loại bàn người dùng đang chọn
const roundTo=x=>Math.round(x/10)*10;
function seeded(t){let h=2166136261;for(let i=0;i<t.length;i++)h=Math.imul(h^t.charCodeAt(i),16777619);let a=h>>>0;return()=>{a=(a+0x6D2B79F5)|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}

/* tình huống preflop tương ứng trong bảng; null = bảng chưa có */
function pfSit(){
 if(n()==2)return null; // bàn hai người: bảng 8-max không có
 const F=G.pf,P=i=>MAP[G.ps[i].pos],h=G.ps[0],k=F.r.length;
 if(k==0)return F.l.length||h.pos=='BB'?null:{kind:'rfi'};
 if(F.l.length)return null;
 if(k==1)return F.c.length?{kind:'vsopen',vs:P(F.r[0]),caller:P(F.c[0])}:{kind:'vsopen',vs:P(F.r[0])};
 if(k==2){if(F.r[0]==0)return F.c.length?{kind:'vs3',vs:P(F.r[1]),caller:P(F.c[0])}:{kind:'vs3',vs:P(F.r[1])};return F.c.includes(0)?{kind:'vssq',vs:P(F.r[0]),sq:P(F.r[1])}:null}
 return k==3&&F.r[1]==0&&F.r[2]==F.r[0]?{kind:'vs4',vs:P(F.r[0])}:null;
}
function pfSize(){ // cỡ raise như bảng, co giãn theo cỡ người trước đã raise thật
 const h=G.ps[0],max=h.bet+h.chips,k=G.pf.r.length,ip=G.pf.r.length?postOrd(0)>postOrd(G.pf.r[k-1]):true;
 let to=k==0?(h.pos=='SB'&&n()>2?3:2.5)*BB+G.lim*BB:k==1?G.cb*(ip?3:4.4)+G.pf.c.length*G.cb:k==2?G.cb*2.3:Infinity;
 to=Math.max(roundTo(to),G.cb+G.mr);return to>=max*.5?max:to;
}
const postOrd=i=>(i-G.dealer-1+n())%n();
/* bảng cho từng loại hand: raise và call theo ô 13×13 */
function pfTable(){
 const s=pfSit(),h=G.ps[0],H=MAP[h.pos];
 if(s){const d=std(()=>{try{return LAB.preData(H,s)}catch(_){return null}});if(d&&d.r&&d.c)return{chart:true,sit:s,seat:H,r:d.r,c:d.c,title:d.title}}
 const c=pfCtx(0),r=new Float32Array(169),l=new Float32Array(169),done=new Uint8Array(169),open=c.nr==0&&n()>2&&h.pos!='BB'?std(()=>LAB.preData(H,{kind:'rfi'})).r:null;
 COMBOS.forEach((C,k)=>{const i=LCELL[k];if(done[i])return;done[i]=1;const d=pfDist(c,C.key,1,1);
  if(open&&c.lim>0){r[i]=d.raise>0?open[i]:0;l[i]=open[i]-r[i];if(h.pos=='SB'&&!r[i]&&d.call)l[i]=1;return} // có người limp: không rời range open của bảng
  r[i]=d.raise;l[i]=d.call});
 const t={bbopt:'Chưa ai raise, bạn ở BB',limp:G.lim+' người đã limp',vsopen:'Gặp open',vs3bet:'Gặp 3-bet',vs4bet:'Gặp 4-bet trở lên',open:h.pos+' mở đầu, bàn hai người'}[pfDist(c,'AA',1,1).sit];
 return{chart:false,r,c:l,title:t};
}

/* ảnh chụp tình huống ngay lúc bạn phải quyết định: tính sau cũng không bị ván đang chạy làm sai */
function snapDec(){
 const h=G.ps[0],op=G.ps.map((p,i)=>i).filter(i=>i&&!G.ps[i].folded),pot=potTotal(),toCall=Math.min(G.cb-h.bet,h.chips);
 const C={H:G.H,st:G.street,pos:h.pos,seat:MAP[h.pos],hole:h.hole.slice(),board:G.board.slice(),pot,toCall,cb:G.cb,mr:G.mr,bet:h.bet,max:h.bet+h.chips,po:toCall?toCall/(pot+toCall):0,
  opps:op.map(i=>{const p=G.ps[i];return{i,name:p.name,persona:p.persona,pos:p.pos,bet:p.bet,chips:p.chips,allIn:p.allIn,w:Float32Array.from(p.w)}}),ip:op.every(i=>postOrd(0)>postOrd(i))};
 C.seed=seedOf(C);C.tp=topicOf(op);
 if(C.st==0){C.tab=pfTable();C.to=pfSize();C.how=C.tab.chart?'chart':'rule';return C}
 const o=C.opps[0];
 if(op.length>1||op.length<1){C.how='est';return C}
 if(o.allIn||!(G.root&&G.root.st==C.st)){C.how='est';return C}
 // đúng hai người: dựng lại các bước của street này; tiền của người đã bỏ là tiền chết
 const seq=G.sq.filter(x=>x.i==0||x.i==o.i),dead=G.ps.reduce((a,p,i)=>a+(i==0||i==o.i?0:p.bet),0),hp=postOrd(0)<postOrd(o.i)?0:1;
 C.hp=hp;C.pot0=(G.root.pot+dead)/BB;C.stk=Math.min(h.bet+h.chips,o.bet+o.chips)/BB;C.at=replay(C,seq.map(x=>({p:x.i==0?hp:1-hp,kind:x.kind,to:x.to})));
 C.how=C.at&&C.stk>0.4?'solve':'est';return C;
}
// chủ đề của quyết định sau flop, để tab Tiến bộ tính điểm theo chủ đề
function topicOf(op){const F=G.pf.r,h=G.ps[0],t=[],bl=p=>p=='SB'||p=='BB';if(!G.street||!F.length||op.length!=1)return'';
 if(F.length==1){if(F[0]==0)t.push('open');else if(h.pos=='BB')t.push('bb')}else t.push(F.length==2?'3b':'4b');
 if(bl(h.pos)&&bl(G.ps[op[0]].pos))t.push('bvb');return t.join(',')}
const seedOf=C=>[C.st,C.hole.map(cid).sort().join('.'),C.board.map(cid).join('.'),C.pot,C.toCall,C.bet,C.max,C.opps.map(o=>o.persona+o.pos+o.bet+'/'+o.chips).join(',')].join('|');
/* các hành động thật trên street này → trạng thái cược lúc bạn phải quyết định; null nếu thứ tự không phải của ván hai người */
function replay(C,L){
 const T=LAB.tree,a=T.stNew(C.pot0,C.stk);
 for(const x of L){if(a.p!==x.p)return null;const face=a.inv[1-a.p]-a.inv[a.p]>1e-9,k=x.kind=='check'?'x':x.kind=='call'?'c':face?'r':'b';
  if((k=='x'||k=='b')==face||T.postApply(a,{k,to:Math.min(x.to/BB,C.stk)}))return null}
 return a.p===C.hp?a:null;
}

/* ---------- solver: một máy giải, các việc xếp hàng ---------- */
const ENG={w:null,busy:Promise.resolve(),n:0,idle:0};
function engJob(fresh,msg,onProg){
 const run=()=>new Promise((yes,no)=>{
  clearTimeout(ENG.idle);if(fresh&&ENG.w){ENG.w.terminate();ENG.w=null}
  const w=ENG.w||(ENG.w=new LAB.Engine()),id=++ENG.n;let t=setTimeout(()=>end(no,new Error('quá lâu')),90000);
  const end=(f,x)=>{clearTimeout(t);w.onmessage=w.onerror=null;if(f===no&&ENG.w===w){w.terminate();ENG.w=null}ENG.idle=setTimeout(()=>{if(ENG.w){ENG.w.terminate();ENG.w=null}},30000);f(x)};
  w.onerror=()=>end(no,new Error('solver'));
  w.onmessage=e=>{const m=e.data;
   if(m.type=='progress'){if(m.expl!=null&&onProg)onProg(Math.log(100/Math.max(.5,m.expl))/Math.log(100))}
   else if(m.type=='subprog2'){if(m.id===id&&onProg)onProg(Math.log(100/Math.max(.3,m.expl))/Math.log(100/.3))}
   else if(m.type=='done')end(yes,m);
   else if(m.type=='sub'){if(m.id===id&&!m.part)end(yes,m)}
   else if(m.type=='error')end(no,new Error(m.msg));
   else if(m.type=='suberr'&&m.id===id)end(no,new Error(m.msg))};
  w.postMessage(Object.assign({id},msg))});
 return ENG.busy=ENG.busy.then(run,run);
}
function rangeOf(w,board,hole){ // trọng số 1326 combo → danh sách cho solver
 let mx=0;const dead=new Set(board.map(labC)),o=[];for(let k=0;k<1326;k++)if(w[k]>mx)mx=w[k];if(!(mx>0))mx=1;
 const me=hole?LIDX.get(Math.min(labC(hole[0]),labC(hole[1]))*52+Math.max(labC(hole[0]),labC(hole[1]))):-1;
 for(let k=0;k<1326;k++){const[a,b]=LA[k];if(dead.has(a)||dead.has(b))continue;let v=w[k]/mx;if(k===me)v=Math.max(v,.02);if(v>=.004)o.push(a,b,+v.toFixed(4))}
 return o;
}
/* giải từ đúng chỗ bạn phải quyết định: range đối thủ là range đã cập nhật theo cách bot đó đánh, range của bạn là range đã đánh như từ đầu ván.
   extra: cỡ cược khác hẳn hai cỡ có sẵn mà bạn vừa chọn, thêm vào cây để chấm đúng cỡ đó */
async function solveAt(C,extra,onProg){
 const H=C.H,S=C.st-1,bets=[[.66],[.66],[.66]],raises=[[.5],[.5],[.5]],face=C.toCall>0;bets[S]=SIZES.slice();
 if(extra)(face?raises:bets)[S].push(extra);bets[S].sort((a,b)=>a-b);raises[S].sort((a,b)=>a-b);
 const rg=[null,null];rg[C.hp]=rangeOf(H.hr,C.board,C.hole);rg[1-C.hp]=rangeOf(C.opps[0].w,C.board,null);
 const cfg={board:C.board.map(labC),ranges:rg,pot:C.pot0,stack:C.stk,bets,raises,maxRaise:2,rake:0,rakeCap:0,donk:true,start:{p:C.hp,inv:C.at.inv.slice(),nR:C.at.nR}};
 if(S===0){const q=LAB.isPhone()||rg[0].length+rg[1].length>4500?[6,4]:[9,6];
  const m=await engJob(true,{type:'solve',cfg:Object.assign(cfg,{T:q[0],R:q[1],memLimit:LAB.memCap()}),maxIter:400,every:10,target:1},onProg);return LAB.tree.walkFlop(m.snap,[]).views[0]}
 const m=await engJob(false,{type:'sub',key:H.id+'|'+C.seed+'|'+(extra||''),cfg:Object.assign(cfg,{T:1,R:S===1?48:1,memLimit:1.5e9}),paths:[[]],target:S===1?.4:.15,maxIter:300,keep:1},onProg);
 m.views[0].hands=m.hands;return m.views[0];
}
const chip=(C,x)=>Math.min(C.max,roundTo(x*BB));
function viewItems(C,v){ // điểm trong lời giải → các lựa chọn cho đúng hand của bạn, tiền ghi bằng chip như trên bàn
 const X=v.hands[C.hp],nh=X.c1.length,h=LAB.tree.findHand(X,C.hole.map(labC)),A=v.actions,mt=LAB.actMeta(v);if(h<0||v.kind!=='node'||v.player!==C.hp)throw new Error('không thấy hand');
 const it=mt.order.map(a=>{const x=A[a],to=chip(C,x.amt||0),nm=x.k=='f'?'Fold':x.k=='x'?'Check':x.k=='c'?'Call '+C.toCall:x.allin?'All-in '+to:x.k=='b'?'Bet '+to+' · '+x.pct+'% pot':'Raise '+to;
  return{a,k:x.k,to,name:nm,color:mt.col[a],freq:v.strat[a*nh+h],ev:v.ev?v.ev[a*nh+h]:NaN}});
 const e=v.eq&&v.eq[C.hp]?v.eq[C.hp][h]:NaN;return{items:it,h,nh,eq:e,pot:v.pot,view:v};
}

/* ---------- ước lượng: pot nhiều người hoặc đối thủ đã all-in ---------- */
function estimate(C){
 const rn=seeded(C.seed),infos=C.opps.map(o=>({o,L:comboInfo(o.w,C.board,C.hole)})),k=infos.length,sims=Math.round(3000/Math.sqrt(k)),pot=C.pot,toCall=C.toCall;
 const eq=eqRange(C.hole,C.board,infos.map(x=>mkDist(x.L)),sims,rn),R=C.st==3||infos.every(x=>x.o.allIn)?1:C.ip?1:.88,far=Math.max(...C.opps.map(o=>o.bet+o.chips)),eff=Math.min(C.max,far),it=[];
 it.push(toCall?{k:'c',name:toCall>=C.max-C.bet?'All-in '+toCall:'Call '+toCall,ev:R*eq*(pot+toCall)-toCall}:{k:'x',name:'Check',ev:R*eq*pot});
 if(toCall)it.push({k:'f',name:'Fold',ev:0});
 if(C.max-C.bet>toCall&&!infos.every(x=>x.o.allIn)&&eff>C.cb){
  const S=C.cb?[Math.max(C.cb+C.mr,roundTo(C.cb*3))]:[.33,.75].map(f=>Math.max(BB,roundTo(pot*f))),seen={};
  for(let to of S){if(to>=.67*eff)to=eff;if(seen[to])continue;seen[to]=1;const pct=Math.round(to/pot*100); // all-in chỉ khi cỡ thường đã chạm 67% stack, như cây cược của solver
   it.push({k:C.cb?'r':'b',to:to>=eff?C.max:to,name:to>=eff?'All-in '+to:C.cb?'Raise '+to:'Bet '+to+' · '+pct+'% pot',...evBet(C,to,infos,R,sims>>1,rn)})}
 }
 const passive=it[0].ev>=0?it[0]:it.find(x=>x.k=='f')||it[0],mx=it.filter(x=>x.k!='r'||x.eqc>=.55).reduce((a,b)=>b.ev>a.ev?b:a),best=mx.ev-passive.ev<.04*pot?passive:mx; // chênh dưới 4% pot là trong sai số của mô hình: chọn nước ít tốn tiền. Raise chỉ khi vẫn trên cơ lúc bị call
 it.forEach(x=>{x.freq=x===best?1:0;x.color=LAB.COL[x.k=='f'?'f':x.k=='r'||x.k=='b'?'b2':'p'];x.ev/=BB});
 return{kind:'est',items:it,eq,pot:pot/BB,best,hasEv:true};
}
function evBet(C,to,infos,R,sims,rn){
 const add=to-C.bet,pot=C.pot;let PF=1,money=0;const cd=[];
 for(const{o,L}of infos){
  if(o.allIn){cd.push(mkDist(L));PF=0;continue}
  const f=Math.max(0,Math.min(to-o.bet,o.chips)),mdf=mdfOf(pot+add,to-o.bet,o.chips),d=mkDist(L,x=>postP(x.power,x.draw,'cont',PERS[o.persona],mdf)),fe=1-d.tot/L.tot;
  PF*=fe;money+=(1-fe)*f;cd.push(d)}
 if(PF>.995)return{ev:pot,eqc:0};
 const eqc=eqRange(C.hole,C.board,cd,sims,rn);return{ev:PF*pot+(1-PF)*(R*eqc*(pot+add+money/(1-PF))-add),eqc};
}

/* ---------- lời khuyên cho một quyết định ---------- */
function pfAdvice(C){
 const i=cellOf(C.hole),r=C.tab.r[i],c=C.tab.c[i],it=[];
 if(C.to>C.cb)it.push({k:'r',to:C.to,name:C.to>=C.max?'All-in '+C.max:'Raise '+C.to,color:LAB.COL.b2,freq:r});
 it.push(C.toCall?{k:'c',name:C.toCall>=C.max-C.bet?'All-in '+C.toCall:'Call '+C.toCall,color:LAB.COL.p,freq:c+(C.to>C.cb?0:r)}:{k:'x',name:'Check',color:LAB.COL.p,freq:Math.max(0,1-r)});
 if(C.toCall)it.push({k:'f',name:'Fold',color:LAB.COL.f,freq:Math.max(0,1-r-c)});
 return{kind:C.how,items:it,hasEv:false,best:it.reduce((a,b)=>b.freq>a.freq?b:a)};
}
async function advise(C){
 if(C.st==0)return pfAdvice(C);
 if(C.how=='solve'){try{const v=await solveAt(C,0,p=>{C.pct=Math.max(C.pct||0,Math.min(99,Math.round(p*100)));if(G&&G.C===C&&coachOn)$('coachBody').innerHTML=wait(C)}),x=viewItems(C,v);
   return Object.assign(x,{kind:'solve',hasEv:x.items.every(y=>y.ev===y.ev),best:x.items.reduce((a,b)=>b.freq>a.freq?b:a)})}
  catch(_){C.how='est'}}
 await new Promise(r=>setTimeout(r,20));return estimate(C);
}
/* mỗi ván một hàng việc: tính lời khuyên, chấm nước đã chọn, rồi mới thu hẹp range của bạn cho bước sau */
function think(){
 const C=G.C=snapDec(),H=C.H;
 if(C.st==0){C.res=pfAdvice(C);C.p=Promise.resolve(C.res);return}
 C.p=H.chain=H.chain.then(()=>advise(C)).then(r=>C.res=r);
}
/* thu hẹp range của bạn theo nước vừa đánh; nước mà cả range gần như không dùng thì giữ nguyên range cũ */
function narrow(H,f){const o=H.hr.map((w,j)=>w*f(j));let t=0;for(const x of o)t+=x;if(t>=6)H.hr=o}
async function judge(C,act){ // act: {k:'f'|'x'|'c'|'b'|'r',to}
 const r=await C.p,H=C.H,near=(L,to)=>L.reduce((a,b)=>Math.abs(Math.log(b.to/to))<Math.abs(Math.log(a.to/to))?b:a);
 if(C.st==0){
  const k=act.k=='b'?'r':act.k,me=r.items.find(x=>x.k==k)||(k=='r'&&r.items.find(x=>x.k=='c'));
  narrow(H,j=>{const i=LCELL[j],a=C.tab.r[i];return k=='r'?a:k=='c'?C.tab.c[i]:1-a});
  if(!me)return{r};const g=LAB.grade(me.freq,Math.max(...r.items.map(x=>x.freq)),null,1);return{r,me,g,best:r.best};
 }
 if(r.kind=='solve'){
  let v=r,me;
  if(act.k=='b'||act.k=='r'){const to=Math.min(act.to/BB,C.stk),q=C.at.inv[1-C.hp],L=v.items.filter(x=>x.k===act.k);
   if(to<C.stk&&!L.some(x=>x.to<C.max&&Math.abs(Math.log(act.to/x.to))<.3)||to>=C.stk&&!L.some(x=>x.to>=roundTo(C.stk*BB))){ // cỡ bạn chọn cách xa mọi cỡ có sẵn: giải lại có thêm đúng cỡ đó
    const f=act.k=='b'?to/C.pot0:(to-q)/(C.pot0+2*q);try{const z=viewItems(C,await solveAt(C,+f.toFixed(3)));v=z;me=z.items.filter(x=>x.k===act.k);me=me.length?near(me,act.to):null}catch(_){v=r;me=null}}}
  if(!me){const L=v.items.filter(x=>x.k===act.k);me=L.length>1?near(L,act.to):L[0]||(act.k=='r'?v.items.find(x=>x.k=='c'):null)} // đối thủ hết chip thì raise cũng chỉ là call
  if(!me)return{r};
  const ok=v.items.every(x=>x.ev===x.ev),mx=Math.max(...v.items.map(x=>x.ev));let g=LAB.grade(me.freq,Math.max(...v.items.map(x=>x.freq)),ok?mx-me.ev:null,v.pot);
  if(ok&&g.v>1&&(mx-me.ev)/v.pot<.005)g={v:1,pts:95,loss:0}; // kém dưới 0,5% pot là nằm trong sai số của lời giải
  const best=v.items.reduce((a,b)=>b.freq>a.freq?b:a);
  const X=v.view.hands[C.hp],so=me.a*v.nh,f=new Map();for(let h=0;h<v.nh;h++)f.set(LIDX.get(X.c1[h]*52+X.c2[h]),v.view.strat[so+h]);narrow(H,j=>f.has(j)?f.get(j):0);
  return{r,me,g,best};
 }
 const L=r.items.filter(x=>x.k===act.k||(act.k=='b'||act.k=='r')&&(x.k=='b'||x.k=='r')),me=L.length>1?near(L,act.to):L[0];
 return{r,me,est:true,loss:me?Math.max(0,r.best.ev-me.ev):0,best:r.best};
}

/* ---------- hiện lời khuyên ---------- */
const TIP={nit:'hiếm khi raise, khi raise thì range rất mạnh.',shark:'chơi cân bằng, khó khai thác.',fish:'cược cả bài yếu, có thể call rộng hơn với bài khá.',station:'hiếm khi bluff. Đừng bluff họ, hãy cược dày khi có bài.',maniac:'bluff rất nhiều, bài khá có thể call xuống để bắt bluff.'};
const wait=C=>`<p class="anssay" style="margin:0">${C.how=='solve'?'Đang giải đúng ván này'+(C.pct?' · '+C.pct+'%':'…'):'Đang tính…'}</p>`;
const pc1=x=>Math.round(x*100)+'%';
function adviceHTML(C,r){
 const src={chart:'Theo bảng Preflop 100bb của trang: <b>'+(C.tab?C.tab.title:'')+'</b>'+(C.seat!=C.pos?', ghế '+C.pos+' của bàn này tương ứng ghế '+C.seat+' ở bàn 8 người':'')+'.',rule:(C.tab?C.tab.title:'')+'. Bảng Preflop không có tình huống này nên đây là ước lượng.',
  solve:'Máy vừa giải đúng ván này: pot '+C.pot+', stack '+Math.round((C.stk||0)*BB)+' chip đầu street.',est:C.opps.length>1?'Pot còn '+(C.opps.length+1)+' người nên đây là ước lượng, không phải lời giải.':'Đối thủ đã all-in hoặc ván không theo thứ tự thường gặp: tính theo equity trước range ước tính.'}[r.kind];
 const range=C.opps.map(o=>{let t=0,m=0;for(let k=0;k<1326;k++){t+=o.w[k];if(o.w[k]>m)m=o.w[k]}return o.name+' ('+o.pos+') khoảng '+pc1(Math.min(1,t/m/1326))+' số bài'}).join(', ');
 const ex='<p class="note" style="margin-top:8px">'+src+(r.eq===r.eq&&r.eq!==undefined?' Equity <b class="num">'+pc1(r.eq)+'</b>'+(C.toCall?', call hoà vốn cần <b class="num">'+pc1(C.po)+'</b>':'')+'.':'')+' Range ước tính: '+range+'.</p>'+
  '<p class="note">'+C.opps.filter(o=>o.bet==C.cb&&C.cb>BB||C.opps.length==1).slice(0,1).map(o=>'<b>'+o.name+' ('+PERS[o.persona].n+')</b> '+TIP[o.persona]).join('')+'</p>';
 return'<div class="who"><b>'+C.hole.map(c=>cardH(c,true)).join('')+'</b><span>'+(C.st?handName(C):C.pos)+(r.kind=='est'||r.kind=='rule'?' · ước lượng':'')+'</span></div>'+LAB.bestHTML(r.items,r.hasEv,ex);
}
const handName=C=>HN[cat(evalHand(C.hole.concat(C.board)))];
function coach(){
 const C=G.C;if(!C)return;
 const show=r=>{if(G.C!==C||!heroTurn()||!coachOn)return;$('coachBody').innerHTML=adviceHTML(C,r);if((r.best.k=='r'||r.best.k=='b')&&r.best.to)setSlider(r.best.to);reveal()};
 if(C.res)return show(C.res);
 $('coachBody').innerHTML=wait(C);C.p.then(show);
}
// điện thoại: kéo trang vừa đủ để câu trả lời nằm trên thanh sáu mục
function reveal(){if(innerWidth>1100)return;setTimeout(()=>{const e=$('coachBody').querySelector('.ans');if(!e)return;const say=e.nextElementSibling,b=(say&&say.matches('.anssay')?say:e).getBoundingClientRect().bottom+14,t=document.querySelector('.top .tabs').getBoundingClientRect(),lim=t.top>innerHeight/2?t.top:innerHeight;if(b>lim)window.scrollBy({top:b-lim,behavior:LAB.motionOK()?'smooth':'auto'})},40)}
/* ---------- chấm và ghi lại ---------- */
function rec(type,to){
 const C=G.C||(think(),G.C),H=C.H,k=type=='fold'?'f':type=='call'?(C.toCall?'c':'x'):C.cb?'r':'b',d={C,k,to,st:C.st,lbl:k=='f'?'fold':k=='x'?'check':k=='c'?'call':(k=='b'?'bet ':'raise ')+to};
 G.dec.push(d);G.C=null;
 H.chain=H.chain.then(()=>judge(C,{k,to})).then(o=>{d.out=o;logDec(C,d,o)},()=>{d.out={}}).then(()=>{if(H.review)H.review()});
}
function logDec(C,d,o){ // chỉ ghi vào Tiến bộ những quyết định chấm được bằng bảng hoặc lời giải
 if(!o.g||(o.r.kind!='chart'&&o.r.kind!='solve'))return;const pre=C.st==0,kk=x=>pre?(x=='x'?'c':x):x,bad=o.g.v>=2;
 LAB.logAdd({m:pre?'pre':'post',st:C.st-1,pos:C.seat,sit:pre?C.tab.sit.kind:C.toCall?'face':'lead',v:o.g.v,p:o.g.pts,l:pre?0:o.g.loss||0,g:bad?LAB.tagOf(pre,kk(o.me.k),kk(o.best.k),o.me===o.best):null,f:'bot',tp:pre?std(()=>LAB.tpOfPre(C.seat,C.tab.sit)):C.tp});
 if(bad&&pre){const s=C.tab.sit,c=cellOf(C.hole);LAB.revAdd({m:'pre',f:'std',H:C.seat,s,cell:c,pick:d.lbl,sig:['pre','std',C.seat,s.kind,s.vs||'',s.caller||'',s.sq||'',c].join('|')})}
}
const VT=v=>v<=1?['Đúng','#1f7f4c']:v==2?['Gần đúng','#96670f']:['Sai','#b23a34'];
const lowN=t=>t.split(' · ')[0].replace(/^./,x=>x.toLowerCase()).replace('all-in','all-in');
function reviewHand(net){
 const H=G.H,D=G.dec,res=net>0?`Bạn lời ${net} chip`:net<0?`Bạn lỗ ${-net} chip`:'Bạn hoà vốn';
 const draw=()=>{if(G.H!==H)return;let ok=0,m=0,loss=0,wt=0;
  const rows=D.map(d=>{const o=d.out,row=(a,c,t)=>`<div class="bt-rv"><span class="sev" style="color:${c}">${a}</span><div><b>${STREETS[d.st]}: ${d.lbl}</b>${t?`<p class="note">${t}</p>`:''}</div></div>`;
   if(!o){wt++;return row('Đang chấm','var(--mute)','')}
   if(!o.me)return row('Không chấm','var(--mute)','Nước này nằm ngoài bảng và lời giải.');
   const same=o.me===o.best||o.me.name===o.best.name,nm='Nên '+lowN(o.best.name);
   if(o.est)return row('Ước lượng','var(--mute)',same||o.loss<.04*o.r.pot?'Hợp lý.':nm+', hơn khoảng '+LAB.fmt(o.loss,1)+'bb.');
   m++;const v=o.g.v;if(v<=1)ok++;loss+=o.g.loss||0;const[t,c]=VT(v);
   return row(t,c,v<=1?'':nm+(o.g.loss>.005?', mất '+LAB.fmt(o.g.loss,1)+'bb':'')+(o.r.kind=='rule'?' (ước lượng)':'')+'.')});
  $('reviewBody').innerHTML=`<h3>${res}</h3>`+(rows.length?`<p class="anssay" style="margin:6px 0 10px">${wt?'Đang chấm…':m?`Đúng <b>${ok}/${m}</b> quyết định${loss>.05?`, mất <b>${LAB.fmt(loss,1)}bb</b>`:''}.`:'Ván này chỉ có ước lượng, không tính điểm.'}</p>`+rows.join(''):'<p class="note bt-gap">Ván này bạn không phải ra quyết định nào.</p>')+(D.length&&n()>2&&window.HRTAB?'<button type="button" class="btn" id="bt-openHand">Xem lại từng bước</button>':'')};
 H.review=draw;draw();$('review').hidden=false;
 if(coachOn)$('coachBody').innerHTML='<p class="note">Ván đã xong. Bấm <b>Ván tiếp theo</b> để chơi tiếp.</p>';
}

/* mở ván vừa xong trong mục Xem lại ván: 1bb = 20 chip, ghế UTG của bàn 6 người ứng với LJ của bàn 8 người */
function openHand(){
 const L=G.log,A=L.acts,h=G.ps[0],S=i=>MAP[G.ps[i].pos],K={fold:'f',check:'x',call:'c',bet:'b',raise:'r'},out=new Set(A.filter(a=>a.kind=='fold'&&a.st==0).map(a=>a.i));
 const inn=G.ps.map((p,i)=>i).filter(i=>i&&!out.has(i)),last=[...A].reverse().find(a=>a.i&&!G.ps[a.i].folded&&a.kind!='check'),opp=inn.find(i=>!G.ps[i].folded&&last&&last.i==i)??inn.find(i=>!G.ps[i].folded)??inn[inn.length-1];
 const eff=Math.min(L.start[0],opp!=null?L.start[opp]:Math.max(...L.start.slice(1)));
 window.HRTAB.fromBot({hero:MAP[h.pos],cards:h.hole.map(labC),stack:eff/BB,opp:opp!=null?S(opp):null,seats:G.ps.map((p,i)=>S(i)),board:G.board.map(labC),
  pre:A.filter(a=>a.st==0).map(a=>({s:S(a.i),k:a.kind=='check'?'c':K[a.kind],to:a.to/BB})),
  post:[1,2,3].map(st=>A.filter(a=>a.st==st).map(a=>({s:S(a.i),k:K[a.kind],to:a.to/BB,ai:a.ai})))});
}
$('reviewBody').addEventListener('click',e=>{if(e.target.closest('#bt-openHand'))openHand()});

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
