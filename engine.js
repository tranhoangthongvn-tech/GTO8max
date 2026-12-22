function SolverCore(){
'use strict';
const ACT=0,FOLD=1,SHOW=2,CHANCE=3,OFFW=1e-4;
/* ---------- đánh giá bài 5-7 lá ---------- */
const _rc=new Int8Array(13),_sm=new Int32Array(4),_sc=new Int8Array(4);
function straightHi(m){for(let hi=12;hi>=4;hi--){if(((m>>(hi-4))&31)===31)return hi;}if((m&0x100F)===0x100F)return 3;return -1;}
function evalCards(cs,n){
  _rc.fill(0);_sm.fill(0);_sc.fill(0);let all=0;
  for(let i=0;i<n;i++){const c=cs[i],r=c>>2,s=c&3;_rc[r]++;_sm[s]|=1<<r;_sc[s]++;all|=1<<r;}
  for(let s=0;s<4;s++)if(_sc[s]>=5){const m=_sm[s];const sh=straightHi(m);if(sh>=0)return(8<<20)|(sh<<16);
    let v=0,k=0;for(let r=12;r>=0&&k<5;r--)if(m&(1<<r)){v=(v<<4)|r;k++;}return(5<<20)|v;}
  let quad=-1,t1=-1,t2=-1,p1=-1,p2=-1;
  for(let r=12;r>=0;r--){const c=_rc[r];if(c===4)quad=r;else if(c===3){if(t1<0)t1=r;else if(t2<0)t2=r;}else if(c===2){if(p1<0)p1=r;else if(p2<0)p2=r;}}
  if(quad>=0){let k=0;for(let r=12;r>=0;r--)if(r!==quad&&_rc[r]>0){k=r;break;}return(7<<20)|(quad<<4)|k;}
  if(t1>=0&&(t2>=0||p1>=0)){const pr=t2>p1?t2:p1;return(6<<20)|(t1<<4)|pr;}
  const sh=straightHi(all);if(sh>=0)return(4<<20)|(sh<<16);
  if(t1>=0){let v=t1,k=0;for(let r=12;r>=0&&k<2;r--)if(r!==t1&&_rc[r]>0){v=(v<<4)|r;k++;}return(3<<20)|v;}
  if(p1>=0&&p2>=0){let k=0;for(let r=12;r>=0;r--)if(r!==p1&&r!==p2&&_rc[r]>0){k=r;break;}return(2<<20)|(p1<<8)|(p2<<4)|k;}
  if(p1>=0){let v=p1,k=0;for(let r=12;r>=0&&k<3;r--)if(r!==p1&&_rc[r]>0){v=(v<<4)|r;k++;}return(1<<20)|v;}
  let v=0,k=0;for(let r=12;r>=0&&k<5;r--)if(_rc[r]>0){v=(v<<4)|r;k++;}return v;
}
/* ---------- trạng thái ---------- */
let cfg,root,half,nH=[0,0],C1=[null,null],C2=[null,null],W=[null,null],same=[null,null],withCard=[null,null];
let T=0,R=0,turnCards=null,riverCards=null,boardOf=null,ordH=[null,null],ordS=[null,null],wTurn=0,wRiver=0;
let iter=0,posD=0,negD=0,stratD=0,memBytes=0,actNodes=[],maxA=2;
const pool=[[],[]],spool=[[],[]];const cs=new Float64Array(52);let tsum=[null,null],wkB=[null,null],stB=[null,null];
function getB(p){return pool[p].pop()||new Float32Array(nH[p]);}
function putB(p,b){pool[p].push(b);}
function getS(p){return spool[p].pop()||new Float32Array(maxA*nH[p]);}
function putS(p,b){spool[p].push(b);}

function pick(avail,K,frac){if(K>=avail.length)return avail.slice();const n=avail.length,o=[];for(let i=0;i<K;i++)o.push(avail[Math.min(n-1,Math.floor((i+frac)*n/K))]);return o;}

function buildTree(){
  const acts=[];
  // rake: lấy % trên phần pot đã được hai bên bỏ ngang nhau, có mức trần (bb)
  const rk=a=>{if(!(cfg.rake>0))return 0;let r=cfg.rake*2*a;if(cfg.rakeCap>0&&r>cfg.rakeCap)r=cfg.rakeCap;return r;};
  function next(street,cum,stk,allin){
    if(street===2)return{type:SHOW,amt:half+cum,rk:rk(half+cum)};
    const ch={type:CHANCE,street:street+1,allin:!!allin,pot:2*(half+cum),stk:stk};
    ch.child=(allin||stk<=1e-9)?next(street+1,cum,stk,true):action(street+1,0,cum,stk,[0,0],0);
    return ch;
  }
  function action(street,p,cum,stk,inv,nRaise){
    const q=1-p,node={type:ACT,street,player:p,actions:[],children:[],pot:2*(half+cum)+inv[0]+inv[1],stk:stk-inv[p]};
    acts.push(node);
    const toCall=inv[q]-inv[p],pot0=2*(half+cum);
    if(toCall<=1e-9){
      node.actions.push({k:'x'});
      node.children.push(p===0?action(street,1,cum,stk,inv,0):next(street,cum,stk,false));
      let sizes=cfg.bets[street];if(p===0&&street===0&&cfg.donk===false)sizes=[];
      const seen={};
      for(const f of sizes){let amt=f*pot0;if(amt>=cfg.allinThr*stk)amt=stk;const key=Math.round(amt*1000);if(seen[key])continue;seen[key]=1;
        const inv2=inv.slice();inv2[p]=amt;node.actions.push({k:'b',amt,allin:amt>=stk-1e-9,pct:Math.round(amt/pot0*100)});
        node.children.push(action(street,q,cum,stk,inv2,0));}
    }else{
      node.actions.push({k:'f'});node.children.push({type:FOLD,folder:p,amt:half+cum+inv[p],rk:rk(half+cum+inv[p])});
      const invc=inv[q];
      node.actions.push({k:'c',amt:toCall});
      node.children.push(invc>=stk-1e-9?next(street,cum+invc,0,true):next(street,cum+invc,stk-invc,false));
      if(invc<stk-1e-9){
        const potAfter=pot0+2*invc,seen={};
        const add=(to)=>{if(to>stk)to=stk;if(to<=invc+1e-9)return;const key=Math.round(to*1000);if(seen[key])return;seen[key]=1;
          const inv2=inv.slice();inv2[p]=to;node.actions.push({k:'r',amt:to,allin:to>=stk-1e-9,pct:Math.round((to-invc)/potAfter*100)});
          node.children.push(action(street,q,cum,stk,inv2,nRaise+1));};
        if(nRaise<cfg.maxRaise){for(const f of cfg.raises[street]){let to=invc+f*potAfter;if(to>=cfg.allinThr*stk)to=stk;add(to);}}
        else if(stk-invc<=cfg.allinCap*potAfter)add(stk);
      }
    }
    node.nA=node.actions.length;
    return node;
  }
  root=action(cfg.board.length-3,0,0,cfg.stack,[0,0],0); // 3 lá: gốc là flop, 4 lá: turn, 5 lá: river
  actNodes=acts;
}

function setup(c){
  cfg=Object.assign({allinThr:0.67,allinCap:1.5,maxRaise:1,donk:true,alpha:1.5,beta:0.5,gamma:3,rake:0,rakeCap:0},c);
  half=cfg.pot/2;iter=0;pool[0].length=pool[1].length=spool[0].length=spool[1].length=0;
  const board=cfg.board,dead=new Uint8Array(52);for(const b of board)dead[b]=1;
  for(let p=0;p<2;p++){
    const src=cfg.ranges[p],a=[],b=[],w=[];
    for(let i=0;i<src.length;i+=3){const x=src[i],y=src[i+1],ww=src[i+2];if(ww>0&&!dead[x]&&!dead[y]){a.push(Math.min(x,y));b.push(Math.max(x,y));w.push(ww);}}
    nH[p]=a.length;C1[p]=Uint8Array.from(a);C2[p]=Uint8Array.from(b);W[p]=Float32Array.from(w);
    withCard[p]=[];for(let k=0;k<52;k++)withCard[p].push([]);
    for(let h=0;h<a.length;h++){withCard[p][a[h]].push(h);withCard[p][b[h]].push(h);}
    tsum[p]=new Float32Array(nH[p]);wkB[p]=new Float32Array(nH[p]);stB[p]=new Float32Array(nH[p]);
  }
  if(!nH[0]||!nH[1])throw new Error('Range rỗng sau khi loại các lá trên flop');
  for(let p=0;p<2;p++){const q=1-p,m=new Int32Array(nH[p]).fill(-1),idx={};
    for(let j=0;j<nH[q];j++)idx[C1[q][j]*52+C2[q][j]]=j;
    for(let h=0;h<nH[p];h++){const k=idx[C1[p][h]*52+C2[p][h]];if(k!==undefined)m[h]=k;}same[p]=m;}
  // lấy mẫu turn / river
  const avail=[];for(let k=0;k<52;k++)if(!dead[k])avail.push(k);
  T=Math.min(cfg.T||49,49);R=Math.min(cfg.R||48,48);
  if(board.length>=4){T=1;turnCards=[board[3]];if(board.length===5)R=1;} // giải riêng một lá turn (còn chia river), hoặc riêng river khi đủ 5 lá
  else turnCards=pick(avail,T,0.5);
  riverCards=[];
  for(let t=0;t<T;t++){if(board.length===5){riverCards.push([board[4]]);continue;}const av=avail.filter(x=>x!==turnCards[t]);riverCards.push(pick(av,R,((t+1)*0.6180339)%1));}
  wTurn=(49/T)/45;wRiver=(48/R)/44;
  // thứ tự showdown theo từng board
  boardOf=new Int32Array(T*R);const bmap={};let nb=0;ordH=[[],[]];ordS=[[],[]];
  const seven=new Uint8Array(7);seven[0]=board[0];seven[1]=board[1];seven[2]=board[2];
  for(let t=0;t<T;t++)for(let r=0;r<R;r++){
    const x=turnCards[t],y=riverCards[t][r],key=Math.min(x,y)*52+Math.max(x,y);
    if(bmap[key]===undefined){bmap[key]=nb++;seven[3]=x;seven[4]=y;
      for(let p=0;p<2;p++){const n=nH[p],hs=[],st=new Int32Array(n);
        for(let h=0;h<n;h++){const a=C1[p][h],b=C2[p][h];if(a===x||a===y||b===x||b===y)continue;seven[5]=a;seven[6]=b;st[h]=evalCards(seven,7);hs.push(h);}
        hs.sort((u,v)=>st[u]-st[v]);const oh=Uint16Array.from(hs),os=new Int32Array(hs.length);for(let i=0;i<hs.length;i++)os[i]=st[hs[i]];
        ordH[p].push(oh);ordS[p].push(os);}
    }
    boardOf[t*R+r]=bmap[key];
  }
  buildTree();
  maxA=2;memBytes=0;
  for(const nd of actNodes){const inst=nd.street===0?1:nd.street===1?T:T*R;const len=inst*nd.nA*nH[nd.player];memBytes+=len*8;if(nd.nA>maxA)maxA=nd.nA;}
  if(cfg.memLimit&&memBytes>cfg.memLimit)throw new Error('Cây quá lớn: cần ~'+Math.round(memBytes/1048576)+' MB. Giảm mức runout hoặc bớt size cược.');
  for(const nd of actNodes){const inst=nd.street===0?1:nd.street===1?T:T*R;const len=inst*nd.nA*nH[nd.player];nd.reg=new Float32Array(len);nd.sum=new Float32Array(len);}
  return{mem:memBytes,nodes:actNodes.length,nH:[nH[0],nH[1]],T,R,boards:nb,hands:[Array.from(C1[0]),Array.from(C2[0]),Array.from(C1[1]),Array.from(C2[1])]};
}

function curStrat(node,inst,pl,sb){
  const n=nH[pl],nA=node.nA,reg=node.reg,base=inst*nA*n,ts=tsum[pl];ts.fill(0);
  for(let a=0;a<nA;a++){const o=base+a*n,so=a*n;for(let h=0;h<n;h++){const r=reg[o+h];if(r>0){sb[so+h]=r;ts[h]+=r;}else sb[so+h]=0;}}
  const u=1/nA;
  for(let a=0;a<nA;a++){const so=a*n;for(let h=0;h<n;h++){const s=ts[h];sb[so+h]=s>0?sb[so+h]/s:u;}}
}
function avgStrat(node,inst,pl,sb){
  const n=nH[pl],nA=node.nA,sm=node.sum,base=inst*nA*n,ts=tsum[pl];ts.fill(0);
  for(let a=0;a<nA;a++){const o=base+a*n,so=a*n;for(let h=0;h<n;h++){const r=sm[o+h];sb[so+h]=r;ts[h]+=r;}}
  const u=1/nA;
  for(let a=0;a<nA;a++){const so=a*n;for(let h=0;h<n;h++){const s=ts[h];sb[so+h]=s>0?sb[so+h]/s:u;}}
}
/* mode 0 = huấn luyện, 1 = best response của p, 2 = đánh giá chiến thuật trung bình */
function cfr(node,p,reach,inst,mode){
  const q=1-p,nh=nH[p],nq=nH[q],out=getB(p),t=node.type;
  if(t===FOLD){
    const amt=node.folder===p?-node.amt:node.amt-(node.rk||0),c1=C1[q],c2=C2[q];let S=0;cs.fill(0);
    for(let j=0;j<nq;j++){const r=reach[j];if(r!==0){S+=r;cs[c1[j]]+=r;cs[c2[j]]+=r;}}
    const h1=C1[p],h2=C2[p],sm=same[p];
    for(let h=0;h<nh;h++){const k=sm[h];out[h]=amt*(S-cs[h1[h]]-cs[h2[h]]+(k>=0?reach[k]:0));}
    return out;
  }
  if(t===SHOW){
    const b=boardOf[inst],oh=ordH[p][b],os=ordS[p][b],qh=ordH[q][b],qs=ordS[q][b],amt=node.amt;
    const c1=C1[q],c2=C2[q],h1=C1[p],h2=C2[p],np=oh.length,no=qh.length;
    const rk=node.rk||0;
    if(rk>0){ // có rake: thắng nhận (amt - rake), thua mất amt, hoà mỗi bên chịu nửa rake
      const wk=wkB[p],st=stB[p],sm=same[p];out.fill(0);let j=0,acc=0;cs.fill(0);
      for(let i=0;i<np;i++){const s=os[i];while(j<no&&qs[j]<s){const o=qh[j],r=reach[o];if(r!==0){acc+=r;cs[c1[o]]+=r;cs[c2[o]]+=r;}j++;}
        const h=oh[i];wk[h]=acc-cs[h1[h]]-cs[h2[h]];}
      j=no-1;acc=0;cs.fill(0);
      for(let i=np-1;i>=0;i--){const s=os[i];while(j>=0&&qs[j]>s){const o=qh[j],r=reach[o];if(r!==0){acc+=r;cs[c1[o]]+=r;cs[c2[o]]+=r;}j--;}
        const h=oh[i];st[h]=acc-cs[h1[h]]-cs[h2[h]];}
      let S=0;cs.fill(0);for(let k=0;k<no;k++){const o=qh[k],r=reach[o];if(r!==0){S+=r;cs[c1[o]]+=r;cs[c2[o]]+=r;}}
      for(let i=0;i<np;i++){const h=oh[i],k=sm[h],tot=S-cs[h1[h]]-cs[h2[h]]+(k>=0?reach[k]:0);let tie=tot-wk[h]-st[h];if(tie<0)tie=0;
        out[h]=(amt-rk)*wk[h]-amt*st[h]-0.5*rk*tie;}
      return out;
    }
    out.fill(0);let j=0,acc=0;cs.fill(0);
    for(let i=0;i<np;i++){const s=os[i];while(j<no&&qs[j]<s){const o=qh[j],r=reach[o];if(r!==0){acc+=r;cs[c1[o]]+=r;cs[c2[o]]+=r;}j++;}
      const h=oh[i];out[h]=amt*(acc-cs[h1[h]]-cs[h2[h]]);}
    j=no-1;acc=0;cs.fill(0);
    for(let i=np-1;i>=0;i--){const s=os[i];while(j>=0&&qs[j]>s){const o=qh[j],r=reach[o];if(r!==0){acc+=r;cs[c1[o]]+=r;cs[c2[o]]+=r;}j--;}
      const h=oh[i];out[h]-=amt*(acc-cs[h1[h]]-cs[h2[h]]);}
    return out;
  }
  if(t===CHANCE){
    out.fill(0);const isTurn=node.street===1,cards=isTurn?turnCards:riverCards[inst],K=cards.length,w=isTurn?wTurn:wRiver,child=node.child;
    const r2=getB(q);
    for(let k=0;k<K;k++){const c=cards[k];r2.set(reach);const wq=withCard[q][c];for(let i=0;i<wq.length;i++)r2[wq[i]]=0;
      const cu=cfr(child,p,r2,isTurn?k:inst*R+k,mode);const wp=withCard[p][c];for(let i=0;i<wp.length;i++)cu[wp[i]]=0;
      for(let h=0;h<nh;h++)out[h]+=w*cu[h];putB(p,cu);}
    putB(q,r2);return out;
  }
  const nA=node.nA,ch=node.children;
  if(node.player===p){
    const base=inst*nA*nh;
    if(mode===1){
      for(let a=0;a<nA;a++){const cu=cfr(ch[a],p,reach,inst,mode);if(a===0)out.set(cu);else for(let h=0;h<nh;h++)if(cu[h]>out[h])out[h]=cu[h];putB(p,cu);}
      return out;
    }
    const sb=getS(p);if(mode===0)curStrat(node,inst,p,sb);else avgStrat(node,inst,p,sb);
    out.fill(0);const cus=new Array(nA);
    for(let a=0;a<nA;a++){const cu=cfr(ch[a],p,reach,inst,mode);cus[a]=cu;const so=a*nh;for(let h=0;h<nh;h++)out[h]+=sb[so+h]*cu[h];}
    if(mode===0){const reg=node.reg,pd=posD,nd=negD;
      for(let a=0;a<nA;a++){const cu=cus[a],o=base+a*nh;for(let h=0;h<nh;h++){let r=reg[o+h];r*=r>0?pd:nd;reg[o+h]=r+cu[h]-out[h];}}}
    for(let a=0;a<nA;a++)putB(p,cus[a]);
    putS(p,sb);return out;
  }
  const base=inst*nA*nq,sb=getS(q);if(mode===0)curStrat(node,inst,q,sb);else avgStrat(node,inst,q,sb);
  out.fill(0);const r2=getB(q),sm=node.sum,sd=stratD;
  for(let a=0;a<nA;a++){const so=a*nq,o=base+so;let tot=0;
    if(mode===0){for(let j=0;j<nq;j++){const s0=sb[so+j],v=reach[j]*s0;r2[j]=v;tot+=v;sm[o+j]=sm[o+j]*sd+v+OFFW*s0;}} // OFFW: hand không tới được điểm này vẫn học được cách chơi đúng ở đây
    else{for(let j=0;j<nq;j++){const v=reach[j]*sb[so+j];r2[j]=v;tot+=v;}}
    if(tot>0){const cu=cfr(ch[a],p,r2,inst,mode);for(let h=0;h<nh;h++)out[h]+=cu[h];putB(p,cu);}}
  putB(q,r2);putS(q,sb);return out;
}
function iterate(){
  iter++;const k=iter-1,pa=Math.pow(k,cfg.alpha),pb=Math.pow(k,cfg.beta);
  posD=pa/(pa+1);negD=k>0?pb/(pb+1):0;stratD=Math.pow(k/iter,cfg.gamma);
  for(let p=0;p<2;p++){const u=cfr(root,p,W[1-p],0,0);putB(p,u);}
  return iter;
}
function compatW(p){ // tổng trọng số đối thủ tương thích với từng hand của p
  const f={type:FOLD,folder:1-p,amt:1};return cfr(f,p,W[1-p],0,2);
}
function exploit(){
  let tot=0;
  for(let p=0;p<2;p++){const u=cfr(root,p,W[1-p],0,1),z=compatW(p);let v=0,Z=0;for(let h=0;h<nH[p];h++){v+=W[p][h]*u[h];Z+=W[p][h]*z[h];}putB(p,u);putB(p,z);
    if(cfg.rake>0){const e=cfr(root,p,W[1-p],0,2);for(let h=0;h<nH[p];h++)v-=W[p][h]*e[h];putB(p,e);}
    tot+=v/Z;}
  return tot/2/cfg.pot*100; // % pot
}
const EQ_WL={type:CHANCE,street:1,child:{type:CHANCE,street:2,child:{type:SHOW,amt:1}}},EQ_T={type:CHANCE,street:2,child:{type:SHOW,amt:1}},EQ_R={type:SHOW,amt:1};
function kindOf(c){return c.type===ACT?'node':c.type===FOLD?'fold':c.type===SHOW?'show':(c.allin?'allin':'chance');}
/* xem một nút bất kỳ: path = dãy chỉ số hành động, xen kẽ chỉ số lá bài tại các nút chia bài.
   EV của một hành động = giá trị khi chọn nó rồi chơi tốt nhất về sau trước chiến thuật GTO của đối thủ, nên cả những nước GTO không dùng cũng có EV đúng.
   rv (chỉ dùng khi xem lại ván thật): ván thật có thể đi qua nước mà lời giải gần như không dùng, khi đó range được giữ lại bằng một mức sàn thay vì về 0 */
function view(path0,final,advance,rv){
  let node,inst,reach,crumbs,extra,full;
  const step=st=>{
    if(node.type===ACT){if(!(st>=0&&st<node.nA))throw new Error('badpath');
      const p=node.player,nh=nH[p],sb=getS(p);avgStrat(node,inst,p,sb);const r=reach[p],so=st*nh,cr={t:'a',player:p,action:node.actions[st],street:node.street};
      if(rv){let t=0,u=0;for(let h=0;h<nh;h++){t+=r[h];u+=r[h]*sb[so+h];}cr.f=t>0?u/t:0;const fl=cr.f<0.015?0.02:0;for(let h=0;h<nh;h++)r[h]*=Math.max(sb[so+h],fl);}
      else for(let h=0;h<nh;h++)r[h]*=sb[so+h];putS(p,sb);
      crumbs.push(cr);node=node.children[st];}
    else if(node.type===CHANCE&&!node.allin){const isTurn=node.street===1,cards=isTurn?turnCards:riverCards[inst];if(!(st>=0&&st<cards.length))throw new Error('badpath');
      const c=cards[st];for(let pl=0;pl<2;pl++){const w=withCard[pl][c];for(let i=0;i<w.length;i++)reach[pl][w[i]]=0;}
      inst=isTurn?st:inst*R+st;extra.push(c);crumbs.push({t:'c',street:node.street,card:c});node=node.child;}
    else throw new Error('badpath');
    full.push(st);
  };
  // mode 'main': đi theo hành động có tần suất cao nhất (không tính fold); 'passive': check, hoặc call nếu đang bị bet
  const walk=mode=>{
    node=root;inst=0;reach=[Float32Array.from(W[0]),Float32Array.from(W[1])];crumbs=[];extra=[];full=[];
    for(let s=0;s<path0.length;s++)step(path0[s]);
    while(mode&&node.type===ACT){let k=-1;
      if(mode==='main'){const p=node.player,nh=nH[p],sb=getS(p);avgStrat(node,inst,p,sb);let best=-1;
        for(let a=0;a<node.nA;a++){if(node.actions[a].k==='f')continue;let f=0;const so=a*nh,r=reach[p];for(let h=0;h<nh;h++)f+=r[h]*sb[so+h];if(f>best){best=f;k=a;}}putS(p,sb);}
      else{k=node.actions.findIndex(a=>a.k==='x');if(k<0)k=node.actions.findIndex(a=>a.k==='c');}
      if(k<0)break;step(k);}
  };
  walk(advance?'main':null);
  if(advance&&kindOf(node)!=='chance')walk('passive');
  const path=full;
  const out={path:path.slice(),crumbs,extra,reach,kind:kindOf(node),final:!!final};
  if(out.kind==='chance'){out.pot=node.pot;out.stk=node.stk;out.street=node.street;out.cards=(node.street===1?turnCards:riverCards[inst]).slice();out.total=node.street===1?49:48;return out;}
  if(out.kind!=='node')return out;
  const p=node.player,q=1-p,nh=nH[p],nA=node.nA,sb=getS(p);avgStrat(node,inst,p,sb);
  out.strat=new Float32Array(sb.subarray(0,nA*nh));putS(p,sb);
  out.player=p;out.street=node.street;out.pot=node.pot;out.stk=node.stk;out.actions=node.actions;out.children=node.children.map(kindOf);out.ev=null;out.eq=null;
  if(final||node.street>0){
    const norm=cfr({type:FOLD,folder:q,amt:1},p,reach[q],inst,2),ev=new Float32Array(nA*nh);const base=half+(cfg.stack-node.stk); // EV so với fold ngay tại đây (fold = 0)
    for(let a=0;a<nA;a++){const cu=cfr(node.children[a],p,reach[q],inst,1);for(let h=0;h<nh;h++)ev[a*nh+h]=norm[h]>1e-9?cu[h]/norm[h]+base:NaN;putB(p,cu);}
    putB(p,norm);out.ev=ev;
    const chain=node.street===0?EQ_WL:node.street===1?EQ_T:EQ_R;out.eq=[null,null];
    for(let pl=0;pl<2;pl++){const o=1-pl,wl=cfr(chain,pl,reach[o],inst,2),nm=cfr({type:FOLD,folder:o,amt:1},pl,reach[o],inst,2),e=new Float32Array(nH[pl]);
      for(let h=0;h<nH[pl];h++)e[h]=nm[h]>1e-9?0.5+0.5*wl[h]/nm[h]:NaN;out.eq[pl]=e;putB(pl,wl);putB(pl,nm);}
  }
  return out;
}
/* ảnh chụp toàn bộ phần flop (chiến thuật, EV, equity tại mọi nút): đủ để xem flop và làm đầu vào giải turn, không cần giữ cây lớn */
function snapshot(){
  const rec=(node,path)=>{const k=kindOf(node);
    if(k==='chance')return{k,pot:node.pot,stk:node.stk};
    if(k!=='node')return{k};
    const v=view(path,true),o={k,player:v.player,pot:v.pot,stk:v.stk,actions:v.actions.map(a=>Object.assign({},a)),strat:v.strat,ev:v.ev,eq:v.eq,ch:[]};
    for(let a=0;a<node.nA;a++)o.ch.push(rec(node.children[a],path.concat(a)));return o;};
  return{v:1,root:rec(root,[]),hands:[C1[0].slice(),C2[0].slice(),C1[1].slice(),C2[1].slice()],W:[W[0].slice(),W[1].slice()]};
}
function free(){for(const nd of actNodes){nd.reg=null;nd.sum=null;}actNodes=[];root=null;ordH=[[],[]];ordS=[[],[]];boardOf=null;pool[0].length=pool[1].length=spool[0].length=spool[1].length=0;}
function actLen(path){let node=root,n=0;while(n<path.length&&node.type===ACT){const st=path[n];if(!(st>=0&&st<node.nA))throw new Error('badpath');node=node.children[st];n++;}return n;}
function cards(){return{turn:turnCards.slice(),river0:riverCards[0].slice()};}
function handList(){return[C1[0],C2[0],C1[1],C2[1]];}
return{setup,iterate,exploit,view,actLen,cards,handList,evalCards,snapshot,free,_dbg:()=>({cfr,nH,C1,C2,W,ordH,ordS,boardOf,turnCards,riverCards,root,T,R})};
}
/* ---------- xem flop từ ảnh chụp (cùng giao diện view / actLen / handList với SolverCore) ---------- */
function SnapView(s){
  const nH=[s.hands[0].length,s.hands[2].length];
  function view(path0,final,advance){
    let node,reach,crumbs,full;
    const step=st=>{if(node.k!=='node'||!(st>=0&&st<node.actions.length))throw new Error('badpath');
      const p=node.player,nh=nH[p],r=reach[p],so=st*nh,sb=node.strat;for(let h=0;h<nh;h++)r[h]*=sb[so+h];
      crumbs.push({t:'a',player:p,action:node.actions[st],street:0});node=node.ch[st];full.push(st);};
    const walk=mode=>{node=s.root;reach=[Float32Array.from(s.W[0]),Float32Array.from(s.W[1])];crumbs=[];full=[];
      for(let i=0;i<path0.length;i++)step(path0[i]);
      while(mode&&node.k==='node'){let k=-1;const A=node.actions;
        if(mode==='main'){const p=node.player,nh=nH[p],r=reach[p];let best=-1;
          for(let a=0;a<A.length;a++){if(A[a].k==='f')continue;let f=0;const so=a*nh;for(let h=0;h<nh;h++)f+=r[h]*node.strat[so+h];if(f>best){best=f;k=a;}}}
        else{k=A.findIndex(a=>a.k==='x');if(k<0)k=A.findIndex(a=>a.k==='c');}
        if(k<0)break;step(k);}};
    walk(advance?'main':null);if(advance&&node.k!=='chance')walk('passive');
    const out={path:full.slice(),crumbs,extra:[],reach,kind:node.k,final:true};
    if(node.k==='chance'){out.pot=node.pot;out.stk=node.stk;out.street=1;out.cards=[];out.total=49;return out;}
    if(node.k!=='node')return out;
    out.strat=node.strat;out.player=node.player;out.street=0;out.pot=node.pot;out.stk=node.stk;out.actions=node.actions;out.children=node.ch.map(n=>n.k);out.ev=node.ev;out.eq=node.eq;return out;
  }
  function actLen(path){let node=s.root,n=0;while(n<path.length&&node.k==='node'){const st=path[n];if(!(st>=0&&st<node.actions.length))throw new Error('badpath');node=node.ch[st];n++;}return n;}
  return{view,actLen,handList:()=>s.hands};
}
/* ---------- nén / giải nén ảnh chụp để lưu: chiến thuật 1 byte, EV bước 0,02bb, equity 1 byte ---------- */
function packSnap(s){
  const q=n=>{if(n.k!=='node')return Object.assign({},n);
    const st=new Uint8Array(n.strat.length);for(let i=0;i<st.length;i++)st[i]=Math.round(n.strat[i]*255);
    const ev=new Int16Array(n.ev.length);for(let i=0;i<ev.length;i++){const x=n.ev[i];ev[i]=x===x?Math.max(-32767,Math.min(32767,Math.round(x*50))):-32768;}
    const eq=n.eq.map(e=>{const u=new Uint8Array(e.length);for(let i=0;i<u.length;i++){const x=e[i];u[i]=x===x?Math.round(Math.max(0,Math.min(1,x))*254):255;}return u;});
    return{k:'node',player:n.player,pot:n.pot,stk:n.stk,actions:n.actions,strat:st,ev,eq,ch:n.ch.map(q)};};
  return{v:1,q:1,root:q(s.root),hands:s.hands.map(h=>Uint8Array.from(h)),W:s.W.map(w=>{const u=new Uint16Array(w.length);for(let i=0;i<u.length;i++)u[i]=Math.round(Math.min(1,Math.max(0,w[i]))*65535);return u;})};
}
function unpackSnap(p){
  const q=n=>{if(n.k!=='node')return Object.assign({},n);
    const nA=n.actions.length,nh=n.strat.length/nA,st=new Float32Array(n.strat.length);
    for(let h=0;h<nh;h++){let t=0;for(let a=0;a<nA;a++)t+=n.strat[a*nh+h];for(let a=0;a<nA;a++)st[a*nh+h]=t>0?n.strat[a*nh+h]/t:1/nA;}
    const ev=new Float32Array(n.ev.length);for(let i=0;i<ev.length;i++)ev[i]=n.ev[i]===-32768?NaN:n.ev[i]/50;
    const eq=n.eq.map(e=>{const f=new Float32Array(e.length);for(let i=0;i<f.length;i++)f[i]=e[i]===255?NaN:e[i]/254;return f;});
    return{k:'node',player:n.player,pot:n.pot,stk:n.stk,actions:n.actions,strat:st,ev,eq,ch:n.ch.map(q)};};
  return{v:1,root:q(p.root),hands:p.hands.map(h=>Uint8Array.from(h)),W:p.W.map(w=>{const f=new Float32Array(w.length);for(let i=0;i<f.length;i++)f[i]=w[i]/65535;return f;})};
}
function b64enc(u8){let s='';for(let i=0;i<u8.length;i+=8192)s+=String.fromCharCode.apply(null,u8.subarray(i,i+8192));return btoa(s);}
function b64dec(str){const s=atob(str),u=new Uint8Array(s.length);for(let i=0;i<s.length;i++)u[i]=s.charCodeAt(i);return u;}
function snapToJSON(p){
  const T=a=>({t:a instanceof Uint8Array?'u8':a instanceof Int16Array?'i16':'u16',b:b64enc(new Uint8Array(a.buffer,a.byteOffset,a.byteLength))});
  const q=n=>n.k!=='node'?n:Object.assign({},n,{strat:T(n.strat),ev:T(n.ev),eq:n.eq.map(T),ch:n.ch.map(q)});
  return{v:1,q:1,root:q(p.root),hands:p.hands.map(T),W:p.W.map(T)};
}
function snapFromJSON(j){
  const F=o=>{const u=b64dec(o.b);return o.t==='u8'?u:o.t==='i16'?new Int16Array(u.buffer,0,u.length>>1):new Uint16Array(u.buffer,0,u.length>>1);};
  const q=n=>n.k!=='node'?n:Object.assign({},n,{strat:F(n.strat),ev:F(n.ev),eq:n.eq.map(F),ch:n.ch.map(q)});
  return{v:1,q:1,root:q(j.root),hands:j.hands.map(F),W:j.W.map(F)};
}
/* ---------- flop tương đương về chất: đổi chất để mọi flop cùng cấu trúc dùng chung một lời giải ---------- */
const SUIT_PERMS=(function(){const o=[],go=(a,r)=>{if(!r.length){o.push(a);return;}r.forEach((x,i)=>go(a.concat(x),r.slice(0,i).concat(r.slice(i+1))));};go([],[0,1,2,3]);return o;})();
function canonBoard(board){ // trả về flop chuẩn hoá và phép đổi chất perm[chất thật] = chất chuẩn
  let best=null,bp=null;
  for(const pm of SUIT_PERMS){const b=board.map(c=>(c>>2)*4+pm[c&3]).sort((x,y)=>y-x);
    if(!best||b[0]>best[0]||(b[0]===best[0]&&(b[1]>best[1]||(b[1]===best[1]&&b[2]>best[2])))){best=b;bp=pm;}}
  const inv=[0,0,0,0];bp.forEach((v,k)=>{inv[v]=k;});return{board:best,perm:bp,inv};
}
function mapSnapSuits(s,perm){
  const m=c=>(c>>2)*4+perm[c&3],H=s.hands,out=[];
  for(let p=0;p<2;p++){const a=H[p*2],b=H[p*2+1],x=new Uint8Array(a.length),y=new Uint8Array(a.length);
    for(let i=0;i<a.length;i++){const u=m(a[i]),v=m(b[i]);x[i]=Math.min(u,v);y[i]=Math.max(u,v);}out.push(x,y);}
  return Object.assign({},s,{hands:out});
}
function solKey(o){ // o: {board (đã chuẩn hoá), pot, stack, bets, raises, donk, maxRaise, rake, rakeCap, rOOP, rIP (169 trọng số)}
  let h1=2166136261,h2=5381;const mix=x=>{h1=Math.imul(h1^x,16777619)>>>0;h2=(Math.imul(h2,33)+x)>>>0;};
  for(const r of [o.rOOP,o.rIP])for(let i=0;i<169;i++)mix(Math.round(r[i]*1000));
  return['s1',o.board.join('.'),+(+o.pot).toFixed(3),+(+o.stack).toFixed(3),o.bets.map(b=>b.join('/')).join(';'),o.raises[0].join('/'),o.donk?1:0,o.maxRaise||1,o.rake||0,o.rakeCap||0,h1.toString(36)+h2.toString(36)].join('|');
}
if(typeof module!=='undefined'){module.exports=SolverCore;Object.assign(module.exports,{SolverCore,SnapView,packSnap,unpackSnap,snapToJSON,snapFromJSON,canonBoard,mapSnapSuits,solKey});}

function workerMain(self){
  const core=SolverCore();let stop=false,killed=false,ready=false,mainCfg=null,live=[],flop=core,isSnap=false;
  // lời giải turn: cache = đã xong, inflight = đang giải dở. wantKey = lá mà một yêu cầu xem đang chờ; preKey = lá đang được giải trước.
  const cache=new Map(),inflight=new Map();let wantKey=null,wantId=0,preKey=null;
  const sleep=()=>new Promise(r=>setTimeout(r,0));
  // giải riêng một lá turn với đủ 48 lá river, dùng range hai bên lấy từ lời giải flop
  async function solveSub(key,flopPath,card){
    const vf=flop.view(flopPath,true);if(vf.kind!=='chance')throw new Error('badpath');
    const hs=flop.handList(),ranges=[[],[]];
    for(let p=0;p<2;p++){const r=vf.reach[p],c1=hs[p*2],c2=hs[p*2+1];for(let h=0;h<r.length;h++)if(r[h]>5e-4&&c1[h]!==card&&c2[h]!==card)ranges[p].push(c1[h],c2[h],r[h]);}
    if(!ranges[0].length||!ranges[1].length)return{empty:true};
    const sc=SolverCore(),info=sc.setup(Object.assign({},mainCfg,{board:mainCfg.board.concat(card),ranges,pot:vf.pot,stack:vf.stk,T:1,R:48,memLimit:1.5e9}));
    const t0=Date.now();let expl=null,i=0;
    while(i<300){i=sc.iterate();if(i%10===0){expl=sc.exploit();if(key===wantKey)self.postMessage({type:'subprog',id:wantId,card,iter:i,expl});if(expl<=0.3)break;await sleep();if(killed||(key!==wantKey&&key!==preKey))return null;}}
    return{core:sc,hands:[{c1:info.hands[0],c2:info.hands[1]},{c1:info.hands[2],c2:info.hands[3]}],rivers:sc.cards().river0,expl,iter:i,ms:Date.now()-t0,pre:vf.crumbs};
  }
  function subFor(flopPath,card){
    const key=flopPath.join(',')+'|'+card;let s=cache.get(key);if(s){cache.delete(key);cache.set(key,s);return Promise.resolve(s);}
    let p=inflight.get(key);if(p)return p;
    p=solveSub(key,flopPath,card).then(r=>{inflight.delete(key);if(r&&!r.empty){cache.set(key,r);if(cache.size>8)cache.delete(cache.keys().next().value);}return r;},e=>{inflight.delete(key);throw e;});
    inflight.set(key,p);return p;
  }
  async function doView(m){
    const id=m.id,fl=flop.actLen(m.path);
    if(m.path.length<=fl||!m.final){const v=flop.view(m.path.slice(0,fl),m.final,m.advance&&m.final,m.rv);if(v.kind==='chance'){v.cards=live.slice();v.total=live.length;}return v;}
    const flopPath=m.path.slice(0,fl),card=m.path[fl];if(live.indexOf(card)<0)throw new Error('badpath');
    const key=flopPath.join(',')+'|'+card;wantKey=key;wantId=id;if(preKey!==key)preKey=null;
    const s=await subFor(flopPath,card);if(s===null)return null;
    if(s.empty){const v=flop.view(flopPath,true);v.cards=live.slice();v.total=live.length;v.emptyCard=card;return v;}
    const sp=m.path.slice(fl+1),k=s.core.actLen(sp),conv=sp.slice();
    if(sp.length>k){const ix=s.rivers.indexOf(sp[k]);if(ix<0)throw new Error('badpath');conv[k]=ix;}
    const v=s.core.view(conv,true,m.advance),kk=s.core.actLen(v.path);
    v.path=flopPath.concat([card],v.path.map((x,i)=>i===kk?s.rivers[x]:x));v.crumbs=s.pre.concat([{t:'c',street:1,card}],v.crumbs);v.extra=[card].concat(v.extra);
    v.hands=s.hands;v.sub={expl:s.expl,iter:s.iter,ms:s.ms,card};return v;
  }
  // giải trước một lá turn trong lúc người dùng còn đang nghĩ; nhường chỗ ngay khi có yêu cầu xem một lá khác
  function doPrefetch(m){
    if(!ready||!isSnap)return;
    try{const fl=flop.actLen(m.path);if(m.path.length!==fl+1)return;const card=m.path[fl];if(live.indexOf(card)<0)return;
      preKey=m.path.slice(0,fl).join(',')+'|'+card;subFor(m.path.slice(0,fl),card).catch(()=>{});}catch(_){}
  }
  // tab Xem lại ván: giải turn hoặc river từ gốc street với range, pot, stack cho sẵn, rồi trả về mọi điểm trên đường đánh thật
  const subs=new Map();let subTok=0;
  async function doSub(m){
    const tok=++subTok;let s=null,early=false;
    const send=part=>{const views=m.paths.map(p=>{const k=s.core.actLen(p),q=p.slice();if(s.rivers&&p.length>k){const ix=s.rivers.indexOf(p[k]);if(ix<0)throw new Error('badpath');q[k]=ix;}return s.core.view(q,true,false,true);});
      self.postMessage({type:'sub',id:m.id,part,hands:s.hands,expl:s.expl,iter:s.iter,ms:s.ms,views});};
    try{s=subs.get(m.key);
      if(s)subs.delete(m.key);
      else{const sc=SolverCore(),info=sc.setup(m.cfg);s={core:sc,hands:[{c1:info.hands[0],c2:info.hands[1]},{c1:info.hands[2],c2:info.hands[3]}],rivers:m.cfg.board.length===4?sc.cards().river0:null,expl:null,iter:0,ms:0,done:false};}
      subs.set(m.key,s);while(subs.size>(m.keep||2))subs.delete(subs.keys().next().value);
      let ty=Date.now();
      while(!s.done){const t0=Date.now();s.iter=s.core.iterate();const ck=s.iter%10===0;if(ck){s.expl=s.core.exploit();if(s.expl<=m.target||s.iter>=m.maxIter)s.done=true;}s.ms+=Date.now()-t0;
        if(ck)self.postMessage({type:'subprog2',id:m.id,iter:s.iter,expl:s.expl,ms:s.ms});
        if(ck&&!s.done&&!early&&s.expl<=1.2&&s.ms>1500){early=true;send(true);}
        if(Date.now()-ty>40){await sleep();if(killed||tok!==subTok)return;ty=Date.now();}}
      send(false);
    }catch(err){if(tok===subTok)self.postMessage({type:'suberr',id:m.id,msg:String(err&&err.message||err)});}
  }
  function setLive(cfg){mainCfg=cfg;live=[];for(let c=0;c<52;c++)if(cfg.board.indexOf(c)<0)live.push(c);}
  async function doSolve(m){
    stop=false;ready=false;cache.clear();setLive(m.cfg);
    try{const info=core.setup(m.cfg);ready=true;self.postMessage({type:'init',info});const t0=Date.now();let expl=null,i=0,fresh=false;
      while(i<m.maxIter){i=core.iterate();fresh=false;
        if(i%m.every===0||i===m.maxIter){expl=core.exploit();fresh=true;self.postMessage({type:'progress',iter:i,expl,ms:Date.now()-t0,update:true});if(expl<=m.target)break;}
        else self.postMessage({type:'progress',iter:i,ms:Date.now()-t0});
        await sleep();if(stop)break;}
      if(killed)return;
      if(!fresh)expl=core.exploit();
      // giải xong: chỉ giữ ảnh chụp phần flop, trả lại bộ nhớ của cây lớn
      const snap=core.snapshot();core.free();flop=SnapView(snap);isSnap=true;
      self.postMessage({type:'done',iter:i,expl,ms:Date.now()-t0,snap});
    }catch(err){self.postMessage({type:'error',msg:String(err&&err.message||err)});}
  }
  function doLoad(m){ // dùng lại lời giải flop đã lưu, không phải giải lại
    try{setLive(m.cfg);cache.clear();flop=SnapView(m.snap);isSnap=true;ready=true;
      self.postMessage({type:'init',info:m.info});self.postMessage({type:'done',iter:m.meta.iter,expl:m.meta.expl,ms:0,cached:m.meta});
    }catch(err){self.postMessage({type:'error',msg:String(err&&err.message||err)});}
  }
  self.onmessage=e=>{const m=e.data;
    if(m.type==='kill'){stop=true;killed=true;}
    else if(m.type==='stop')stop=true;
    else if(m.type==='solve')doSolve(m);
    else if(m.type==='load')doLoad(m);
    else if(m.type==='prefetch')doPrefetch(m);
    else if(m.type==='sub')doSub(m);
    else if(m.type==='view'&&ready)doView(m).then(v=>{if(v)self.postMessage({type:'view',id:m.id,view:v});},()=>self.postMessage({type:'viewerr',id:m.id}));
  };
}

workerMain(self);
