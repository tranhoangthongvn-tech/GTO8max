/* Nhân tính của solver GTO: CFR dạng vector, có giảm dần (DCFR), viết bằng SIMD.
   Trang web dùng bản biên dịch ra WebAssembly của file này, nhúng dạng base64 trong index.html và engine.js (hằng KERNEL).
   Cây cược, thứ tự showdown và mẫu runout do SolverCore (JavaScript) dựng; nhân này chỉ chạy các vòng lặp.
   Chỗ làm nhanh: trên mỗi board, điểm kết thúc của mọi nhánh được gom lại rồi tính K showdown trong một lượt quét.
   Biên dịch:
     clang --target=wasm32 -O3 -msimd128 -mbulk-memory -mnontrapping-fptoint -msign-ext -ffast-math -nostdlib \
       -Wl,--no-entry -Wl,--import-memory -Wl,-z,stack-size=65536 -Wl,--strip-all -DK=8 -DKW=4 -o kernel.wasm kernel.c */
#ifndef K
#define K 4
#endif
typedef unsigned short u16;
typedef float vf __attribute__((vector_size(4*K)));
typedef int vi __attribute__((vector_size(4*K)));
typedef float vfu __attribute__((vector_size(4*K),aligned(4),may_alias));
#define LD(p) (*(const vfu*)(p))
#define ST(p,v) (*(vfu*)(p)=(v))
#define INL static inline __attribute__((always_inline))
#ifdef __wasm__
#define EXP(n) __attribute__((export_name(n)))
#define TLS
#define memset(d,c,n) __builtin_memset(d,c,n)
#define memcpy(d,s,n) __builtin_memcpy(d,s,n)
#else
#include <string.h>
#define EXP(n)
#define TLS __thread
#endif
enum{ACT=0,FOLD=1,SHOW=2,CHANCE=3,MAXA=8};
typedef struct{int type,street,player,nA,folder,ch[MAXA];float amt,rk;float*reg,*sum;}Node;
/* mọi mảng theo hand được đệm cho tròn bội của K (nP); phần đệm luôn bằng 0 */
static Node*N;static int nN,nH[2],nP[2],T,R;
static const int*C1[2],*C2[2],*SM[2];static const float*W[2];
static const int*turnC,*rivC,*bOf,*WC[2],*WN[2];      /* WC[p][c*52+i]: các hand của p chứa lá c */
static const u16*OH[2],*OR[2];static const int*ON[2];  /* theo board: hand xếp từ yếu tới mạnh, và thứ hạng của nó */
static const float*WTc,*WRc,*AT[2],*AR[2];              /* trọng số từng lá mẫu, và hệ số theo hand bù cho phần mẫu bị chính hand đó chặn */
static float wT,wR,posD,negD,stratD,offW;
static int*PR,*PN;                                     /* chương trình cho từng gốc river: danh sách nút theo thứ tự đi trước */
static TLS float*sp;                                   /* ngăn xếp bộ nhớ tạm */
INL vf spl(float x){return x-(vf){0};}

/* phần cập nhật regret có thể dùng số làn khác (KW) với phần điểm kết thúc (K) */
#ifndef KW
#define KW K
#endif
typedef float wf __attribute__((vector_size(4*KW)));
typedef int wi __attribute__((vector_size(4*KW)));
typedef float wfu __attribute__((vector_size(4*KW),aligned(4),may_alias));
#define WLD(p) (*(const wfu*)(p))
#define WST(p,v) (*(wfu*)(p)=(v))
INL wf wspl(float x){return x-(wf){0};}
INL wf wsel(wi m,wf a,wf b){return(wf)(((wi)a&m)|((wi)b&~m));}
INL wf wpos(wf a){return(wf)((wi)a&(wi)(a>(wf){0}));}
#if KW==4
INL float whsum(wf v){return v[0]+v[1]+v[2]+v[3];}
#else
INL float whsum(wf v){float s=0;for(int i=0;i<KW;i++)s+=v[i];return s;}
#endif
/* điểm của p: chiến thuật theo regret, giá trị, cập nhật regret */
INL void pTrain(const int nA,int n,float*reg,float*const*cv,float*out){
  const wf z={0},u=wspl(1.f/nA),P=wspl(posD),Q=wspl(negD);
  for(int h=0;h<n;h+=KW){wf r[MAXA],c[MAXA],s=z,v=z,t=z;
    for(int a=0;a<nA;a++){r[a]=WLD(reg+a*n+h);c[a]=WLD(cv[a]+h);wf q=wpos(r[a]);s+=q;v+=q*c[a];t+=c[a];}
    v=wsel(s>z,v/s,t*u);WST(out+h,v);
    for(int a=0;a<nA;a++)WST(reg+a*n+h,r[a]*wsel(r[a]>z,P,Q)+c[a]-v);}
}
INL void pEval(const int nA,int n,const float*sum,float*const*cv,float*out){
  const wf z={0},u=wspl(1.f/nA);
  for(int h=0;h<n;h+=KW){wf s=z,v=z,t=z;for(int a=0;a<nA;a++){wf q=WLD(sum+a*n+h),c=WLD(cv[a]+h);s+=q;v+=q*c;t+=c;}WST(out+h,wsel(s>z,v/s,t*u));}
}
/* điểm của đối thủ: chia reach theo chiến thuật, cộng dồn chiến thuật trung bình khi huấn luyện */
INL void qTrain(const int nA,int n,const float*reg,float*sum,const float*reach,float*const*ro,float*tot){
  const wf z={0},u=wspl(1.f/nA),D=wspl(stratD),F=wspl(offW);wf tt[MAXA];for(int a=0;a<nA;a++)tt[a]=z;
  for(int h=0;h<n;h+=KW){wf r[MAXA],s=z,w=WLD(reach+h);for(int a=0;a<nA;a++){r[a]=wpos(WLD(reg+a*n+h));s+=r[a];}
    wi m=s>z;wf iv=wspl(1.f)/s;
    for(int a=0;a<nA;a++){wf g=wsel(m,r[a]*iv,u),v=w*g;WST(ro[a]+h,v);tt[a]+=v;float*q=sum+a*n+h;WST(q,WLD(q)*D+v+F*g);}}
  for(int a=0;a<nA;a++)tot[a]=whsum(tt[a]);
}
INL void qEval(const int nA,int n,const float*sum,const float*reach,float*const*ro,float*tot){
  const wf z={0},u=wspl(1.f/nA);wf tt[MAXA];for(int a=0;a<nA;a++)tt[a]=z;
  for(int h=0;h<n;h+=KW){wf r[MAXA],s=z,w=WLD(reach+h);for(int a=0;a<nA;a++){r[a]=WLD(sum+a*n+h);s+=r[a];}
    wi m=s>z;wf iv=wspl(1.f)/s;for(int a=0;a<nA;a++){wf v=w*wsel(m,r[a]*iv,u);WST(ro[a]+h,v);tt[a]+=v;}}
  for(int a=0;a<nA;a++)tot[a]=whsum(tt[a]);
}
#define SW(f,...) switch(nA){case 1:f(1,__VA_ARGS__);break;case 2:f(2,__VA_ARGS__);break;case 3:f(3,__VA_ARGS__);break;case 4:f(4,__VA_ARGS__);break;default:f(nA,__VA_ARGS__);}
static void pNode(const Node*nd,int p,int inst,int mode,float*const*cv,float*out){
  const int nA=nd->nA,n=nP[p];const long o=(long)inst*nA*n;
  if(mode==0){SW(pTrain,n,nd->reg+o,cv,out)}
  else if(mode==2){SW(pEval,n,nd->sum+o,cv,out)}
  else for(int h=0;h<n;h+=KW){wf m=WLD(cv[0]+h);for(int a=1;a<nA;a++){wf c=WLD(cv[a]+h);m=wsel(c>m,c,m);}WST(out+h,m);}
}
static void qNode(const Node*nd,int q,int inst,int mode,const float*reach,float*const*ro,float*tot){
  const int nA=nd->nA,n=nP[q];const long o=(long)inst*nA*n;
  if(mode==0){SW(qTrain,n,nd->reg+o,nd->sum+o,reach,ro,tot)}
  else{SW(qEval,n,nd->sum+o,reach,ro,tot)}
}

/* ---- điểm kết thúc, K điểm một lượt: chuyển vị K dòng range thành mảng vector theo hand, quét một lần, rồi chuyển vị kết quả trả lại ---- */
#define SH __builtin_shufflevector
#if K==4
INL void tr(vf*r){vf a=SH(r[0],r[1],0,4,1,5),b=SH(r[0],r[1],2,6,3,7),c=SH(r[2],r[3],0,4,1,5),d=SH(r[2],r[3],2,6,3,7);
  r[0]=SH(a,c,0,1,4,5);r[1]=SH(a,c,2,3,6,7);r[2]=SH(b,d,0,1,4,5);r[3]=SH(b,d,2,3,6,7);}
#elif K==8
#define LO(x,y) SH(x,y,0,8,1,9,4,12,5,13)
#define HI(x,y) SH(x,y,2,10,3,11,6,14,7,15)
#define L2(x,y) SH(x,y,0,1,8,9,4,5,12,13)
#define H2(x,y) SH(x,y,2,3,10,11,6,7,14,15)
#define L4(x,y) SH(x,y,0,1,2,3,8,9,10,11)
#define H4(x,y) SH(x,y,4,5,6,7,12,13,14,15)
INL void tr(vf*r){vf a=LO(r[0],r[1]),b=HI(r[0],r[1]),c=LO(r[2],r[3]),d=HI(r[2],r[3]),e=LO(r[4],r[5]),f=HI(r[4],r[5]),g=LO(r[6],r[7]),h=HI(r[6],r[7]);
  vf A=L2(a,c),B=H2(a,c),C=L2(b,d),D=H2(b,d),E=L2(e,g),F=H2(e,g),G=L2(f,h),H=H2(f,h);
  r[0]=L4(A,E);r[1]=L4(B,F);r[2]=L4(C,G);r[3]=L4(D,H);r[4]=H4(A,E);r[5]=H4(B,F);r[6]=H4(C,G);r[7]=H4(D,H);}
#endif
typedef struct{const float*r;float*v;float amt,rk;}Term;
#define ALN(p) ((vf*)(((unsigned long)(p)+4*K-1)&~(unsigned long)(4*K-1)))
INL void tin(const Term*t,int m,vf*z,int n){for(int i=0;i<n;i+=K){vf r[K];for(int l=0;l<K;l++){if(l<m)r[l]=LD(t[l].r+i);else r[l]=(vf){0};}tr(r);for(int l=0;l<K;l++)z[i+l]=r[l];}}
INL void tout(const Term*t,int m,const vf*z,int n){for(int i=0;i<n;i+=K){vf r[K];for(int l=0;l<K;l++)r[l]=z[i+l];tr(r);for(int l=0;l<m;l++)ST(t[l].v+i,r[l]);}}
static void folds(int p,const Term*t,int m){
  const int q=1-p,nq=nH[q],np=nH[p];const int*a=C1[q],*b=C2[q],*x=C1[p],*y=C2[p],*sm=SM[p];
  vf*Z=ALN(sp),*O=Z+nP[q]+1,A={0};for(int l=0;l<m;l++)A[l]=t[l].amt;Z[nP[q]]=(vf){0};tin(t,m,Z,nP[q]);
  vf C[52],S={0};for(int i=0;i<52;i++)C[i]=S;
  for(int j=0;j<nq;j++){const vf w=Z[j];S+=w;C[a[j]]+=w;C[b[j]]+=w;}
  for(int h=0;h<np;h++){const int k=sm[h];O[h]=(S-C[x[h]]-C[y[h]]+Z[k<0?nP[q]:k])*A;}
  for(int h=np;h<nP[p];h++)O[h]=(vf){0};
  tout(t,m,O,nP[p]);
}
static void shows(int p,int b,const Term*t,int m){
  const int q=1-p,no=ON[q][b],np=ON[p][b];const int*a=C1[q],*d=C2[q],*x=C1[p],*y=C2[p],*sm=SM[p];
  const u16*qh=OH[q]+(long)b*nH[q],*qr=OR[q]+(long)b*nH[q],*ph=OH[p]+(long)b*nH[p],*pr=OR[p]+(long)b*nH[p];
  vf*Z=ALN(sp),*O=Z+nP[q],A={0},B={0};int rake=0;
  for(int l=0;l<m;l++){A[l]=t[l].amt-0.5f*t[l].rk;B[l]=0.5f*t[l].rk;if(t[l].rk>0)rake=1;}
  tin(t,m,Z,nP[q]);for(int h=0;h<nP[p];h++)O[h]=(vf){0};
  /* X = thắng - thua. Bắt đầu từ -tổng; hand yếu hơn được cộng 2 lần, hand bằng nhau cộng 1 lần */
  vf C[52],S={0},D[52],E;for(int i=0;i<52;i++)C[i]=(vf){0};
  for(int j=0;j<no;j++){const int o=qh[j];const vf w=Z[o];S-=w;C[a[o]]-=w;C[d[o]]-=w;}
  if(rake){E=-S;for(int i=0;i<52;i++)D[i]=-C[i];}
  int i=0,j=0;
  while(i<np){const int s=pr[i];
    while(j<no&&qr[j]<s){const int o=qh[j++];vf w=Z[o];w+=w;S+=w;C[a[o]]+=w;C[d[o]]+=w;}
    int k=j;while(k<no&&qr[k]==s){const int o=qh[k++];const vf w=Z[o];S+=w;C[a[o]]+=w;C[d[o]]+=w;}
    do{const int h=ph[i++];vf w=(S-C[x[h]]-C[y[h]])*A;
      if(rake){vf g=E-D[x[h]]-D[y[h]];if(sm[h]>=0)g+=Z[sm[h]];w-=B*g;}
      O[h]=w;}while(i<np&&pr[i]==s);
    for(;j<k;j++){const int o=qh[j];const vf w=Z[o];S+=w;C[a[o]]+=w;C[d[o]]+=w;}}
  tout(t,m,O,nP[p]);
}

/* ---- chương trình: mỗi cây con của một street được trải thành danh sách nút theo thứ tự đi trước.
   down() đi xuống tính reach và gom điểm kết thúc, up() đi lên tính giá trị ---- */
#define PW (3+MAXA)   /* mỗi dòng: id nút, chỉ số cha, thứ tự hành động, chỉ số các con */
typedef struct{const int*g;int n;const float**rc;float**vb;float*RB;}Fr;
typedef struct{int p,b,ns,nf;Term sh[K],fo[K];}Bag;    /* các điểm kết thúc cùng một board, chờ đủ K điểm thì tính */
INL void flush(Bag*B){if(B->ns){shows(B->p,B->b,B->sh,B->ns);B->ns=0;}if(B->nf){folds(B->p,B->fo,B->nf);B->nf=0;}}
static void down(Fr*f,int root,int p,const float*reach,int inst,int mode,float*out,Bag*B){
  const int*g=f->g=PR+PN[2*root]*PW,n=f->n=PN[2*root+1],q=1-p,np=nP[p],nq=nP[q];
  const float**rc=f->rc=(const float**)ALN(sp);float**vb=f->vb=(float**)(rc+n);float*VB=(float*)ALN(vb+n),*RB=f->RB=VB+(long)n*np;sp=RB+(long)n*nq;
  for(int i=0;i<n;i++){const int*e=g+i*PW;const Node*nd=N+e[0];vb[i]=i?VB+(long)i*np:out;
    if(i==0)rc[0]=reach;
    else{const Node*pa=N+g[e[1]*PW];if(!rc[e[1]]){rc[i]=0;continue;}if(pa->player==p)rc[i]=rc[e[1]];else if(!rc[i])continue;}
    if(nd->type==SHOW){B->sh[B->ns++]=(Term){rc[i],vb[i],nd->amt,nd->rk};}
    else if(nd->type==FOLD){B->fo[B->nf++]=(Term){rc[i],vb[i],nd->folder==p?-nd->amt:nd->amt-nd->rk,0};}
    else if(nd->type==ACT&&nd->player==q){float*ro[MAXA],tot[MAXA];for(int a=0;a<nd->nA;a++)ro[a]=RB+(long)e[3+a]*nq;
      qNode(nd,q,inst,mode,rc[i],ro,tot);for(int a=0;a<nd->nA;a++)rc[e[3+a]]=tot[a]>0?ro[a]:0;}
    if(B->ns==K){shows(p,B->b,B->sh,K);B->ns=0;}if(B->nf==K){folds(p,B->fo,K);B->nf=0;}
  }
}
static void up(const Fr*f,int p,int inst,int mode){
  const int np=nP[p];const float**rc=f->rc;float**vb=f->vb;
  for(int i=f->n-1;i>=0;i--){const int*e=f->g+i*PW;const Node*nd=N+e[0];if(nd->type!=ACT||!rc[i])continue;
    if(nd->player==p){float*cv[MAXA];for(int a=0;a<nd->nA;a++)cv[a]=vb[e[3+a]];pNode(nd,p,inst,mode,cv,vb[i]);}
    else{float*o=vb[i];int first=1;for(int a=0;a<nd->nA;a++){if(!rc[e[3+a]])continue;const float*c=vb[e[3+a]];if(first){memcpy(o,c,4ul*np);first=0;}else for(int h=0;h<np;h+=K)ST(o+h,LD(o+h)+LD(c+h));}
      if(first)memset(o,0,4ul*np);}}
}
#define MR 64
/* m gốc river trên cùng một board: gom chung điểm kết thúc để mỗi lượt quét luôn đủ K làn */
static void rivers(int m,const int*root,const float*const*reach,float*const*out,int p,int inst,int mode){
  for(int i=0;i<m;){float*save=sp;Fr f[MR];Bag B;B.p=p;B.b=bOf[inst];B.ns=B.nf=0;int j=i,rows=0;
    for(;j<m&&(j==i||rows<96);j++){rows+=PN[2*root[j]+1];down(&f[j-i],root[j],p,reach[j],inst,mode,out[j],&B);}
    flush(&B);for(int l=i;l<j;l++)up(&f[l-i],p,inst,mode);sp=save;i=j;}
}
/* cây con của lá turn thứ k: đi xuống, chia từng lá river cho mọi nhánh cùng lúc, rồi đi lên */
static void turn(int root,int p,const float*reach,int k,int mode,float*out){
  float*save=sp;const int q=1-p,np=nP[p],nq=nP[q];Fr f;Bag B;B.p=p;B.b=0;B.ns=B.nf=0;down(&f,root,p,reach,k,mode,out,&B);flush(&B);
  int id[MR],m=0;const float*r0[MR],*rr[MR];float*v0[MR],*vv[MR];
#define RUN { \
    float*s2=sp;for(int i=0;i<m;i++){rr[i]=sp;sp+=nq;vv[i]=sp;sp+=np;memset(v0[i],0,4ul*np);} \
    const float*aq=AR[q]+(long)k*nq,*ap=AR[p]+(long)k*np;for(int i=0;i<m;i++){float*x=sp;sp+=nq;const float*y=r0[i];for(int h=0;h<nq;h+=K)ST(x+h,LD(y+h)*LD(aq+h));r0[i]=x;} \
    for(int r=0;r<R;r++){const vf w=spl(wR*WRc[k*R+r]);const int c=rivC[k*R+r],in=k*R+r,*wq=WC[q]+c*52,*wp=WC[p]+c*52,nw=WN[q][c],nv=WN[p][c]; \
      for(int i=0;i<m;i++){float*x=(float*)rr[i];memcpy(x,r0[i],4ul*nq);for(int j=0;j<nw;j++)x[wq[j]]=0;} \
      rivers(m,id,rr,vv,p,in,mode); \
      for(int i=0;i<m;i++){float*x=vv[i],*o=v0[i];for(int j=0;j<nv;j++)x[wp[j]]=0;for(int h=0;h<np;h+=K)ST(o+h,LD(o+h)+w*LD(x+h));}} \
    for(int i=0;i<m;i++){float*o=v0[i];for(int h=0;h<np;h+=K)ST(o+h,LD(o+h)*LD(ap+h));} \
    sp=s2;m=0;}
  for(int i=0;i<f.n;i++){const Node*nd=N+f.g[i*PW];if(nd->type!=CHANCE||!f.rc[i])continue;id[m]=nd->ch[0];r0[m]=f.rc[i];v0[m]=f.vb[i];if(++m==MR)RUN}
  if(m)RUN
  up(&f,p,k,mode);sp=save;
}

static void walk(int id,int p,const float*reach,int inst,int mode,float*out);
static void go(int id,int p,const float*reach,int inst,int mode,float*out){ /* gốc có chương trình thì chạy chương trình, không thì đệ quy */
  if(!PN[2*id+1])walk(id,p,reach,inst,mode,out);else if(PN[2*id+1]>0&&(N[id].type==SHOW||(N[id].type==ACT&&N[id].street==2)))rivers(1,&id,&reach,&out,p,inst,mode);else turn(id,p,reach,inst,mode,out);
}
static void card(const Node*nd,int p,const float*reach,int inst,int k,int mode,float*cu){ /* chia lá thứ k tại nút chia bài */
  const int q=1-p,tn=nd->street==1,c=tn?turnC[k]:rivC[inst*R+k],in=tn?k:inst*R+k;float*save=sp,*r2=sp;sp+=nP[q];
  memcpy(r2,reach,4ul*nP[q]);const int*w=WC[q]+c*52;for(int i=0;i<WN[q][c];i++)r2[w[i]]=0;
  go(nd->ch[0],p,r2,in,mode,cu);
  w=WC[p]+c*52;for(int i=0;i<WN[p][c];i++)cu[w[i]]=0;sp=save;
}
#ifdef NATIVE
static float*arena(int t);
#endif
static void walk(int id,int p,const float*reach,int inst,int mode,float*out){
  const Node*nd=N+id;const int q=1-p,np=nP[p],nq=nP[q];float*save=sp;
  if(nd->type==FOLD){Term t={reach,out,nd->folder==p?-nd->amt:nd->amt-nd->rk,0};folds(p,&t,1);return;}
  if(nd->type==SHOW){Term t={reach,out,nd->amt,nd->rk};shows(p,bOf[inst],&t,1);return;}
  if(nd->type==CHANCE){const int tn=nd->street==1,M=tn?T:R;const float*wc=tn?WTc:WRc+(long)inst*R,*aq=tn?AT[q]:AR[q]+(long)inst*nq,*ap=tn?AT[p]:AR[p]+(long)inst*np,w1=tn?wT:wR;
    {float*x=sp;sp+=nq;for(int h=0;h<nq;h+=K)ST(x+h,LD(reach+h)*LD(aq+h));reach=x;}
#ifdef NATIVE
    if(nd->street==1){float*all=sp;sp+=(long)M*np;
      #pragma omp parallel for schedule(dynamic,1)
      for(int k=0;k<M;k++){float*s0=sp;sp=arena(k);card(nd,p,reach,inst,k,mode,all+(long)k*np);sp=s0;}
      memset(out,0,4ul*np);for(int k=0;k<M;k++){const vf w=spl(w1*wc[k]);for(int h=0;h<np;h+=K)ST(out+h,LD(out+h)+w*LD(all+(long)k*np+h));}for(int h=0;h<np;h+=K)ST(out+h,LD(out+h)*LD(ap+h));sp=save;return;}
#endif
    float*cu=sp;sp+=np;memset(out,0,4ul*np);
    for(int k=0;k<M;k++){const vf w=spl(w1*wc[k]);card(nd,p,reach,inst,k,mode,cu);for(int h=0;h<np;h+=K)ST(out+h,LD(out+h)+w*LD(cu+h));}
    for(int h=0;h<np;h+=K)ST(out+h,LD(out+h)*LD(ap+h));
    sp=save;return;}
  const int nA=nd->nA;float*cv[MAXA];for(int a=0;a<nA;a++){cv[a]=sp;sp+=np;}
  if(nd->player==p){for(int a=0;a<nA;a++)walk(nd->ch[a],p,reach,inst,mode,cv[a]);pNode(nd,p,inst,mode,cv,out);}
  else{float*ro[MAXA],tot[MAXA];for(int a=0;a<nA;a++){ro[a]=sp;sp+=nq;}qNode(nd,q,inst,mode,reach,ro,tot);
    memset(out,0,4ul*np);for(int a=0;a<nA;a++)if(tot[a]>0){walk(nd->ch[a],p,ro[a],inst,mode,cv[a]);for(int h=0;h<np;h+=K)ST(out+h,LD(out+h)+LD(cv[a]+h));}}
  sp=save;
}
/* dựng chương trình cho mỗi nút đứng ngay sau một lần chia bài, và cho gốc nếu cây bắt đầu ở turn hoặc river */
static int prog(int id,int par,int act,int*n,int*w){int me=(*n)++;int*e=w+me*PW;e[0]=id;e[1]=par;e[2]=act;const Node*nd=N+id;for(int a=0;a<MAXA;a++)e[3+a]=-1;if(nd->type==ACT)for(int a=0;a<nd->nA;a++){int c=prog(nd->ch[a],me,a,n,w);w[me*PW+3+a]=c;}return me;}
static void programs(void){int at=0;for(int i=0;i<2*nN;i++)PN[i]=0;for(int i=0;i<nN;i++){const Node*nd=N+i;int c=nd->type==CHANCE?nd->ch[0]:i==0&&nd->type==ACT&&nd->street>0?0:-1;
    if(c>=0){int n=0;prog(c,-1,0,&n,PR+at*PW);PN[2*c]=at;PN[2*c+1]=n;at+=n;}}}
static void top(int p,const float*reach,int mode,float*out){go(0,p,reach,0,mode,out);}

#ifdef __wasm__
extern unsigned char __heap_base;
EXP("heap")int heap(void){return(int)&__heap_base;}
EXP("nodeSize")int nodeSize(void){return sizeof(Node);}
EXP("progWidth")int progWidth(void){return PW;}
/* a: bảng địa chỉ và số nguyên do JavaScript ghi sẵn (cùng thứ tự với phía JavaScript) */
EXP("init")void init(const int*a,float wt,float wr,float off){
  nN=a[0];T=a[1];R=a[2];N=(Node*)a[3];turnC=(int*)a[4];rivC=(int*)a[5];bOf=(int*)a[6];PR=(int*)a[7];PN=(int*)a[8];sp=(float*)a[9];
  for(int p=0;p<2;p++){const int*b=a+10+p*12;nH[p]=b[0];nP[p]=b[1];C1[p]=(int*)b[2];C2[p]=(int*)b[3];SM[p]=(int*)b[4];W[p]=(float*)b[5];WC[p]=(int*)b[6];WN[p]=(int*)b[7];OH[p]=(u16*)b[8];OR[p]=(u16*)b[9];ON[p]=(int*)b[10];AT[p]=(float*)a[36+p*2];AR[p]=(float*)a[37+p*2];}WTc=(float*)a[34];WRc=(float*)a[35];
  wT=wt;wR=wr;offW=off;programs();}
/* ba hệ số giảm dần của vòng hiện tại: regret dương, regret âm, chiến thuật trung bình */
EXP("discount")void discount(float a,float b,float c){posD=a;negD=b;stratD=c;}
EXP("iterate")void iterate(float*u){for(int p=0;p<2;p++)top(p,W[1-p],0,u);}
/* giá trị của một nút bất kỳ cho người chơi p; reach có độ dài đã đệm */
EXP("value")void value(int id,int p,const float*reach,int inst,int mode,float*out){go(id,p,reach,inst,mode,out);}
/* (thắng - thua) của m range đối thủ trên mọi board mẫu; reach và out xếp liền nhau, mỗi dòng nP phần tử */
EXP("equity")void equity(int p,int m,const float*reach,float*out){
  const int q=1-p,np=nP[p],nq=nP[q];float*save=sp,*tmp=sp;sp+=(long)K*np;float*rs=sp;sp+=(long)m*nq;memset(out,0,4ul*m*np);
  for(int i=0;i<T*R;i++){const int k=i/R;const vf w=spl(wT*wR*WTc[k]*WRc[i]);const float*a=AT[p],*b=AR[p]+(long)k*np;
    if(i%R==0)for(int j=0;j<m;j++)for(int h=0;h<nq;h+=K)ST(rs+(long)j*nq+h,LD(reach+(long)j*nq+h)*LD(AT[q]+h)*LD(AR[q]+(long)k*nq+h));
    for(int j=0;j<m;j+=K){Term t[K];const int c=m-j<K?m-j:K;for(int l=0;l<c;l++)t[l]=(Term){rs+(long)(j+l)*nq,tmp+(long)l*np,1,0};
    shows(p,bOf[i],t,c);for(int l=0;l<c;l++){float*o=out+(long)(j+l)*np;for(int h=0;h<np;h+=K)ST(o+h,LD(o+h)+w*LD(a+h)*LD(b+h)*LD(tmp+(long)l*np+h));}}}
  sp=save;}
#endif

#ifdef __wasm__
/* ---- equity chính xác của từng cặp hand trên flop, qua mọi cặp turn + river, để bù sai số của mẫu runout ----
   F[h][j]: thắng trừ thua trung bình trên đủ 990 runout; D = F trừ đi giá trị cùng loại tính trên mẫu.
   Mỗi vòng giải chỉ còn một phép nhân ma trận với range, rất rẻ so với phần turn và river */
static int hi5(int m){for(int h=12;h>=4;h--)if(((m>>(h-4))&31)==31)return h;return(m&0x100F)==0x100F?3:-1;}
static inline int top1(int m){return 31-__builtin_clz(m);}
static int tops(int m,int n){int v=0;for(;n>0&&m;n--){int r=top1(m);m^=1<<r;v=v<<4|r;}return v;}
/* sm: rank theo từng chất, c: số lá mỗi rank */
static int eval7(const int*sm,const unsigned char*c){
  int all=sm[0]|sm[1]|sm[2]|sm[3];
  for(int s=0;s<4;s++)if(__builtin_popcount(sm[s])>=5){int h=hi5(sm[s]);if(h>=0)return 8<<20|h<<16;for(int r=0;r<13;r++)if(c[r]==4)return 7<<20|r<<4|top1(all&~(1<<r));
    int t=0,p=0;for(int r=0;r<13;r++){if(c[r]==3)t|=1<<r;else if(c[r]==2)p|=1<<r;}if(t){int a=top1(t),b=(t&~(1<<a))|p;if(b)return 6<<20|a<<4|top1(b);}return 5<<20|tops(sm[s],5);}
  int q=0,t=0,p=0;for(int r=0;r<13;r++){if(c[r]==2)p|=1<<r;else if(c[r]==3)t|=1<<r;else if(c[r]==4)q|=1<<r;}
  if(q){int r=top1(q);return 7<<20|r<<4|top1(all&~q);}
  if(t){int a=top1(t),b=(t&~(1<<a))|p;if(b)return 6<<20|a<<4|top1(b);}
  int h=hi5(all);if(h>=0)return 4<<20|h<<16;
  if(t)return 3<<20|top1(t)<<8|tops(all&~t,2);
  if(p&(p-1)){int x=tops(p,2);int a=x>>4,b=x&15;return 2<<20|x<<4|top1(all&~(1<<a|1<<b));}
  if(p)return 1<<20|top1(p)<<12|tops(all&~p,3);
  return tops(all,5);
}
typedef short sv __attribute__((vector_size(16)));
typedef short svu __attribute__((vector_size(16),aligned(2),may_alias));
typedef float f4 __attribute__((vector_size(16)));
typedef float f4u __attribute__((vector_size(16),aligned(4),may_alias));
/* thứ hạng dày đặc 1..k của mọi hand hai bên trên một board, 0 nếu hand trùng lá trên board */
static void ranks(const int*bd,int n,const unsigned char*a,const unsigned char*b,short*o,int*key,int*ix,int*tmp){
  int sm[4]={0},m=0;unsigned char c[13]={0};for(int i=0;i<5;i++){sm[bd[i]&3]|=1<<(bd[i]>>2);c[bd[i]>>2]++;}
  for(int h=0;h<n;h++){int x=a[h],y=b[h];o[h]=0;if(x==bd[3]||x==bd[4]||y==bd[3]||y==bd[4]||x==255)continue;
    int s0=sm[x&3];sm[x&3]|=1<<(x>>2);int s1=sm[y&3];sm[y&3]|=1<<(y>>2);c[x>>2]++;c[y>>2]++;key[h]=eval7(sm,c);c[x>>2]--;c[y>>2]--;sm[y&3]=s1;sm[x&3]=s0;ix[m++]=h;}
  for(int sh=0;sh<24;sh+=8){int ct[257]={0};for(int i=0;i<m;i++)ct[((key[ix[i]]>>sh)&255)+1]++;for(int i=0;i<256;i++)ct[i+1]+=ct[i];for(int i=0;i<m;i++)tmp[ct[(key[ix[i]]>>sh)&255]++]=ix[i];int*t=ix;ix=tmp;tmp=t;}
  int r=0,last=-1;for(int i=0;i<m;i++){int h=ix[i];if(key[h]!=last){r++;last=key[h];}o[h]=(short)r;}
}
/* n0, n1: số hand mỗi bên (n1p: làm tròn bội 8); c1,c2: lá của n0 hand rồi n1p hand (đệm 255); smp: TT*RR lá mẫu, sw trọng số từng river, ta/ra hệ số bù (đã nhân trọng số turn) */
EXP("pairs")void pairs(int n0,int n1,int n1p,const unsigned char*c1,const unsigned char*c2,const int*flop,int TT,int RR,const int*tc,const int*rc,const float*tw,const float*rw,const float*ra0,const float*ra1,float*F,float*D,char*work){
  const int n=n0+n1p;short*rk=(short*)work;work+=(1176l+(long)TT*RR)*n*2;int*key=(int*)work,*ix=key+n,*tmp=ix+n;short*row=(short*)(tmp+n);row=(short*)(((unsigned long)row+15)&~15ul);float*acc=(float*)(row+n1p);
  int bd[5]={flop[0],flop[1],flop[2],0,0},nb=0;
  for(int x=0;x<52;x++)for(int y=x+1;y<52;y++){if(x==bd[0]||x==bd[1]||x==bd[2]||y==bd[0]||y==bd[1]||y==bd[2])continue;bd[3]=x;bd[4]=y;ranks(bd,n,c1,c2,rk+(long)nb*n,key,ix,tmp);nb++;}
  for(int t=0;t<TT;t++)for(int r=0;r<RR;r++){bd[3]=tc[t];bd[4]=rc[t*RR+r];ranks(bd,n,c1,c2,rk+(long)nb*n,key,ix,tmp);nb++;}
  for(int h=0;h<n0;h++){float*f=F+(long)h*n1p,*d=D+(long)h*n1p;for(int j=0;j<n1p;j+=8)*(sv*)(row+j)=(sv){0};
    for(int b=0;b<1176;b++){const short*q=rk+(long)b*n;const short r=q[h];if(!r)continue;q+=n0;const sv R=r-(sv){0};for(int j=0;j<n1p;j+=8){sv v=*(const svu*)(q+j);*(sv*)(row+j)+=((v>R)-(v<R))&(v!=(sv){0});}}
    for(int j=0;j<n1p;j++){f[j]=row[j]*(1.f/990);acc[j]=0;}
    for(int t=0;t<TT;t++){const float A=tw[t]*ra0[t*n0+h];const float*B=ra1+(long)t*n1p;for(int r=0;r<RR;r++){const short*q=rk+(long)(1176+t*RR+r)*n;const short z=q[h];if(!z)continue;q+=n0;const float w=A*rw[t*RR+r];
        for(int j=0;j<n1p;j++)acc[j]+=w*B[j]*(float)((q[j]!=0)&(q[j]<z))-w*B[j]*(float)(q[j]>z);}}
    for(int j=0;j<n1p;j++){const int x=c1[n0+j],y=c2[n0+j];if(x==c1[h]||x==c2[h]||y==c1[h]||y==c2[h])f[j]=d[j]=0;else d[j]=f[j]-acc[j];} /* hai hand trùng lá không gặp nhau */
  }
}
/* tr=0: out[h] = tổng M[h][j]*x[j]; tr=1: out[j] = -tổng M[h][j]*x[h] */
EXP("mulm")void mulm(int n0,int n1p,const float*M,int tr,const float*x,float*o){
  if(!tr){for(int h=0;h<n0;h++){f4 s={0},s2={0};const float*m=M+(long)h*n1p;for(int j=0;j<n1p;j+=8){s+=*(const f4u*)(m+j)**(const f4u*)(x+j);s2+=*(const f4u*)(m+j+4)**(const f4u*)(x+j+4);}s+=s2;o[h]=s[0]+s[1]+s[2]+s[3];}return;}
  for(int j=0;j<n1p;j++)o[j]=0;
  for(int h=0;h<n0;h++){if(x[h]==0)continue;const f4 w=x[h]-(f4){0};const float*m=M+(long)h*n1p;for(int j=0;j<n1p;j+=4)*(f4u*)(o+j)-=w**(const f4u*)(m+j);}
}
#endif
