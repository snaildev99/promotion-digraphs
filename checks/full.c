/* Heavy checks of the paper by a second program, written from the definitions alone. "Statement.lean" below means the definitions in
   lean/PromotionDigraphs.lean, "proof.md" the first draft of the paper: its section 0, Lemmas 1-3 and Theorem A are now section 2, Lemmas 5, 7, 8 and Theorem 1.
   gcc -O2 -march=native -o full full.c
   modes:
     lit  r c q            literal slides against the path rule, whole orbit, plus the "dots" claim of section 0
     thm  r C q P          all fillings with r rows, 0..C columns, labels in [q]; theorem + Theorem A by grouping
     row  r C q P          the same with only the two boundaries next to one row (Remark 1)
     lem  r C q            E1-E5, Lemmas 1, 2, 3 on every filling that contains the recycled label
     sharp r c q           smallest pairs, see notes
     chain r C q           proof of Theorem A followed on every pair with n >= 2 (difference, hops, lock)
     rnd  seed secs        random and hill-climbed large pairs: theorem, Lemmas 1-3, the lock in Theorem A
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MR 12
#define MC 18
#define INF 1000000
typedef unsigned long long u64;
typedef unsigned __int128 M;
#define B1 ((M)1)
typedef int Tab[MR+2][MC+2];
typedef struct { int on, rt, dn, ab, lf; } Cell;   /* on path, moves right, moves down, entered from above, from the left */
typedef Cell Path[MR+2][MC+2];
static u64 fails=0;
#define FAIL(...) do{ if(fails++<20){printf("FAIL "); printf(__VA_ARGS__); printf("\n"); fflush(stdout);} }while(0)

static void frame(Tab T,int r,int c){ for(int i=0;i<=r+1;i++)T[i][c+1]=INF; for(int j=0;j<=c+1;j++)T[r+1][j]=INF; for(int i=0;i<=r;i++)T[i][0]=0; for(int j=0;j<=c;j++)T[0][j]=0; }
static inline int bit(int v,int q){ return (v-1)%q; }

/* path rule, unrolled labels. S[i] (0<=i<=r) as masks of labels mod q. returns 1 if a is an entry */
static int step(Tab T,int r,int c,int q,int a,M*S,Tab U,Path P){
  for(int i=0;i<=r;i++)S[i]=0;
  for(int i=0;i<=r+1;i++)memcpy(U[i],T[i],sizeof(int)*(c+2));
  for(int i=0;i<=r+1;i++)memset(P[i],0,sizeof(Cell)*(c+2));
  if(c==0||T[1][1]!=a)return 0;
  P[1][1].on=1;
  for(int i=1;i<=r;i++)for(int j=1;j<=c;j++)if(P[i][j].on){
    int x=T[i][j+1],y=T[i+1][j],m=x<y?x:y;
    if(m==INF){U[i][j]=a+q;continue;}
    U[i][j]=m;
    if(x==m){P[i][j].rt=1;P[i][j+1].on=1;P[i][j+1].lf=1;}
    if(y==m){P[i][j].dn=1;P[i+1][j].on=1;P[i+1][j].ab=1;S[i]|=B1<<bit(m,q);}
  }
  return 1;
}

/* literal gromotion on labels 1..q, 0 = dot; Rec[i][b]=1 if arrow a->b in prom_i. Also tests the dots claim against path data */
static void literal(int B[MR+2][MC+2],int r,int c,int q,int a,unsigned char Rec[MR+2][140],Tab T,Tab U,Path P,int entry){
  int N[MR+2][MC+2]; memset(Rec,0,(MR+2)*140);
  static const int di[4]={0,0,1,-1},dj[4]={1,-1,0,0};
  for(int i=1;i<=r;i++)for(int j=1;j<=c;j++)if(B[i][j]==a)B[i][j]=0;
  for(int k=1;k<=q;k++){
    int b=(a-1+k)%q+1, ub=a+k; /* unrolled */
    for(int i=1;i<=r;i++)for(int j=1;j<=c;j++){ /* claim just before ub is slid (k=q: the end state) */
      int pc=entry&&P[i][j].on, dot=pc&&((i==1&&j==1)||T[i][j]<ub)&&U[i][j]>=ub;
      int show=dot?0:((pc&&U[i][j]<ub)?U[i][j]:T[i][j]); if(show)show=(show-1)%q+1;
      if(show!=B[i][j])FAIL("dots claim a=%d b=%d",a,b);
    }
    if(k==q)break;
    for(int i=1;i<r;i++)for(int j=1;j<=c;j++)if(B[i][j]==0&&B[i+1][j]==b)Rec[i][b]=1;
    for(int i=1;i<=r;i++)for(int j=1;j<=c;j++){
      int d=0,l=0; for(int e=0;e<4;e++){int x=i+di[e],y=j+dj[e]; if(x<1||y<1||x>r||y>c)continue; if(B[x][y]==0)d=1; if(B[x][y]==b)l=1;}
      N[i][j]= (B[i][j]==0&&l)?b : (B[i][j]==b&&d)?0 : B[i][j];
    }
    memcpy(B,N,sizeof N);
  }
  for(int i=1;i<=r;i++)for(int j=1;j<=c;j++)if(B[i][j]==0)B[i][j]=a;
}

/* enumeration of all increasing r x c fillings in [q] */
static Tab E_; static int er,ec,eq; static void(*ecb)(void); static int emin;
static void rec(int i,int j){
  if(j>ec){ i++; j=1; if(i>er){ecb();return;} }
  int lo=(E_[i][j-1]>E_[i-1][j]?E_[i][j-1]:E_[i-1][j])+1, hi=eq-(er-i)-(ec-j);
  if(i==1&&j==1&&emin)hi=1;
  for(int v=lo;v<=hi;v++){E_[i][j]=v;rec(i,j+1);}
  E_[i][j]=INF;
}
static void enumerate(int r,int c,int q,void(*cb)(void),int one){ er=r;ec=c;eq=q;ecb=cb;emin=one; if(c==0){frame(E_,r,0);cb();return;} frame(E_,r,c); rec(1,1); }

static u64 cnt=0,cnt2=0;
static void copyT(Tab A,Tab B,int r){ memcpy(A,B,sizeof(int)*(MC+2)*(r+2)); }
/* ---------- lit ---------- */
static void cb_lit(void){
  Tab T,U; Path P; M S[MR+2]; int B[MR+2][MC+2]; unsigned char R[MR+2][140];
  copyT(T,E_,er); for(int i=1;i<=er;i++)for(int j=1;j<=ec;j++)B[i][j]=T[i][j];
  cnt++;
  for(int a=1;a<=eq;a++){
    int e=step(T,er,ec,eq,a,S,U,P); literal(B,er,ec,eq,a,R,T,U,P,e); cnt2++;
    for(int i=1;i<er;i++)for(int b=1;b<=eq;b++)if((int)(S[i]>>(b-1)&1)!=R[i][b])FAIL("record a=%d i=%d b=%d",a,i,b);
    for(int i=1;i<=er;i++)for(int j=1;j<=ec;j++)if((U[i][j]-1)%eq+1!=B[i][j])FAIL("gromotion a=%d",a);
    copyT(T,U,er);
  }
}
/* ---------- thm / row ---------- */
typedef struct { u64 key; u64 cnt:25,dep:4,mn:12,nx:12,low:11; } Node;
static Node*H; static u64 HM,used; static int PP,pp,rowmode; static u64 perc[MC+1]; static int hbits=26;
static inline u64 mix(u64 x){ x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;return x; }
static void visit(u64 key,int n,int q,int*rs,int row){
  /* rs[d] = set of rows of label d (bit i-1), rs[q+1]=0; row=0: all rows; row=i: only the bit of row i is compared */
  u64 p=key&HM; if(!key)key=1;
  while(H[p].key&&(H[p].key!=key))p=(p+1)&HM;
  int full_n=n?rs[n]:0, full_x=rs[n+1], low=full_x>>1;
  Node*h=H+p;
  if(!h->key){ if(++used>HM*7/10){printf("table full, use more passes\n");exit(1);} h->key=key;h->cnt=1;h->dep=n;h->mn=full_n;h->nx=full_x;h->low=low;return; }
  if(h->cnt==(1u<<25)-1){printf("count overflow\n");exit(1);} h->cnt++;
  if(h->dep!=n)FAIL("hash collision between depths");
  if(!row){
    if(h->mn!=full_n)FAIL("label n=%d rows differ",n);
    if(full_x){ if(!h->nx)h->nx=full_x; else if(h->nx!=full_x)FAIL("label n+1=%d occurs in both, rows differ",n+1); }
    if(h->low!=low)FAIL("Theorem A, label n+1=%d, rows >= 2 differ",n+1);
    if(n==q)FAIL("two different fillings with equal full records");
  } else {
    int b=1<<(row-1);
    if((h->mn^full_n)&b)FAIL("row version label n=%d row %d",n,row);
    if(row>1){ if((h->nx^full_x)&b)FAIL("row version label n+1=%d row %d",n+1,row); }
    else { if(full_x){ if(!h->nx)h->nx=full_x; else if((h->nx^full_x)&1)FAIL("row version label n+1=%d row 1",n+1);} }
  }
}
static void cb_thm(void){
  int q=eq,r=er; Tab T,U; Path P; M S[70][MR+2]; int rs[70]; memset(rs,0,sizeof rs);
  if(pp==0)perc[ec]++;
  copyT(T,E_,r);
  if(!rowmode){
    u64 k=12345; 
    step(T,r,ec,q,1,S[1],U,P);
    for(int i=1;i<r;i++)k=mix(k*31+(u64)S[1][i]+i);
    k=mix(k+1);
    
    for(int i=1;i<=r;i++)for(int j=1;j<=ec;j++)rs[T[i][j]]|=1<<(i-1);
    if(rs[1]>1)FAIL("label 1 not in row 1 only");      /* n = 0 */
    if(pp==0)visit(k,1,q,rs,0); copyT(T,U,r);
    for(int a=2;a<=q;a++){ step(T,r,ec,q,a,S[a],U,P); for(int i=1;i<r;i++)k=mix(k*31+(u64)S[a][i]+i); k=mix(k+a); if(a==2&&(int)((k>>40)%PP)!=pp)return; visit(k,a,q,rs,0); copyT(T,U,r); }  /* passes split by the first two steps; n = 1 is compared over all fillings in pass 0 */
  } else {
    for(int i=1;i<=r;i++)for(int j=1;j<=ec;j++)rs[T[i][j]]|=1<<(i-1);
    u64 k[MR+2]; int part[MR+2]; for(int i=1;i<=r;i++)k[i]=mix(777+i);
    for(int a=1;a<=q;a++){ step(T,r,ec,q,a,S[a],U,P);
      for(int i=1;i<=r;i++){ u64 lo=i>1?(u64)S[a][i-1]:0, up=i<r?(u64)S[a][i]:0; k[i]=mix(mix(k[i]*31+lo)*37+up+a); if(a==1)part[i]=(int)((k[i]>>40)%PP); if(part[i]!=pp)continue; visit(k[i],a,q,rs,i); }
      copyT(T,U,r); }
  }
}
/* ---------- lemmas ---------- */
static u64 nE,nL2,nL3,nL3t,nL3n,nCase[2][3],nL1i,nL1ii,nL1iii,nLck;
static int Mcol(Tab T,int i,int c,int u){ int k=0; while(k<c&&T[i-1][k+1]<u)k++; return k; }
static int locked(Tab T,int i,int c,int k,int m){ int g=Mcol(T,i,c,T[i][m])-m+1; if(g<1)FAIL("g<1"); for(int j=k;j<m;j++)if(!(j+g<=c&&T[i-1][j+g]<T[i][j]))return 0; return 1; }
static int colof(Tab T,int i,int c,int v){ for(int j=1;j<=c;j++)if(T[i][j]==v)return j; return 0; }
static int inS(M*S,int i,int r,int v,int q){ return i>=1&&i<r&&(S[i]>>bit(v,q)&1); }
static void facts(Tab T,Tab U,Path P,M*S,int r,int c,int q,int a){ /* E1..E5 */
  nE++;
  for(int i=1;i<=r;i++)for(int j=1;j<=c;j++){
    int on=P[i][j].on;
    if(on?!(T[i][j]<U[i][j]):U[i][j]!=T[i][j])FAIL("E1"); if(j<c&&U[i][j]>T[i][j+1])FAIL("E1b");
    if((j<c&&U[i][j]>=U[i][j+1])||(i<r&&U[i][j]>=U[i+1][j]))FAIL("E2"); if(U[i][j]<a+1||U[i][j]>a+q)FAIL("E2 range");
    if(on&&!P[i][j].lf&&!P[i][j].ab&&!(i==1&&j==1))FAIL("E3 start");
    if(on&&i<r&&!P[i][j].rt&&!(P[i][j].dn&&U[i][j]==T[i+1][j]&&U[i][j]<T[i][j+1]&&inS(S,i,r,U[i][j],q)))FAIL("E3 end");
    if(P[i][j].ab&&!inS(S,i-1,r,T[i][j],q))FAIL("E5"); if(i>1&&inS(S,i-1,r,T[i][j],q)&&!P[i][j].ab)FAIL("E5b");
  }
  if(!P[r][c].on||U[r][c]!=a+q)FAIL("end cell");
  for(int i=1;i<=r;i++){
    for(int j=1;j<=c;j++)if(i>1&&P[i][j].ab&&colof(T,i,c,T[i][j])==0)FAIL("E5c");
    for(int w=a+1;w<=a+q-1;w++){ int K=colof(T,i,c,w),Z=colof(U,i,c,w);
      if(K){ if((Z>0)!=(!P[i][K].on||P[i][K].lf||inS(S,i,r,w,q)))FAIL("E4"); if(P[i][K].on&&P[i][K].lf&&Z!=K-1)FAIL("E4 column"); }
      else if((Z>0)!=inS(S,i,r,w,q))FAIL("E4b"); } }
}
static void lem23(Tab T,Tab U,Path P,M*S,int r,int c,int q){
  for(int i=2;i<=r;i++){
    for(int k=2;k<c;k++)if(P[i][k-1].on&&P[i][k-1].rt)for(int K=k+1;K<=c;K++){ /* Lemma 2 hypotheses, literally */
      int ok=P[i][K].ab; for(int l=k-1;l<=K-1&&ok;l++){ if(!(P[i][l].on&&P[i][l].rt))ok=0; if(l>=k&&P[i][l].ab)ok=0; }
      if(!ok)continue; nL2++; int x=colof(U,i,c,T[i][k]),y=colof(U,i,c,T[i][K]);
      if(!x||!y||!locked(U,i,c,x,y))FAIL("Lemma 2"); }
    for(int m=2;m<=c;m++){ int u=T[i][m],Mu=Mcol(T,i,c,u),g=Mu-m+1; int inU=inS(S,i-1,r,u,q);
      for(int k=1;k<m;k++)if(locked(T,i,c,k,m)){ nLck++; if(inU)continue; nL3++; int d=T[i][k];
        for(int l=k;l<=m;l++)if(P[i][l].ab)FAIL("Lemma 3 (i)");
        int x=colof(U,i,c,d),y=colof(U,i,c,u); if(!x||!y||!locked(U,i,c,x,y)){FAIL("Lemma 3 (ii)");continue;}
        int t=0; for(int l=k;l<=Mu;l++)if(P[i-1][l].on)t=1;       /* steps inside the proof */
        int M2=Mcol(U,i,c,u),g2=M2-y+1,cs=!P[i][k].on?0:!P[i][m].on?1:2; nCase[t][cs]++;
        if(M2!=Mu-t)FAIL("M+"); if(g2!=g-t+(cs==2))FAIL("g+");
        if(t){ if(g<2)FAIL("touching g"); for(int l=k;l<Mu;l++)if(P[i-1][l].on&&(!P[i-1][l].rt||P[i-1][l].dn))FAIL("touching path"); }
      } } }
}
/* Lemma 1: everything it says depends only on (i,S_{i-1},S_i,N,N+) and, for the last sentence, on T alone */
static int geom(Tab T,Tab U,Path P,M*S,int r,int c,int q,int i,int m){ /* u=x_m in S_i: last part of (iii) for T; 0 if false */
  int K=0; if(i<2)return 0; for(int j=m+1;j<=c;j++)if(inS(S,i-1,r,T[i][j],q)){K=j;break;}
  if(!K||m<2||!P[i][K].ab)return 0;
  for(int l=m-1;l<=K-1;l++){ if(!(P[i][l].on&&P[i][l].rt))return 0; if(l>=m&&P[i][l].ab)return 0; }
  return colof(U,i,c,T[i][K])>0;
}
typedef struct { unsigned i,s0,s1,N,Np,g; u64 mult; } Tup; static Tup*TH; static u64 THM,Tn;
static void addtup(Tup t){ u64 p=mix(mix(mix((u64)t.N<<32|t.Np)+((u64)t.s0<<32|t.s1))+((u64)t.g<<8|t.i))&THM;
  for(;;p=(p+1)&THM){ Tup*h=TH+p; if(!h->mult){*h=t;h->mult=1;if(++Tn>THM*7/10){printf("tup full\n");exit(1);}return;}
    if(h->i==t.i&&h->s0==t.s0&&h->s1==t.s1&&h->N==t.N&&h->Np==t.Np&&h->g==t.g){h->mult++;return;} } }
static void cb_lem(void){
  Tab U; Path P; M S[MR+2]; int r=er,c=ec,q=eq; cnt++;perc[ec]++;
  step(E_,r,c,q,1,S,U,P); facts(E_,U,P,S,r,c,q,1); lem23(E_,U,P,S,r,c,q);
  for(int i=1;i<=r;i++){ Tup t; memset(&t,0,sizeof t); t.i=i;t.s0=i>1?(unsigned)S[i-1]:0;t.s1=i<r?(unsigned)S[i]:0;
    for(int j=1;j<=c;j++){ t.N|=1u<<(E_[i][j]-1); t.Np|=1u<<(U[i][j]-1); if(inS(S,i,r,E_[i][j],q)&&geom(E_,U,P,S,r,c,q,i,j))t.g|=1u<<(E_[i][j]-1); }
    addtup(t); }
}
static int cmpt(const void*a,const void*b){ const Tup*x=a,*y=b; if(x->i!=y->i)return x->i<y->i?-1:1; if(x->s0!=y->s0)return x->s0<y->s0?-1:1; if(x->s1!=y->s1)return x->s1<y->s1?-1:1; return 0; }
static double wpairs,whop;
static void lemma1_all(void){
  u64 n=0; for(u64 p=0;p<=THM;p++)if(TH[p].mult)TH[n++]=TH[p]; qsort(TH,n,sizeof(Tup),cmpt);
  for(u64 s=0;s<n;){ u64 e=s; while(e<n&&!cmpt(TH+s,TH+e))e++;
    for(u64 x=s;x<e;x++)for(u64 y=s;y<e;y++)if(TH[x].N!=TH[y].N||TH[x].Np!=TH[y].Np){ Tup*A=TH+x,*B=TH+y; double w=(double)A->mult*B->mult; wpairs+=w;
      unsigned D=A->N&~B->N&~1u;
      for(int v=1;v<32;v++)if(D>>v&1){ unsigned b=1u<<v;
        nL1i++; if(A->s0&b)FAIL("Lemma 1 (i)");
        if(!(A->s1&b)){ nL1ii++; if(!(A->Np&b)||(B->Np&b))FAIL("Lemma 1 (ii)"); }
        else { nL1iii++; whop+=w; unsigned hi=A->s0&~((b<<1)-1); if(A->i<2||!hi){FAIL("Lemma 1 (iii) exists");continue;} unsigned wv=hi&-hi; if(!(A->Np&wv)||(B->Np&wv))FAIL("Lemma 1 (iii) w"); if(!(A->g&b))FAIL("Lemma 1 (iii) geometry"); } }
    } s=e; }
  printf("Lemma 1: %llu row classes; weighted (T,T',i) with different rows %.0f, weighted hops %.0f; class instances (i) %llu (ii) %llu (iii) %llu\n",n,wpairs,whop,nL1i,nL1ii,nL1iii);
}
/* ---------- sharp ---------- */
typedef struct { u64 key; unsigned char dep,m2,t[22]; } SN; static SN*SH; static u64 SM,Sn; static int smode; static int found[70]; static unsigned char best[70][2][22];
static void svisit(u64 key,int n,int m){ u64 p=key&SM; if(!m)return; while(SH[p].key&&SH[p].key!=key)p=(p+1)&SM; SN*h=SH+p; unsigned char t[22]={0}; int k=0; for(int i=1;i<=er;i++)for(int j=1;j<=ec;j++)t[k++]=E_[i][j];
  if(!h->key){ if(++Sn>SM*7/10){printf("sharp table full\n");exit(1);} h->key=key;h->dep=n;h->m2=m;memcpy(h->t,t,22);return; }
  if(h->m2!=m){ if(!found[n]){memcpy(best[n][0],h->t,22);memcpy(best[n][1],t,22);} found[n]++; } }
static void cb_sharp(void){ if(er*ec>22){printf("too many cells\n");exit(1);} int q=eq,r=er; int rs[70]={0}; for(int i=1;i<=r;i++)for(int j=1;j<=ec;j++)rs[E_[i][j]]|=1<<(i-1);
  if(smode==0)for(int v=1;v<=q;v++)if(!rs[v])return;     /* packed */
  cnt++; Tab T,U; Path P; M S[MR+2]; copyT(T,E_,r); u64 k=99;
  for(int n=0;n<q;n++){ if(n){ step(T,r,ec,q,n,S,U,P); for(int i=1;i<r;i++)k=mix(k*31+(u64)S[i]+i); k=mix(k+n); copyT(T,U,r);} 
    if(smode==0){ if(n+2<=q)svisit(k,n,rs[n+2]); } else svisit(k,n,rs[n+1]?1:2); } }
/* ---------- random ---------- */
static u64 rs_; static inline u64 rn(void){ rs_+=0x9e3779b97f4a7c15ULL; return mix(rs_); } static inline int ri(int n){ return (int)(rn()%n); } static double rf(void){ return (rn()>>11)*(1.0/9007199254740992.0); }
/* grow a filling by adding, for each new label, a random set of addable cells */
static int grow(Tab T,int r,int c,int*len,int v,double pc,double skip){ /* labels v, v+1, ... ; returns last label used */
  int tot=0; for(int i=1;i<=r;i++)tot+=len[i];
  while(tot<r*c){ if(rf()<skip){v++;continue;} int ad[MR+2],n=0; for(int i=1;i<=r;i++)if(len[i]<c&&(i==1||len[i-1]>len[i]))ad[n++]=i;
    int f=ri(n); for(int x=0;x<n;x++)if(x==f||rf()<pc){ T[ad[x]][++len[ad[x]]]=v; tot++; } v++; }
  return v-1; }
static int agree(Tab A,int c,Tab B,int c2,int r,int q,int*mis){ Tab T,U,V,W; Path P; M S[MR+2],R[MR+2]; copyT(T,A,r);copyT(V,B,r); *mis=0;
  for(int a=1;a<=q;a++){ step(T,r,c,q,a,S,U,P); step(V,r,c2,q,a,R,W,P); int d=0; for(int i=1;i<r;i++){ M x=S[i]^R[i]; d+=__builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64)); }
    if(d){*mis=d;return a-1;} copyT(T,U,r);copyT(V,W,r); } return q; }
static void rowsets(Tab T,int r,int c,int*rs){ memset(rs,0,sizeof(int)*140); for(int i=1;i<=r;i++)for(int j=1;j<=c;j++)rs[T[i][j]]|=1<<(i-1); }
static u64 nLit,nPairs,nTight,nNear,nChain,nHop,nHop2,nMaxAfter,nOrb,nEqual,nAgreePos,maxn_,nVal;
/* the statement: labels d<=n same rows; n+1 as in Theorem A */
static int validate(int*x,int*y,int n,int q){ nVal++; for(int d=1;d<=n&&d<=q;d++)if(x[d]!=y[d]){FAIL("THEOREM: agree %d, label %d",n,d);return 0;} if(n<q){ int d=n+1; if(x[d]&&y[d]&&x[d]!=y[d])FAIL("THEOREM n+1=%d",d); if((x[d]>>1)!=(y[d]>>1))FAIL("Theorem A n+1=%d",d);} return 1; }
/* follow the difference particles of the proof of Theorem A while records agree, n steps */
static int chain(Tab A,int c,Tab B,int c2,int r,int q,int n){ int best=0;
  for(int i=1;i<=r;i++)for(int j=1;j<=c;j++){ int d=A[i][j]; if(colof(B,i,c2,d))continue; int u=d,hops=0,after=0; Tab T,U,V,W; Path P,Q; M S[MR+2],R[MR+2]; copyT(T,A,r);copyT(V,B,r); nChain++;
    for(int t=1;t<=n&&t<d;t++){ int e=step(T,r,c,q,t,S,U,P),e2=step(V,r,c2,q,t,R,W,Q); if(e!=e2)FAIL("entry of one only");
      if(e){ int m=colof(T,i,c,u); if(!m||colof(V,i,c2,u)){FAIL("chain: u not a difference");break;} if(inS(S,i-1,r,u,q))FAIL("Lemma 1 (i) chain");
        if(inS(S,i,r,u,q)){ int g=geom(T,U,P,S,r,c,q,i,m); if(!g){FAIL("Lemma 1 (iii) chain");break;} int K=m+1; while(!inS(S,i-1,r,T[i][K],q))K++; u=T[i][K]; hops++; if(hops==1)nHop++; else nHop2++; } }
      copyT(T,U,r);copyT(V,W,r);
      if(!colof(T,i,c,u)||colof(V,i,c2,u)){FAIL("chain after step");break;}
      if(hops){ int k=colof(T,i,c,d),m=colof(T,i,c,u); if(!k||!locked(T,i,c,k,m))FAIL("lock in Theorem A"); if(++after>(int)nMaxAfter)nMaxAfter=after; } } if(hops>best)best=hops; } return best; }
static void orbitlem(Tab A,int r,int c,int q){ Tab T,U; Path P; M S[MR+2]; copyT(T,A,r); int B[MR+2][MC+2]; static unsigned char R[MR+2][140]; int L=ri(4)==0; if(L)for(int i=1;i<=r;i++)for(int j=1;j<=c;j++)B[i][j]=T[i][j];
  for(int a=1;a<=q;a++){ int e=step(T,r,c,q,a,S,U,P); if(L){ nLit++; literal(B,r,c,q,a,R,T,U,P,e); for(int i=1;i<r;i++)for(int b=1;b<=q;b++)if((int)(S[i]>>(b-1)&1)!=R[i][b])FAIL("random: record"); for(int i=1;i<=r;i++)for(int j=1;j<=c;j++)if((U[i][j]-1)%q+1!=B[i][j])FAIL("random: gromotion"); }
   if(e){facts(T,U,P,S,r,c,q,a);lem23(T,U,P,S,r,c,q);} copyT(T,U,r);} nOrb++; }
static int moveone(Tab T,int r,int c,int q,int d){ int i=1+ri(r),j=1+ri(c); if(T[i][j]<d)return 0; int lo=(T[i][j-1]>T[i-1][j]?T[i][j-1]:T[i-1][j])+1,x=T[i][j+1],y=T[i+1][j],hi=(x<y?x:y)-1; if(hi>q)hi=q; if(lo<d)lo=d; if(hi<=lo)return 0; int v=lo+ri(hi-lo+1); if(v==T[i][j])return 0; T[i][j]=v; return 1; }
static u64 byshape[MR+2][MC+2],tightshape[MR+2][MC+2];
static void rnd(int secs){
  time_t t0=time(0); 
  while(time(0)-t0<secs){
    int r=2+ri(7),c=3+ri(12),c2=ri(3)?c:2+ri(13); if(r==2&&ri(4))r=3+ri(5); double pc=0.1+0.8*rf(),sk=ri(2)?0:0.15*rf(); int cm=c>c2?c:c2;
    if((r*cm)>112)continue;
    Tab A,B; int la[MR+2]={0},lb[MR+2]; frame(A,r,c);frame(B,r,c2);
    /* common labels 1..d-1 */
    int d=1+ri(r+c), cs=c<c2?c:c2; { int v=1; int tot=0; while(v<d&&tot<r*cs-1){ if(rf()>=sk){ int ad[MR+2],n=0; for(int i=1;i<=r;i++)if(la[i]<cs&&(i==1||la[i-1]>la[i]))ad[n++]=i; if(!n)break; int f=ri(n); for(int x=0;x<n;x++)if(x==f||rf()<pc){A[ad[x]][++la[ad[x]]]=v;tot++;} } v++; } d=v; }
    memcpy(lb,la,sizeof la); for(int i=1;i<=r;i++)for(int j=1;j<=la[i];j++)B[i][j]=A[i][j];
    int qa=grow(A,r,c,la,d,pc,sk), qb=grow(B,r,c2,lb,d,pc,sk); int q=(qa>qb?qa:qb)+ri(3); if(q>120)continue;
    int x[140],y[140],mis; rowsets(A,r,c,x);rowsets(B,r,c2,y);
    int n=agree(A,c,B,c2,r,q,&mis); nPairs++; byshape[r][cm]++; validate(x,y,n,q); if(n>0)nAgreePos++;
    if(ri(8)==0)orbitlem(A,r,c,q);
    if(n&&ri(4)==0){chain(A,c,B,c2,r,q,n);chain(B,c2,A,c,r,q,n);}
    /* hill climb: labels below d stay equal, the rows of d must differ; try to push n as far as possible */
    if(x[d]==y[d])continue; int hb=ri(3)>0; double e=n*3.0-mis*0.5; if(hb&&n){int z=chain(A,c,B,c2,r,q,n),w=chain(B,c2,A,c,r,q,n);e+=5*(z>w?z:w);} double tm=0.7; int lastn=n; int its=1500;
    for(int it=0;it<its;it++){ Tab A2,B2; copyT(A2,A,r);copyT(B2,B,r); int k=1+ri(3),ch=0; while(k--)ch|=ri(2)?moveone(A2,r,c,q,d):moveone(B2,r,c2,q,d); if(!ch)continue;
      if(ri(3)==0){ int v=d+ri(q-d+1); /* copy trick: make one common cell equal */ (void)v; int i=1+ri(r),j=1+ri(cs); int z=A2[i][j]; if(z>=d&&B2[i][j]>=d&&z>B2[i][j-1]&&z>B2[i-1][j]&&z<B2[i][j+1]&&z<B2[i+1][j])B2[i][j]=z; }
      int x2[140],y2[140]; rowsets(A2,r,c,x2);rowsets(B2,r,c2,y2); if(x2[d]==y2[d])continue; if((!x2[d]||!y2[d])&&ri(10))continue;
      int m2,n2=agree(A2,c,B2,c2,r,q,&m2); nPairs++; byshape[r][cm]++; validate(x2,y2,n2,q); if(n2)nAgreePos++; if(n2==q)nEqual++;
      if(n2==d-2){nTight++;tightshape[r][cm]++;} if(n2==d-1)nNear++; if(n2>(int)maxn_)maxn_=n2;
      double e2=n2*3.0-m2*0.5; if(hb&&n2){int z=chain(A2,c,B2,c2,r,q,n2),w=chain(B2,c2,A2,c,r,q,n2);e2+=5*(z>w?z:w);} if(e2>=e||rf()<__builtin_exp((e2-e)/tm)){ e=e2; copyT(A,A2,r);copyT(B,B2,r); lastn=n2; if(n2&&ri(40)==0){chain(A,c,B,c2,r,q,n2);chain(B,c2,A,c,r,q,n2);} } }
    if(lastn){chain(A,c,B,c2,r,q,lastn);chain(B,c2,A,c,r,q,lastn);} if(ri(4)==0){orbitlem(A,r,c,q);orbitlem(B,r,c2,q);}
  }
}
/* ---------- chain: every ordered pair whose records agree in >= 2 steps: follow the proof of Theorem A ---------- */
typedef struct { u64 key; unsigned char c,t[55]; } CT; static CT*CL; static u64 CN,CA;
static void cb_chain(void){ if(er*ec>55){printf("too many cells\n");exit(1);} if(CN==CA){CA=CA?2*CA:1<<20;CL=realloc(CL,CA*sizeof(CT));} CT*x=CL+CN++; memset(x,0,sizeof*x); x->c=ec; int k=0; for(int i=1;i<=er;i++)for(int j=1;j<=ec;j++)x->t[k++]=E_[i][j];
  Tab T,U; Path P; M S[MR+2]; copyT(T,E_,er); u64 h=5; for(int a=1;a<=2;a++){ step(T,er,ec,eq,a,S,U,P); for(int i=1;i<er;i++)h=mix(h*31+(u64)S[i]+i); copyT(T,U,er);} x->key=h; }
static int cmpc(const void*a,const void*b){ u64 x=((const CT*)a)->key,y=((const CT*)b)->key; return x<y?-1:x>y; }
static void unpack(CT*x,Tab T,int r){ frame(T,r,x->c); int k=0; for(int i=1;i<=r;i++)for(int j=1;j<=x->c;j++)T[i][j]=x->t[k++]; }
static u64 chainall(int r,int C,int q){ u64 np=0; for(int c=1;c<=C;c++)enumerate(r,c,q,cb_chain,0); qsort(CL,CN,sizeof(CT),cmpc);
  for(u64 s=0;s<CN;){ u64 e=s; while(e<CN&&CL[e].key==CL[s].key)e++; for(u64 x=s;x<e;x++){ Tab A,B; unpack(CL+x,A,r); for(u64 y=x+1;y<e;y++){ unpack(CL+y,B,r); int m,n=agree(A,CL[x].c,B,CL[y].c,r,q,&m); if(n<2)FAIL("chain key"); np++; int xs[140],ys[140]; rowsets(A,r,CL[x].c,xs);rowsets(B,r,CL[y].c,ys); validate(xs,ys,n,q); chain(A,CL[x].c,B,CL[y].c,r,q,n);chain(B,CL[y].c,A,CL[x].c,r,q,n);} } s=e; } return np; }
static void plem(void){ printf("facts E1-E5 on %llu steps; Lemma 2 configurations %llu; locked pairs %llu; Lemma 3 instances %llu; cases not touching A/B/C %llu/%llu/%llu touching %llu/%llu/%llu\n",nE,nL2,nLck,nL3,nCase[0][0],nCase[0][1],nCase[0][2],nCase[1][0],nCase[1][1],nCase[1][2]); }
int main(int ac,char**av){
  if(ac<4||sizeof(Node)!=16)return 1; clock_t t0=clock(); 
  if(!strcmp(av[1],"rnd")){ rs_=strtoull(av[2],0,10)*1000003ULL+17; rnd(atoi(av[3]));
    printf("seed %s: pairs %llu, with n>=1 %llu, tight (n=d-2) %llu, n=d-1 (label d missing from one) %llu, n=q %llu, largest n %llu, orbits for lemmas %llu, of these literal steps %llu\n",av[2],nPairs,nAgreePos,nTight,nNear,nEqual,maxn_,nOrb,nLit);
    printf("Theorem A chains %llu, first hops %llu, further hops %llu, longest lock (steps) %llu\n",nChain,nHop,nHop2,nMaxAfter); plem();
    printf("pairs per r x max(c,c'): "); for(int r=2;r<=8;r++){ u64 s=0,t=0; for(int c=0;c<=MC;c++){s+=byshape[r][c];t+=tightshape[r][c];} printf("r=%d:%llu(tight %llu) ",r,s,t);} printf("\nfails %llu, %.0fs\n",fails,(double)(clock()-t0)/CLOCKS_PER_SEC); return fails>0; }
  int r=atoi(av[2]),C=atoi(av[3]),q=atoi(av[4]);
  if(!strcmp(av[1],"lit")){ enumerate(r,C,q,cb_lit,0); printf("lit %dx%d q%d: fillings %llu, steps %llu, fails %llu, %.0fs\n",r,C,q,cnt,cnt2,fails,(double)(clock()-t0)/CLOCKS_PER_SEC); }
  if(!strcmp(av[1],"thm")||!strcmp(av[1],"row")){ rowmode=av[1][0]=='r'; PP=ac>5?atoi(av[5]):1; HM=(1ULL<<hbits)-1; H=calloc(HM+1,sizeof(Node)); static double pr[70]; u64 nodes=0; u64 big=0;
    for(pp=0;pp<PP;pp++){ if(pp)memset(H,0,(HM+1)*sizeof(Node)); used=0; for(int c=0;c<=C;c++)enumerate(r,c,q,cb_thm,0); nodes+=used; for(u64 p=0;p<=HM;p++)if(H[p].key){double k=H[p].cnt;pr[H[p].dep]+=k*(k-1)/2; if(H[p].dep==1&&H[p].cnt>big)big=H[p].cnt;} }
    u64 t=0; for(int c=0;c<=C;c++)t+=perc[c]; double s=0; for(int n=1;n<=q;n++)s+=pr[n];
    printf("%s r=%d q=%d: fillings %llu (by columns",av[1],r,q,t); for(int c=0;c<=C;c++)printf(" %d:%llu",c,perc[c]); printf("); pairs agreeing n steps:"); for(int n=1;n<=q;n++)printf(" n%d:%.0f",n,pr[n]); printf("; sum %.0f; nodes %llu; fails %llu; %.0fs\n",s,nodes,fails,(double)(clock()-t0)/CLOCKS_PER_SEC); }
  if(!strcmp(av[1],"lem")){ THM=(1ULL<<22)-1; TH=calloc(THM+1,sizeof(Tup)); for(int c=1;c<=C;c++)enumerate(r,c,q,cb_lem,1);
    printf("lem r=%d q=%d: fillings with label a %llu (by columns",r,q,cnt); for(int c=1;c<=C;c++)printf(" %d:%llu",c,perc[c]); printf(")\n"); plem(); lemma1_all(); printf("fails %llu; %.0fs\n",fails,(double)(clock()-t0)/CLOCKS_PER_SEC); }
  if(!strcmp(av[1],"chain")){ u64 np=chainall(r,C,q); printf("chain r=%d q=%d: pairs with n>=2 %llu, differences followed %llu, first hops %llu, further hops %llu, longest lock %llu; fails %llu; %.0fs\n",r,q,np,nChain,nHop,nHop2,nMaxAfter,fails,(double)(clock()-t0)/CLOCKS_PER_SEC); }
  if(!strcmp(av[1],"sharp")){ smode=ac>5?atoi(av[5]):0; SM=(1ULL<<25)-1; SH=calloc(SM+1,sizeof(SN)); enumerate(r,C,q,cb_sharp,0); printf("sharp%d %dx%d q%d fillings %llu:",smode,r,C,q,cnt);
    for(int n=0;n<q;n++)if(found[n]){ printf(" n%d",n); if(ac>6){ printf("["); for(int z=0;z<2;z++){ for(int k=0;k<r*C;k++)printf("%d%s",best[n][z][k],(k+1)%C?" ":k+1<r*C?" / ":""); printf(z?"]":" | "); } } } printf("\n"); }
  return fails>0;
}
