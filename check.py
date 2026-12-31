# Exhaustive check of Theorem 1 on small shapes. Slides the labels literally, as in the definition. Python 3.9+, no packages, about a second.
# 'violations 0' is the expected result. The rest of each line shows example pairs: label n+1 used by only one tableau, and a difference at n+2.
import sys,time
def fillings(r,c,q):
    T=[[0]*c for _ in range(r)]; out=[]
    def go(p):
        if p==r*c: out.append(tuple(map(tuple,T))); return
        i,j=divmod(p,c)
        lo=max(T[i][j-1] if j else 0, T[i-1][j] if i else 0)+1
        for v in range(lo,q-(r-1-i)-(c-1-j)+1):
            T[i][j]=v; go(p+1)
        T[i][j]=0
    go(0); return out
def record(T,q):
    r=len(T);c=len(T[0]);B=[list(x) for x in T];rec=[]
    for a in range(1,q+1):
        S=[0]*(r-1)
        B=[[0 if v==a else v for v in row] for row in B]
        if any(0 in row for row in B):
            for k in range(1,q):
                b=(a+k-1)%q+1
                new=[row[:] for row in B]
                for i in range(r):
                    for j in range(c):
                        if B[i][j] in (0,b):
                            o=b if B[i][j]==0 else 0
                            for x,y in((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
                                if 0<=x<r and 0<=y<c and B[x][y]==o:
                                    new[i][j]=o
                                    if o==b and x==i+1: S[i]|=1<<b
                B=new
            B=[[a if v==0 else v for v in row] for row in B]
        rec.append(tuple(S))
    return tuple(rec)
def rows(T,q):
    m=[0]*(q+2)
    for i,row in enumerate(T):
        for v in row: m[v]|=1<<i
    return m
def run(r,cs,q):
    t=time.time()
    L=[(T,record(T,q),rows(T,q)) for c in cs for T in fillings(r,c,q)]
    bad=0;tight={};only=None
    for n in range(q+1):
        G={}
        for T,R,m in L: G.setdefault(R[:n],[]).append((T,m))
        for g in G.values():
            m0=g[0][1]
            for T,m in g:
                if m[1:n+1]!=m0[1:n+1]: bad+=1
            if n<q:
                if len({m[n+1] for _,m in g if m[n+1]})>1: bad+=1
                # n+1 in one but not the other
                has=[x for x in g if x[1][n+1]]; no=[x for x in g if not x[1][n+1]]
                if has and no:
                    if any(x[1][n+1]!=1 for x in has): bad+=1   # then it must be in row 1 only
                    if n>=1 and only is None: only=(n,has[0][0],no[0][0])
            if n+2<=q and n>=1 and n not in tight:
                by={}
                for T,m in g:
                    if m[n+1]:by.setdefault((m[n+1],m[n+2]),T)
                ks=[k for k in by if k[1]]
                for x in ks:
                    for y in ks:
                        if x[0]==y[0] and x[1]!=y[1] and n not in tight and len(by[x][0])==len(by[y][0]):
                            tight[n]=(by[x],by[y])
            if n==q and len(g)>1: bad+=1
    print(f"r={r} c={list(cs)} q={q}: {len(L)} fillings, violations {bad}, {time.time()-t:.0f}s; n+1 in one only: {only}; tight: {tight}",flush=True)
if __name__=="__main__":
  for a in [(2,(1,2,3,4),7),(3,(1,2,3),7),(4,(1,2,3),7),(3,(1,2,3,4),8)]: run(*a)
