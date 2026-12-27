"""For squarefree phi: enumerate all labelled H != A from the pairwise sign conditions, and those reached by ONE two-class switching
(classes W, V-W; factor set S flipped on W). Reports graphs whose H are not all single, and graphs with some H but no single one."""
import sys,time
from ranklib import *
def setup(G):
    phi=fmpz_mat(G).charpoly(); fs=phi.factor()[1]; m=len(fs)
    if any(e>1 for _,e in fs): return None
    n=len(G); E,B=blocks(G,fs,phi); N=[[k for k in range(m) if E[k][i][i]] for i in range(n)]
    return n,m,E,B,N,fs
def solve(G,X,states,cap=200000):
    n,m,E,B,N,_=X; order=[0]; left=set(range(1,n))
    while left:
        v=max(left,key=lambda v:sum(len(set(N[v])&set(N[u])) + 5*G[u][v] for u in order)); order.append(v); left.remove(v)
    st=[]
    for i in range(n): st.append(sorted({tuple(s[k] if k in N[i] else 0 for k in range(m)) for s in states}))
    memo={}
    def val(i,j,a,b):
        p=tuple(x*y for x,y in zip(a,b)); key=(i,j,p)
        if key not in memo:
            r=None
            if sum(x*E[k][i][j] for k,x in enumerate(p) if x)%P==0:
                h=sum(x*B[k][i][j] for k,x in enumerate(p) if x)%P
                if h in(0,1): r=h
            memo[key]=r
        return memo[key]
    out={}; cnt=0; ass={}
    def rec(t,H):
        nonlocal cnt
        if cnt>cap: return
        if t==n:
            cnt+=1; out.setdefault(frozenset(H),dict(ass)); return
        v=order[t]
        for a in (st[v] if t else [tuple(1 if k in N[v] else 0 for k in range(m))]):
            add_=[];ok=True
            for u in order[:t]:
                h=val(v,u,a,ass[u])
                if h is None: ok=False;break
                if h: add_.append((min(u,v),max(u,v)))
            if ok: ass[v]=a; rec(t+1,H+add_); del ass[v]
    rec(0,[]); A=frozenset((i,j) for i in range(n) for j in range(i+1,n) if G[i][j]); assert A in out; out.pop(A)
    return out,cnt>cap
def study(G):
    X=setup(G)
    if X is None or X[1]<2: return None
    m=X[1]; full=list(product((1,-1),repeat=m)); allH,capd=solve(G,X,full); single={}
    if allH:
        for c in full:
            if c[0]==1 and -1 in c:
                # vertex 0 normalised to +; either class may contain it
                sts=[tuple(d*x for x in w) for d in(1,-1) for w in((1,)*m,c)]
                single.update(solve(G,X,sts)[0])
    return X,allH,single,capd
if __name__=='__main__':
    src,part,tot,lim=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); C=Counter(); prim=[]; t0=time.time(); done=True
    L=[l.split()[2] for r,l in enumerate(open('pairs.txt' if src=='58' else f'n{src}.txt')) if r%tot==part]
    for g in L:
        if time.time()-t0>lim: done=False;break
        G=dec(g); R=study(G)
        if not R: continue
        X,a,s,c=R; m=X[1]; C[m,'graphs']+=1; C[m,'cap']+=c
        if a:
            C[m,'some H']+=1; C[m,'all H single']+=(set(s)>=set(a)); C[m,'no single']+=(not s)
            if not s: prim.append((g,m,len(a)))
    print(src,part,'complete' if done else 'TIME LIMIT',sorted((k,v) for k,v in C.items() if v),prim[:6],round(time.time()-t0),'s',flush=True)
