"""Exact test. Sign vector s_i in {+-1}^(N_i), N_i = factors k with E_k(i,i) != 0. For each pair i<j:
 sum_k s_ik s_jk E_k(i,j) = 0  and  sum_k s_ik s_jk A_k(i,j) in {0,1}.   Backtracking over vertices.
Arithmetic mod p=2^61-1: a condition true over Q stays true mod p, so 'only H=A' is rigorous; every other H is re-verified exactly.
Also: rigid pairs (only constant sign patterns allowed) and the linear condition over GF(2) built from them."""
import sys,random,time
from itertools import combinations,product
from collections import Counter
from flint import fmpz_mat,nmod_mat,nmod_poly
P=2**61-1
exec(open('gamma.py').read().split('def dec')[1].split('def test')[0].join(['def dec','']))
def ctrl(G):
    n=len(G); v=[1]*n; c=[v]
    for _ in range(n-1): v=[sum(a*x for a,x in zip(r,v)) for r in G]; c.append(v)
    return fmpz_mat(c).rank()==n,sorted(zip(*c))
def blocks(G,fs,phi):
    n=len(G); A=nmod_mat(n,n,[x for r in G for x in r],P); I=nmod_mat(n,n,[int(i==j) for i in range(n) for j in range(n)],P)
    pw=[I]
    for _ in range(n-1): pw.append(pw[-1]*A)
    q=lambda f:nmod_poly([int(c)%P for c in f.coeffs()],P); ph=q(phi); out=[]
    for f,_ in fs:
        g=ph//q(f); d,s,t=q(f).xgcd(g); assert d==nmod_poly([1],P)
        M=I*0
        for k,c in enumerate(((t*g)%ph).coeffs()): M+=pw[k]*c
        out.append((M,A*M))
    return [[[int(M[i,j]) for j in range(n)] for i in range(n)] for M,_ in out],[[[int(M[i,j]) for j in range(n)] for i in range(n)] for _,M in out]
def data(G):
    n=len(G); return [fmpz_mat(G).charpoly()]+[fmpz_mat([[G[i][j] for j in range(n) if j!=v] for i in range(n) if i!=v]).charpoly() for v in range(n)]
def analyse(G,wr):
    n=len(G); phi=fmpz_mat(G).charpoly(); fs=phi.factor()[1]; m=len(fs)
    assert all(e==1 for _,e in fs)
    if m==1: return 1,True,0
    E,B=blocks(G,fs,phi); N=[[k for k in range(m) if E[k][i][i]] for i in range(n)]
    ok={}; rigid=[]
    for i,j in combinations(range(n),2):
        c=[k for k in N[i] if k in N[j]]; good=set()
        for sg in product((1,-1),repeat=len(c)):
            if sum(x*E[k][i][j] for x,k in zip(sg,c))%P==0 and sum(x*B[k][i][j] for x,k in zip(sg,c))%P in (0,1): good.add(sg)
        ok[i,j]=(c,good)
        if all(len(set(g))<=1 for g in good): rigid.append((i,j,c,(-1,)*len(c) not in good or not c))
    # GF(2): unknowns s_ik, tau_ij ; want solution space = {d_i + c_k}
    idx={(i,k):t for t,(i,k) in enumerate((i,k) for i in range(n) for k in N[i])}; nv=len(idx); rows=[]
    for i,j,c,plus in rigid:
        if plus: rows+=[(1<<idx[i,k])|(1<<idx[j,k]) for k in c]
        else: rows+=[(1<<idx[i,c[0]])|(1<<idx[j,c[0]])^(1<<idx[i,k])^(1<<idx[j,k]) for k in c[1:]]
    def rk(R):
        b=[]
        for r in R:
            for x in b: r=min(r,r^x)
            if r: b.append(r)
        return b
    b=rk(rows); 
    triv=[sum(1<<idx[i,k] for k in N[i]) for i in range(n)]+[sum(1<<idx[i,k] for i in range(n) if k in N[i]) for k in range(m)]
    # trivial solutions that satisfy the constraints: solution space inside span(triv)?
    # solve: dimension of solution space vs dimension of its intersection with span(triv)
    piv=[]; sol=nv-len(b)
    tb=rk(triv); lin=[]  # constraints evaluated on span basis
    for r in b: lin.append(sum(((bin(r&t).count('1')&1)<<a) for a,t in enumerate(tb)))
    simple=(sol==len(tb)-len(rk(lin)))
    # backtracking
    order=sorted(range(n),key=lambda i:-len(N[i])); sols=set(); s={}
    def go(t,seen):
        if len(sols)>64: return
        if t==n:
            H=tuple(tuple(0 if i==j else sum(s[i][k]*s[j][k]*B[k][i][j] for k in N[i] if k in s[j])%P for j in range(n)) for i in range(n)); sols.add(H); return
        i=order[t]
        for sg in product((1,-1),repeat=len(N[i])):
            d=dict(zip(N[i],sg))
            if any(d[k]==-1 for k in N[i] if k not in seen): continue
            if all(tuple(d[k]*s[j][k] for k in ok[min(i,j),max(i,j)][0]) in ok[min(i,j),max(i,j)][1] for j in order[:t]):
                s[i]=d; go(t+1,seen|set(N[i])); del s[i]
    go(0,frozenset())
    me=tuple(map(tuple,G)); assert me in sols
    mates=0
    for H in sols-{me}:
        assert data(G)==data([list(r) for r in H])
        if ctrl(H)[1]!=wr: mates+=1
    return m,simple,mates,len(sols)-1
if __name__=='__main__':
    mode=sys.argv[1]; lim=float(sys.argv[2]); t0=time.time(); C=Counter(); ex=[]
    if mode=='ex': src=['L?_oANyZLdI]bY','L?_oANycyZTe[i']
    elif mode[0]=='r':
        n=int(mode[1:]); random.seed(n+100)
        def gen():
            while 1:
                G=[[0]*n for _ in range(n)]
                for i,j in combinations(range(n),2): G[i][j]=G[j][i]=random.randint(0,1)
                yield G
        src=gen()
    else:
        src=[l.split()[2] for l in open('n'+mode+'.txt' if mode!='10' else 'n10.'+sys.argv[3]) if l.split()[1]=='1']
        if int(mode)>8: random.seed(1); random.shuffle(src)
    for g in src:
        if time.time()-t0>lim: break
        G=dec(g) if isinstance(g,str) else g; c,wr=ctrl(G)
        if not c: continue
        if len(fmpz_mat(G).charpoly().factor()[1])==1: C['irreducible']+=1; continue
        r=analyse(G,wr); C['reducible']+=1; C['simple condition holds']+=r[1]; C['with mates']+=r[2]>0; C['other labelled H']+=r[3]>0
        assert not (r[1] and r[3])
        if r[2]: ex.append((r,g))
    print(mode,dict(C),ex[:2],round(time.time()-t0,1),'s')
