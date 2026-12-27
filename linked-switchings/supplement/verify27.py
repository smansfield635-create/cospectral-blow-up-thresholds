"""Exact, independent check (rational arithmetic only; no code shared with three.py/pairwise.py except graph generator for part 2)."""
from flint import fmpz_mat,fmpq_mat,fmpq,fmpz_poly,fmpq_poly
import subprocess,random,itertools
def dec(g):
    n=ord(g[0])-63; b=[(ord(c)-63)>>(5-i)&1 for c in g[1:] for i in range(6)]; G=[[0]*n for _ in range(n)]; t=0
    for j in range(n):
        for i in range(j): G[i][j]=G[j][i]=b[t]; t+=1
    return G
cp=lambda M:fmpz_mat(M).charpoly()
dl=lambda M,i:[[x for b,x in enumerate(r) if b!=i] for a,r in enumerate(M) if a!=i]
def same(G,H): return cp(G)==cp(H) and all(cp(dl(G,i))==cp(dl(H,i)) for i in range(len(G)))
def canon(g): return subprocess.run(['nauty-labelg','-qg'],input=g+'\n',capture_output=True,text=True).stdout.strip()
def ev(p,A,n):  # p(A), fmpq_poly
    R=fmpq_mat(n,n); I=fmpq_mat(n,n,[int(i==j) for i in range(n) for j in range(n)])
    for c in reversed(p.coeffs()): R=R*A+I*c
    return R
def analyse(g):
    G=dec(g); n=len(G); A=fmpq_mat(fmpz_mat(G)); phi=cp(G); fs=[f for f,_ in phi.factor()[1]]; q=fmpq_poly
    res=[]; Es=[]
    for f in fs:
        co=q(phi)//q(f); d,s,t=co.xgcd(q(f)); E=ev(s*co/d.coeffs()[0],A,n); assert E*E==E and E*A==A*E and E.transpose()==E; Es.append(E)
        Z=A-A*E*2; par=list(range(n))
        def find(x):
            while par[x]!=x: x=par[x]
            return x
        for i in range(n):
            for j in range(i):
                if E[i,j]!=0 or Z[i,j] not in (0,1,-1): par[find(i)]=find(j)
        comps={}
        for i in range(n): comps.setdefault(find(i),[]).append(i)
        nontriv=[c for c in comps.values() if any(E[i,i] not in (0,1) for i in c)]
        res.append((f.degree(),len(nontriv)))
    assert sum((e for e in Es[1:]),Es[0])==fmpq_mat(fmpz_mat([[int(i==j) for j in range(n)] for i in range(n)]))
    W=[]; v=fmpz_mat(n,1,[1]*n)
    for _ in range(n): W.append([int(v[i,0]) for i in range(n)]); v=fmpz_mat(G)*v
    return n,sum(map(sum,G))//2,[str(f) for f in fs],'(degree, components that could be switched alone; <=1 means none):',res,'walk rank',fmpz_mat(W).rank()
g,h='Z?~vfbu}fr}mKHWEwAs`RBo{NBw]Fg]FsN{EB~AV_Fe]?^_~tZfU_AFlaxfo','Z?~vf_EA_R_mNxZuxys~R{NBo{N`wN`wVoBu{?}O^wE@~`_~tZfU_AFlaxfo'
print('same data',same(dec(g),dec(h)),'isomorphic',canon(g)==canon(h)); print(analyse(g)); print(analyse(h)[3:])
c='L?_oANyZLdI]bY'; print('control, 13-vertex single switching:',analyse(c)[3:])
# part 2: explicit rule on random members of the design, any number of factors, repeated roots allowed
import sys; sys.argv=["x","1","1"]
from linked2 import make
random.seed(99); ok=0; tot=0; im=0
def rule(G,n):
    H=[r[:] for r in G]; r1,r2,c1,c2=[range(4*i,4*i+4) for i in range(4)]
    def s(i,j,x): H[i][j]=H[j][i]=x
    for i in r1:
        for j in c1: s(i,j,0)
    for i in r2:
        for j in c2: s(i,j,1)
    for v in range(16,n):
        for P,Q in((r1,r2),(c1,c2)):
            a,b=sum(G[v][i] for i in P),sum(G[v][i] for i in Q)
            if {a,b}=={0,4}:
                for i in P: s(v,i,1-G[v][i])
                for i in Q: s(v,i,1-G[v][i])
    return H
G=dec(g); print('rule gives this mate',rule(G,27)==dec(h))
for _ in range(1500):
    G,n=make(); H=rule(G,n); tot+=1; ok+=same(G,H)
print('rule keeps all data:',ok,'of',tot)
