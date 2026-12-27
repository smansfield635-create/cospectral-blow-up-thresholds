"""Condition: join i,j if no proper nonempty set K of irreducible factors has sum_K E_k(i,j)=0. If the graph of joined pairs is connected, the graph is reconstructible.
Projections computed exactly modulo a prime p > 2^30 (certifies 'nonzero' rigorously provided denominators are units mod p)."""
import sys,random,subprocess,time
from itertools import combinations
from flint import fmpz_mat, nmod_mat, nmod_poly, fmpz_poly
P=2305843009213693951
def dec(s):
    n=ord(s[0])-63; b=''.join(format(ord(c)-63,'06b') for c in s[1:]); A=[[0]*n for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j): A[i][j]=A[j][i]=int(b[k]); k+=1
    return A
def test(G):
    n=len(G); phi=fmpz_mat(G).charpoly(); fs=phi.factor()[1]
    if any(e>1 for _,e in fs): return None
    m=len(fs)
    if m==1: return 1,True
    A=nmod_mat(n,n,[x for r in G for x in r],P); I=nmod_mat(n,n,[int(i==j) for i in range(n) for j in range(n)],P)
    pw=[I]
    for _ in range(n-1): pw.append(pw[-1]*A)
    q=lambda f:nmod_poly([int(c)%P for c in f.coeffs()],P)
    ph=q(phi); E=[]
    for f,_ in fs:
        g=ph//q(f); d,s,t=q(f).xgcd(g); assert d==nmod_poly([1],P)
        e=(t*g)%ph; M=I*0
        for k,c in enumerate(e.coeffs()): M+=pw[k]*c
        E.append(M)
    par=list(range(n))
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    for i,j in combinations(range(n),2):
        if fd(i)==fd(j): continue
        v=[int(M[i,j]) for M in E]
        # subsets containing factor 0, proper
        if all((v[0]+sum(v[k] for k in range(1,m) if K>>(k-1)&1))%P for K in range(2**(m-1)-1)): par[fd(i)]=fd(j)
    return m,len({fd(x) for x in range(n)})==1
def ctrl(G):
    n=len(G); v=[1]*n; c=[v]
    for _ in range(n-1): v=[sum(a*x for a,x in zip(r,v)) for r in G]; c.append(v)
    return fmpz_mat(c).rank()==n
from collections import Counter
mode=sys.argv[1]; t0=time.time(); C=Counter(); bad=[]
if mode in('6','7','8'): src=[l.split()[2] for l in open('n'+mode+'.txt') if l.split()[1]=='1']
elif mode in ('9','10'):
    f='n9.txt' if mode=='9' else 'n10.0'
    src=[l.split()[2] for l in open(f) if l.split()[1]=='1']; random.seed(1); random.shuffle(src)
elif mode=='ex': src=['L?_oANyZLdI]bY','L?_oANycyZTe[i']
else:
    n=int(mode[1:]); random.seed(n)
    def gen():
        while 1:
            G=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2): G[i][j]=G[j][i]=random.randint(0,1)
            if ctrl(G): yield G
    src=gen()
for s in src:
    if time.time()-t0>40: break
    G=dec(s) if isinstance(s,str) else s; r=test(G); assert r
    C[(min(r[0],5),r[1])]+=1
    if not r[1] and len(bad)<3 and isinstance(s,str): bad.append(s)
tot=sum(C.values()); ok=sum(v for k,v in C.items() if k[1]); red=sum(v for k,v in C.items() if k[0]>1); okr=sum(v for k,v in C.items() if k[0]>1 and k[1])
print(mode,'tested',tot,'certified',ok,'| reducible',red,'certified',okr,'|',sorted(C.items()),bad)
