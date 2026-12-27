"""Core = the 44-vertex example without vertices 24-26 and 43 (40 vertices). Add k new vertices whose neighbourhoods are orthogonal to K1, K2;
edges among them free. Data equality then follows from the general theorem; here we count 3 factors / controllable / no single switching / isomorphic."""
import sys,time,random
from three import *; from mates_util import *; from flint import fmpz_mat
seed,lim=int(sys.argv[1]),float(sys.argv[2]); random.seed(seed); ch=random.choice
g0=open('g44.txt').read().split()[0]; G0=dec(g0); keep=[v for v in range(44) if v not in(24,25,26,43)]; B=[[G0[i][j] for j in keep] for i in keep]
A=fmpz_mat(B); vec=[]
for a in(0,8):
    v=fmpz_mat(40,1,[1 if a<=i<a+4 else -1 if a+4<=i<a+8 else 0 for i in range(40)])
    for t in range(4): vec.append([int(x) for x in v.entries()]); v=A*v
print('core: rank of Krylov spaces',fmpz_mat(vec[:4]).rank(),fmpz_mat(vec[4:]).rank(),'K1 ortho K2',all(sum(x*y for x,y in zip(a,b))==0 for a in vec[:4] for b in vec[4:]))
W=[vec[0],vec[1],vec[2],vec[4],vec[5],vec[6]]
def nb():
    while 1:
        x=ch([0,2,2,2,4]); y=ch([0,2,2,2,4]); r=[0]*40
        def put(rg,c):
            for i in random.sample(list(rg),c): r[i]=1
        put(range(0,4),x);put(range(4,8),x);put(range(8,12),y);put(range(12,16),y)
        for rg in(range(16,20),range(20,22),range(22,24),range(24,28),range(28,32),range(32,36),range(36,40)): put(rg,random.randint(0,len(rg)))
        for _ in range(1):
            if all(sum(a*b for a,b in zip(r,w))==0 for w in W): return r
C=Counter(); t0=time.time(); best=None
while time.time()-t0<lim:
    k=random.randint(0,5) if C['tried'] else 0; n=40+k; G=[r+[0]*k for r in B]+[[0]*n for _ in range(k)]
    for p in range(40,n):
        for i,x in enumerate(nb()): G[p][i]=G[i][p]=x
        for q in range(40,p): G[p][q]=G[q][p]=random.randint(0,1)
    C['tried']+=1; fs=fmpz_mat(G).charpoly().factor()[1]
    if any(e>1 for _,e in fs): C[k,'repeated']+=1; continue
    m=len(fs); c=bool(ctrl(G)[0])
    if m!=3: C['m',m]+=1; continue
    X,al,si,cp=study(G); ms=set()
    gg=enc(frozenset((i,j) for i in range(n) for j in range(i+1,n) if G[i][j]),n)
    if al: ms=set(can([enc(h,n) for h in al]))-set(can([gg]))
    C[n,'3 factors','ctrl' if c else 'not ctrl','H',len(al),'single',len(si),'mates',len(ms)]+=1
    if c and ms and not si and (best is None or n<best[0]): best=(n,gg,enc(next(iter(al)),n),[str(f) for f,_ in fs])
print(seed,sorted(C.items(),key=str),best,flush=True)
