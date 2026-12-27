"""Exact integer example of the strengthened matching: full Laplacian spectrum and root-deleted spectrum equal."""
from fractions import Fraction as F
from math import lcm
from star_chain import chain
import sympy as sp
def build(groups,links,Lam,complete=True):          # groups: sizes; links (i,j,edge weight): complete joins
    st=[sum(groups[:i]) for i in range(len(groups))];n=sum(groups);W=[[F(0)]*n for _ in range(n)];ext=[F(0)]*len(groups)
    for i,j,w in links:
        ext[i]+=w*groups[j];ext[j]+=w*groups[i]
        for a in range(groups[i]):
            for b in range(groups[j]):W[st[i]+a][st[j]+b]=W[st[j]+b][st[i]+a]=w
    for i,g in enumerate(groups):
        if g>1 and complete:
            assert Lam>ext[i]
            for a in range(g):
                for b in range(g):
                    if a!=b:W[st[i]+a][st[i]+b]=(Lam-ext[i])/g
    return [[sum(W[i]) if i==j else -W[i][j] for j in range(n)] for i in range(n)]
def cp(M):
    n=len(M);B=[[F(int(i==j)) for j in range(n)] for i in range(n)];c=[F(1)]
    for k in range(1,n+1):
        T=list(zip(*B));B=[[sum(x*y for x,y in zip(r,t) if x) for t in T] for r in M];t=sum(B[i][i] for i in range(n));c.append(-t/k)
        for i in range(n):B[i][i]+=c[-1]
    return c
for mu,w0 in (((2,4),3),((2,5),4),((2,3,7),2)):
    ch=chain(mu);m=lcm(*[S.denominator for _,S in ch]);S=[1]+[int(S*m) for _,S in ch];k=[c*m for c,_ in ch]
    if sum(S)+w0>60:print(mu,'skip order',sum(S)+w0,S);continue
    X=([1,w0]+[m]*len(mu),[(0,1,F(1))]+[(0,2+i,F(u)) for i,u in enumerate(mu)])
    Y=([1,w0]+S[1:],[(0,1,F(1))]+[(0 if i==0 else 1+i,2+i,k[i]/(S[i]*S[i+1])) for i in range(len(mu))])
    Lam=F(200);A,B=build(*X,Lam),build(*Y,Lam);d=lambda M:[r[1:] for r in M[1:]]
    print('mu',mu,'order',len(A),len(B),'group sizes',X[0],Y[0],'full spectra equal',cp(A)==cp(B),'root-deleted equal',cp(d(A))==cp(d(B)),'control, no internal edges, spectra equal:',cp(build(*X,Lam,False))==cp(build(*Y,Lam,False)))
