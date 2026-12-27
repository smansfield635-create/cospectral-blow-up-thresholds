"""Ignition threshold theta for u'=-Lu-cu+u^2 started at one vertex, against data that matched vertices share.
G=((L+c)^-1)_vv.  usage: ign.py family"""
import sys,numpy as np,subprocess
from scipy.integrate import solve_ivp
def lap(n,E):
    L=np.zeros((n,n))
    for a,b in E:L[a,a]+=1;L[b,b]+=1;L[a,b]-=1;L[b,a]-=1
    return L
def ignites(L,c,v,a):
    d=np.diag(L);n=len(L);M=L+c*np.eye(n);u0=np.zeros(n);u0[v]=a
    lo=lambda t,u:u.max()-c*.999999;hi=lambda t,u:(u-c-d).max()-1e-9
    lo.terminal=hi.terminal=True
    if u0.max()<=c:return False
    if a>c+d[v]:return True
    s=solve_ivp(lambda t,u:u*u-M@u,(0,1e7),u0,method='LSODA',rtol=1e-7,atol=1e-12,events=(lo,hi),jac=lambda t,u:2*np.diag(u)-M)
    return len(s.t_events[1])>0
def theta(L,c,v,k=16):
    lo,hi=c,c+L[v,v]
    for _ in range(k):
        m=(lo*hi)**.5
        if ignites(L,c,v,m):hi=m
        else:lo=m
    return (lo*hi)**.5
def G(L,c,v):return np.linalg.inv(L+c*np.eye(len(L)))[v,v]
def graphs(n):
    for g in subprocess.run(['nauty-geng','-cq',str(n)],capture_output=True,text=True).stdout.split():
        b=[(ord(x)-63)>>i&1 for x in g[1:] for i in range(5,-1,-1)];E=[];k=0
        for j in range(n):
            for i in range(j):
                if b[k]:E.append((i,j))
                k+=1
        yield n,E,g
def torus(m,dim):
    import itertools
    P=list(itertools.product(range(m),repeat=dim));ix={p:i for i,p in enumerate(P)}
    E={tuple(sorted((ix[p],ix[p[:k]+((p[k]+1)%m,)+p[k+1:]]))) for p in P for k in range(dim)}
    return len(P),sorted(E)
if __name__=='__main__':
    f=sys.argv[1];J=[]
    if f=='small':J=[(f'{n}:{g}',lap(n,E),v) for n in (3,4,5) for _,E,g in graphs(n) for v in range(n)]
    if f=='star':
        for d in (3,10,40,100):
            L=lap(d+1,[(0,i) for i in range(1,d+1)]);J+=[(f'star{d} hub',L,0),(f'star{d} leaf',L,1)]
        for m in (10,50):J.append((f'K{m}',lap(m,[(i,j) for i in range(m) for j in range(i)]),0))
        for m in (10,40):J.append((f'lollipop{m} tip',lap(m+3,[(i,j) for i in range(m) for j in range(i)]+[(0,m),(m,m+1),(m+1,m+2)]),m+2))
    if f=='lattice':
        for m,k in((60,1),(9,2),(15,2),(6,3)):J.append((f'torus{m}^{k}',lap(*torus(m,k)),0))
        E=[((i-1)//2,i) for i in range(1,127)];J+=[('bintree root',lap(127,E),0),('bintree leaf',lap(127,E),126)]
        E=[(i,i+1) for i in range(60)];J+=[('path end',lap(61,E),0)]
    R=[]
    for nm,L,v in J:
        for c in (.001,.03,1,10):
            t=theta(L,c,v);R.append((t*G(L,c,v),nm,v,c,t))
    R.sort();print(f,len(R),'theta*G: min',R[:3],'max',R[-3:])
    if f!='small':
        for r in sorted(R,key=lambda r:(r[1],r[3])):print('  %-16s c=%-6g theta=%-9.4g theta*G=%.3f'%(r[1],r[3],r[4],r[0]))
