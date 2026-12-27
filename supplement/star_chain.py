"""Matched pair: root + w0 leaves of weight 1 + either a STAR of l leaves (weights mu_j) or the CHAIN with the same response.
Chain found exactly (Cauer continued fraction): level i has S_i equal vertices, total conductance k_i to level i-1.
Each class of equal vertices is one coordinate. c=1."""
import sys,math,numpy as np
from fractions import Fraction as F
from scipy.integrate import solve_ivp
def padd(a,b):
    n=max(len(a),len(b));r=[F(0)]*n
    for i,x in enumerate(a):r[i]+=x
    for i,x in enumerate(b):r[i]+=x
    while len(r)>1 and r[-1]==0:r.pop()
    return r
def pmul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def chain(mu):
    num,den=[F(0)],[F(1)]
    for m in mu:num,den=padd(pmul(num,[F(m),F(1)]),pmul(den,[F(0),F(m)])),pmul(den,[F(m),F(1)])
    out=[]
    while any(num):
        k=num[-1]/den[-1];assert len(num)==len(den) and k>0         # value at infinity
        r=padd(den,[-x/k for x in num])                              # 1/F-1/k = r/num ; its inverse = S s + F2
        S=num[-1]/r[-1];assert len(num)==len(r)+1 and S>0
        num=padd(num,pmul([F(0),-S],r));den=r;out.append((k,S))
    return out
def system(kind,mu,w0):
    l=len(mu);n=l+2;A=np.zeros((n,n))        # u'=A u -u+u^2 ; 0 root,1 reservoir
    def join(i,j,k,si,sj):A[i,j]+=k/si;A[i,i]-=k/si;A[j,i]+=k/sj;A[j,j]-=k/sj
    join(0,1,w0,1,w0)
    if kind=='star':
        for i,m in enumerate(mu):join(0,2+i,m,1,1)
    else:
        ch=chain(mu);p,sp=0,1
        for i,(k,S) in enumerate(ch):join(p,2+i,float(k),sp,float(S));p,sp=2+i,float(S)
    return A
def runs_away(A,a):
    n=len(A);B=A-np.eye(n);d=-np.diag(A)
    lo=lambda t,u:u.max()-.9999999;hi=lambda t,u:(u/(1+d)).max()-1-1e-9
    lo.terminal=hi.terminal=True;u=np.zeros(n);u[0]=a
    if hi(0,u)>0:return True
    s=solve_ivp(lambda t,u:B@u+u*u,(0,1e4),u,method='Radau',rtol=1e-8,atol=1e-11,events=(lo,hi),jac=lambda t,u:B+2*np.diag(u),first_step=1e-4/(d.max()+a))
    assert s.status==1,s.message
    return len(s.t_events[1])>0
def theta(A):
    lo,hi=1.,1-A[0,0]
    for _ in range(17):
        m=math.sqrt(lo*hi) if hi/lo>1.5 else (lo+hi)/2
        if runs_away(A,m):hi=m
        else:lo=m
    return (lo+hi)/2
if __name__=='__main__':
    l,R=map(int,sys.argv[1:]);mu=[R**j for j in range(1,l+1)];w0=R**(l+1)
    X,Y=system('star',mu,w0),system('chain',mu,w0);e=np.eye(l+2)
    dev=max(abs(np.linalg.inv(s*e-X)[0,0]/np.linalg.inv(s*e-Y)[0,0]-1) for s in np.logspace(-2,(l+2)*math.log10(R),40))
    g=np.linalg.inv(e-X)[0,0];b=1.
    for _ in range(l):b=1-math.exp(-b)
    a,z=theta(X),theta(Y);print(f'l={l} R={R} response mismatch {dev:.1e} | threshold/w0 star {a/w0:.4f} chain {z/w0:.4f} | RATIO {a/z:.3f} | limit predicted {(1-math.exp(-1))/b:.3f} | theta*G star {a*g:.3f} chain {z*g:.3f}',flush=True)
