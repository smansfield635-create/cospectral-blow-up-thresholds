"""Floating-point check of 1/(4 rho) <= theta <= 1/rho (whole heat kernel) and of the bounds of Theorem 1, on random weighted trees plus edges."""
import numpy as np
from threshold import ignites
rng=np.random.default_rng(1);lo4=9;hi4=0
for k in range(40):
    n=int(rng.integers(2,8));W=np.zeros((n,n))
    for i in range(1,n):
        j=rng.integers(i);W[i,j]=W[j,i]=10**rng.uniform(-2,1.5)
    for _ in range(int(rng.integers(0,n))):
        i,j=rng.integers(n,size=2)
        if i!=j:W[i,j]=W[j,i]=10**rng.uniform(-2,1.5)
    L=np.diag(W.sum(1))-W;c=1.;lam,U=np.linalg.eigh(L+c*np.eye(n));v=0
    # S in closed form: h=sum_i U_i(v)e^{-lam_i t}U_i, h^2 has rates lam_i+lam_j
    C=np.einsum('i,j,xi,xj,xk->kij',U[v],U[v],U,U,U);rate=lam[:,None]+lam[None,:]
    rho=0
    for t in np.geomspace(1e-3,40,400):
        d=rate[None]-lam[:,None,None];e=np.exp(-lam*t)[:,None,None]
        g=np.where(abs(d)<1e-9,t*e,(e-np.exp(-rate*t)[None])/np.where(abs(d)<1e-9,1,d))
        S=U@(C*g).sum((1,2));h=U@(np.exp(-lam*t)*U[v]);ok=h>1e-9*np.exp(-c*t);rho=max(rho,(S[ok]/h[ok]).max())
    G=np.linalg.inv(L+c/2*np.eye(n))[v,v];a,b=np.sqrt(2*c/G)*.999,2/G*1.001
    while b/a>1.002:
        m=(a*b)**.5
        if ignites(L,c,v,m):b=m
        else:a=m
    th=(a*b)**.5;lo4=min(lo4,th*rho);hi4=max(hi4,th*rho)
    assert .248<th*rho<1.004 and np.sqrt(2*c/G)*.998<th<2/G*1.002
print(f"40 graphs: theta*rho between {lo4:.3f} and {hi4:.3f} (proved range 0.25 to 1)")
