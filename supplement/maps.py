"""Runaway model on real maps. Rule fixed before running: vertices of one map 'look the same' if G_c AND G_{c/2} agree within 1%;
report largest threshold ratio among such pairs, and among all pairs. c = f * mean weighted degree, f in .001 .01 .1 1."""
import sys,time,numpy as np
sys.path.insert(0,'.')
from load_map import load
from threshold import ignites
f,mode,budget=sys.argv[1],sys.argv[2],float(sys.argv[3]);T=time.time()
E=load(f) if f.endswith('.m') else [(*l.split()[1:3],1) for l in open(f) if l.strip()]
V=sorted({x for e in E for x in e[:2]},key=int);ix={v:i for i,v in enumerate(V)};n=len(V);W=np.zeros((n,n))
for a,b,w in E:
    if a!=b:
        i,j=ix[a],ix[b];W[i,j]+=float(w);W[j,i]=W[i,j]
if mode=='equal':W=(W!=0)*1.
if (W<0).any():print(f.split('/')[-1],mode,'has negative line strengths: model does not apply');sys.exit()
W/=W.sum()/n;L=np.diag(W.sum(1))-W                 # mean degree 1
rng=np.random.default_rng(0);order=rng.permutation(n)
for k,fr in enumerate((.001,.01,.1,1)):
    G1=np.diag(np.linalg.inv(L+fr*np.eye(n)));G2=np.diag(np.linalg.inv(L+fr/2*np.eye(n)));R=[]
    for v in order:
        if time.time()-T>budget*(k+1)/4 and len(R)>7:break
        lo,hi=max(fr,np.sqrt(2*fr/G2[v])),2/G2[v]*1.0001;win=hi/lo
        while hi/lo>1.003:
            m=(lo*hi)**.5
            if ignites(L,fr,v,m):hi=m
            else:lo=m
        R.append((v,(lo*hi)**.5,win))
    v=np.array([r[0] for r in R]);t=np.array([r[1] for r in R]);best=(1,None);pairs=0
    for i in range(len(v)):
        for j in range(i):
            if max(abs(np.log(G1[v[i]]/G1[v[j]])),abs(np.log(G2[v[i]]/G2[v[j]])))<.01:
                pairs+=1;q=max(t[i]/t[j],t[j]/t[i])
                if q>best[0]:best=(q,(V[v[i]],V[v[j]]))
    x=t*G2[v]/2
    print(f"{f.split('/')[-1]:11s} {mode:6s} loss {fr:<6} tested {len(v):3d}/{n} | look-alike pairs {pairs:4d}, largest gap {best[0]:.3f} {best[1]} | all pairs gap {t.max()/t.min():6.2f} | threshold/ceiling {x.min():.3f}-{x.max():.3f}",flush=True)
