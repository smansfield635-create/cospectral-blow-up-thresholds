"""Welded double switching. Cells r1,r2,c1,c2,NN of size t=4 and NP,PN of size 2, plus extras. See RESULT note."""
import sys,time,random
from three import *
from mates_util import can,enc
seed,lim=int(sys.argv[1]),float(sys.argv[2]); random.seed(seed); T=4; h=.5
size=dict(r1=T,r2=T,c1=T,c2=T,NN=T,NP=T//2,PN=T//2)
def make():
    ch=random.choice; a,a2=ch([(0,h),(h,0)]); b,b2=1-a,1-a2; gm=ch([0,h])
    k=ch(range(0,6)); cells={}; n=0
    for c,s in size.items(): cells[c]=list(range(n,n+s)); n+=s
    n0=n; n+=k; G=[[0]*n for _ in range(n)]
    def put(x,y,d):
        X,Y=cells[x],cells[y]; l,m=len(X),len(Y)
        if x==y:
            if d==h:
                p=random.sample(X,l); E=[(p[0],p[1])] if l==2 else [(p[i],p[(i+1)%l]) for i in range(l)]
                for i,j in E: G[i][j]=G[j][i]=1
            return
        for _ in range(1000):   # random biregular block
            M=[[0]*m for _ in range(l)]
            for i in range(l):
                for j in random.sample(range(m),int(d*m)): M[i][j]=1
            if all(sum(M[i][j] for i in range(l))==d*l for j in range(m)): break
        else: raise Exception
        for i in range(l):
            for j in range(m):
                if M[i][j]: G[X[i]][Y[j]]=G[Y[j]][X[i]]=1
    for x,y,d in [('r1','r1',a),('r2','r2',a),('r1','r2',b),('c1','c1',a2),('c2','c2',a2),('c1','c2',b2),('r1','c1',1),('r1','c2',h),('r2','c1',h),('r2','c2',0),
      ('r1','NN',0),('r2','NN',1),('r1','NP',0),('r2','NP',1),('r1','PN',1),('r2','PN',0),
      ('c1','NN',0),('c2','NN',1),('c1','NP',1),('c2','NP',0),('c1','PN',0),('c2','PN',1),
      ('NN','NN',h),('NN','NP',h),('NN','PN',h),('NP','PN',gm),('NP','NP',gm),('PN','PN',gm)]: put(x,y,d)
    for p in range(n0,n):
        while 1:
            g,hh=ch([0,h,h,1]),ch([0,h,h,1]); nn=(g+hh)*T/2; df=(hh-g)*T/2
            opts=[(x,y) for x in range(3) for y in range(3) if x-y==df]
            if nn<=T and opts: break
        x,y=ch(opts)
        for c,q in(('r1',g*T),('r2',g*T),('c1',hh*T),('c2',hh*T),('NN',nn),('NP',x),('PN',y)):
            for i in random.sample(cells[c],int(q)): G[p][i]=G[i][p]=1
        for q in range(n0,p):
            if random.random()<h: G[p][q]=G[q][p]=1
    return G,n
if __name__=='__main__':
    t0=time.time(); C=Counter(); best=None
    while time.time()-t0<lim:
        G,n=make(); C['tried']+=1; fs=fmpz_mat(G).charpoly().factor()[1]
        if any(x>1 for _,x in fs): C['repeated']+=1; continue
        m=len(fs); C['m',m]+=1
        if m!=3: continue
        X,al,si,cp=study(G); g0=frozenset((i,j) for i in range(n) for j in range(i+1,n) if G[i][j])
        c0=can([enc(g0,n)])[0]; mates=sorted(set(can([enc(x,n) for x in al]))-{c0}) if al else []
        C['m3','H',len(al),'single',len(si),'mates',len(mates)]+=1
        if al and not si and mates and (best is None or n<best[0]): best=(n,enc(g0,n),enc(next(iter(al)),n),[str(f) for f,_ in fs])
    print(seed,sorted(C.items(),key=str),best,flush=True)
