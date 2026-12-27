"""Compare with Wang-Xu 2007, p.157: two factors, Q=E1-E2; if Q is not (after permutation) diag(Q1,Q2) with both blocks non-diagonal, G is reconstructible.
t07: at most one component of the graph {ij: E1(i,j)!=0} has more than one vertex.  eonly: rank certificate using only sum p_k E_k(i,j)=0 (no 0/1 condition)."""
import sys,time
from ranklib import *
def t07(E,n):
    seen=set(); big=0
    for r in range(n):
        if r in seen: continue
        st=[r];comp={r}
        while st:
            x=st.pop()
            for y in range(n):
                if y not in comp and y!=x and E[0][x][y]: comp.add(y);st.append(y)
        seen|=comp; big+=len(comp)>1
    return big<=1
def eonly(E,n,m):
    N=[[k for k in range(m) if E[k][i][i]] for i in range(n)]; idx={}
    for i in range(n):
        for k in N[i]: idx[i,k]=len(idx)
    rows=[]
    for i in range(n):
        for j in range(i):
            c=[k for k in N[i] if k in N[j]]
            if len(c)<2: continue
            if any(sum(x*E[k][i][j] for x,k in zip((1,)+sg,c))%P==0 for sg in product((1,-1),repeat=len(c)-1) if -1 in sg): continue
            v=[(1<<idx[i,k])|(1<<idx[j,k]) for k in c]; rows+=[v[0]^x for x in v[1:]]
    b=red(rows); adj={}
    for (i,k),t in idx.items(): adj.setdefault(('v',i),[]).append((('f',k),t)); adj.setdefault(('f',k),[]).append((('v',i),t))
    path={}
    for r in adj:
        if r in path: continue
        path[r]=0; st=[r]
        while st:
            x=st.pop()
            for y,t in adj[x]:
                if y not in path: path[y]=path[x]^(1<<t); st.append(y)
    return all(add(b,path['v',i]^path['f',k]^(1<<t)) for (i,k),t in idx.items())
def one(G):
    phi=fmpz_mat(G).charpoly(); fs=phi.factor()[1]; m=len(fs)
    if m==1 or any(e>1 for _,e in fs): return None
    n=len(G); E,B=blocks(G,fs,phi); ok,info=cert(G,fs,phi); e=eonly(E,n,m); o=t07(E,n) if m==2 else None
    return m,ok,e,o
if __name__=='__main__':
    n=sys.argv[1]; part=int(sys.argv[2]); tot=int(sys.argv[3]); C=Counter(); t0=time.time()
    f=f'n10.{part%4}' if n=='10' else f'n{n}.txt'; q=part//4 if n=='10' else part; T=tot//4 if n=='10' else tot
    for r,l in enumerate(open(f)):
        w=l.split()
        if r%T!=q or w[1]!='1': continue
        x=one(dec(w[2]))
        if x: C[x]+=1
    for k,v in sorted(C.items(),key=str): print(n,part,*k,v)
    print('#',n,part,round(time.time()-t0),'s')
