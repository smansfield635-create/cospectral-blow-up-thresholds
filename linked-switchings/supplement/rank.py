"""Rank form: M = rigid-pair equations, C = cycle basis of the vertex-factor support graph. Certificate: rank[M;C]=rank M over GF(2).
Compared on every graph with the first form (solution space inside {d_i+c_k}). Exact pairwise search only where the certificate fails."""
import sys,time,random
from pairwise import *
def red(rows):
    b={}
    for r in rows:
        while r:
            h=r.bit_length()
            if h in b: r^=b[h]
            else: b[h]=r;break
    return b
def add(b,r):
    while r:
        h=r.bit_length()
        if h not in b: return False
        r^=b[h]
    return True
def cert(G,fs,phi):
    n=len(G); m=len(fs); E,B=blocks(G,fs,phi); N=[[k for k in range(m) if E[k][i][i]] for i in range(n)]
    idx={}
    for i in range(n):
        for k in N[i]: idx[i,k]=len(idx)
    rows=[]; nr=0; mc=0
    for i in range(n):
        for j in range(i):
            c=[k for k in N[i] if k in N[j]]; mc=max(mc,len(c)); plus=minus=other=False
            for sg in product((1,-1),repeat=len(c)):
                if sum(x*E[k][i][j] for x,k in zip(sg,c))%P==0 and sum(x*B[k][i][j] for x,k in zip(sg,c))%P in(0,1):
                    if -1 not in sg: plus=True
                    elif 1 not in sg: minus=True
                    else: other=True;break
            if other or not c: continue
            nr+=1; v=[(1<<idx[i,k])|(1<<idx[j,k]) for k in c]
            rows+=[v[0]^x for x in v[1:]]
            if not minus: rows.append(v[0])
    b=red(rows)
    # cycle basis from a spanning forest of the bipartite support graph; path[x]= edge mask from root
    adj={}
    for (i,k),t in idx.items(): adj.setdefault(('v',i),[]).append((('f',k),t)); adj.setdefault(('f',k),[]).append((('v',i),t))
    path={}
    for r in adj:
        if r in path: continue
        path[r]=0; st=[r]
        while st:
            x=st.pop()
            for y,t in adj[x]:
                if y not in path: path[y]=path[x]^(1<<t); st.append(y)
    cyc=[path['v',i]^path['f',k]^(1<<t) for (i,k),t in idx.items()]; cyc=[c for c in cyc if c]
    ok=all(add(b,c) for c in cyc)
    # first form
    triv=[sum(1<<idx[i,k] for k in N[i]) for i in range(n)]+[sum(1<<idx[i,k] for i in range(n) if k in N[i]) for k in range(m)]
    tb=list(red(triv).values()); lin=[sum(((bin(r&t).count('1')&1)<<a) for a,t in enumerate(tb)) for r in b.values()]
    old=(len(idx)-len(b)==len(tb)-len(red(lin))); assert old==ok
    return ok,(len(idx),nr,len(b),len(red(list(b.values())+cyc)),mc)
def main():
    mode=sys.argv[1]; lim=float(sys.argv[2]); part=int(sys.argv[3]) if len(sys.argv)>3 else None
    C=Counter(); bad=[]; t0=time.time(); full=True
    def src():
        if mode=='ex': yield from ('L?_oANyZLdI]bY','L?_oANycyZTe[i')
        elif mode=='58': yield from (l.split()[2] for l in open('pairs.txt'))
        elif mode[0]=='r':
            n=int(mode[1:]); random.seed(1000*n+(part or 0))
            while 1:
                G=[[0]*n for _ in range(n)]
                for i,j in combinations(range(n),2): G[i][j]=G[j][i]=random.randint(0,1)
                yield G
        elif mode=='10': yield from (l.split()[2] for l in open(f'n10.{part}') if l.split()[1]=='1')
        elif mode[0]=='s': yield from (l.split()[2] for l in open(f'n{mode[1:]}.txt'))
        else: yield from (l.split()[2] for r,l in enumerate(open(f'n{mode}.txt')) if l.split()[1]=='1' and (part is None or r%4==part))
    for g in src():
        if time.time()-t0>lim: full=False; break
        G=dec(g) if isinstance(g,str) else g
        if mode[0]=='r' and not ctrl(G)[0]: continue
        phi=fmpz_mat(G).charpoly(); fs=phi.factor()[1]; m=len(fs)
        if any(e>1 for _,e in fs): C['repeated root']+=1; continue
        if m==1: C['m=1']+=1; continue
        ok,info=cert(G,fs,phi); C[f'm={m} tested']+=1; C[f'm={m} pass']+=ok
        if mode=='ex': print(info,ok)
        if not ok:
            mates=None
            if mode[0]!='5' and ctrl(G)[0]: mates=analyse(G,ctrl(G)[1])[2]
            bad.append((m,mates,g if isinstance(g,str) else 'random'))
    print(mode,part,'complete' if full else 'time limit',sorted(C.items()),'FAILS',len(bad),Counter((b[0],b[1]) for b in bad),bad[:8],round(time.time()-t0),'s',flush=True)
main()
