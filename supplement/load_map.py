"""Exact look (exploratory, after the fact): what does each single vertex of a real network map distinguish?
Recordings (M^s)_{rj}, s<n, computed modulo two 61-bit primes; equal in both = treated as equal.
usage: theorem_on_real_maps.py file..."""
import re,sys
from collections import Counter,defaultdict
from fractions import Fraction
from decimal import Decimal
P=((1<<61)-1,2305843009213693921)
def load(f):
    t=open(f).read()
    if f.endswith('.m'):
        b=re.search(r'mpc\.branch\s*=\s*\[(.*?)\];',t,re.S)[1];E=[]
        for l in b.split('\n'):
            x=l.split('%')[0].replace(';',' ').split()
            if len(x)>10 and float(x[10])>0 and Decimal(x[3])!=0:E.append((x[0],x[1],1/Fraction(Decimal(x[3]))))
        return E
    return [(*l.split()[:2],Fraction(1)) for l in t.split('\n') if len(l.split())>=2]
def analyse(name,E,kind,drop=None):
    V=sorted({v for e in E for v in e[:2]});ix={v:i for i,v in enumerate(V)};n=len(V);W=defaultdict(Fraction)
    for a,b,w in E:
        if a!=b:W[tuple(sorted((ix[a],ix[b])))]+=w
    if kind!='Laplacian, real line strengths':W={k:Fraction(1) for k in W}
    rows=[]
    for r in range(n):
        R=[()]*n;D=[()]*n
        for p in P:
            N=[[] for _ in range(n)];d=[0]*n
            for (a,b),w in W.items():
                q=w.numerator*pow(w.denominator,-1,p)%p;N[a].append((b,q));N[b].append((a,q));d[a]+=q;d[b]+=q
            v=[0]*n;v[r]=1
            for s in range(n):
                R=[R[i]+(v[i],) for i in range(n)]
                if kind=='adjacency':v=[sum(q*v[j] for j,q in N[i])%p for i in range(n)]
                else:v=[(d[i]*v[i]-sum(q*v[j] for j,q in N[i]))%p for i in range(n)]
        c=Counter(R);rows.append((len(c),R[r],[tuple(V[i] for i in range(n) if R[i]==k) for k,m in c.items() if m>1]))
    cnt=[x[0] for x in rows];G=defaultdict(list)
    for i,x in enumerate(rows):G[x[1]].append(i)
    m=[g for g in G.values() if len(g)>1];dif=[g for g in m if len({cnt[i] for i in g})>1]
    hid=Counter(k for x in rows for k in x[2])
    print(f'{name:10s} {kind:32s} n={n:3d} lines={len(W):3d} told apart: min {min(cnt)} median {sorted(cnt)[n//2]} max {max(cnt)}; see all: {cnt.count(n)}/{n}; matched vertex groups {len(m)}, of these with different sight {len(dif)}')
    print('     sets hidden from most vertices:',hid.most_common(4));
    for g in dif[:3]:print('     DIFFERENT:',[(V[i],cnt[i]) for i in g])
if __name__=='__main__':
    for f in sys.argv[1:]:
        E=load(f);nm=f.split('/')[-1]
        for k in ('Laplacian','adjacency')+(('Laplacian, real line strengths',) if f.endswith('.m') else ()):analyse(nm,E,k)
