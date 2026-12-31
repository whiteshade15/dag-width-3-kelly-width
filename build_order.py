"""Follows the proof of 'DAG-width <= 3 => Kelly-width <= 3' literally and checks every claim on random digraphs.
usage: python3 build_order.py n seed seconds"""
import sys,random,time
from functools import lru_cache
n,seed,T=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);rng=random.Random(seed)
FULL=(1<<n)-1
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
class G:
    def __init__(s,A):s.A=A;s.win_=lru_cache(None)(s._win);s.ord_={}
    def N(s,X):
        r=0
        for v in bits(X):r|=s.A[v]
        return r&~X
    def reach(s,w,X):
        r=f=1<<w
        while f:
            g=0
            for v in bits(f):g|=s.A[v]
            f=g&X&~r;r|=f
        return r
    def valid(s,R,c):return s.win_(R&~(1<<c))
    def _win(s,X):
        for w in bits(X):
            R=s.reach(w,X)
            if bin(s.N(R)).count('1')>2:return False
            if not any(s.valid(R,c) for c in bits(R)):return False
        return True
    def vis(s,Q,dead):
        r=f=Q
        while f:
            g=0
            for v in bits(f&dead):g|=s.A[v]
            f=g&~r;r|=f
        return r&~dead
    def singles(s,H):
        out=[];sub=H
        while sub:
            N=s.N(sub)
            if N&(N-1)==0 and N&H and s.win_(sub):out.append((sub,N))
            sub=(sub-1)&H
        return out
def one(x):return x&(x-1)==0
def build(g,H):
    """good order of H (list), with |vis|<=2 and property F"""
    if H in g.ord_:return g.ord_[H]
    if not H:return []
    comp={v:g.reach(v,H) for v in bits(H)}
    scc={v:sum(1<<u for u in bits(comp[v]) if comp[u]>>v&1) for v in comp}
    v0=next(v for v in bits(H) if all(not(comp[u]>>v&1) or comp[v]>>u&1 for u in bits(H)))
    S0=scc[v0];Tt=H&~S0;w=v0
    sig=build(g,Tt)
    pre=[0]
    for x in sig:pre.append(pre[-1]|1<<x)
    def goods(Z,a):return [i for i,d in enumerate(pre) if one(g.vis(Z|a,d))]
    pairs=[(Z,a) for Z,a in g.singles(H) if a&Tt and Z&S0]
    ins={}
    if pairs:
        assert all(S0&~Z==0 for Z,a in pairs)
        t,Zs=min((max(goods(Z&Tt,a)),Z) for Z,a in pairs)
        X=g.reach(w,Zs)
    else:t=len(sig);X=g.reach(w,H)
    while True:
        assert S0&~X==0 and bin(g.N(X)).count('1')<=2
        cs=[c for c in bits(X) if g.valid(X,c)]
        c=rng.choice(cs)
        if S0>>c&1:break
        X=g.reach(w,X&~(1<<c))
    e=c;E=1<<e;NX=g.N(X);M0=0;P={}
    for u in bits(S0&~E):
        Y=g.reach(u,X&~E);NY=g.N(Y);assert NY&E and bin(NY).count('1')<=2
        if NY==E:M0|=Y
        else:P[NY&~E]=P.get(NY&~E,0)|Y
    assert M0&Tt==0
    seq=[(0 if not pairs else t,build(g,M0))]
    for a,Pa in P.items():
        o=[x for x in build(g,Pa) if S0>>x&1 and not M0>>x&1]
        if pairs:tg=t;assert one(g.vis(Pa&Tt|a,pre[t]))
        elif a&Tt:tg=goods(Pa&Tt,a)[0]
        else:tg=t;assert one(g.vis(Pa&Tt|a,pre[t]))
        seq.append((tg,o))
    seq.append((t,[e]));res=[]
    for i in range(len(sig)+1):
        for tt,o in seq:
            if tt==i:res+=o
        if i<len(sig):res.append(sig[i])
    assert sorted(res)==list(bits(H))
    d=0;pr=[0]
    for x in res:
        assert bin(g.vis(1<<x,d|1<<x)).count('1')<=2,('cost',x);d|=1<<x;pr.append(d)
    for Z,a in g.singles(H):assert any(one(g.vis(Z|a,q)) for q in pr),('F',Z,a)
    g.ord_[H]=res;return res
if __name__=='__main__':
    t0=time.time();ok=0;big=0;A=[0]*n
    while time.time()-t0<T:
        if rng.random()<.02:A=[0]*n
        B=A[:]
        for _ in range(rng.randint(1,3)):
            i,j=rng.randrange(n),rng.randrange(n)
            if i!=j and (not A[i]>>j&1 or rng.random()<.4):A[i]^=1<<j
        g=G(A)
        if not g.win_(FULL):A=B;continue
        for w in range(n):          # strongly connected components: remove one vertex c first
            C=sum(1<<u for u in bits(g.reach(w,FULL)) if g.reach(u,FULL)>>w&1)
            if C&-C!=1<<w or one(C):continue
            h=G([x&C for x in A])
            c=next(c for c in bits(C) if h.valid(C,c));o=build(h,C&~(1<<c));big+=1
        ok+=1
    print(f"n={n} seed={seed}: {ok} digraphs of DAG-width <= 3, {big} strong components, all assertions hold")
