"""独立核对多灯全空间公式，另用一般图匹配对照固定读数。"""
from collections import Counter
from itertools import combinations,product
from random import Random
import networkx as nx
from collision import Network,bits,mask
from test_collision import direct,sub
if not __debug__:
    raise RuntimeError("请保留断言")

def worst(g,require_connected=True):
    """显式枚举所有前驱闭集，只用于小图。"""
    active=[g.arcs[j] for j in bits(g.A)]
    nodes={v for e in active for v in e}
    adj={v:set() for v in nodes}
    for i,j in active:
        adj[i].add(j);adj[j].add(i)
    bound=0
    for pick in sub(mask(nodes-{g.D})):
        if not pick: continue
        U=set(bits(pick))
        if any(v in U and u not in U for u,v in active): continue
        if require_connected:
            seen=set();stack=[min(U)]
            while stack:
                v=stack.pop()
                if v in seen:continue
                seen.add(v);stack.extend((adj[v]&U)-seen)
            if seen!=U:continue
        b=len(U.intersection(g.lights))
        t=sum(u in U and v not in U for u,v in active)
        assert b
        bound=max(bound,(t//2+b-1)//b)
    return bound

def verify(g,stats):
    T,A=direct(g.n,g.edges,g.lights,g.D)
    # 不调用流、割或基。从两个实际停机表出发，逐层枚举异或。
    D={x^y for x in T for y in T}
    got={0};k=0
    while True:
        more={a^b for a in got for b in D}
        if more==got:break
        k+=1;got=more
    assert k==worst(g)
    stats[k]+=1
    return T

def match(g,target):
    """target 为指定的相对翻转，包含可选出口。仅用于四层及以下简单图。"""
    assert max(g.h)<=4
    if target.get(len(g.edges),len(g.lights)%2)!=len(g.lights)%2: return False
    if any(v and j not in g.arcs and j<len(g.edges) for j,v in target.items()):return False
    parity={};choices={}
    for c,h in enumerate(g.h):
        if h!=2:continue
        bottom=g.down[c][0][1]
        if bottom in target:
            parity['v',c]=target[bottom]^int(c in g.lights)
    for j,(b,c) in g.arcs.items():
        if g.h[b]!=3 or j not in target:continue
        parity['e',j]=target[j]
        if ('v',c) in parity:parity['v',c]^=target[j]
    for v,h in enumerate(g.h):
        if h<3:continue
        if v not in g.lights:
            if h==4 and any(target.get(j,0) for _,j in g.down[v]):return False
            continue
        allowed=[v] if h==3 else [b for b,j in g.down[v] if
                      all(target.get(k,int(j==k))==int(j==k) for _,k in g.down[v])]
        choices[v]=set()
        for b in allowed:
            for c,j in g.down[b]:
                choices[v].add(('e',j) if j in target else ('v',c) if ('v',c) in parity else '*')
    if sum(parity.values())>len(choices):return False
    parity['*']=(len(choices)-sum(parity.values()))%2
    H=nx.Graph()
    H.add_nodes_from(choices);H.add_nodes_from(v for v,d in parity.items() if d)
    H.add_edges_from((v,t) for v,opts in choices.items() for t in opts if parity[t])
    H.add_edges_from((u,v) for u,v in combinations(choices,2) if choices[u]&choices[v])
    return 2*len(nx.max_weight_matching(H,maxcardinality=True))==len(H)

if __name__=='__main__':
    rng=Random(312406)
    counts=Counter()
    for n in range(1,6):
        slots=list(combinations(range(n),2))
        for m in sub((1<<len(slots))-1):
            E=[slots[j] for j in bits(m)]
            G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E)
            if nx.is_connected(G):
                for b in range(1<<n):verify(Network(n,E,list(bits(b))),counts)
    print('至多五点连通简单图，含空灯集，最坏配对数直方图',dict(sorted(counts.items())))
    # 两个互不相交的三支扇只在 D 汇合。合并前驱集会把两个奇余数误加。
    E=[e for s in (1,2) for t in range(3*s,3*s+3) for e in [(s,t),(t,0)]]
    g=Network(9,E,[1,2])
    verify(g,Counter())
    assert worst(g)==1 and worst(g,False)==2
    print('去连通性阴性对照：真实 1，错误公式 2')
    counts=Counter()
    for _ in range(600):
        n=rng.randint(2,8)
        E=[(i,rng.randrange(i)) for i in range(1,n)]
        E+= [tuple(rng.sample(range(n),2)) for j in range(rng.randrange(8))]
        verify(Network(n,E,list(bits(rng.randrange(1<<n)))),counts)
    for n in range(1,10):verify(Network(2,[(1,0)]*n,[1]),counts)
    print('随机多重图及单灯平行边，最坏配对数直方图',dict(sorted(counts.items())))
    checked=ok=0
    for _ in range(200):
        # 强制四层，允许同层线，初灯可在任意层
        levels=[[0],[1,2],[3,4],[5,6]]
        E=[]
        for a,b in zip(levels,levels[1:]):
            for v in b:
                E.extend((v,u) for u in rng.sample(a,rng.randint(1,len(a))))
            if rng.randrange(2):E.append(tuple(b))
        g=Network(7,E,list(bits(rng.randrange(128))))
        T,_=direct(g.n,g.edges,g.lights,g.D)
        for _ in range(24):
            s=rng.randrange(1<<(len(E)+1))
            val=s & rng.choice([rng.randrange(1<<(len(E)+1)),min(T)])
            res=match(g,{j:val>>j&1 for j in bits(s)})
            assert res==any(t&s==val for t in T)
            checked+=1;ok+=res
    print('NetworkX',nx.__version__,'四层指定线值',checked,'肯定',ok)
    print('OK')

