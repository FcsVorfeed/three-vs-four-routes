"""树分解动态规划，按掩码计数。直接在普通树分解相邻两袋间执行忘点、引点。
表键按顺序为活跃点的奇偶掩码、已选边非空位、每种袋模式的最小余量元组。"""
from test_cuts import nx,Network,direct,bits,mask,Random,Counter
from collections import defaultdict
from itertools import combinations
from paired import theta
if not __debug__:raise RuntimeError("请保留断言")

INF=float('inf')

def count(g,S):
    H=nx.Graph()
    H.add_nodes_from(range(g.n))
    H.add_edges_from(g.arcs[j] for j in bits(g.A))
    width,tree=nx.approximation.treewidth_min_fill_in(H)
    root=next(iter(tree))
    bags=list(nx.dfs_preorder_nodes(tree,root))
    first={}
    for b in bags:
        for v in b:
            first.setdefault(v,b)
    order={b:i for i,b in enumerate(bags)}
    introduce=defaultdict(list)
    for j in bits(g.A):
        u,v=g.arcs[j]
        b=max([first[u],first[v]],key=order.get)
        assert u in b and v in b
        introduce[b].append(j)
    def modes(b):
        vs=sorted(b)
        return [mask(v for i,v in enumerate(vs) if m>>i&1)
                for m in range(1<<len(vs))]
    def project(T,b,dst):
        # 一次忘记 b-dst 并引入 dst-b，右侧只保留共同模式。
        gone=mask(b-dst)
        lamps=mask(g.lights)&gone
        P=defaultdict(list)
        for i,u in enumerate(modes(b)):
            P[u&~gone].append((i,2*(u&lamps).bit_count()))
        out=Counter()
        for (par,nz,r),cnt in T.items():
            if par&gone:continue
            rr=tuple(INF if m>>g.D&1 else min(r[i]+a for i,a in P[m&mask(b)])
                     for m in modes(dst))
            out[par,nz,rr]+=cnt
        return out
    def rec(b,prev):
        mm=modes(b)
        T={(0,False,tuple(INF if m>>g.D&1 else 0 for m in mm)):1}
        for child in tree[b]:
            if child==prev: continue
            U=project(rec(child,b),child,b)
            out=Counter()
            for (p,n,r),c in T.items():
                for (q,s,t),d in U.items():
                    out[p^q,n or s,tuple(x+y for x,y in zip(r,t))]+=c*d
            T=out
        for j in introduce[b]:
            x,y=g.arcs[j];u=1<<x;v=1<<y
            out=Counter()
            for (p,n,r),c in T.items():
                for take in range(1+((S>>j)&1)):
                    rr=tuple(INF if m&v and not m&u else a-take*int(bool(m&u) and not m&v)
                             for m,a in zip(mm,r))
                    out[p^((u|v)*take),n or bool(take),rr]+=c
            T=out
        return T
    ans=project(rec(root,None),root,frozenset())
    return sum(c for (p,n,r),c in ans.items() if n and r[0]>=0)

def run():
    for yes in (False,True):
        v=theta(yes)
        g=Network(v['n'],v['edges'],v['lights'])
        assert count(g,mask(v['region']))==int(yes)
    rng=Random(71230);stats=Counter()
    for _ in range(500):
        n=rng.randint(1,8)
        E=[(v,rng.randrange(v)) for v in range(1,n)]
        if n>1:E.extend(tuple(rng.sample(range(n),2)) for i in range(rng.randint(0,7)))
        g=Network(n,E,list(bits(rng.randrange(1<<n))),rng.randrange(n))
        T,_=direct(n,E,g.lights,g.D)
        for S in ((1<<len(E))-1,rng.randrange(1<<len(E)),rng.randrange(1<<len(E))):
            result=count(g,S)
            assert result==len({t^u for t in T for u in T if t!=u and not (t^u)&~S})
            stats[result]+=1
    print('20 点开关两态均正确，随机 500 图、1500 组区域的非零差数直方图',dict(sorted(stats.items())))
    print('OK')
if __name__=='__main__':run()

