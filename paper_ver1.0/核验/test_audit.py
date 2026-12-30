"""审查意见触发的补测。仅使用同目录程序和 NetworkX，随机部分固定种子。"""
from itertools import product,combinations
from test_cuts import match,direct,Network,nx,mask,bits,sub
from switches import compile_graph,route,fabric,gate_count
from random import Random
from paired import build
if not __debug__: raise RuntimeError("请保留断言")
def fixed():
    c=k=0
    for n in range(1,5):
        edges=list(combinations(range(n),2))
        for s in sub((1<<len(edges))-1):
            E=[edges[i] for i in bits(s)]
            H=nx.Graph()
            H.add_nodes_from(range(n));H.add_edges_from(E)
            if not nx.is_connected(H):continue
            for x in range(1<<n):
                g=Network(n,E,list(bits(x)))
                T,_=direct(n,E,g.lights,0)
                for t in product((-1,0,1),repeat=len(E)+1):
                    given={j:z for j,z in enumerate(t) if z!=-1}
                    ok=match(g,given)
                    assert ok==any(all((u>>j)&1==v for j,v in given.items()) for u in T)
                    c+=1;k+=ok
    print('1–4 点指定线三态全枚举',c,'肯定',k)
def record():
    # 每条编号边的端点按小到大排列，可重复使用同一对。
    total=0
    for r in (1,2,3):
        for E in product(combinations(range(3),2),repeat=2*r):
            all_masks=set()
            for pick in product((0,1),repeat=r):
                groups={}
                for x in product((0,1),repeat=r):
                    outside=inside=0
                    for k,j in enumerate(pick):
                        e=2*k+j
                        outside^=1<<E[e][x[k]]
                        inside|=1<<(2*e+x[k])
                    groups.setdefault(outside,[]).append(inside)
                for row in groups.values():
                    all_masks.update(x^y for x in row for y in row)
            expected=set()
            for ds in product((-1,0,1),repeat=r):
                d=bd=0
                for k,j in enumerate(ds):
                    if j<0:continue
                    e=2*k+j;u,v=E[e]
                    d|=3<<(2*e)
                    bd^=(1<<u)|(1<<v)
                if not bd:expected.add(d)
            assert all_masks==expected
            total+=1
    print('三顶点辅助记录，含同色重边与相邻边',total)
def cycles():
    for row,answer in [((1,2,3),7),((1,-2,1),3),((1,-1,-1),2),((1,1,1),1)]:
        g,_=build([row])
        # 完全从物理接线提取简单圈、配色与长度，不使用变量段和选项表
        H=nx.Graph()
        H.add_edges_from(g['edges'][j] for j in g['region'])
        layer4=set(g['lights'])
        lamps={v:u for u,v in g['edges'] if u in layer4}
        assert nx.check_planarity(H)[0] and nx.is_connected(H) and max(dict(H.degree()).values())==3
        all_cycles=list(nx.simple_cycles(H))
        passed=[]
        for cycle in all_cycles:
            colors=[lamps[v] for v in cycle if v in lamps]
            if len(colors)==len(set(colors)):passed.append(len(cycle))
        assert len(all_cycles)==175 and passed==[84]*answer
        print(row,'物理区域简单圈',len(all_cycles),'合法',len(passed))
def gates():
    rng=Random(923)
    for n in [*range(1,101),127,128,129,513,1025]:
        for _ in range(10):
            p=rng.sample(range(n),n);s=route(p)
            assert len(s)==gate_count(n)
            bs=iter(s)
            got=fabric(list(range(n)),lambda u,v:(v,u) if next(bs) else (u,v))
            assert all(got[j]==i for i,j in enumerate(p))
    print('补充路由 1050 次')
    for t in range(1,6):
        counts=set()
        for choices in product((0,1),repeat=t-1):
            clauses=[];last=1
            for i,op in enumerate(choices,2):
                z=t+i-1
                if op:clauses.extend([(-last,z),(-i,z),(last,i,-z)])
                else:clauses.extend([(last,-z),(i,-z),(-last,-i,z)])
                last=z
            clauses.append((last,))
            count=0
            for val in product((0,1),repeat=2*t-1):
                count+=all(any(val[abs(i)-1]==(i>0) for i in c) for c in clauses)
            counts.add(count)
        assert counts==set(range(1,1<<t,2))
        print('只计数下界，输入数',t,'所得奇数',sorted(counts))
if __name__=='__main__':
    cycles();gates();record();fixed();print('OK')

