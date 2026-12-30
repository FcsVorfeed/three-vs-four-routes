"""三种核查分别针对路由、固定 CNF 的赋值和真实接线。"""
from itertools import permutations,product
from random import Random
from switches import route,fabric,template,extend,compile_graph,program
from paired import encoded
from collections import deque,defaultdict
if not __debug__:
    raise RuntimeError("请保留断言")
rng=Random(302812)

def test_route():
    for n in (*range(1,9),9,13,16,31,32,63,64):
        samples = permutations(range(n)) if n<=8 else (rng.sample(range(n),n) for _ in range(100))
        k=0
        for perm in samples:
            codes=iter(route(perm))
            got=fabric(list(range(n)),lambda x,y:(y,x) if next(codes) else (x,y))
            assert next(codes,None) is None
            assert all(got[v]==i for i,v in enumerate(perm))
            k+=1
        print('路由',n,'置换',k)

def expected(F):
    flat=sum((list(c) for c in F),[])
    names=sorted({abs(v) for v in flat})
    words=set()
    for vals in product((0,1),repeat=len(names)):
        a=dict(zip(names,vals))
        if all(any(a[abs(v)]==(v>0) for v in c) for c in F):
            words.add(tuple(a[abs(v)] for v in flat))
    return words

def decode_all(h,colors,read):
    """仅用实际颜色、固定支路和必经边。允许所有未被一元或二元冲突排除的选择。
    单值传播加穷举，无需读取正文中的控制式及任何变量的取值。"""
    fixed=[colors[x] for x in h['fixed']]
    assert len(set(fixed))==len(fixed)
    assert colors[h['bad'][0]]==colors[h['bad'][-1]]
    never=set(fixed)
    nbr=defaultdict(list)
    owner={}
    domains=[set() for row in h['options']]
    for j,row in enumerate(h['options']):
        for k,branch in enumerate(row):
            c=[colors[e] for e in branch]
            if len(c)!=len(set(c)) or never.intersection(c):
                continue
            domains[j].add(k)
            for a in c:
                for v in owner.get(a,[]):
                    if v[0]!=j:
                        nbr[v].append((j,k))
                        nbr[j,k].append(v)
                owner.setdefault(a,[]).append((j,k))
    order=list(dict.fromkeys([j for j,_ in read]+list(range(len(domains)))))
    answers={}
    def dfs(ds,queue):
        while queue:
            j,k=queue.popleft()
            for v,t in nbr[j,k]:
                if t not in ds[v]:continue
                ds[v].remove(t)
                if not ds[v]:return
                if len(ds[v])==1:queue.append((v,next(iter(ds[v]))))
        for i in order:
            if not ds[i]:return
            if len(ds[i])>1:
                for k in sorted(ds[i]):
                    child=[d.copy() for d in ds];child[i]={k}
                    dfs(child,deque([(i,k)]))
                return
        chosen=set(h['fixed'])
        for j,d in enumerate(ds):chosen.update(h['options'][j][next(iter(d))])
        word=tuple(int(e//2 in chosen) for _,e in read)
        assert word not in answers
        answers[word]=chosen
    dfs(domains,deque((j,next(iter(d))) for j,d in enumerate(domains) if len(d)==1))
    return answers

def check_wiring(F,cache,words):
    g,h,spec,sw,read=compile_graph(F)
    G,pins,X,_=spec
    assert g==program(len(F),''.join(map(str,pins.values())))[0]
    M=len(G)
    # 从底层以外的实线反推控制配对，消去开关位后逐边比对。
    nv=h['vertices']; ne=len(h['E']); r=len(g['lights'])
    assert len(g['edges'])==3*ne+nv and g['n']==392*M+15 and ne==160*M+6
    assert g['region']==list(range(2*ne))
    incidence=g['edges'][:2*ne]
    assert all(x==1+nv+i//2 and 1<=v<=nv for i,(x,v) in enumerate(incidence))
    assert g['edges'][2*ne:2*ne+nv]==[(v+1,0) for v in range(nv)]
    colors=[None]*ne
    data=g['edges'][2*ne+nv:]
    for j,(u,v) in enumerate(data):
        assert u==g['lights'][j//2]
        k=v-nv-1
        assert 0<=k<ne and colors[k] is None
        colors[k]=j//2
    assert None not in colors
    decoded=decode_all(h,colors,read)
    assert set(decoded)==words
    used=set()
    for i,z,f,d,e0,e1 in sw:
        assert {i,i+1}.isdisjoint(used)
        used.update([i,i+1])
        assert colors[f]==i and colors[d]==i+1
        assert colors[e0]==i+1-pins[z] and colors[e1]==i+pins[z]
        assert len(set(h['E'][e0]+h['E'][e1]+h['E'][d]+h['E'][f]))==8
        # 逐个代入锁定和错误值，选择另一条支路必与 f 同色。
        assert colors[[e0,e1][pins[z]]]!=colors[f]==colors[[e1,e0][pins[z]]]
        colors[e0],colors[e1]=i+1,i
    key=G,sw,read,g['lights'],incidence,colors
    assert cache.setdefault(len(F),key)==key
    # 对真值表得到的每个解，在实线层独立重放两个合法路径族，核对差、坐标与区外值。
    for word in sorted(words):
        val=extend(spec,word)
        C=encoded(h,G,val)
        assert C.bit_count()==80*M+4 and tuple(C>>e&1 for _,e in read)==word
        sel=set()
        for e in range(ne):
            bits=(C>>(2*e))&3
            assert bits in (0,3)
            if bits:
                sel.add(e)
        assert sel==decoded[word]
        outs=[]
        for phase in (0,1):
            lights=set(g['lights'])
            flips=set()
            for i in range(r):
                v1,v2=(data[2*i+j][1]-1-nv for j in range(2))
                assert not (v1 in sel and v2 in sel)
                t=int(v2 in sel)
                v=[v1,v2][t]
                edge=2*v+int(phase and v in sel)
                c=incidence[edge][1]
                for step in (2*ne+nv+2*i+t,edge,2*ne+c-1,-1):
                    tail,head=g['edges'][step] if step>=0 else (0,None)
                    assert tail in lights
                    lights.remove(tail)
                    if head is not None:
                        lights.symmetric_difference_update([head])
                    flips.symmetric_difference_update([step])
            assert not lights
            outs.append(flips)
        assert outs[0]^outs[1]=={j for v in sel for j in (2*v,2*v+1)}
    print('真实模板',F,'M',M,'开关',len(sw),'物理节点',g['n'],'重放差',len(words))
    return len(words)

def check_cnf():
    ntest=sol=instances=replay=0
    bank={}
    for m in (1,2,3):
        if m==1:
            cases=[[p] for p in product((-3,-2,-1,1,2,3),repeat=3)]
        else:
            cases=[[tuple(rng.choice([-2,-1,1,2,3]) for _ in range(3)) for _ in range(m)] for i in range(40)]
        if m==2:
            cases.insert(0,[(1,1,1),(-1,-1,-1)])
        if m==1:
            cases.sort(key=lambda f:f[0] not in [(1,2,3),(1,-1,1),(-1,-1,-1)])
        seed=template(cases[0])
        for j,F in enumerate(cases):
            spec=template(F)
            assert spec[0]==seed[0] and list(spec[1])==list(seed[1]) and spec[2:]==seed[2:]
            actual={w for w in product((0,1),repeat=3*m) if extend(spec,w) is not None}
            assert actual==expected(F)
            ntest+=1;sol+=len(actual)
            if j<3:
                instances+=1
                replay+=check_wiring(F,bank,actual)
    print('固定 CNF',ntest,'满足位置串',sol,'实际接线',instances,'重放',replay)
    # 以所有第一、二列置换核对下界的区分依据，恢复相同位置分组
    for m in range(1,6):
        signatures=set()
        for perm in permutations(range(m)):
            F=[(i+1,perm[i]+1,m+i+1) for i in range(m)]
            # 全真及单个变量为假的 m*2 个赋值均满足
            names=sum((list(row) for row in F),[])
            vecs=[tuple(int(x!=k) for k in range(1,2*m+1)) for x in names]
            match=tuple(vecs[0::3].index(vec) for vec in vecs[1::3])
            assert match==perm and match not in signatures
            signatures.add(match)
        print('可区别的等值关系',m,len(signatures))
if __name__=='__main__':
    test_route()
    check_cnf()
    print('OK')

