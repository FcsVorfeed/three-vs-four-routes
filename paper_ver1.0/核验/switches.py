"""固定模板的两态开关归约。Python 3.10+，只用标准库和同目录 paired.py。
template(F) 返回不依赖 F 内容的三元式、需要锁定的控制位、读出变量以及求值电路。
compile_graph(F) 生成物理接线。所有编号从 0 开始，布尔变量从 1 开始。
"""
from itertools import product
from paired import build, physical
if not __debug__:
    raise RuntimeError('请保留断言')

def route(perm):
    """perm[i] 为标号 i 去往的输出位置，奇数时单端口直连上网。返回递归顺序的控制位。"""
    n = len(perm)
    assert n >= 1 and sorted(perm) == list(range(n))
    if n == 1:
        return []
    if n == 2:
        return [perm[0]]
    inv = [0]*n
    for i, j in enumerate(perm):
        inv[j] = i
    # 二部多重图的边就是输入标号。沿输入对和输出对交替二染色。
    col = [-1]*n
    # 奇数规模先染从左单端口出发的奇长路，另一端也在上网。
    for start in reversed(range(n)):
        if col[start] != -1:
            continue
        col[start] = 0
        stack = [start]
        while stack:
            i = stack.pop()
            for k in ([i^1] if (i^1)<n else []) + ([inv[perm[i]^1]] if (perm[i]^1)<n else []):
                if col[k] == -1:
                    col[k] = 1-col[i]
                    stack.append(k)
                assert col[k] != col[i]
    pairs = range(0,n-1,2)
    sub = [[perm[i+(col[i]^c)]//2 for i in pairs] for c in (0,1)]
    if n%2:
        assert col[n-1]==col[inv[n-1]]==0
        sub[0].append(perm[n-1]//2)
    return [col[i] for i in pairs] + route(sub[0]) + route(sub[1]) + [col[inv[j]] for j in pairs]

def fabric(xs, gate):
    n = len(xs)
    if n==1:
        return list(xs)
    first = [gate(xs[i],xs[i+1]) for i in range(0,n-1,2)]
    if n == 2:
        return list(first[0])
    a = fabric([p[0] for p in first]+([xs[-1]] if n%2 else []),gate)
    b = fabric([p[1] for p in first],gate)
    return [y for u,v in zip(a,b) for y in gate(u,v)] + ([a[-1]] if n%2 else [])

def gate_count(n):
    if n<=2:return n-1
    return 2*(n//2)+gate_count(n//2)+gate_count((n+1)//2)

def template(F):
    m = len(F)
    assert m and all(len(c)==3 and all(type(t) is int and t for t in c) for c in F)
    flat = [v for c in F for v in c]
    n = 3*m
    names = [abs(v) for v in flat]
    order = sorted(range(n),key=names.__getitem__)
    dest = [0]*n
    for j,i in enumerate(order):
        dest[i] = j
    codes = iter(route(dest))
    pins, cnf, gates = {}, [], []
    idx = 0
    def var(bit=None):
        nonlocal idx
        idx += 1
        if bit is not None:
            pins[idx] = int(bit)
        return idx
    def cond(guard,u,v):
        # guard 为假时强制 u=v
        cnf.extend([(guard,-u,v),(guard,u,-v)])
    def gate(a,b):
        z,u,v = var(next(codes)),var(),var()
        gates.append(('swap',z,a,b,u,v))
        cond(z,a,u); cond(z,b,v)
        cond(-z,b,u); cond(-z,a,v)
        return u,v
    X = [var() for _ in flat]
    Y = []
    for x,t in zip(X,flat):
        z,y = var(t<0),var()
        gates.append(('xor',z,x,y))
        for a,b in product((0,1),repeat=2):
            cnf.append((-x if a else x, -z if b else z, y if a^b else -y))
        Y.append(y)
    cnf.extend(tuple(Y[j:j+3]) for j in range(0,n,3))
    out = fabric(X,gate)
    assert next(codes,None) is None
    for j in range(n-1):
        c = var(names[order[j]]==names[order[j+1]])
        cond(-c,out[j],out[j+1])
    t = gate_count(n)
    assert t<=n*(n-1).bit_length()
    assert len(pins)==n+t+n-1 and len(cnf)==m+4*n+8*t+2*(n-1)
    assert {abs(v) for row in cnf for v in row}==set(range(1,idx+1))
    return cnf,pins,X,gates

def extend(spec,word):
    G,pins,X,gates = spec
    assert len(X)==len(word)
    a = dict(pins)
    a.update(zip(X,word))
    for op,z,*fields in gates:
        if op=='xor':
            x,y = fields
            a[y] = a[z]^a[x]
        else:
            x,y,u,v = fields
            a[u],a[v] = (a[y],a[x]) if a[z] else (a[x],a[y])
    return a if all(any(a[abs(t)]==(t>0) for t in row) for row in G) else None

def compile_graph(F):
    return wire(template(F))

def program(m,control_word):
    """只输入公开规模与开关串，无需原公式，按固定编号直接造物理图。"""
    if type(m) is not int or m<1 or m>len(control_word)//3:
        raise ValueError("不合法的规模")
    G,pins,X,gates=template([(1,1,1)]*m)
    if len(control_word)!=len(pins) or set(control_word)-{'0','1'}:
        raise ValueError("控制串长度或字母表有误")
    return wire((G,dict(zip(pins,map(int,control_word))),X,gates))

def wire(spec):
    G,pins,X,_ = spec
    _,h = build(G)
    M = len(G)
    base = h['pairs'][:24*M]  # 段内互斥、禁用、环一致、首真
    used = {e for p in base for e in p}
    first = {}
    for i,v in enumerate(abs(t) for row in G for t in row):
        first.setdefault(v,i)
    bad = h['bad']
    pairs = base + [(bad[0],bad[-1])]
    switches = []
    for j,(z,b) in enumerate(pins.items()):
        seg = first[z]
        # 取两条有效横支路的最后一条边，必经边只从子句区取
        e0,e1 = (h['rungs'][seg][i][-1] for i in (0,1))
        f = h['fixed'][3*M+1+j]  # 子句段之间，跳过从变量段进入子句区的边
        assert all(x not in used for x in (f,e0,e1))
        used.update([f,e0,e1])
        l,d,r = bad[1+3*j:4+3*j]
        # 首盏灯常接 f，另一盏常接 d，只对调 e0 和 e1
        switches.append((len(pairs),z,f,d,e0,e1))
        pairs.extend([(f,[e1,e0][b]),(d,[e0,e1][b]),(l,r)])
    singles = [x for x in range(bad[0]) if x not in used]
    rest = bad[1+3*len(pins):-1]
    assert len(singles)==len(rest)
    pairs.extend(zip(singles,rest))
    h['pairs'] = pairs
    g = physical(h['vertices'],h['E'],pairs)
    return g,h,spec,switches,[(first[x],h['rungs'][first[x]][1][0]*2) for x in X]

if __name__=='__main__':
    import json,sys
    from pathlib import Path
    F = json.loads(Path(sys.argv[1]).read_text('utf-8-sig'))
    g,h,spec,sw,read = compile_graph(F)
    print(json.dumps({'network':g,'switches':sw,'controls':spec[1],
                      'read_edges':[e for _,e in read]},separators=(',',':')))

