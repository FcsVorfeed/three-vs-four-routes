"""固定两态开关的一个子句。输出读出位置和开关所涉及的边节点编号。"""
import json
from itertools import product
from pathlib import Path
from switches import compile_graph,extend,program
from paired import encoded
from test_switches import decode_all,expected
F=json.loads(Path(__file__).with_name('一个子句.json').read_text('utf8'))
g,h,spec,sw,read=compile_graph(F)
assert (g,h,spec,sw,read)==program(1,'01010001')
num=h['vertices'];ne=len(h['E']);offset=1+num
colors=[None]*ne
for lamp,z in g['edges'][2*ne+num:]:
    colors[z-offset]=lamp
accepted=decode_all(h,colors,read)
assert set(accepted)==expected(F)
assert g['n']==16087 and len(sw)==8
def word(xs):return ''.join(map(str,xs))
print('输入',F,'固定式子句数',len(spec[0]),'节点数',g['n'],'内线数',len(g['edges']))
print('控制串（顺序为符号、递归交换器、相邻同名位）',word(spec[1].values()))
print('状态  灯甲   灯乙    必经点   长路点   选项0点   选项1点')
for j,z,f,d,e0,e1 in sw:
    print(' '.join('%6d'%v for v in [spec[1][z],g['lights'][j],g['lights'][j+1],offset+f,offset+d,offset+e0,offset+e1]))
print('原位置读出的区内线编号',[e for _,e in read])
for w,es in sorted(accepted.items()):
    # 根据真实配对选出的整圈对照正向编码
    a=extend(spec,w)
    C=encoded(h,spec[0],a)
    assert C==sum(3<<(2*i) for i in es)
    print('读出变量',word(w),'文字真值',word([b^int(t<0) for b,t in zip(w,F[0])]),'差的内线数',C.bit_count())
print('非零差数',len(accepted))

