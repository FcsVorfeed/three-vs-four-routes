"""重编依赖，展开定义，分别检查 3 组声明，可选导出到 Nanoda。
replay.py 取自原版分支与终局 1.4 的独立重放.py 前 67 行（导出流检查与调用约定）。"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,re,shutil,argparse
import replay as m
from concurrent.futures import ThreadPoolExecutor
if not __debug__: raise SystemExit("请保留断言")
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',type=Path,default=shutil.which('lean'))
p.add_argument('--export',type=Path)
p.add_argument('--nanoda',type=Path)
p.add_argument('--mods',type=Path)
a=p.parse_args()
if a.lean is None:
    p.error("Lean 4.27.0 is required. Add lean to PATH or pass --lean PATH.")
assert bool(a.export)==bool(a.nanoda)
lean=a.lean.resolve(strict=True)
groups=['LocalDiff','Audit14','ExactMask']
with TemporaryDirectory(dir=root) as t:
    w=Path(t)
    env=dict(os.environ,LEAN_PATH=str(w)+(os.pathsep+str(a.mods.resolve(strict=True)) if a.mods else ''))
    def run(cmd):return m.invoke(cmd,w,env)
    print(run([lean,'--version']),'--trust=0 -DwarningAsError=true -j2',flush=True)
    base=[lean,'--trust=0','-DwarningAsError=true','-j2']
    deps={}
    for source in sorted((root/'Lean').glob('*.lean')):
        shutil.copyfile(source,w/source.name)
        raw=source.read_text('utf-8-sig')
        deps[source.stem]=set(re.findall(r'^import (\w+)',raw,re.M))-{'Std'}
        if source.stem in ['ExactMask','LocalDiff']:
            assert not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|opaque|extern)\b',raw)
        print(source.name,m.sha(source))
    def compile_src(stem):
        s=run(base+['-o',stem+'.olean',stem+'.lean'])
        assert 'sorryAx' not in s
        return s
    compiled=set()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while len(compiled)!=len(deps):
            batch=sorted(k for k,v in deps.items() if k not in compiled and v<=compiled)
            assert batch
            for k,res in zip(batch,pool.map(compile_src,batch)):
                if res:print(res)
                compiled.add(k)
    if a.export:
        nano=a.nanoda.resolve(strict=True)
        print(run([nano,'--help']).splitlines()[0],m.sha(nano))
        for file,checksum in [('Main.lean','bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a'),
             ('Export.lean','c1c154a1b5d308acb6db78f9bfe8663c7f06c2e7ea288b31ff4e70f0225af704')]:
            assert m.linehash(a.export/file)==checksum
            shutil.copyfile(a.export/file,w/file)
        compile_src('Export')
    for group in groups:
        names=[group+'.'+name for name in re.findall(r'^theorem (\w+)',(w/(group+'.lean')).read_text('utf-8-sig'),re.M)]
        assert len(names)==dict(LocalDiff=6,Audit14=7,ExactMask=4)[group]
        if group=='ExactMask':
            names+=['ReachCoh.paired_records','ReachCoh.invalid_padding','ReachCoh.toggle_preserves']
        keys={'LocalDiff':'Paths.Terminal Paths.Route Paths.Family ReachCoh.HasDifference ReachCoh.Collision Coherence.outside Coherence.kernel LocalDiff.Few LocalDiff.Compress LocalDiff.Span LocalDiff.Lamps LocalDiff.one',
              'Audit14':'Audit14.encodes Audit14.observed',
              'ExactMask':'ReachCoh.PairedGraph ReachCoh.thin ReachCoh.valid ReachCoh.active ReachCoh.boundary ReachCoh.arrivals ReachCoh.obs ReachCoh.hidden ExactMask.Mask ExactMask.double ExactMask.diff ExactMask.Admissible ExactMask.Realizes'}[group].split()
        cmds=['import '+group]+['#print '+k for k in keys]+['#check '+k for k in names]+['#print axioms '+k for k in names]
        (w/'Read.lean').write_text('\n'.join(cmds)+'\n','utf8')
        diag=run(base+['Read.lean']);print(diag,flush=True)
        for name in names:
            hit=re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",diag)
            assert hit and set((hit[1] or '').split(', '))<=set(m.allowed+[''])
        if a.export:
            data=w/(group+'.ndjson')
            m.invoke([lean,'--run','Main.lean',group,'--',*names],w,env,output=data)
            print(group,len(names),'targets NDJSON SHA-256',m.sha(data))
            print('axioms, theorems incl. dependencies, lines',m.scan(data,names))
            print(m.checkfile(w,nano,data,env,targets=names),flush=True)
print('OK')
