
"""供 check_lean.py 调用的导出流检查和 Nanoda 重放函数。"""
import argparse, sys, os, re, json, hashlib, shutil, subprocess, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
here=Path(__file__).resolve().parent
proof=here.parent
allowed=['Classical.choice','Quot.sound','propext']
def ok(cond,why):
    if not cond: raise RuntimeError(why)
def sha(p):
    with Path(p).open('rb') as f:
        h=hashlib.sha256()
        for data in iter(lambda:f.read(1<<20),b''): h.update(data)
        return h.hexdigest()
def linehash(p):
    return hashlib.sha256(p.read_text('utf-8-sig').encode('utf8')).hexdigest()
def invoke(cmd,path,env,output=None,fail=False):
    with (output.open('wb') if output else nullcontext(subprocess.PIPE)) as fd:
        p=subprocess.run(list(map(str,cmd)),cwd=path,env=env,stdin=subprocess.DEVNULL,stdout=fd,stderr=subprocess.PIPE)
    log=((p.stdout or b'')+p.stderr).decode('utf8','replace')
    ok((p.returncode!=0)==fail,' '.join(map(str,cmd))[:250]+'\n'+log[-3100:])
    if not fail:ok(not re.search(r'(?i)(^|\s)(error|panic|warning):',log),log[-1800:])
    return log.strip()
def dump(obj,dest):
    dest.write_text(json.dumps(obj,ensure_ascii=False,indent=2),'utf8')
def scan(p,wanted):
    names={0:''}
    decl=set()
    axioms=[]
    count=0
    with p.open('rb') as f:
        meta=json.loads(next(f))['meta']
        ok(meta['lean']['version']=='4.27.0' and meta['format']['version']=='3.1.0',meta)
        for data in f:
            if b'"in":' in data and (b'"str":' in data or b'"num":' in data):
                ent=json.loads(data)
                if 'in' in ent:
                    part=ent.get('str',ent.get('num'))
                    pref=names[part['pre']]
                    names[ent['in']]=(pref+'.' if pref else '')+str(part.get('str',part.get('i')))
            elif b'"thm":{' in data:
                thm=json.loads(data)['thm']
                ok('value' in thm and 'type' in thm,'缺少证明或命题')
                decl.add(names[thm['name']])
            elif b'"axiom":{' in data:
                axioms.append(names[json.loads(data)['axiom']['name']])
            count+=1
    ok(set(wanted)<=decl,sorted(set(wanted)-decl))
    ok(set(axioms)<=set(allowed),axioms)
    return sorted(axioms),len(decl),count
def checkfile(root,nanoda,data,env,expect_error=False,targets=()):
    cfg=data.with_suffix('.json')
    pp=data.with_suffix('.types.txt')
    pp.write_text('','utf8')
    dump(dict(export_file_path=str(data),use_stdin=False,num_threads=3,stack_size_bytes=67108864,
              permitted_axioms=allowed,unpermitted_axiom_hard_error=True,unsafe_permit_all_axioms=False,
              nat_extension=True,string_extension=True,print_success_message=True,
              print_axioms=True,pp_output_path=str(pp),pp_declars=list(targets),unknown_pp_declar_hard_error=True,
              pp_options=dict(proofs=False,indent=2,width=112)),cfg)
    result=invoke([nanoda,cfg],root,env,fail=expect_error)
    if not expect_error:ok(re.fullmatch(r'Checked \d+ declarations with no errors',result),result)
    return result
