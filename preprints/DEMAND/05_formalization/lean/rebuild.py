"""Compile the source closure from scratch, with only Mathlib and its libraries on LEAN_PATH."""
from pathlib import Path
import sys, re, os, subprocess as sp, time, hashlib, json, datetime
os.chdir(Path(__file__).resolve().parent)
pkg = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
resume = '--resume' in sys.argv
out.mkdir(exist_ok=resume)
libs = [pkg / n / '.lake/build/lib/lean' for n in
        ('mathlib','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','Cli')]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out]+libs)), LEAN_NUM_THREADS='2')
assert sp.check_output(['git','-C',pkg/'mathlib','rev-parse','HEAD']).decode().strip() == 'c55e6e786f49471c72fbddbec5415808896aec1e'
version = sp.check_output(['lean','--version'],env=env).decode().strip()
assert '4.35.0-rc3' in version, version
print(version,flush=True)
plan={}
def visit(m):
    if m in plan: return
    f=Path(m.replace('.','/')+'.lean')
    if not f.exists():
        assert m.split('.')[0] in ('Mathlib','Std','Batteries','Aesop','Lean','Qq','Init','Plausible','ImportGraph','ProofWidgets'),m
        return
    for i in re.findall(r'^(?:public |private |meta )*import (?:all )?([\w.]+)',f.read_text('utf8'),re.M): visit(i)
    plan[m]=f
visit('PaperD')
assert set(plan.values()) == set(Path('.').rglob('*.lean')), set(Path('.').rglob('*.lean'))-set(plan.values())
print(len(plan), 'modules',flush=True)
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
hashes={str(f.as_posix()):sha(f) for f in plan.values()}
record=out/'inputs.json'
if resume: assert json.loads(record.read_text())==hashes
else: record.write_text(json.dumps(hashes,indent=2))
for i,(m,f) in enumerate(plan.items(),1):
    target=out/f.with_suffix('.olean')
    target.parent.mkdir(exist_ok=True,parents=True)
    log=out/(m+'.log')
    marker=out/(m+'.ok')
    if resume and marker.exists() and target.exists() and marker.read_text()==sha(target): continue
    print(datetime.datetime.now().isoformat(),i,m,flush=True)
    with log.open('wb') as h:
        ret=sp.call(['lean','-DmaxHeartbeats=8000000','-Dpp.fullNames=true',str(f),'-o',str(target)],stdout=h,stderr=sp.STDOUT,env=env)
    data=log.read_text('utf8',errors='replace')
    if ret or re.search(r'\bsorry\b|error:|native_decide',data): print(data[-1300:]);sys.exit(ret or 1)
    for axioms in re.findall(r'depends on axioms:\s*\[([^]]*)\]',data):
        assert set(map(str.strip,axioms.split(','))) <= {'propext','Classical.choice','Quot.sound'},(m,axioms)
    if m=='PaperD':
        for name in re.findall(r'^#print axioms (.+)$',f.read_text().strip(),re.M):
            assert "'"+name+"' depends on axioms:" in data or "'"+name+"' does not depend on any axioms" in data, name
    marker.write_text(sha(target))
assert hashes=={f:sha(Path(f)) for f in hashes}
print('PASS',len(plan),flush=True)
