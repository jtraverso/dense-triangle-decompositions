"""Check the fixed source inventory and audit a completed Paper E Lake build."""
import hashlib, json, os, re, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here/'lean'
def require(test,msg):
    if not test:raise SystemExit(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
inputs=json.loads((here/'inputs.json').read_text('utf8'))
mods={k for k in inputs if k.endswith('.lean')}
require(len(mods)==682 and len(inputs)==685,'Invalid source inventory')
actual=set()
for folder,dirs,files in os.walk(root):
    dirs[:]=[d for d in dirs if d not in ('.lake','.git')]
    actual.update((Path(folder)/f).relative_to(root).as_posix() for f in files if f.endswith('.lean'))
require(actual==mods,'Missing or additional Lean source')
for k,h in inputs.items():
    f=root/k
    require(sha(f)==h,'Input mismatch in '+k)
    if k in mods:
        src=re.sub(r'/-.*?-/|--[^\n]*','',f.read_text('utf-8-sig'),flags=re.S)
        require(not re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by)\b',src),'Unapproved token in '+k)
want=re.findall(r'^#print axioms (\S+)$',(root/'PaperE.lean').read_text('utf8'),re.M)
require(len(want)==len(set(want))==72,'Unexpected declaration inventory')
print('PASS for',len(mods),'sources and three build inputs')
if sys.argv[1:]==['--sources-only']:sys.exit(0)
require(len(sys.argv)==1,'Usage: python audit.py [--sources-only]')
for k in mods:require((root/'.lake/build/lib/lean'/Path(k).with_suffix('.olean')).is_file(),'Missing object for '+k)
env={k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SRC_PATH')}
subprocess.run(['lake','--no-build','build','PaperE'],cwd=root,env=env,check=True,stdout=subprocess.DEVNULL)
log=subprocess.check_output(['lake','env','lean','PaperE.lean'],cwd=root,env=env,encoding='utf8',stderr=subprocess.STDOUT)
rows=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",log)
require(len(rows)==len(want) and {n for n,s in rows}==set(want),'Incomplete report')
for n,s in rows:
    require(not s or {x.strip() for x in s.split(',')}<={'propext','Classical.choice','Quot.sound'},'Unapproved axioms in '+n)
    print(n,s or 'none')
print('PASS for',len(rows),'distinct declarations')
