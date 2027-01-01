"""Verify the joint edition with the Python standard library. No Lean invocation."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

root = Path(__file__).resolve().parents[1]
a = root / 'preprints/INTEGRAL'
b = root / 'preprints/ENTROPY'
validation = a / '02_validation'

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return sha256(data).hexdigest()

def check_manifest(folder):
    path = (folder if folder == root else folder/'04_integrity') / 'manifest_sha256.txt'
    for line in path.read_text(encoding='utf8').splitlines():
        expected, name = line.split('  ', 1)
        require(digest((folder / name).read_bytes()) == expected, name)

def check_math(en, es):
    def extract(path):
        text = path.read_text(encoding='utf8')
        for old, new in [(r'\mathrm{libre\ en\ la\ estrella}',r'\mathrm{free\ in\ the\ star}'),
                         (r'\text{o sobrevive una cara impar de }H^+\text{}',r'\text{or an odd face of }H^+\text{ survives}')]:
            text = text.replace(old, new)
        display = re.findall(r'\$\$(.+?)\$\$', text, flags=re.S)
        inline = Counter(re.findall(r'(?<!\\)\$([^$\n]+?)(?<!\\)\$', re.sub(r'\$\$.+?\$\$', '', text, flags=re.S)))
        return display, inline
    left, right = extract(en), extract(es)
    require(left[0] == right[0], f'{en.stem} display differences: '+str([(i,x,y) for i,(x,y) in enumerate(zip(left[0],right[0])) if x!=y])[:450])
    require(left[1] == right[1], f'{en.stem} inline differences: '+str((left[1]-right[1],right[1]-left[1]))[:500])
    return len(left[0]), sum(left[1].values())

def check_historical_replay():
    with ZipFile(validation/'lean/historical-r6-replay.zip') as evidence:
        frozen = evidence.read('audit-inventory.json')
        require(digest(frozen) == 'b57a3a2f8f06c8d06a5e965ed65affb08f52d68b2c4e9710e4433b4fdf8993b7',
                'R6 inventory fingerprint')
        expected = json.loads(frozen)['endpoints']
        report = json.loads(evidence.read('axioms.json'))
        require(report['passed'] and not report['failures'], 'R6 axiom checker')
        require(len(expected) == 504 and list(report['endpoints']) == expected, 'R6 inventory order')
        log = evidence.read('axioms.log').decode()
        pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
        entries = re.findall(pattern, log)
        require([name for name, _ in entries] == expected, 'R6 kernel output order')
        for name, printed in entries:
            axioms = sorted(filter(None, map(str.strip, printed.split(','))))
            require(axioms == report['endpoints'][name], name)
            require(set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, name)
    print('PASS. All 504 historical R6 axiom reports match the frozen inventory.')

def main():
    for folder in [a,b]:
        check_manifest(folder)
    check_historical_replay()
    for en in sorted([*a.rglob('*_en.md'), *b.rglob('*_en.md')]):
        es = en.with_name(en.name.replace('_en.md','_es.md'))
        print(en.stem, 'matching display and inline expressions', *check_math(en,es))
    zip_path = a/'05_formalization/dense-triangle-lean-v1.0.zip'
    baseline = json.loads((validation/'lean/baseline-files.json').read_text())
    with ZipFile(zip_path) as z:
        actual={key:digest(z.read(key)) for key in z.namelist() if key.startswith('lean/')}
        require(actual == baseline, 'main source archive differs from the archived build inputs')
        with ZipFile(validation/'lean/extension-replay-evidence.zip') as evidence:
            expected=evidence.read('extension-sources.sha256').decode().splitlines()
            for line in expected:
                checksum,basename=line.split()
                names=[n for n in z.namelist() if n.startswith('research/') and n.endswith('/'+basename)]
                require(len(names)==1 and digest(z.read(names[0]))==checksum,basename)
        require(z.testzip() is None, 'corrupt Lean archive member')
    checker=a/'03_reproducibility/check_cycle_absorber.py'
    for args, report in [([],validation/'cycle-partitions.json'),(['--lists'],a/'03_reproducibility/cycle-triangles.json')]:
        result=subprocess.check_output([sys.executable,'-B',str(checker),*args])
        require(json.loads(result)==json.loads(report.read_text()),'cycle partitions')
    with ZipFile(root/'archives/dense-triangle-decompositions-v1.0.zip') as z:
        listed=(root/'manifest_sha256.txt').read_text(encoding='utf8').splitlines()
        original={name: checksum for checksum, name in (line.split('  ',1) for line in listed)}
        wanted={name for name in original if not name.startswith('archives/')}
        require(set(z.namelist())==wanted,'joint distribution inventory')
        for name in wanted:
            archived=z.read(name)
            require(digest(archived)==original[name],name)
            if name.startswith(('preprints/INTEGRAL/', 'preprints/ENTROPY/')):
                require(archived==(root/name).read_bytes(),name)
    for path in original.keys() - wanted:
        require(digest((root/path).read_bytes())==original[path],path)
    print('PASS. Manifests, translated mathematics, cycle partitions, historical source identity and joint archive.')
    for label, folder, stem in [('C','RIGIDITY','rigidity'), ('D','DEMAND','demand'), ('E','CUT','cut')]:
        paper=root/'preprints'/folder
        require(paper.is_dir(),folder)
        subprocess.run([sys.executable, '-B', str(paper/'03_reproducibility/verify_release.py')], check=True)
        archive=root/'archives'/f'{stem}-preprint-1.0.zip'
        checksum, name=(archive.with_suffix('.zip.sha256')).read_text().split()
        require(name==archive.name and digest(archive.read_bytes())==checksum,archive.name)
        with ZipFile(archive) as z:
            members={path.relative_to(root).as_posix():path for path in paper.rglob('*')
                     if path.is_file() and '__pycache__' not in path.parts}
            require(len(z.namelist())==len(members) and set(z.namelist())==members.keys(),
                    f'Paper {label} distribution inventory')
            for member, path in members.items():
                require(z.read(member)==path.read_bytes(),member)
        print(f'PASS. Paper {label} archive matches the edition.')

if __name__=='__main__':
    main()
