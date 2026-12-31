"""Check the distributed sources and evidence without running the Lean compiler."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
formal = root / '05_formalization'
evidence = formal / 'evidence'


def require(condition, message):
    if not condition:
        raise SystemExit('FAIL. ' + message)


def read(path):
    return path.read_text(encoding='utf8')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_inventory():
    manifest = root / '04_integrity/SHA256SUMS'
    lines = read(manifest).splitlines()
    expected = {name: h for h, name in (line.split('  ', 1) for line in lines)}
    actual = {f.relative_to(root).as_posix(): digest(f) for f in root.rglob('*')
              if f.is_file() and f != manifest and '__pycache__' not in f.parts}
    require(len(lines) == len(expected) and expected == actual, 'Distribution manifest')
    sources = formal / 'lean'
    inputs = json.loads(read(formal / 'inputs.json'))
    lean = {f.relative_to(sources).as_posix(): digest(f) for f in sources.rglob('*.lean')}
    require(inputs == lean and len(inputs) == 263, 'Lean source inventory')
    deps = json.loads(read(formal / 'dependencies.json'))
    revisions = deps['revisions']
    require(deps['toolchain'] == read(sources / 'lean-toolchain').strip() == 'leanprover/lean4:v4.35.0-rc3',
            'Lean toolchain')
    require(revisions['mathlib'] == 'c55e6e786f49471c72fbddbec5415808896aec1e' and len(revisions) == 9
            and all(re.fullmatch('[0-9a-f]{40}', rev) for rev in revisions.values()), 'Package revisions')
    names = re.findall(r'^#check (\S+)', read(sources / 'PaperD.lean'), re.M)
    rows = re.findall(r'\x60(DLP\.[\w.]+)\x60 \| \[\w+\]\(lean/(\w+\.lean)#L(\d+)\)',
                      read(formal / 'FORMAL_CORRESPONDENCE.md'))
    require(len(rows) == 13 and sorted(name for name, _, _ in rows) == sorted(names),
            'Statement index')
    require(rows == re.findall(r'\x60(DLP\.[\w.]+)\x60 \| \[\w+\]\(lean/(\w+\.lean)#L(\d+)\)',
                               read(formal / 'FORMAL_CORRESPONDENCE.es.md')), 'Spanish statement index')
    for name, filename, number in rows:
        line = read(sources / filename).splitlines()[int(number) - 1]
        require(re.search(r'\btheorem ' + re.escape(name.split('.')[-1]) + r'\b', line), name)
    return {name[:-5].replace('/', '.') for name in inputs}


def verify_paper():
    reference = None
    translations = {'for every price.': 'para todo precio.', ' red': ' roja', 'present, ordered': 'presentes, ordenados', 'If ': 'Si ', 'core edges': 'aristas del núcleo', ' in class ': ' en la clase '}
    for lang in ('en', 'es'):
        paper = root / '01_manuscript' / ('demand_' + lang)
        md, tex = (read(paper.with_suffix(ext)) for ext in ('.md', '.tex'))
        require('figures/rectangle.png' in md and 'figures/rectangle.png' in tex
                and (paper.parent / 'figures/rectangle.png').is_file(), 'Figure 1')
        require('10.5281/zenodo.25852581' in md and '10.5281/zenodo.25852581' in tex, 'DOI')
        def displays(pattern, text):
            return [' '.join(s.split()) for s in re.findall(pattern, text, re.S)]
        equations = displays(r'\$\$(.*?)\$\$', md)
        require(len(equations) == 114 and equations == displays(r'\\\[(.*?)\\\]', tex),
                lang + ' displayed mathematics in Markdown and TeX')
        require(re.findall(r'\\tag\{(\d+)\}', ''.join(equations)) == [str(i) for i in range(1, 37)],
                'Equation numbers')
        inline = re.findall(r'\$([^$\n]+?)\$', re.sub(r'\$\$.+?\$\$', '', md, flags=re.S))
        tex_inline = [x or y for x, y in re.findall(r'\\\((.*?)\\\)|\$([^$\n]+?)\$', tex)]
        require(len(inline) == 999 and inline == tex_inline, lang + ' inline mathematics')
        formulas = '\n'.join(equations + inline)
        if lang == 'en':
            reference = formulas
        else:
            for en, es in translations.items():
                formulas = formulas.replace(r'\text{' + es + '}', r'\text{' + en + '}')
            require(reference == formulas, 'Translated formulas')
    for name in ('replay25', 'crosscheck'):
        result = subprocess.check_output([sys.executable, '-B', name + '.py'], cwd=here)
        require(result.decode().splitlines() == read(root / '02_validation' / (name + '.txt')).splitlines(),
                name + ' output')


def verify_evidence(modules):
    require((evidence / 'PaperD.log').is_file(), 'Joint Lean evidence is missing')
    require(read(evidence / 'build.log').splitlines()[-1] == 'PASS 263', 'Final build status')
    objects = json.loads(read(evidence / 'objects.json'))
    require(objects.keys() == modules and all(re.fullmatch('[0-9a-f]{64}', h) for h in objects.values()),
            'Compiled module receipt inventory')
    entry = read(formal / 'lean/PaperD.lean')
    names = re.findall(r'^#print axioms (\S+)', entry, re.M)
    require(len(names) == len(set(names)) == 13 and names == re.findall(r'^#check (\S+)', entry, re.M),
            'Joint declaration list')
    pattern = r"'([^'\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
    rows = re.findall(pattern, read(evidence / 'PaperD.log'))
    require([name for name, _ in rows] == names, 'Joint axiom queries')
    reports = json.loads(read(evidence / 'axioms.json'))
    combined = json.loads(read(evidence / 'module-axioms.json'))
    require(len(combined) == 807 and all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in combined.values()),
            'Module axiom sets')
    require(set(reports) == set(names), 'Axiom inventory')
    for name, raw in rows:
        axioms = sorted(a.strip() for a in raw.split(',') if a.strip())
        require(axioms == reports[name] == combined[name], name)


if __name__ == '__main__':
    require(__debug__, 'Run without Python optimization')
    inventory = verify_inventory()
    verify_paper()
    verify_evidence(inventory)
    print('PASS. Paper D manifest, mathematics, Table 1, 263 module receipts and 807 distinct axiom reports and 13 joint axiom reports.')
