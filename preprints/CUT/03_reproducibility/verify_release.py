"""Check the Paper E distribution, including Lean evidence, without invoking Lean."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
formal = root / '05_formalization'
validation = root / '02_validation'
integrity = root / '04_integrity'
evidence = formal / 'evidence'


def require(test, message):
    if not test:
        raise SystemExit('FAIL. ' + message)


def read(path):
    return path.read_text(encoding='utf-8-sig')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    manifest = integrity / 'SHA256SUMS'
    pairs = [line.split('  ', 1) for line in read(manifest).splitlines()]
    sums = {name: h for h, name in pairs}
    files = {p.relative_to(root).as_posix(): digest(p) for p in root.rglob('*')
             if p.is_file() and p != manifest and '__pycache__' not in p.parts
             and '.lake' not in p.parts}
    require(len(pairs) == len(sums) and sums == files, 'Paper E file inventory')
    for rel in files:
        if not rel.endswith('.md'):
            continue
        for url in re.findall(r'\]\(([^)\n]+)\)', read(root / rel)):
            if url.startswith(('http:', 'https:', 'mailto:')):
                continue
            name, _, anchor = url.partition('#')
            target = ((root / rel).parent / name).resolve()
            require(target.is_relative_to(root) and target.exists(), rel + ' -> ' + url)
            if re.fullmatch('L[0-9]+', anchor):
                require(0 < int(anchor[1:]) <= len(read(target).splitlines()), url)


def manuscripts(freeze):
    previous = None
    for lang in ['en', 'es']:
        stem = root / '01_manuscript' / ('cut_' + lang)
        record = json.loads(read(validation / ('TYPESETTING' + ('.es' if lang == 'es' else '') + '.json')))
        hashes = {ext: digest(stem.with_suffix('.' + ext)) for ext in ['md', 'tex', 'pdf']}
        require(record['sha256'] == hashes == freeze['manuscripts'][lang], lang + ' files')
        src = read(stem.with_suffix('.md'))
        require(len(re.findall(r'^\[\d+\] ', src, re.M)) == 15, lang + ' references')
        require(re.findall(r'\\tag\{(\d+)\}', src) == list(map(str, range(1, 30))), lang + ' numbers')
        require(record['verdict'] == 'PASS' and record['missing_glyphs'] == 0
                and record['overfull_boxes'] == record['undefined_references'] == 0, lang + ' TeX')
        for a, b in [(' en el enlace', ' in the link'), ('y', 'and'), (' libre', ' free'),
                     (' libre en el vértice', ' free at the vertex')]:
            src = src.replace(r'\text{' + a + '}', r'\text{' + b + '}')
        formulas = re.findall(r'\$\$.*?\$\$|\$[^\n$]+?\$', src, re.S)
        require(len(formulas) == record['inline_math_occurrences'] + record['display_blocks'], lang + ' math')
        match = (formulas, src.split('## References' if lang == 'en' else '## Referencias')[-1],
                 re.findall(r'\]\((figures/[^)]+)\)', src))
        require(previous is None or previous == match, 'Different formulas, figures, or references')
        previous = match
    for script, output in [('check_hinges', 'crosscheck'), ('check_five_parts', 'five_parts')]:
        run = subprocess.check_output([sys.executable, '-B', str(Path(__file__).with_name(script + '.py'))],
                                      cwd=root, encoding='utf8')
        require(run.splitlines() == read(validation / (output + '.txt')).splitlines(), script)


def reports(log):
    rows = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", log)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for name, printed in rows:
        require(not printed or set(map(str.strip, printed.split(','))) <= allowed, name)
    return rows


def formal_check(freeze):
    require(freeze['formal_status'] == 'PASS', 'No clean build certificate')
    subprocess.run([sys.executable, '-B', str(formal / 'audit.py'), '--sources-only'], check=True)
    inputs = json.loads(read(formal / 'inputs.json'))
    require(freeze['inventory_sha256'] == digest(formal / 'inputs.json'), 'Lean inputs')
    deps = json.loads(read(formal / 'dependencies.json'))
    manifest = json.loads(read(formal / 'lean/lake-manifest.json'))
    require(deps['revisions'] == {x['name']: x['rev'] for x in manifest['packages']}
            and deps == freeze['dependencies'], 'Package revisions')
    names = re.findall(r'^#print axioms (\S+)$', read(formal / 'lean/PaperE.lean'), re.M)
    result = json.loads(read(evidence / 'result.json'))
    objects = json.loads(read(evidence / 'objects.json'))
    require(result['result'] == 'PASS' and result['modules'] == len(objects) == 682 and
            result['source_inventory'] == freeze['inventory_sha256'], 'Lean record')
    require(set(objects) == {n[:-5].replace('/', '.') for n in inputs if n.endswith('.lean')}
            and all(re.fullmatch('[a-f0-9]{64}', h) for h in objects.values()), 'Object receipts')
    src=(formal/'lean/PaperE.lean').read_bytes()
    require(hashlib.sha256(src).hexdigest()==inputs['PaperE.lean'], 'Preprint 1.0 entry point')
    require('No project objects at start.' in read(evidence/'clean.log'),'Clean start')
    imported=json.loads(read(evidence/'import-objects.json'))
    require(imported=={k:h for k,h in objects.items() if k not in {'Hinges','Pieces','AuditCut','PaperE'}},'Unchanged fresh imports')
    parts=sorted(evidence.glob('imports*.log'))
    seen=set()
    for part in parts:
        data=read(part)
        reports(data)
        seen.update(re.findall(r'\] Built (\S+) \(',data))
    require(seen==set(imported) and len(seen)==678 and
            'Build completed successfully' in read(evidence/'imports.log'),'All imports built')
    log = read(evidence/'library.log')
    require(set(re.findall(r'\] Built (\S+) \(', log))=={'Hinges','Pieces','AuditCut','PaperE'},'Final four modules')
    require(freeze['entry_point_reports']==72 and freeze['module_count']==682,'Freeze counts')
    require('Build completed successfully' in log and not re.search(r'^error:|\bsorry(Ax)?\b|native_decide',log,re.M),
            'Lake build')
    require('All targets up-to-date' in read(evidence/'uptodate.log'),'Lake freshness')
    require([list(row) for row in reports(log)]==json.loads(read(evidence/'module-axioms.json')),'Module reports')
    rows=reports(read(evidence/'axioms.log'))
    require([n for n,_ in rows]==names and len(set(names))==72 and dict(rows)==result['axioms']
            and digest(evidence/'axioms.log')==result['audit'],'Entry point reports')
    require(all(set(map(str.strip,s.split(',')))=={'propext','Classical.choice','Quot.sound'}
                for _,s in rows),'Unexpected entry point axiom set')
    coverage=json.loads(read(formal/'COVERAGE.json'))
    text=src.decode('utf8').splitlines()
    for lang in ['en','es']:
        md=read(root/'01_manuscript'/('cut_'+lang+'.md'))
        results=re.findall(r'^\*\*(Theorem|Proposition|Lemma|Corollary|Teorema|Proposición|Lema|Corolario) (\d+\.\d+)',md,re.M)
        norm={'Teorema':'Theorem','Proposición':'Proposition','Lema':'Lemma','Corolario':'Corollary'}
        require(len(results)==12 and [norm.get(t,t).lower()+'_'+n.replace('.','_') for t,n in results]
                ==[item['name'].split('.')[1] for item in coverage[:12]],lang+' numbered statements')
    require([item['name'] for item in coverage[12:16]]==['PaperE.five_parts','PaperE.five_parts_deleted',
            'PaperE.five_parts_orders','PaperE.five_parts_count'],'Five-part examples')
    require([item['name'] for item in coverage[16:]]==['PaperE.piece_edge_count','PaperE.piece_difference',
            'PaperE.lemma_5_3_count'],'Exact piece counts')
    for item in coverage:
        name=item['name']
        require(name in names and re.match(r'^(theorem|alias) '+re.escape(name.split('.')[1])+r'\b',
                text[item['line']-1]),name)
    require(digest(formal/'COVERAGE.json')==freeze['coverage_sha256'],'Correspondence index')


if __name__ == '__main__':
    inventory()
    freeze = json.loads(read(integrity / 'FREEZE.json'))
    manuscripts(freeze)
    formal_check(freeze)
    print('PASS. Paper E manuscripts, finite checks, 682 module receipts and 72 entry point reports.')
