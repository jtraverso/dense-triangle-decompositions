"""Convert the Markdown body with Pandoc, using the local series layout."""
from pathlib import Path
import re
import shutil
import subprocess
import sys

base = Path(__file__).resolve().parent
ms = base.parent / '01_manuscript'
lang = sys.argv[1]
assert lang in ('en', 'es')
src = (ms / f'cut_{lang}.md').read_text(encoding='utf8')
title = src.splitlines()[0][2:]
version = src.splitlines()[7].strip().strip('*')
layout = (base / 'layout/series_en.tex').read_text(encoding='utf8')
layout = layout.replace('@TITLE@', title).replace('@VERSION@', version)
heading = '## Resumen' if lang == 'es' else '## Abstract'
header, body = src.split(heading, 1)
links = re.findall(r'\[([^]]+)\]\((https?://[^)]+)\)', header)
doi = re.search(r'<(https://doi.org/[^>]+)>', header)
links = [(name, dest) for name, dest in links if not dest.startswith('https://orcid.org/')]
if doi:
    links.insert(0, ('DOI ' + doi[1].split('org/')[1], doi[1]))
layout = layout.replace('@LINKS@', r' \quad '.join(
    r'\href{' + url + '}{' + name + '}' for name, url in links))
if lang == 'es':
    layout = (layout.replace('english,11pt', 'spanish,11pt')
              .replace('[english]{babel}', '[spanish,es-noshorthands,es-tabla,es-nodecimaldot]{babel}')
              .replace('en-US', 'es-CL').replace('Independent researcher','Investigador independiente'))
body = heading + body

def table(m):
    grid, number, caption = m.groups()
    rows = [line[2:-2].split(' | ') for line in grid.strip().splitlines()]
    assert rows.pop(1) == ['---'] * 3 and all(len(row) == 3 for row in rows)
    data = [' & '.join(row) + r'\\' for row in rows]
    if number == '1':
        data = [line.replace(', ', r',\ ') for line in data]
    return '\n'.join([r'\begin{table}[H]', r'\centering\small',
        r'\begin{tabular}{@{}' + ('cll' if number == '1' else 'lll') + '@{}}',
        r'\toprule', data[0], r'\midrule', *data[1:], r'\bottomrule',
        r'\end{tabular}', r'\caption{' + caption + '}', r'\end{table}'])

def figure(m):
    name, num, caption = m.groups()
    diagram = (ms / 'figures' / (name + '.tikz')).read_text(encoding='utf8')
    return '\n'.join([r'\begin{figure}[H]', r'\centering', diagram.rstrip(),
                      r'\caption{' + caption + '}', r'\end{figure}'])

body = re.sub(r'(?m)^((?:\| .+ \|\n)+)\n\*\*(?:Table|Tabla) (\d+)\.\*\* (.+)$', table, body)
body = re.sub(r'(?m)^!\[.*?\]\(figures/(\w+)\.png\)\n\n\*\*(?:Figure|Figura) (\d+)\.\*\* (.+)$', figure, body)
body = re.sub(r'\n\n\$\$\n(.*?)\n\$\$\n\n', r'\n$$\n\1\n$$\n', body, flags=re.S)
body = body.replace('$\n##', '$\n\n##')
pandoc = sys.argv[2] if len(sys.argv) > 2 else shutil.which('pandoc')
out = subprocess.run([pandoc, '-f', 'markdown+tex_math_dollars+raw_tex', '-t',
                      'latex', '--wrap=none'], input=body, text=True, encoding='utf8',
                      check=True, capture_output=True).stdout
assert r'\#\#' not in out and len(re.findall(r'^#{2,3} ', body, re.M)) == len(re.findall(r'\\(?:sub){1,2}section\{',out))
assert out.count(r'\begin{figure}') == out.count(r'\begin{table}') == 2
out = re.sub(r'\\textbf\{((?:Theorem|Lemma|Proposition|Corollary|Corolario|Teorema|Lema|Proposición) [^{}]+)\}',
             r'\\Needspace{5\\baselineskip}\\textbf{\1}',out)
out = out.replace(r'cut\_sparse\_deletion\_normalized\_entropy\_stability', r'cut\_\allowbreak{}sparse\_\allowbreak{}deletion\_\allowbreak{}normalized\_\allowbreak{}entropy\_\allowbreak{}stability')
out = out.replace(r' \(\square\)',r'\nobreak\hspace{.3em}\hfill\(\square\)')
refs = r'\subsection{Referencias}' if lang == 'es' else r'\subsection{References}'
out = out.replace(refs, r'\Needspace{31\baselineskip}' + refs + r'\small\sloppy\setlength{\parskip}{3pt}')
(ms / f'cut_{lang}.tex').write_text(layout + out + '\n\\end{document}\n',encoding='utf8',newline='\n')
