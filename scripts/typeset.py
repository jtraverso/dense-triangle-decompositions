"""Generate the six edition TeX files from Markdown using Pandoc."""
from pathlib import Path
import re, subprocess, os
root=Path(__file__).resolve().parents[1]
layout=root/'preprints/INTEGRAL/03_reproducibility/layout'
for md in sorted((root/'preprints').rglob('*_*.md')):
    stem=md.stem
    if not re.fullmatch(r'(integral|entropy|companion)_(en|es)',stem):continue
    kind,lang=stem.split('_')
    title,author,meta,body=md.read_text(encoding='utf8').split('\n\n',3)
    title=title[2:];date,doi=meta.splitlines()
    pre=(layout/f'series_{lang}.tex').read_text(encoding='utf8')
    def table(m):
        lines=m[0].splitlines(); cap=''
        if lines[-1].startswith(('Table ','Tabla ')):cap=lines.pop().partition('. ')[2]
        rows=[l.strip('|').split('|') for l in lines if l.startswith('|') and not l.startswith('| ---')]
        widths=([.39,.47] if kind=='integral' and len(rows[0])==2 else [.13,.32,.46] if kind=='integral' and len(rows[0])==3 else [.221]*4 if kind=='integral' else [.26,.24,.41] if kind=='entropy' else [.46,.48])
        fmt='@{}'+''.join(r'>{\raggedright\arraybackslash}p{'+str(d)+r'\linewidth}' for d in widths)+'@{}'
        b=[r'\begin{table}[H]\centering\small',r'\begin{tabular}{'+fmt+'}',r'\toprule']
        for i,row in enumerate(rows):
            cells=[v.strip() for v in row]
            if kind=='companion' and i:
                cells[-1]=re.sub(r'(?<=[a-z0-9])(?=[A-Z])',lambda _:r'\allowbreak{}',cells[-1])
            b.append(' & '.join(cells)+r' \\')
            if i==0:b.append(r'\midrule')
        b.append(r'\bottomrule\end{tabular}')
        if cap:b.append(r'\caption{'+cap+'}')
        return '\n'.join(b+[r'\end{table}'])
    body=re.sub(r'(?m)^\| .*(?:\n\| .*)+(?:\n\n(?:Table|Tabla) \d+\. [^\n]+)?',table,body)
    body=re.sub(r'!\[(?:Figure|Figura) \d+\. (.*?)\]\((figures/[^)]+)\)',lambda m:r'\begin{figure}[H]\centering\includegraphics[width=.87\linewidth]{'+m[2]+r'}\caption{'+m[1]+r'}\end{figure}',body)
    bt=subprocess.run([os.environ.get('PANDOC','pandoc'),'--from=markdown+tex_math_dollars+raw_tex','--to=latex','--wrap=none','--syntax-highlighting=none'],input=body,capture_output=True,text=True,encoding='utf8',check=True).stdout
    bt=bt.replace(r'\(\square\)',r'\nobreak\hfill\(\square\)')
    if kind=='companion':
        bt=bt.replace(r'\begin{verbatim}',r'{\small\begin{verbatim}').replace(r'\end{verbatim}',r'\end{verbatim}'+'\n}')
        bt=re.sub(r'\\textbf\{((?:[A-Za-z0-9]+\\_)+[A-Za-z0-9]+)\}',lambda m:r'\texttt{'+m[1].replace(r'\_',r'\_\allowbreak{}')+'}',bt)
        bt=re.sub(r'\\textbf\{([a-zA-Z0-9./-]+\.(?:lean|json|md|txt))\}',lambda m:r'\texttt{'+re.sub(r'(?<=[a-z0-9])(?=[A-Z])|(?<=/)',lambda _:r'\allowbreak{}',m[1])+'}',bt)
    bt=re.sub(r'(\\textbf\{(?:Theorem|Lemma|Proposition|Corollary|Teorema|Lema|Proposición|Corolario) [^}]+\})',r'\\Needspace{5\\baselineskip}\1',bt)
    name=author.splitlines()[0].strip('* ');aff=author.splitlines()[1].strip()
    front=r'\hypersetup{pdfauthor={'+name+'},pdftitle={'+title+'},pdflang={'+lang+r'},colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue}'
    front+='\n'+r'\title{'+title+r'}\author{'+name+r'\\\small '+aff+r'\\\small \href{mailto:jtraverso@gmail.com}{jtraverso@gmail.com}\\\small \href{https://orcid.org/0009-0003-6068-4096}{ORCID: 0009-0003-6068-4096}}\date{}\begin{document}\raggedbottom\maketitle'
    front+='\n'+r'\begin{center}\textbf{'+date.strip().replace(' · ',' --- ')+r'}\\'+doi+r'\end{center}'
    md.with_suffix('.tex').write_text(pre+'\n'+front+'\n'+bt+'\n'+r'\end{document}'+'\n',encoding='utf8')

