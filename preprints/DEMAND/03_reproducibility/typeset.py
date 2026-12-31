"""Render the English or Spanish edition from Markdown with Pandoc and XeTeX."""
from pathlib import Path
import os,subprocess as sp,re,sys
lang=sys.argv[1]
assert lang in ('en','es')
es=lang=='es'
here=Path(__file__).resolve().parent
root=here.parent/'01_manuscript'
os.chdir(root)
src=Path(f'demand_{lang}.md').read_text('utf8')
formal='Formalización' if es else 'Formalization'
src=src.replace(f'[{formal}](#{formal.lower()})',r'\hyperlink{formalization}{'+formal+'}').replace('## '+formal+'\n','## '+formal+'\n\n'+r'\hypertarget{formalization}{}'+'\n')
title=src.splitlines()[0][2:]
assert title and src.startswith("# ")
head=(here/'layout.tex').read_text('utf8').replace('@TITLE@',title)
if es:
    head=head.replace('english,11pt','spanish,11pt').replace('[english]{babel}','[spanish,es-noshorthands,es-tabla,es-nodecimaldot]{babel}').replace('en-US','es-CL').replace('Independent researcher','Investigador independiente')
version=src.splitlines()[7].strip().strip('*')
links=re.findall(r'\[([^\]]+)\]\(([^)]+)\)',src.splitlines()[9])
doi=src.splitlines()[8].split('<')[1].split('>')[0]
head+=r'\begin{center}\textbf{'+version+r'}\\\small '+r' \quad '.join(r'\href{'+url+'}{'+name+'}' for name,url in [('DOI '+doi.split('org/')[1],doi)]+links)+r'\end{center}'+'\n'
tab=src[src.index('Tabla 1. Bisecciones' if es else 'Table 1. Bisections'):src.index('Leemos cada árbol' if es else 'Read each tree')]
rows=[line.strip('|').split('|') for line in tab.splitlines() if line.startswith('|')]
lines=[r'@@\begin{table}[H]\centering\small',r'\caption{'+tab.splitlines()[0][9:]+'}',r'\begin{tabular}{@{}lcc lrr@{}}\toprule']
for j,row in enumerate(rows):
    if j==1:
        lines.append(r'\midrule')
        continue
    row=[a.strip().strip(chr(96)) for a in row]
    if j==len(rows)-1:lines.append(r'\midrule')
    elif j:row[3]=r'\texttt{'+row[3]+'}'
    lines.append(' & '.join(row)+r'\\')
lines.append(r'\bottomrule\end{tabular}\end{table}@@')
src=src.replace(tab,'\n'.join(lines)+'\n\n')
oldfig=next(a for a in src.splitlines() if a.startswith('!['))
cap=oldfig.split('](')[0][2:]
src=src.replace(oldfig,r'@@\begin{figure}[H]\centering\includegraphics[width=.79\linewidth]{figures/rectangle.png}\caption{'+cap+r'}\end{figure}@@')

parts=src[src.index('## Resumen' if es else '## Abstract'):].split('@@')
for i in range(0,len(parts),2):
    parts[i]=sp.run([os.environ.get('PANDOC','pandoc'),'-f','markdown+tex_math_dollars+raw_tex','-t','latex','--wrap=none'],input=parts[i],encoding='utf8',capture_output=True,check=True).stdout
tex=''.join(parts)
tex=re.sub(r'\\textbf\{((?:Theorem|Lemma|Corollary|Proposition|Teorema|Lema|Corolario|Proposición) [^{}]+)\}',r'\\Needspace{5\\baselineskip}\\textbf{\1}',tex)
if es:tex=tex.replace(r'\subsection{Referencias}',r'\subsection{References}')
tex=tex.replace(r' \(\square\)',r'\nobreak\hspace{.25em}\(\square\)').replace(r'\subsection{References}',r'\Needspace{26\baselineskip}\subsection{References}\small\sloppy\setlength{\parskip}{3pt}')
if es:tex=tex.replace(r'\subsection{References}',r'\subsection{Referencias}')
f=Path(f'demand_{lang}.tex')
f.write_text(head+tex+"\n\\end{document}\n",encoding='utf8',newline='\n')
