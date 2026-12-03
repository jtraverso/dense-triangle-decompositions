"""Convert the English manuscript to the established Paper A LaTeX layout."""
import re
import subprocess
import sys
from pathlib import Path


pandoc, template = map(Path, sys.argv[1:3])
language = sys.argv[3] if len(sys.argv) == 4 else "en"
if language not in ("en", "es"):
    raise SystemExit("Expected language en or es")
spanish = language == "es"
draft = Path(__file__).resolve().parents[1] / f"01_manuscript/rigidity_{language}.md"
source = draft.read_text(encoding="utf-8")
title = source.splitlines()[0].removeprefix("# ")
body = source[source.index("## Resumen" if spanish else "## Abstract") :]
series_label = "**Artículo C" if spanish else "**Paper C"
version = next(line.strip("* ") for line in source.splitlines() if line.startswith(series_label))
version = version.replace(" · ", " --- ")
doi = re.search(r"DOI: <https://doi\.org/(10\.\d+/zenodo\.\d+)>", source).group(1)
preamble = template.read_text(encoding="utf-8").split(r"\hypersetup")[0]
preamble = "% Inherited from Paper A v1.0 of the dense triangle decomposition series.\n" + preamble
preamble = preamble.replace("\\usepackage{float}\n", "")
preamble = preamble.replace(r"\usepackage{hyperref,bookmark}", "\\usepackage{float}\n" + r"\usepackage{hyperref,bookmark}")
converted = subprocess.run([str(pandoc), "--from=markdown+tex_math_dollars",
                            "--to=latex", "--wrap=none"], input=body, text=True,
                           encoding="utf-8", capture_output=True, check=True).stdout
converted = re.sub(r"\\textbf\{((?:Theorem|Lemma|Corollary|Proposition|Teorema|Lema|Corolario|Proposición) [^{}]+)\}",
                   r"\\Needspace{5\\baselineskip}\\textbf{\1}", converted)
converted = re.sub(r"\n\\emph\{((?:Table|Tabla) [123])\.", r"\n\\nopagebreak[4]\n\\emph{\1.", converted)
converted = converted.replace(r" \(\square\)", r"\nobreak\hspace{.25em}\(\square\)")
references = "Referencias" if spanish else "References"
converted = converted.replace(r"\subsection{" + references + "}", r"\Needspace{14\baselineskip}\subsection{" + references + "}")
converted = converted.replace(r"\begin{figure}", r"\begin{figure}[!htbp]")
converted = re.sub(r"\\includegraphics(?:\[[^\]\n]*\])?\{(figures/[^{}]+)\.png\}",
                   r"\\includegraphics[width=.9\\linewidth]{\1.pdf}", converted)
converted = re.sub(r"\\caption\{(?:Figure|Figura) [12]\. ", r"\\caption{", converted)
pdf_language = "es" if spanish else "en-US"
affiliation = "Investigador independiente" if spanish else "Independent researcher"
header = "\n".join([
    r"\hypersetup{pdftitle={" + title + r"},pdfauthor={Juan Pablo Traverso Gianini},pdflang={" + pdf_language + r"},colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue}",
    r"\title{" + title + r"}",
    r"\author{Juan Pablo Traverso Gianini\\\small " + affiliation + r", Santiago, Chile\\\small \href{mailto:jtraverso@gmail.com}{jtraverso@gmail.com}\\\small \href{https://orcid.org/0009-0003-6068-4096}{ORCID: 0009-0003-6068-4096}}",
    r"\clubpenalty=10000\widowpenalty=10000\displaywidowpenalty=10000",
    r"\date{}\begin{document}\raggedbottom\maketitle",
    r"\begin{center}\textbf{" + version + r"}\\DOI \url{https://doi.org/" + doi + r"}\end{center}",
])
draft.with_suffix(".tex").write_text(preamble + header + "\n" + converted
                                    + "\n\\end{document}\n", encoding="utf-8")
