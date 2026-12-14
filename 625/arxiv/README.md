# A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers of a Random Graph

The [35-page manuscript](main.pdf) is the repository revision of 14 December 2026. Its date records the [first arXiv submission on 31 August 2026](https://arxiv.org/abs/2608.30604v1). The posted version and this repository revision can differ.

## Result

For the uniform random graph, the difference between the chromatic and cochromatic numbers is asymptotic to $n/(4(\log_2 n)^3)$ almost surely. The normalized gap also converges in every finite $L^p$ for $p\ge1$. The argument uses class-size counts and bounds on the number of disjoint large classes. The same restriction enters the two individual estimates and cancels in their difference.

Page 26 gives the acknowledgements and describes the [Lean proof](https://github.com/SamPetkov/Erdos/blob/449e0c45eeaf8b35273a827cc3c95a78333da214/625/formalization/Erdos625HPSelfContained.lean). The references precede Appendices A–C. The paper gives a separate derivation of the bound on the running maximum in (8.1).

## Build

Extract [Erdos625_source.zip](Erdos625_source.zip) into an empty directory. Its four files are [main.tex](main.tex), [main.bbl](main.bbl), [references.bib](references.bib) and [petkov-preprint.sty](petkov-preprint.sty). Use a TeX distribution with pdfLaTeX, BibTeX, TikZ and the newtx fonts. Run the following in that directory.

    pdflatex -halt-on-error main.tex
    bibtex main
    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

The [abstract](arxiv-abstract.txt) and [comments](arxiv-comments.txt) are separate metadata. [MANIFEST.txt](MANIFEST.txt) lists the files in this directory. [SHA256SUMS](SHA256SUMS) covers all files except itself.
