# Erdős Problem 625

[A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers of a Random Graph](arxiv/main.pdf) studies the least number of classes in a partition of the vertices of a random graph. For a coloring all classes must be independent. For a cocoloring each class may be independent or a clique.

For $G_n\sim G(n,1/2)$ the manuscript proves

$$
\frac{(\log_2 n)^3}{n}\big(\chi(G_n)-\zeta(G_n)\big)\longrightarrow \frac14
$$

almost surely and in $L^p$ for every $1\le p<\infty$ under any coupling of the graphs. The paper also estimates both numbers individually. The restriction on disjoint large classes contributes the same correction to each estimate.

## Manuscript

- [Read the paper](arxiv/main.pdf) or open the [LaTeX source](arxiv/main.tex).
- [Download the source ZIP](arxiv/Erdos625_source.zip). The [package notes](arxiv/README.md) include compilation instructions and the bibliography.
- The [arXiv record](https://arxiv.org/abs/2608.30604) gives the submission history. The repository copy can be newer than the posted version.

## Formal verification

The [standalone Lean development for the limit theorem](https://github.com/SamPetkov/Erdos/blob/449e0c45eeaf8b35273a827cc3c95a78333da214/625/formalization/Erdos625HPSelfContained.lean) has a different scope from the earlier project in this directory. The paper identifies the declarations for the normalized limit, the seven-size bounds and the joint estimates. The source uses Lean 4.31.0 and the dependency versions at the linked commit.

The [earlier formalization](formalization/) proves an explicit uniform lower bound that suffices for divergence. Its [single-file proof](formalization/Erdos625SelfContained.lean) and [cloud replay record](https://github.com/SamPetkov/Erdos/tree/31bbe00c529a996bdb61b880120d71240172d18f/625/formalization/replay) remain available for that result.

The [finite checks](verification/) and [twelve-vertex illustration](assets/animations/) are supplementary. This is a preprint.
