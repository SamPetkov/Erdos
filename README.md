# Erdős problem research

- On Hexagon · [Erdős 625, chromatic and cochromatic numbers](https://hexagonmath.org/2611.00562v1) · [Companion repository](https://github.com/SamPetkov/Erdos625-formalization)
- On Hexagon · [Erdős 593, obligatory triple systems](https://hexagonmath.org/2611.00563v1) · [Companion repository](https://github.com/SamPetkov/Erdos593-formalization)

[![License: CC BY 4.0](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

This repository collects self-contained research dossiers on individual
Erdős problems.

<!-- mathematical-illustration -->
## How many colors can you save by allowing cliques?

Flip a fair coin independently for each pair of vertices to decide whether to join them. A coloring splits the vertices into groups with no edges inside. In a **cocoloring**, each group can also be a **clique**, with every possible edge. Three fixed groups of three vertices have nine internal pairs. Of their 512 equally likely edge patterns, one gives a coloring and eight give cocolorings.

Erdős and Gimbel asked whether the saving in the *minimum* number of groups grows without bound with high probability. The difficulty is that the largest candidate groups can overlap. The [Problem 625 preprint](625/arxiv/main.pdf) shows that the cost of requiring disjoint groups cancels when subtracting the two estimates. On $n$ vertices, the saving is asymptotic to $n/(4(\log_2 n)^3)$ almost surely.

![Three groups of three vertices switch between empty and complete, tracing all eight binary labels of a cube. Only 000 also gives an ordinary coloring.](docs/intuition/motion.gif)

Each corner records one valid pattern for this fixed partition, with 0 for no edges and 1 for all three edges within a group.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Available dossiers

- [Problem 593](593/) -- the maintained `Erdos593` repository, linked here as
  a Git submodule.
- [Problem 625](625/) gives the [asymptotic chromatic–cochromatic gap](625/arxiv/main.pdf)
  for the uniform random graph, with a [Lean proof of the limit](https://github.com/SamPetkov/Erdos/blob/449e0c45eeaf8b35273a827cc3c95a78333da214/625/formalization/Erdos625HPSelfContained.lean)
  and the [earlier lower-bound formalization](625/formalization/).

The canonical Problem 625 publication package is in [`625/arxiv/`](625/arxiv/).
Problem 593 submission files remain in [`arxiv_preprints/`](arxiv_preprints/).

Both manuscripts are preprints and have not undergone external peer review.
The repository makes the arguments and supporting material available for
expert scrutiny; it does not assert an official change in the published status
of either Erdős problem.

## Citation and license

Original repository material is licensed under the
[Creative Commons Attribution 4.0 International License](LICENSE). When the
license requires attribution, credit **Samuil Petkov**, link to this repository
when reasonably practicable, identify CC BY 4.0, and state whether changes were
made. Scholarly users are also asked to cite the project using
[`CITATION.cff`](CITATION.cff).

See [`LICENSE_SCOPE.md`](LICENSE_SCOPE.md) for the scope of the license and the
exclusions for third-party literature, source scans, dependencies, and files
carrying their own notices.
