# A graphic matroid with nonreal Kazhdan--Lusztig zeroes


**Bishal Deb**  
Yau Mathematical Sciences Center,
Tsinghua University, China.  
Email: bishal@gonitsora.com  
[Personal webpage](https://bishaldeb.com/)

> [!IMPORTANT]
> **Disclaimer — Work in progress**
>
> The author used AI tools to obtain a Lean formalization of the
> main result. The author intends to acquire a full human understanding
> of the proof, independently check the arguments, and rewrite them
> before submitting the manuscript to arXiv.
>
> This work should be considered a work in progress.

## Main theorem

There exists a simple connected graph $G$ with 100,384 vertices, 201,200 edges and treewidth 31 such that its matroidal Kazhdan--Lusztig polynomial of its graphic matroid has a non-log-concave coefficient sequence. This polynomial has a pair of nonreal conjugate zeros $z,\overline{z}$ such that $z$ in the upper half-plane satisfies

$$
\left|2^{1792}\sqrt{735}\,\operatorname{Im}(z)-1\right|<2^{-62}.
$$

## Lean statement

[GraphicKL.LocatedWitness.main](GraphicKL/LocatedWitness.lean#L202-L206) · Lean 4.36.0

The formal statement counts edges using the graph’s explicit edge list and represents complex zeros by Cauchy sequences of rational complex numbers.

<p align="center">
  <img src="assets/trust-level.png" width="96" alt="Shield with a check mark and a computer chip"><br>
  <strong>Trust level: Formally verified modulo one explicit computational assumption</strong>
</p>

This project’s badge is motivated by the trust spectrum introduced by [Sorani et al. (arXiv:2610.40551)](https://arxiv.org/abs/2610.40551).

The assumption concerns the [finite search for 4, 6 and 8 blocks](GraphicKL/CoreWordSearch.lean#L445-L456), which Lean checks using `native_decide`.

## Citation

If you use this formalization in your research, please cite this
repository using the following BibTeX entry.

```bibtex
@misc{GraphicKL2026,
  author       = {Deb, Bishal},
  title        = {A Graphic {Kazhdan--Lusztig} Polynomial
                  with a Nonreal Zero},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/USERNAME/nonrealrooted-KL-graphic},
  note         = {Lean 4 formalization}
}
```
