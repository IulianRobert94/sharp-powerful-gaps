# Source comparison and priority record

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

Research version prepared 26 December 2026. A local date establishes no public priority. No peer review is claimed. No public release, DOI or archival link is asserted for this version.

## Original question

- [Erdős, p. 31](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7) and the [formal catalogue, declaration `erdos_366`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/366.lean) specify the setting. The quantified statement checked here about a divisor of the upper integer does not decide the existential statement about the entire upper integer.
- At distance one, finiteness follows from rational abc. See [Sutherland's verified further theorems](https://math.mit.edu/~drew/alpoge-anon-claude/further/). Finiteness is not an exclusion of every case.

## Ingredients and earlier results

- The [author's earlier note on the two-term product for Erdős 367](https://github.com/IulianRobert94/erdos367-rfull-consecutive/blob/6cfe6aa39dddbcd1bbe9e44a818a4f6c424bc8a7/rfull-consecutive.tex#L191-L201) contains the quintic used here, up to affine transformation. The threshold for that product with equal fullness on both sides is a different question. See [earlier formal work](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/367.lean).
- [Dujella, On Hall's conjecture, p. 5 of preprint](https://web.math.pmf.unizg.hr/~duje/pdf/hall3.pdf#page=5) gives the identity equivalent to Danilov's construction. That identity and the underlying Pell equation are classical.
- The upper estimates import [the explicit abc theorem](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Abc.lean). See [Sutherland's checks](https://math.mit.edu/~drew/abc-lean/) of the arithmetic library. External checks of the library do not cover the deductions in this project.
- [Explicit gaps between cube-full and powerful integers](https://hexagonmath.org/pdf/2612.02830v1) and [Spectral gaps and powerful neighbours](https://hexagonmath.org/pdf/2612.06748v1) use additional spectral comparisons to obtain explicit small cutoffs. The [December catalogue proposal](https://github.com/google-deepmind/formal-conjectures/pull/11484) addresses the unit-distance exclusion. Neither those comparisons nor the finite searches enter the present proof.

## Questions checked for overlap

Searches on 26 December 2026 included the terms “largest cube-full divisor”, “cube-full part”, “powerful numbers”, “consecutive”, “Hall's conjecture”, “cube-full gaps” and the combinations with $3/4$, $7/3$, “Erdős 366” and “Erdős 367”. The comparison included the original statement, catalogue references, recent manuscripts, the classical identity and the author's prior construction.

The elementary upper exponent at a unit gap is a direct consequence of abc. The main results to compare for priority are the sharp lower exponent with a prescribed powerful predecessor, its unbounded logarithmic gain, and the sharp exponents for variable $k$-full gaps in both orders. I found no matching explicit theorem for this combination in the sources checked. This search cannot rule out earlier work in other terminology or unpublished manuscripts.

OpenAI Codex was used as a research, verification and writing tool.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/sharp-powerful-gaps/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/sharp-powerful-gaps/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
