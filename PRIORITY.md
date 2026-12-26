# Scope, statements and prior work

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

The literature and statement checks are dated 26 December 2026. OpenAI Codex assisted as a research and verification tool.

## Earlier results

- Erdős and Graham's finiteness question is [problem 363](https://www.erdosproblems.com/363). It was refuted for short blocks. Ulas, [On products of disjoint blocks of consecutive integers](https://www.e-periodica.ch/view/ens-001/2005/51/417), *L'Enseignement Mathématique* 51 (2005), 331–334, gives examples for length four. Conjecture 4 on page 333 asks about every sufficiently large fixed count for each common length at least five.
- [Bauer and Bennett, Theorem 2.2](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf) treat length four. [Bennett and van Luijk, Theorem 1.1](https://personal.math.ubc.ca/~bennett/BeVL-Oct18-2011b.pdf) treat length five from five blocks, and [Yıldız and Gürel](https://doi.org/10.1007/s00574-019-00158-9) study lengths six and seven. These results also show why the new sufficient count is not presented as optimal.
- The [earlier proof by Cinna Davis](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/proof/) settles Ulas's existence question. The [mixed-length extension](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/mixed-lengths/) also handles a prescribed square class beyond an endpoint, with a threshold allowed to depend on both in Section 2. Section 3 treats prescribed multisets. Both pages on [Solved Conjectures](https://itsdavis.com/) were checked. Its author credits OpenAI Codex as a tool.
- [Skałba](https://doi.org/10.4064/cm98-1-1) allows the number of blocks to vary. [Problem 930](https://www.erdosproblems.com/930) asks a different question about fixing that count before allowing the lengths to grow.

## Contribution examined

The rectangle and one-block shift in the [paper](paper/disjoint-blocks.pdf) give an explicit threshold $2k-1$ independent of both the prescribed square class $D$ and the endpoint $H$. A multiset with that many copies of one length $k$ suffices, so $r>L(L-1)$ works uniformly at maximum length $L$. The mixed statement allows a permutation of the lengths. See the [five checked declarations](verification/Lean.txt). The proof uses Mathlib's Pell theorem. It needs no external arithmetic computations.

Searches covered Ulas's conjecture, linear thresholds, prescribed square classes, disjoint consecutive blocks, polynomial parametrizations and indexed Lean proofs. I did not identify a precedent for the explicit uniform threshold in this search. No claim of global priority or optimality is inferred.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/disjoint-blocks/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/disjoint-blocks/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
