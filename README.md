# A linear bound for square products of disjoint blocks

**Iulian Robert Andrei**  
Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper](paper/disjoint-blocks.pdf) · [LaTeX](paper/disjoint-blocks.tex) · [Ulas, Conjecture 4](https://www.e-periodica.ch/view/ens-001/2005/51/417) · [Related Erdős problem 363](https://www.erdosproblems.com/363)

For any positive length $k$, any positive integer $D$ and every $r≥2k-1$, there are infinitely many ordered sets of $r$ disjoint blocks of $k$ consecutive positive integers such that $D$ times the product of the entries is a square. The least entry can exceed any prescribed bound.

For mixed lengths, any multiset containing at least $2k-1$ copies of some $k$ works. In particular every list of more than $L(L-1)$ lengths from 1 to $L$ works when the spatial order is free.

[Cinna Davis's proof](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/proof/) and [mixed-length extension](https://itsdavis.com/solved-conjectures/results/ulas-disjoint-square-blocks/mixed-lengths/) already give existence at sufficiently large counts. This construction gives explicit sufficient counts independent of the square class and the lower endpoint. It does not settle [Erdős problem 930](https://www.erdosproblems.com/930).

## Construction

Set $A=\{1,\ldots,k-1\}$, $B=\{k,\ldots,2k-1\}$ and $C=(2k-1)!$. For a large multiple $T$ of $C$, start the blocks at $T/i+k$ for $i$ in $A$, and $T/j$ for $j$ in $B$. Each factor $T+ij$ in the rectangular array occurs in its row and its column. The total product is $(T/C)^k$ times a square. Shifting the block that starts at $T/k$ one step to the right multiplies this value by $(T+k^2)/T$. The paper explains how a Pell equation chooses the desired square class.

## Verification

Lean 4.36.0, with Mathlib pinned in [lakefile.toml](lakefile.toml). The complete target is `lake build MixedLength`.

| Module | Result |
|---|---|
| [PellShift](PellShift.lean) | Existence of the shifted parameter |
| [Rectangle](Rectangle.lean) | Row and column identity, one-step shift |
| [Batch](Batch.lean) | Separation, integrality, ordered base family |
| [CommonLength](CommonLength.lean) | Exact cardinality, infinitude and Ulas's square case |
| [MixedLength](MixedLength.lean) | Repeated length and bounded multiset statements |

All five declarations audited by `#print axioms` report only `propext`, `Classical.choice`, and `Quot.sound`. No numerical search enters the proof.

[Statements and audit](verification/Lean.txt) · [Verification file](verification/Audit.lean)

```sh
lake build
lake env lean verification/Audit.lean
```

[GitHub Actions](https://github.com/IulianRobert94/disjoint-blocks/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/disjoint-blocks) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
