# Problem 9(ii) · Five-term arithmetic progressions

**Status — partial Lean formalisation.** The manuscript proposes a proof. The Lean project verifies a conditional reduction. The local simultaneous approximation estimate remains unproved here, so the project does not certify a solution to Problem 9(ii).

Let $r_5(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no five-term arithmetic progression of nonzero common difference. Ben Green's question asks whether there are absolute constants $c,C>0$ such that

$$
r_5(N) \le C\frac{N}{(\log N)^c}\qquad(N\ge 2).
$$

[Manuscript (PDF)](Five-term-progressions.pdf) · [LaTeX source](Five-term-progressions.tex) · [Lean project](Lean%20formalisation/) · [Verification log](Lean%20formalisation/verification.txt)

## What Lean proves

The main theorem in [Local.lean](Lean%20formalisation/Green9/Local.lean) has the following type.

```lean
theorem r5_bound_of_local (h : LocalRegularity) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c
```

The argument `h` is essential. [Extremal.lean](Lean%20formalisation/Green9/Extremal.lean) proves that the displayed conclusion is equivalent to the uniform bound on all progression-free subsets. [Reduction.lean](Lean%20formalisation/Green9/Reduction.lean) also proves `failure_forces_bad_tests` without any regularity premise. If the proposed bound fails, every choice of starting scale and polynomial cost gives an instance where the weighted approximation fails.

The main implication passes through three precisely defined propositions.

1. [LocalRegularity](Lean%20formalisation/Green9/Local.lean) asks for one simultaneous unweighted approximation on an ordinary progression.
2. [UnweightedRegularity](Lean%20formalisation/Green9/Unweighted.lean) gives covers of the whole group that can be refined at squared scales.
3. [DualRegularity](Lean%20formalisation/Green9/Regularity.lean) supplies a simultaneous approximation against a controlled weight. Lean derives bounded models and the proposed upper bound from this estimate.

Lean verifies each implication in this sequence. A proof of any one of these three inputs would suffice.

## The missing estimate

For a prime $8N<p\le16N$, consider the real fourth-order cube duals of functions bounded in absolute value by one on $\mathbb Z/p\mathbb Z$. The exact test family is defined in [Dual.lean](Lean%20formalisation/Green9/Dual.lean). Write $R(m)=\log(2N)/\log(2m)$. The local statement asks for fixed $K\ge128$ and an integer $e\ge1$ with the following property.

For $K\le J\le S$ and $S^{2e}\le\log(2N)$, take a list of `testBudget J` such duals and an ordinary progression $P\subseteq[1,N]$ with $R(|P|)\le S^e$. Resolve $1_P$ exactly as a sum of nonnegative multiples of indicators of progressions with $R(|Q|)\le S^{2e}$. For each test, the weighted sum of its absolute errors from constants on those pieces must be at most `fineTol S` times the mass of $P$. The pieces are shared by all tests. The constants may vary with the test and the piece.

This is a finite alternative to the manuscript's route. The draft uses graph-based tests and random progressions. The Lean project uses bounded real cube duals and, for the local route, exact covers. The change of test family and covering requirement needs mathematical justification. In particular, the graph, Fourier level-set and simultaneous approximation arguments in the PDF have not been verified end to end.

## Proof map

| Verified part | Main files |
| --- | --- |
| Records, pullbacks and density estimates on progressions | [Records](Lean%20formalisation/Green9/Records.lean), [Cells](Lean%20formalisation/Green9/Cells.lean), [Scales](Lean%20formalisation/Green9/Scales.lean) |
| Cyclic count, lifting to the interval and a strict count gap for large records | [Counts](Lean%20formalisation/Green9/Counts.lean), [Gap](Lean%20formalisation/Green9/Gap.lean) |
| Five-term generalized von Neumann inequality, cube pairing and successive bounded models | [Transfer](Lean%20formalisation/Green9/Transfer.lean), [Dual](Lean%20formalisation/Green9/Dual.lean), [Chain](Lean%20formalisation/Green9/Chain.lean) |
| Finite energy descent and projection onto common cells | [Model](Lean%20formalisation/Green9/Model.lean), [Projection](Lean%20formalisation/Green9/Projection.lean) |
| Combining local covers and controlling weighted errors on refinements | [Assemble](Lean%20formalisation/Green9/Assemble.lean), [Refinement](Lean%20formalisation/Green9/Refinement.lean), [Unweighted](Lean%20formalisation/Green9/Unweighted.lean) |
| Independent supporting lemmas on simultaneous Dirichlet approximation, subdivisions and signed sums of graphs | [Subdivision](Lean%20formalisation/Green9/Subdivision.lean), [Templates](Lean%20formalisation/Green9/Templates.lean) |

## Reproduce the checks

With Git and Elan installed, run the following from the repository root.

```sh
cd 'Problem 9(ii)/Lean formalisation'
./verify.sh
```

The project pins Lean 4.19.0 and Mathlib v4.19.0. The script fetches the required Mathlib cache, compiles the project in a fresh temporary directory with warnings treated as errors, and runs [Audit.lean](Lean%20formalisation/Audit.lean). With an existing dependency cache, use `lake env sh ./verify.sh --offline`. The usual `lake build Green9` target is also defined.

The audit checks theorem dependencies across all imported project modules, including private theorems. It rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`. The log also prints the main theorem types because explicit hypotheses do not appear in an axiom report.

## Manuscript

The PDF is the supplied draft, unchanged. Its SHA-256 digest is `d8af01ee16025c84cead08ce67332f438d86630dd8960a84daa0daac28dcd6cf`. To compile the source, run `pdflatex Five-term-progressions.tex` twice in this directory.
