# Problem 9(ii) · Five-term arithmetic progressions

**Verification status.** Lean proves a common disjoint progression partition with mean oscillation at most $S^{-2000}$ for every one of at most $S^{2000}$ graph tests. The theorem holds for any prescribed minimum child length $L$ once the parent is sufficiently long. The new note gives a proposed proof of the required growth rate for the parent threshold. That rate remains to be verified in Lean, so the project does not yet formally certify Problem 9(ii).

[CommonCover.pdf](CommonCover.pdf) · [CommonCover.tex](CommonCover.tex) · [GraphCover.lean](Lean%20formalisation/Green9/GraphCover.lean) · [Verification log](Lean%20formalisation/verification.txt)

Let $r_5(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no five-term arithmetic progression with nonzero common difference. Ben Green asks whether there are absolute constants $c,C>0$ such that

$$
r_5(N) \le C\frac{N}{(\log N)^c}\qquad(N\ge 2).
$$

[Original manuscript (PDF)](Five-term-progressions.pdf) · [LaTeX source](Five-term-progressions.tex) · [Lean project](Lean%20formalisation/) · [Verification log](Lean%20formalisation/verification.txt)

## The implication for five-term progressions

The following theorem in [GraphReduction.lean](Lean%20formalisation/Green9/GraphReduction.lean) displays the outstanding quantitative premise explicitly.

```lean
theorem r5_bound_of_graphRegularity (reg : GraphRegularity) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c
```

[Extremal.lean](Lean%20formalisation/Green9/Extremal.lean) proves that the conclusion is equivalent to the uniform bound on every progression-free set. Three results explain the scope of the verification.

- **Order two.** [`order_two_split`](Lean%20formalisation/Green9/OrderTwo.lean) proves the simultaneous approximation statement for second-order duals with no regularity assumption. It combines the large Fourier spectra into one list and constructs a common partition by simultaneous Dirichlet approximation.
- **Order four.** [`bounded_graph_decomposition`](Lean%20formalisation/Green9/GraphReduction.lean) proves an unconditional approximation of the whole list of fourth-order duals by sums of graph averages. At scales $128\le J\le S$ the list of `testBudget J` duals requires at most $S^{2000}$ summands in total. For each dual, the error is at most `fineTol S / 2` at every point.
- **An obstruction.** [`failure_forces_bad_graphs`](Lean%20formalisation/Green9/Obstruction.lean) proves that if the logarithmic bound fails, every choice of starting scale and length exponent admits a list of graph averages that defeats all common covers at the prescribed accuracy.

## Unconditional results for the graph tests

[GraphSubboxes.lean](Lean%20formalisation/Green9/GraphSubboxes.lean) proves `graph_subboxes` directly for a finite nonempty family of `GraphTest` functions. It requires no regularity or recurrence hypothesis. The theorem combines the following estimates.

### Completing the matrices

[Completion.lean](Lean%20formalisation/Green9/Completion.lean) proves `complete_matrix` for any finite abelian group of order $p$. Suppose at least $p^2/D$ entries are specified, each nonempty row contains at least $p/D$ entries, and the specified entries have compatible total row and column extensions. Each extended line graph $A$ must satisfy $|2A-2A|\le Mp$.

For $L\ge128D^2$, two passes of the construction retain at least $p^2/(16D^2)$ original entries and leave at most $10p^2/L$ positions where the two new extensions may disagree. The new line bound is the explicit polynomial `completionCost M D L`. The amount retained is independent of $L$.

[GraphCompletion.lean](Lean%20formalisation/Green9/GraphCompletion.lean) constructs the initial extensions, removes thin rows from each remainder and repeats the extraction. For $J\ge1$ and $L\ge128(2J)^2$, each test is approximated by a sum of $64J^2$ completed terms, with pointwise error at most $1/J$. A coefficient vanishes at every position outside its agreement domain.

### Choosing common steps

[PowerHits.lean](Lean%20formalisation/Green9/PowerHits.lean) proves simultaneous recurrence for squares and cubes by a finite sequence of increments and a pigeonhole argument. For every $n$ and $\varepsilon>0$, there is a bound $B$ uniform over all moduli $p$ and sets of at most $n$ residues. For each degree $d=2,3$ separately there is $1\le t\le B$ with

$$
\max_{a\in S} |e_p(t^d a)-1|\le\varepsilon.
$$

[MixedFlattening.lean](Lean%20formalisation/Green9/MixedFlattening.lean) uses these results, four-row templates and concentration in both coordinates. For $L>2652$, any prescribed finite box side and any positive tolerance, it gives a common positive integer step with a bound independent of $p$. For each pair of side increments separately, at most $884p^2/L$ base pairs fail the mixed phase estimate. The error is measured by chord distance on the unit circle.

[LocalFrequency.lean](Lean%20formalisation/Green9/LocalFrequency.lean) controls the two boundary lines as well. A second step can be chosen after sampling the bases. Its bound is fixed before the side length of the outer box is chosen.

### Approximating a test on a box

The input points may enumerate an arbitrary parent progression. With $K$ sampled bases the mean squared error, averaged over summands and input points, is at most $5/K$. Let $I$ index all completed summands. For an outer box of side $D$, smaller side $N$, substep bound $B$, and phase tolerance $\varepsilon$, the error of replacing the sampled mean by the mean with fixed local frequencies at position $t$ is at most

$$
6BN/D + t\varepsilon + 5|I|\cdot 894/L.
$$

Here $N$ denotes the side length in the local theorem. The bound is uniform in the starting point. [LocalForm.lean](Lean%20formalisation/Green9/LocalForm.lean) proves that each resulting term is an average of expressions

$$
\mathbb E_{0\le v,w<N}\operatorname{Re}\big(F(t+v)G(t+w)H(t+v+w)c(v,w)\big)
$$

with all four factors bounded in modulus by one. The coefficient $c(v,w)$ is independent of $t$.

## The graph tests and the quantitative target

Write $G=\mathbb Z/p\mathbb Z$, with $8N<p\le16N$ prime. A graph average in the Lean argument has the form

$$
T(x)=\mathbb E_{h,k\in G}\, f(x+h)f(x+k)f(x+h+k)
\operatorname{Re}\!\left(1_V(h,k)c(h,k)e^{2\pi i x r(h,k)/p}\right).
$$

Here $f$ is real, $c$ is complex, both are bounded in absolute value by one, and $r$ assigns a frequency to each pair of shifts. For every nonempty row or column of $V$, the graph $A$ of the restricted frequency map satisfies

$$
|A|\ge p/S^{1100},\qquad |A+A|\le S^{17000}p.
$$

These bounds are proved for the summands in the decomposition. [Extension.lean](Lean%20formalisation/Green9/Extension.lean) also proves that each such slice separately extends to a full graph with explicit bounds on signed sumsets and their vertical fibres. Separate extensions need not agree with one another at the missing entries of the matrix.

The proposition [`GraphRegularity`](Lean%20formalisation/Green9/GraphReduction.lean) asks for fixed $K\ge128$ and an integer $e\ge1$. Let $S\ge K$, $S^{2e}\le\log(2N)$ and $R(m)=\log(2N)/\log(2m)$. Given at most $S^{2000}$ graph averages and an ordinary progression $P\subseteq[1,N]$ with $R(|P|)\le S^e$, find a single exact cover

$$
1_P=\sum_Q w_Q 1_Q,\qquad w_Q\ge0,\qquad R(|Q|)\le S^{2e}
$$

by ordinary progressions such that each test $T$ admits constants $b_{T,Q}$ with

$$
\sum_Q w_Q\sum_{x\in Q}|T(x)-b_{T,Q}|\le S^{-2000}|P|.
$$

## The common oscillation bound in Lean

[GraphCover.lean](Lean%20formalisation/Green9/GraphCover.lean) proves `graph_fit` for arbitrary list size $n$, error $\varepsilon>0$ and positive integer minimum child length $L$. For $S\ge128$ it gives a threshold $B(S,n,L,\varepsilon)$ **before** the choice of modulus, parent, or tests. For prime $p>N$ and any parent of positive step in $[1,N]$ with $|P|\ge B$, the result is a disjoint progression partition of $P$ with $|Q|\ge L$ and

$$
\forall i,\qquad \sum_Q\sum_{x\in Q}|T_i(x)-b_{i,Q}|\le\varepsilon |P|.
$$

The definition [`APFit`](Lean%20formalisation/Green9/APFit.lean) requires each parent point to belong to exactly one child. [`graph_oscillation`](Lean%20formalisation/Green9/GraphCover.lean) uses $n=\lceil S^{2000}\rceil$ and $\varepsilon=S^{-2000}$ and gives the normalized indicator identity and oscillation bound in the language of `GoodCell`. The length parameter for those cells is $R(L)$. Neither theorem assumes `GraphRegularity`.

| Part of the proof | Lean result |
| --- | --- |
| Expand the padded local form and extract bounded line averages | [`local_lines`](Lean%20formalisation/Green9/LocalLines.lean) |
| Write the short correlation on a shared cyclic group with Fourier coefficient mass at most four | [`line_series`](Lean%20formalisation/Green9/LineSeries.lean) |
| Pool the large frequencies, subdivide simultaneously, and charge the discarded energy on the parent | [`series_fit`](Lean%20formalisation/Green9/APFourier.lean) |
| Combine the line averages and obtain a single partition for the three-input expressions | [`lines_fit`](Lean%20formalisation/Green9/APLines.lean), [`local_fit`](Lean%20formalisation/Green9/APLocal.lean) |
| Sample an arbitrary finite average before fixing its cover | [`mixture_fit`](Lean%20formalisation/Green9/APMixture.lean) |
| Sum the errors over disjoint blocks and transfer to the original graph tests | [`APFit.glue`](Lean%20formalisation/Green9/APGlue.lean), [`graph_fit_interval`](Lean%20formalisation/Green9/APGraph.lean) |
| Transport by the parent parametrization and recover ordinary cells | [`GraphTest.affine`](Lean%20formalisation/Green9/APNormalize.lean), [`APFit.cells`](Lean%20formalisation/Green9/APCells.lean) |

## The growth rate

[CommonCover.pdf](CommonCover.pdf) gives a self-contained argument that at the prescribed list size and accuracy one may take $B=\lceil(SL)^{S^C}\rceil$ for an absolute $C$ and all sufficiently large $S$. Lemmas 2 and 3 supply the quantitative recurrence estimate. Section 7 calculates the cost of the three subdivisions and derives the asserted logarithmic ratio.

[`cover_length`](Lean%20formalisation/Green9/CoverLength.lean) proves the numerical choice of $L$ for this growth rate. [`three_scales`](Lean%20formalisation/Green9/ThreeScales.lean) also checks the intermediate integer lengths. These are arithmetic results. The existing Lean proof of simultaneous recurrence in [PowerHits.lean](Lean%20formalisation/Green9/PowerHits.lean) gives a finite bound. Formal verification of the quantitative recurrence and its propagation through the common steps remains necessary to justify the stated rate in Lean.

## How the proof fits together

Lean verifies each implication below. Establishing any one of these four inputs independently would suffice for the proposed bound.

1. [GraphRegularity](Lean%20formalisation/Green9/GraphReduction.lean) supplies a common cover for the graph averages. Summing the errors gives [LocalRegularity](Lean%20formalisation/Green9/Local.lean) for bounded fourth-order duals.
2. Local splits assemble into [UnweightedRegularity](Lean%20formalisation/Green9/Unweighted.lean), which provides refinements at successively squared scales.
3. Controlling the mean of the weight on the finer cells gives [DualRegularity](Lean%20formalisation/Green9/Regularity.lean).
4. [Reduction.lean](Lean%20formalisation/Green9/Reduction.lean) combines bounded models, the record argument and the five-term count to obtain the desired inequality.

| Verified step | Main files |
| --- | --- |
| Fourier expansion and uniform truncation | [Fourier](Lean%20formalisation/Green9/Fourier.lean), [DualSpectrum](Lean%20formalisation/Green9/DualSpectrum.lean), [SpectralTail](Lean%20formalisation/Green9/SpectralTail.lean) |
| Large correlations and extraction of a subset with few differences | [CorrelationPairs](Lean%20formalisation/Green9/CorrelationPairs.lean), [Extraction](Lean%20formalisation/Green9/Extraction.lean), [Walks](Lean%20formalisation/Green9/Walks.lean) |
| Selection in both coordinates, pruning and control of the discarded mass | [Matrix](Lean%20formalisation/Green9/Matrix.lean), [Prune](Lean%20formalisation/Green9/Prune.lean), [Mask](Lean%20formalisation/Green9/Mask.lean) |
| Fourth-order decomposition and bounds on the number of terms | [GraphTerms](Lean%20formalisation/Green9/GraphTerms.lean), [Pieces](Lean%20formalisation/Green9/Pieces.lean), [TermCount](Lean%20formalisation/Green9/TermCount.lean) |
| Records, pullbacks and density estimates | [Records](Lean%20formalisation/Green9/Records.lean), [Cells](Lean%20formalisation/Green9/Cells.lean), [Scales](Lean%20formalisation/Green9/Scales.lean) |
| Cyclic counts, lifting and the strict count gap | [Counts](Lean%20formalisation/Green9/Counts.lean), [Gap](Lean%20formalisation/Green9/Gap.lean) |
| Five-term generalized von Neumann inequality and successive bounded models | [Transfer](Lean%20formalisation/Green9/Transfer.lean), [Dual](Lean%20formalisation/Green9/Dual.lean), [Chain](Lean%20formalisation/Green9/Chain.lean) |
| Energy descent, projection and refinement | [Model](Lean%20formalisation/Green9/Model.lean), [Projection](Lean%20formalisation/Green9/Projection.lean), [Refinement](Lean%20formalisation/Green9/Refinement.lean) |

## Reproduce the checks

With Git and Elan installed, run the following from the repository root.

```sh
cd 'Problem 9(ii)/Lean formalisation'
./verify.sh
```

The project pins Lean 4.19.0 and Mathlib v4.19.0. The script fetches the required Mathlib cache, compiles the project into a fresh temporary directory with warnings treated as errors, and runs [Audit.lean](Lean%20formalisation/Audit.lean). With an existing dependency cache, use `lake env sh ./verify.sh --offline`. The usual `lake build Green9` target is also defined.

The audit checks theorem dependencies across all imported project modules, including private theorems. It rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`. The log also prints the main theorem types because explicit hypotheses do not appear in an axiom report. A successful build establishes the displayed implications while leaving `GraphRegularity` open.

## Manuscript

The original `Five-term-progressions.pdf` is unchanged. Its SHA-256 digest is `d8af01ee16025c84cead08ce67332f438d86630dd8960a84daa0daac28dcd6cf`. To compile the source, run `pdflatex Five-term-progressions.tex` twice in this directory. The supplementary proof builds separately with two runs of `pdflatex CommonCover.tex`.

### Last verification

The verification log records 153 source module checks and the audit of 877 theorem declarations in 154 project modules, including the aggregate module. The checks ran in stages with a fresh build directory and the pinned dependency cache. The log combines the module checks in dependency order and the final audit output. The same checks are listed in the verification script.
