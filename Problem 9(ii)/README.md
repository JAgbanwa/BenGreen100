# Problem 9(ii) · Five-term arithmetic progressions

Let $r_5(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no nonconstant five-term arithmetic progression. The Lean theorem `Green9.r5_bound` proves that there exist absolute real constants $c,C>0$ such that

$$
r_5(N) \le C\frac{N}{(\log N)^c}\qquad(N\ge 2).
$$

[Final theorems](Lean%20formalisation/Green9/Conclusion.lean) · [Statements with only Mathlib imports](Lean%20formalisation/Statements.lean) · [Verification log](Lean%20formalisation/verification.txt) · [Proof of the cover estimate](CommonCover.pdf)

The exponent $c$ is existential. The recurrence bound used to prove the result is explicit. Independent reproduction of the Lean checks and review of the mathematical argument are welcome.

## What the kernel checks

```lean
theorem r5_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c
```

[Extremal.lean](Lean%20formalisation/Green9/Extremal.lean) defines the maximum over the eligible subsets and proves it is attained. The equivalent theorem `five_term_bound` quantifies over each finite subset of the interval. Its progression condition is

$$
\forall a,d\in\mathbb N,\quad
\bigl(\forall i<5,\ a+id\in A\bigr)\ \Longrightarrow\ d=0 .
$$

Positive differences suffice because a decreasing progression can be read in reverse. The theorem has no regularity or recurrence hypothesis.

## Quantitative recurrence

Write $e_p(a)=\exp(2\pi i a/p)$. For any integer $p\ge1$, any set $F\subseteq\mathbb Z/p\mathbb Z$ of size at most $n$, any $\varepsilon>0$, and each fixed $d\in\{2,3\}$, there exists a positive integer $t$ with

$$
t\le\left(100+n+\left\lceil\frac{n+1}{\varepsilon}\right\rceil\right)^{11\,200\,000(n+1)^2},
\qquad |e_p(t^d a)-1|\le\varepsilon\quad(a\in F).
$$

One $t$ works for all $a$ at that degree. The square and cube steps can differ. The bound is uniform in the modulus, including composite moduli.

1. [Detect.lean](Lean%20formalisation/Green9/Detect.lean) expands a product of binomial kernels. Failure of recurrence up to $X$ gives an integer frequency vector $u$ with a large exponential sum and nonzero pairing with the input vector.
2. [WeylInverse.lean](Lean%20formalisation/Green9/WeylInverse.lean) proves the inverse estimate by differencing. [ManyLags.lean](Lean%20formalisation/Green9/ManyLags.lean) uses collisions of translates to gain the last factor of $X$ in the denominator.
3. [PivotDescent.lean](Lean%20formalisation/Green9/PivotDescent.lean) replaces a row of an integer matrix and uses an adjugate correction to annihilate its new evaluation. Every earlier zero row stays zero. Squared determinants avoid division in the cyclic group.
4. [PivotChain.lean](Lean%20formalisation/Green9/PivotChain.lean) counts the nonzero row evaluations. With $K=100+n+\lceil(n+1)/\varepsilon\rceil$ and $R=(K^{20(n+1)})^{40000}$, at most $m$ active rows require search length $R^{14(m+1)}$ and error at most $(m+1)/K$. The entry bound on the matrix stays fixed.
5. [PowerBudget.lean](Lean%20formalisation/Green9/PowerBudget.lean) starts at the identity matrix and simplifies the exponent. [PowerReturn.lean](Lean%20formalisation/Green9/PowerReturn.lean) combines the estimates. The statement `power_return_explicit` in [Conclusion.lean](Lean%20formalisation/Green9/Conclusion.lean) expands the bound and character in full.

## Preservation of progression lengths

For $S\ge128$ and any desired integer child length $L\ge1$, there is an absolute integer $c_0$ uniform in both parameters such that

$$
\mathcal B(S,\lceil S^{2000}\rceil,L,S^{-2000})\le (SL)^{S^{c_0}} .
$$

Here $\mathcal B$ is the explicit parent threshold `graphBound` in [RateGraphDefs.lean](Lean%20formalisation/Green9/RateGraphDefs.lean). The bound is proved by `graph_threshold`. The theorem `common_progression_cover` gives the disjoint partition directly from this length condition.

[Cost.lean](Lean%20formalisation/Green9/Cost.lean) distinguishes bounds polynomial in $S$ from those bounded by $(SL)^{S^{O(1)}}$. Only the former enter variable exponents. In particular a step bound may increase the reciprocal of the next tolerance, while the number of frequencies stays polynomial in $S$. The quadratic dependence on $n+1$ in the recurrence exponent is sufficient for this distinction.

| Choice | Explicit construction | Growth proof |
| --- | --- | --- |
| Common line and mixed steps | [RateBounds](Lean%20formalisation/Green9/RateBounds.lean), [RateMixed](Lean%20formalisation/Green9/RateMixed.lean) | [CostSteps](Lean%20formalisation/Green9/CostSteps.lean), [CostMixed](Lean%20formalisation/Green9/CostMixed.lean) |
| Sampled bases and smaller boxes | [RateSubboxes](Lean%20formalisation/Green9/RateSubboxes.lean) | [CostBudget](Lean%20formalisation/Green9/CostBudget.lean) |
| Local forms and their averages | [RateLocalDefs](Lean%20formalisation/Green9/RateLocalDefs.lean), [RateLocal](Lean%20formalisation/Green9/RateLocal.lean) | [CostLocal](Lean%20formalisation/Green9/CostLocal.lean) |
| Full graph family | [RateGraph](Lean%20formalisation/Green9/RateGraph.lean), [RateGraphCover](Lean%20formalisation/Green9/RateGraphCover.lean) | [CostGraph](Lean%20formalisation/Green9/CostGraph.lean) |

Put $e=c_0+2$ and let $\ell$ be the parent length. Under the scale hypotheses $S^{2e}\le\log(2N)$ and $\log(2N)/\log(2\ell)\le S^e$, [CoverLength.lean](Lean%20formalisation/Green9/CoverLength.lean) chooses

$$
L=\left\lfloor \exp\left(\frac{\log(2\ell)}{S^e}\right)\right\rfloor .
$$

It verifies $S^{c_0}\log(SL)\le\log\ell$ and $\log(2N)/\log(2L)\le S^{2e}$. Thus the parent is long enough, and every child has the required logarithmic ratio. [RateFinish.lean](Lean%20formalisation/Green9/RateFinish.lean) applies these inequalities before the graph tests are chosen. Sections 8 and 9 of [CommonCover.pdf](CommonCover.pdf) detail the recurrence and its use.

## Unconditional results for the graph tests

[GraphSubboxes.lean](Lean%20formalisation/Green9/GraphSubboxes.lean) proves `graph_subboxes` directly for a finite nonempty family of `GraphTest` functions. It requires no regularity or recurrence hypothesis. The theorem combines the following estimates.

### Completing the matrices

[Completion.lean](Lean%20formalisation/Green9/Completion.lean) proves `complete_matrix` for any finite abelian group of order $p$. Suppose at least $p^2/D$ entries are specified, each nonempty row contains at least $p/D$ entries, and the specified entries have compatible total row and column extensions. Each extended line graph $A$ must satisfy $|2A-2A|\le Mp$.

For $L\ge128D^2$, two passes of the construction retain at least $p^2/(16D^2)$ original entries and leave at most $10p^2/L$ positions where the two new extensions may disagree. The new line bound is the explicit polynomial `completionCost M D L`. The amount retained is independent of $L$.

[GraphCompletion.lean](Lean%20formalisation/Green9/GraphCompletion.lean) constructs the initial extensions, removes thin rows from each remainder and repeats the extraction. For $J\ge1$ and $L\ge128(2J)^2$, each test is approximated by a sum of $64J^2$ completed terms, with pointwise error at most $1/J$. A coefficient vanishes at every position outside its agreement domain.

### Choosing common steps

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

## From the cover to five-term progressions

[`bounded_graph_decomposition`](Lean%20formalisation/Green9/GraphReduction.lean) proves an unconditional approximation of the whole list of fourth-order duals by sums of graph averages. At scales $128\le J\le S$ the list of `testBudget J` duals requires at most $S^{2000}$ summands in total. For each dual, the error is at most `fineTol S / 2` at every point.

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

The project pins Lean 4.19.0 and Mathlib v4.19.0. With the dependencies and compiled cache already installed, use `lake env sh ./verify.sh --offline`. The [script](Lean%20formalisation/verify.sh) uses a fresh temporary directory and treats warnings as errors.

1. [Statements.lean](Lean%20formalisation/Statements.lean) declares two propositions with Mathlib alone. Each project source module is compiled in dependency order.
2. [Audit.lean](Lean%20formalisation/Audit.lean) traverses the dependencies of every project theorem, including private theorems. It rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`. It also displays the theorem types to expose any hypotheses.
3. [Replay.lean](Lean%20formalisation/Replay.lean) reads the project objects as data. It constructs a fresh environment containing only external dependencies, replays the safe declarations in Lean's kernel, and checks both proof constants at the types from the separately compiled statements. Lean's replay excludes unsafe and partial implementation declarations. No theorem is excluded. This second check uses the same Lean kernel.

The [verification log](Lean%20formalisation/verification.txt) combines the clean module checks in dependency order, the audit and the kernel replay. The recorded build used the pinned local dependency cache and ran independent modules in parallel. The audit covered 1,127 theorem declarations across 193 project modules. The kernel replay checked 1,124 distinct theorems. The 3 repeated entries were identical copies of automatically generated equation lemmas.

## Manuscripts

[Five-term-progressions.pdf](Five-term-progressions.pdf) · [Original source](Five-term-progressions.tex) · [CommonCover.pdf](CommonCover.pdf) · [Supplement source](CommonCover.tex)

The original PDF is unchanged. Its SHA-256 digest is `d8af01ee16025c84cead08ce67332f438d86630dd8960a84daa0daac28dcd6cf`. Compile each document separately with two passes of `pdflatex`. The formal verification applies to the Lean statements. The prose, including the discussion of complex inputs in the supplement, is a guide to the argument.
