# Problem 9(ii) · Five-term arithmetic progressions

Ben Green asks the following question in *100 Open Problems* (December 2025 update, Section 2, p. 6).

> **Problem 9(ii).** Is $r_5(N) \ll N(\log N)^{-c}$?

**The answer is yes.** [The Lean theorem `Green9.r5_bound`](Lean%20formalisation/Green9/Conclusion.lean#L74-L77) proves this bound unconditionally.

Here $r_5(N)$ is the largest size of a subset of $[N]=\{1,\ldots,N\}$ containing no nonconstant five-term arithmetic progression. The proof gives absolute constants $c,C>0$ such that

$$
r_5(N)\le C\,N(\log N)^{-c}\qquad\text{for every integer }N\ge2.
$$

The theorem establishes the existence of a positive exponent without specifying a numerical value for it.

**[Read the manuscript](Five-term-progressions.pdf)** · [LaTeX source](Five-term-progressions.tex) · [Lean project](Lean%20formalisation) · [Verification log](Lean%20formalisation/verification.txt)

## Manuscript

*A logarithmic bound for five-term progression-free sets* combines the density argument and the common progression cover in one paper. Theorem 1.1 states the bound. Appendix A.1 on p. 32 indexes all 24 numbered results. Clicking a declaration in the PDF opens its source line in [the verified revision](https://github.com/JAgbanwa/BenGreen100/commit/526af106890d7fee0194156744556870833879a5). The Lean source tree is unchanged.

| Paper | Role in the proof | Principal Lean declarations |
| --- | --- | --- |
| Theorem 1.1 | Bound on individual sets and on the maximum | [`five_term_bound`](Lean%20formalisation/Green9/Conclusion.lean#L80), [`r5_bound`](Lean%20formalisation/Green9/Conclusion.lean#L74) |
| Theorem 1.2 | A common partition for all graph tests | [`common_progression_cover`](Lean%20formalisation/Green9/Conclusion.lean#L41), [`graphRegularity`](Lean%20formalisation/Green9/Conclusion.lean#L58) |
| Sections 2–4 | Record densities, comparison of five-term counts and the weighted model argument | [`record_gap`](Lean%20formalisation/Green9/Gap.lean#L68), [`multiscale`](Lean%20formalisation/Green9/Chain.lean#L64), [`r5_bound_of_graphRegularity`](Lean%20formalisation/Green9/GraphReduction.lean#L90) |
| Theorems 5.1 and 6.1 | Decompose fourth-order duals and complete the partial frequency graphs | [`bounded_graph_decomposition`](Lean%20formalisation/Green9/GraphReduction.lean#L42), [`graph_completion`](Lean%20formalisation/Green9/GraphCompletion.lean#L30) |
| Theorem 7.1 | Simultaneous recurrence at each of degrees two and three | [`power_return_explicit`](Lean%20formalisation/Green9/Conclusion.lean#L14) |
| Lemmas 8.1 and 8.2 | Choose common steps for lines and mixed differences | [`rate_line_flattening`](Lean%20formalisation/Green9/RateLines.lean#L18), [`rate_mixed_flattening`](Lean%20formalisation/Green9/RateMixed.lean#L20) |
| Sections 9–10 | Reduce local averages to lines and partition a family of mixtures | [`local_family`](Lean%20formalisation/Green9/LocalFamily.lean#L20), [`rate_mixture_fit`](Lean%20formalisation/Green9/RateLocal.lean#L135) |
| Theorem 11.1 | Control sampled boxes and obtain an exact disjoint partition | [`rate_graph_subboxes`](Lean%20formalisation/Green9/RateSubboxes.lean#L16), [`rate_graph_fit`](Lean%20formalisation/Green9/RateGraphCover.lean#L16) |
| Theorem 12.1 | Bound the parent length and choose a long enough child length | [`graph_threshold`](Lean%20formalisation/Green9/Conclusion.lean#L26), [`cover_length`](Lean%20formalisation/Green9/CoverLength.lean#L12) |
| Appendix A | Compare statements, audit dependencies and replay proofs | [Statements](Lean%20formalisation/Statements.lean), [Audit](Lean%20formalisation/Audit.lean), [Replay](Lean%20formalisation/Replay.lean) |

The [two earlier drafts](https://github.com/JAgbanwa/BenGreen100/tree/99841f6bee46e9a1107450b41d45c8c7d181bb62/Problem%209%28ii%29) remain available in Git history. The current source is self-contained. See [building the PDF](#building-the-pdf) for commands and file checksums.

## Why this is exactly Green’s question

Green defines $[N]$ and $\ll$ on p. 2 and $r_k(N)$ immediately before Problem 9 on p. 6.

| Green’s formulation | Corresponding Lean statement |
| --- | --- |
| Subsets of $[N]$ | `A ⊆ Finset.Icc 1 N` includes both endpoints. |
| No nontrivial five-term progression | [`APFree`](Lean%20formalisation/Green9/Basic.lean#L20-L21) requires $d=0$ whenever $a+id$ belongs to $A$ for all $i=0,1,2,3,4$. A decreasing progression can be read in reverse. |
| Largest size $r_5(N)$ | [`r5_attained` and `card_le_r5`](Lean%20formalisation/Green9/Extremal.lean#L27-L43) prove that an eligible set attains this size and every eligible set has at most this size. |
| $r_5(N)\ll N(\log N)^{-c}$ | Both constants are chosen before $N$. The exponent is positive, `Real.log` is the natural logarithm, and division by $(\log N)^c$ equals multiplication by $(\log N)^{-c}$ for $N\ge2$. |

```lean
theorem r5_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (r5 N : ℝ) ≤ C * N / (Real.log N) ^ c
```

The cutoff $N\ge2$ avoids $\log 1=0$. A bound valid for all sufficiently large $N$ extends to this range by enlarging $C$ over finitely many values. [`problem9ii_iff_r5`](Lean%20formalisation/Green9/Extremal.lean#L46-L59) proves equivalence with the bound on every eligible subset. [`five_term_bound`](Lean%20formalisation/Green9/Conclusion.lean#L78-L85) spells out that version.

A [separate Lean comparison](#independent-statement-check) lists all five terms, defines the maximum again, and uses Mathlib’s `=O[atTop]`. It proves the equivalence in both directions before applying `Green9.problem9ii`.

## Fresh-clone verification

On 1 January 2027, a fresh clone of [commit `526af10`](https://github.com/JAgbanwa/BenGreen100/commit/526af106890d7fee0194156744556870833879a5) passed Git’s strict integrity check. All 196 tracked Lean files passed with Lean 4.19.0 and warnings treated as errors. The build started with an empty project output directory, used the pinned external dependency cache, and compiled independent modules in parallel.

The axiom audit covered 1,127 theorem declarations across 193 project modules. Lean’s kernel replay checked 1,124 distinct theorems. The three repeated entries were identical copies of automatically generated equation lemmas. No theorem uses `sorry`, `admit` or a project-specific axiom. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. The proof of the five-term bound also passed a kernel check against a [statement compiled with Mathlib alone](Lean%20formalisation/Statements.lean#L18-L22).

The verification checks Lean’s formal statements and proof terms. The mathematical exposition and its correspondence to those statements remain open to mathematical review. All 219 distinct declarations linked from the paper were also checked by name against the compiled project.

## How the proof fits together

For a fixed $c>0$, take a record of the quantity $(|A|/N)\log(2N)^c$ over eligible sets up to length $N$. The set pulled back from a progression of length $\ell$ is again progression-free. The record property bounds its relative density by a factor of $(\log(2N)/\log(2\ell))^c$ times the density on the full interval. Sections 2–4 use this control to compare a sequence of bounded models. A sufficiently large record would force the normalized five-term counts to be both close and separated by a strict gap.

The central input is one partition for the entire family of tests. For prime $8N<p\le16N$ let $G=\mathbb Z/p\mathbb Z$. The graph averages of [Section 1](Five-term-progressions.pdf) have the form

$$
T(x)=\operatorname{Re}\mathbb E_{h,k\in G}\, f(x+h)f(x+k)f(x+h+k)
1_V(h,k)c(h,k)e_p(xr(h,k)).
$$

Here $f$ is real and $c$ is complex, both bounded by one in modulus. On each nonempty row or column of $V$ the graph $B$ of the restricted frequency map satisfies $|B|\ge p/S^{1100}$ and $|B+B|\le S^{17000}p$. The full definition is [`GraphTest`](Lean%20formalisation/Green9/GraphReduction.lean#L18).

Write $R_N(m)=\log(2N)/\log(2m)$. For an absolute integer $e\ge1$, let $S\ge128$ satisfy $S^{2e}\le\log(2N)$. If $P\subseteq[N]$ is a progression with $R_N(|P|)\le S^e$, then for any list of at most $S^{2000}$ tests there is one disjoint partition of $P$ into progressions $Q$ with $R_N(|Q|)\le S^{2e}$ and constants satisfying

$$
\sum_Q\sum_{x\in Q}|T_i(x)-b_{i,Q}|\le S^{-2000}|P|\qquad\text{for each }i .
$$

Every point belongs to exactly one child by [`APFit`](Lean%20formalisation/Green9/APFit.lean#L15). Passing to the indicators gives [`GraphRegularity`](Lean%20formalisation/Green9/GraphReduction.lean#L56) by [`APFit.cells`](Lean%20formalisation/Green9/APCells.lean#L31). The bounds in Sections 7–12 are what make the length requirement possible. In particular, Lemma 8.2 allows at most $884p^2/A$ exceptional base pairs for **each fixed displacement**. Section 11 averages the marked proportion over offsets and bases. This keeps the loss independent of the box side.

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

It verifies $S^{c_0}\log(SL)\le\log\ell$ and $\log(2N)/\log(2L)\le S^{2e}$. Thus the parent is long enough, and every child has the required logarithmic ratio. [RateFinish.lean](Lean%20formalisation/Green9/RateFinish.lean) applies these inequalities before the graph tests are chosen. Sections 7, 8 and 12 of the [manuscript](Five-term-progressions.pdf) give the recurrence, the common steps and the length calculation.

## Reproduce the checks

With Git and Elan installed, the following commands build the project from a fresh clone.

```sh
git clone https://github.com/JAgbanwa/BenGreen100.git
cd 'BenGreen100/Problem 9(ii)/Lean formalisation'
./verify.sh
```

The project pins Lean 4.19.0 and Mathlib v4.19.0. With the dependencies and compiled cache already installed, use `lake env sh ./verify.sh --offline`. The [script](Lean%20formalisation/verify.sh) uses a fresh temporary directory and treats warnings as errors.

1. [Statements.lean](Lean%20formalisation/Statements.lean) declares two propositions with Mathlib alone. Each project source module is compiled in dependency order.
2. [Audit.lean](Lean%20formalisation/Audit.lean) traverses the dependencies of every project theorem, including private theorems. It rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`. It also displays the theorem types to expose any hypotheses.
3. [Replay.lean](Lean%20formalisation/Replay.lean) reads the project objects as data. It constructs a fresh environment containing only external dependencies, replays the safe declarations in Lean’s kernel, and checks both proof constants at the types from the separately compiled statements. Replay excludes unsafe and partial implementation declarations. Every theorem is checked. This second check uses the same Lean kernel.

The [verification log](Lean%20formalisation/verification.txt) records these checks. The fresh-clone run reproduced the axiom audit and kernel replay output byte for byte.

## Independent statement check

`CheckGreen.statement_iff` proves `Green9.Problem9ii ↔ CheckGreen.question`. Its proof was checked with only `Green9.Extremal` and Mathlib’s asymptotics definitions imported, before importing the final theorem. It works for each fixed exponent when converting the numerical inequality to big-O and back. The last line of the proof then uses `Green9.problem9ii` to establish the big-O statement itself.

<details>
<summary>Show the separately checked Lean proof and reproduction commands</summary>

This additional comparison is separate from `verify.sh`. From the `Lean formalisation` directory, run the following commands to extract and check the Lean code below.

```sh
lake build Green9
checkdir=$(mktemp -d)
sed -n '/^import Green9\.Conclusion$/,/^end CheckGreen$/p' ../README.md > "$checkdir/CheckGreen.lean"
lake env lean -DwarningAsError=true "$checkdir/CheckGreen.lean"
```

```lean
import Green9.Conclusion
import Mathlib.Analysis.Asymptotics.Defs

open Filter Asymptotics
namespace CheckGreen

def noFive (A : Finset ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ A ∧ a+d ∈ A ∧ a+2*d ∈ A ∧
    a+3*d ∈ A ∧ a+4*d ∈ A

noncomputable def extremal (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).powerset.filter noFive).sup Finset.card

def question : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun N => (extremal N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * (Real.log N) ^ (-c))

theorem noFive_iff (A : Finset ℕ) : noFive A ↔ Green9.APFree A := by
  constructor
  · intro h a d ha
    by_contra hd
    exact h ⟨a, d, Nat.pos_of_ne_zero hd, by simpa using ha 0 (by decide),
      by simpa using ha 1 (by decide), ha 2 (by decide), ha 3 (by decide),
      ha 4 (by decide)⟩
  · rintro h ⟨a, d, hd, h0, h1, h2, h3, h4⟩
    apply hd.ne'
    apply h a d
    intro i hi
    have cases5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases5 with rfl | rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · exact h2
    · exact h3
    · exact h4

theorem maximum_agrees (N : ℕ) : extremal N = Green9.r5 N := by
  classical
  unfold extremal
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr ?_
    intro A h
    obtain ⟨hs,hf⟩ := Finset.mem_filter.mp h
    exact Green9.card_le_r5 (Finset.mem_powerset.mp hs) ((noFive_iff A).mp hf)
  · obtain ⟨A,hs,hf,he⟩ := Green9.r5_attained N
    rw [he]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs,(noFive_iff A).mpr hf⟩)

theorem uniform_iff_bigO (r : ℕ → ℕ) (c : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
       (r N : ℝ) ≤ C * N / (Real.log N) ^ c) ↔
    (fun N => (r N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * (Real.log N) ^ (-c)) := by
  let g (n : ℕ) := (n : ℝ) * (Real.log n) ^ (-c)
  have logpos (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n from hn))
  have gp (n : ℕ) (hn : 2 ≤ n) : 0 < g n :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos (logpos n hn) _)
  have form (n : ℕ) (hn : 2 ≤ n) (C : ℝ) :
      C * g n = C * n / (Real.log n) ^ c := by
    unfold g
    rw [Real.rpow_neg (logpos n hn).le, ← mul_assoc, div_eq_mul_inv]
  change _ ↔ (fun n => (r n : ℝ)) =O[atTop] g
  constructor
  · rintro ⟨C, _, h⟩
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (gp n hn).le,
      form n hn]
    exact h n hn
  · intro h
    obtain ⟨C, hC, hc⟩ := h.exists_pos
    obtain ⟨M, hM⟩ := eventually_atTop.1 (isBigOWith_iff.mp hc)
    let ratio (n : ℕ) := (r n : ℝ) / g n
    obtain ⟨B,hB⟩ := ((Finset.range M).finite_toSet.image ratio).bddAbove
    refine ⟨max C B, hC.trans_le (le_max_left _ _), fun n hn => ?_⟩
    rw [← form n hn]
    by_cases hmn : M ≤ n
    · have h' := hM n hmn
      change ‖(r n : ℝ)‖ ≤ C * ‖g n‖ at h'
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (gp n hn).le] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gp n hn).le)
    · apply (div_le_iff₀ (gp n hn)).mp
      have hb : ratio n ≤ B := hB ⟨n,Finset.mem_range.mpr (lt_of_not_ge hmn),rfl⟩
      exact hb.trans (le_max_right _ _)

theorem statement_iff : Green9.Problem9ii ↔ question := by
  rw [Green9.problem9ii_iff_r5]
  unfold question
  simp_rw [maximum_agrees]
  constructor
  · rintro ⟨c,C,hc,hC,h⟩
    exact ⟨c,hc,(uniform_iff_bigO Green9.r5 c).mp ⟨C,hC,h⟩⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨C,hC,hu⟩ := (uniform_iff_bigO Green9.r5 c).mpr h
    exact ⟨c,C,hc,hC,hu⟩

theorem verified : question := statement_iff.mp Green9.problem9ii

#print axioms statement_iff
#print axioms verified
end CheckGreen
```

</details>

## Building the PDF

Run these commands from `Problem 9(ii)` with a standard TeX Live installation. The additional passes resolve the contents and cross-references.

```sh
pdflatex -halt-on-error Five-term-progressions.tex
pdflatex -halt-on-error Five-term-progressions.tex
pdflatex -halt-on-error Five-term-progressions.tex
```

SHA-256 digests of the published files are listed below. A local PDF rebuild may differ in timestamps or TeX metadata.

| File | SHA-256 |
| --- | --- |
| [Five-term-progressions.pdf](Five-term-progressions.pdf) | `6b3c8d38c56b1d30f9db624e945fd81d133c40731e3dbd321de970dccfbb47b4` |
| [Five-term-progressions.tex](Five-term-progressions.tex) | `2efd318052084c63e9e56dc586b00ed5db45b41062f29d1c91eaaa2261e700a8` |
