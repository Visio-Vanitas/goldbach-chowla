# Single-Point Binary Goldbach–Chowla Correlations

This repository contains the preprint manuscript, numerical sanity-check suite, and partial Lean 4 (`v4.36.0`) structural formalization for:

> **Single-Point Binary Goldbach–Chowla Correlations: Unconditional Bounds at Powers of Two, Quasi-RH Bounds for All Even Integers, and the Landau–Siegel Barrier**
>
> ([`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex))

---

## Status, Scope, and Provenance

This repository is released cautiously as a working research preprint and companion verification artifact. Readers and reviewers should keep four scope boundaries in mind:

1. **Unrefereed manuscript and Lean 4 formalization of the full GRH binary Goldbach–Chowla theorems.** The manuscript in `paper/main.tex` has not undergone peer review. Its proof adapts the prime-list determinant and prime-lifetime moment contraction framework introduced for *fixed* shifts $n + h$ in recent late-2026 preprints—Lichtman (`arXiv:2611.28392v1`, Nov. 2026), Lü–Wang–Wu (`arXiv:2610.20242v2`, Nov. 2026), and OpenAI (*The Poisson–Dirichlet Law for Prime Predecessors*, Sept. 2026)—to the Goldbach reflection $H - n$. Crucially, the **entire $H$-adic minor-arc determinant engine (`chowla_minor_arc_determinant`, unconditionally)** and the **end-to-end single-point binary Goldbach–Chowla bounds for both $\mu$ and $\lambda$ under explicit `DirichletGRH` (`binary_chowla_moebius_of_grh`, `binary_chowla_liouville_of_grh`)** are now **100% formally verified in Lean 4** inside this repository with zero `sorry` and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).
2. **Scope of the Lean 4 formalization.** The Lean 4 development (`lean/GoldbachChowla/` and `lean/GoldbachChowlaUpstream/`, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) formally verifies:
   - The **core algebraic, $H$-adic lattice, finite harmonic-analytic (Parseval, Cauchy–Schwarz, orthogonal splitting), Hensel-lifting / conductor-8, Ramaré, rough-Möbius, block-interpolation, and deterministic Siegel-lock identities** (`HAdicLattice.lean`, `MajorArcAndSiegel.lean`, `LichtmanCore.lean`, 22 theorems);
   - **Complete unconditional closure of the Stage-3 $H$-adic minor-arc engine** (`chowla_reflected_exceptional_pairs`, `chowla_hadic_fiber_equidistribution`, `chowla_hadic_bad_state_removal`, `chowla_hadic_moment_transfer`, `chowla_relative_unlinked_operator_norm`, `chowla_relative_moment_contraction`, and their end-to-end assembly `chowla_minor_arc_determinant` — all pure Mathlib, zero GRH);
   - **Complete end-to-end formalization of single-point binary Goldbach–Chowla under explicit `DirichletGRH`** (`chowla_major_arc_rough_moebius_of_grh`, `chowla_reflected_type_i_of_grh`, `chowla_major_arc_bilinear_of_grh`, `chowla_reflected_type_ii_of_grh`, `chowla_typical_moebius_of_grh`, `chowla_typical_liouville_of_grh`, **`binary_chowla_moebius_of_grh`**, and **`binary_chowla_liouville_of_grh`** — proving $|C_\mu(H)| \ll_\varepsilon H / (\log H)^{1-\varepsilon}$ and $|C_\lambda(H)| \ll_\varepsilon H / (\log H)^{1-\varepsilon}$ uniformly for all sufficiently large even $H$ under explicit `DirichletGRH`, with zero `sorry` and standard axioms only; plus the Quasi-RH shifted-prime theorem `moebius_shifted_primes_large_shift_of_quasi_rh`).
   - *Remaining manuscript-only extensions*: the GRH-free unconditional bounded-radical $H = 2^k$ closure (Theorem A, via Iwaniec's radical zero-free region and Postnikov–Gallagher–Iwaniec sums), the extension from GRH ($\theta_0 = 1/2$) to general Quasi-RH ($\theta_0 \in (0, 1/2]$), and the shifted-prime corollary (Theorem C) are proved in `paper/main.tex` and remain open for Lean 4 formalization.
3. **Relation to the binary Goldbach conjecture.** Theorems A–C address full-support binary parity-sign cancellation in $\mu(n)\mu(H-n)$, $\lambda(n)\lambda(H-n)$, and $\mu(H-p)$ at a single fixed even target $H$. They do **not** resolve the strong binary Goldbach conjecture $p_1 + p_2 = H$, which remains separated by the $1/(\log H)^2$ prime-density barrier and rough-support lower bounds.
4. **Independent scrutiny welcomed.** Bug reports, counterexamples to intermediate steps, and formalization pull requests are explicitly invited.

---

## 1. Overview of Main Results

For an even integer $H \ge 4$, define the single-point binary Goldbach–Chowla correlations

$$
C_\mu(H) := \sum_{1 \le n < H} \mu(n)\,\mu(H - n), \qquad C_\lambda(H) := \sum_{1 \le n < H} \lambda(n)\,\lambda(H - n).
$$

The manuscript (`paper/main.tex`, Section 1) establishes a two-tier dichotomy for these single-point correlations together with a two-part Landau–Siegel obstruction.

### Theorem A (Unconditional bounds at bounded radical, including powers of two)

Let $R_0 \ge 2$ and $0 < \varepsilon < 1$ be fixed. Then unconditionally, for every even integer $H \ge 4$ satisfying $\mathrm{rad}(H) := \prod_{p \mid H} p \le R_0$ (in particular, for every power of two $H = 2^k$),

$$
C_\mu(H) \ll_{R_0, \varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}, \qquad C_\lambda(H) \ll_{R_0, \varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}.
$$

In particular, $C_\mu(2^k) \ll_\varepsilon 2^k / k^{1-\varepsilon}$ and $C_\lambda(2^k) \ll_\varepsilon 2^k / k^{1-\varepsilon}$ unconditionally.

### Theorem B (All even integers under Quasi-RH, uniform over primorials)

Assume the Quasi-Riemann Hypothesis for Dirichlet $L$-functions: there exists $\theta_0 \in (0, 1/2]$ such that $L(s, \chi) \neq 0$ for all $\mathrm{Re}(s) > 1 - \theta_0$ and all Dirichlet characters $\chi$. Then for every fixed $0 < \varepsilon < 1$ and every sufficiently large even integer $H$ (uniformly over primorials),

$$
C_\mu(H) \ll_{\theta_0, \varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}, \qquad C_\lambda(H) \ll_{\theta_0, \varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}.
$$

### Theorem C (Goldbach-reflected shifted primes)

For every fixed $0 < \varepsilon < 1$,

$$
\sum_{p < H} \mu(H - p) \ll_\varepsilon \frac{\pi(H)}{(\log H)^{1/2 - \varepsilon}}, \qquad \sum_{p < H} \lambda(H - p) \ll_\varepsilon \frac{\pi(H)}{(\log H)^{1/2 - \varepsilon}},
$$

unconditionally for all even $H$ with $\mathrm{rad}(H) \le R_0$ (in particular $H = 2^k$), and for all sufficiently large even $H$ under Quasi-RH.

### Theorem D (Two-part Landau–Siegel and character-lock obstruction)

**Part (i) — Deterministic character-lock at $H = 2q$:** For every odd-conductor real primitive character $\chi \pmod q$,

$$
\bigl\lvert C_\lambda(2q) - 2\varphi(q)\chi(-1) \bigr\rvert \le 4\,\mathcal{D}(\chi; 2q)\cdot 2q, \qquad \mathcal{D}(\chi; 2q) := \sum_{\substack{p \le 2q \\ \chi(p) \neq -1}} \frac{1}{p}.
$$

Consequently, along any sequence of odd-conductor real primitive characters with $\mathcal{D}(\chi_j; 2q_j) \to 0$ (in particular, maximal-bias Siegel zeros satisfying $`L(1, \chi_j) = (1 + o(1))(1 - \beta_j)`$), one has $C_\lambda(2q_j) = (\chi_j(-1) + o(1)) 2q_j$ and $C_\mu(2q_j) = (\chi_j(-1) + o(1)) c_2(2q_j) 2q_j$.

**Part (ii) — Unconditional barrier on the major-arc input:** If the uniform character-aspect Möbius bound $\bigl\lvert\sum_{k \le X} \mu(k)\chi(k)\bigr\rvert \ll X(\log X)^{-3}$ ($X \ge q^{\delta/2}$) held unconditionally for all primitive real characters $\chi \pmod q$, then Abel summation would imply effective lower bounds $L(1, \chi) \ge (2\log q)^{-1}$ and $1 - \beta \gg (\log q)^{-3}$ for every primitive real character $\chi \pmod q$.

### Structural Obstruction and Proof Architecture

Replacing the fixed shift $n + 1$ by the growing reflection $H - n$ causes the determinant in the Ramaré–Cauchy–Schwarz bilinear form to become $bmn - ars = H(b - a) \asymp HY \asymp \mathsf{x}\mathsf{y}'$, breaking the Archimedean slope localization of the fixed-shift determinant operator. The manuscript addresses this via three components:

1. **$H$-adic sublattice decomposition $\Lambda_\alpha$ and reduced basis $\widetilde{G}_H$ ($\det \widetilde{G}_H = -H$).** Decomposing the determinant operator block-diagonally across the $H$ lattices $\Lambda_\alpha = \{(\mathsf{x}, \mathsf{y}) \in \mathbb{Z}^2 : \mathsf{y} \equiv \alpha\mathsf{x} \pmod H\}$ of index $H$ removes the factor $H$ from $\det(\mathsf{v}, \mathsf{v}') = -H\det(\mathsf{w}, \mathsf{w}')$, yields an $R$-independent deterministic block-interpolation bound $\max_\alpha \lvert\Lambda_\alpha^{\ast} \cap B\rvert \ll DY$, preserves the transported completion parameter $\widetilde{r}$ and the Section 11 linked-step window, and extends primitive-vector equidistribution to determinant $-H$ via an exact $e \mid H$ Möbius inversion whose main term satisfies $\sum_{e \mid H} \frac{\mu(e)}{e} \sum_{g_0 \mid H/e} \frac{1}{g_0} = 1$.
2. **Fiber-locked major/minor arc split and character-aspect Gram duality.** Retaining $\mathbf{1}_{H \mid t}$ inside both major- and minor-arc kernels leaves the minor-arc kernel verbatim identical to the fixed-shift kernel while reducing the major arcs via Parseval modulo $H$, Cauchy–Schwarz modulo $qH$, character expansion modulo $q$, and exact orthogonal splitting by $g = \gcd(n, qH)$ to character-aspect large-value and Hermitian Gram-matrix bounds modulo $Q_g = qH/g$.
3. **Unconditional bounded-radical closure ($H = 2^k$).** Combining Iwaniec's (1974) radical-dependent zero-free region and Postnikov–Gallagher–Iwaniec short character-sum bounds with Siegel's theorem and the algebraic fact that every real Dirichlet character modulo $2^k$ has conductor dividing $8$ eliminates the Landau–Siegel barrier completely whenever $\mathrm{rad}(H) \le R_0$.

---

## 2. Lean 4 Formalization Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean/lean-toolchain`](lean/lean-toolchain))
- **Mathlib revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ([`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lake-manifest.json`](lean/lake-manifest.json))
- **Audit result:** **0 `sorry`**, **0 custom axioms**; `lake build GoldbachChowla` and `lake env lean AxiomsAudit.lean` verify that every exported structural theorem, harvested analytic pillar, and 3-stage reduction theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

### Module & Theorem Inventory

#### `lean/GoldbachChowla/HAdicLattice.lean` (166 lines, 10 theorems)

| Theorem | Formalized Statement | Manuscript Reference |
| --- | --- | --- |
| `goldbach_cofactor_eq_det` | $bmn - ars = H(b - a)$ under $H - mn = aq$ and $H - rs = bq$ | Section 2 / Section 6 |
| `lambda_alpha_det_dvd` | $`H \mid \det(\mathsf{v}_1, \mathsf{v}_2)`$ for all $`\mathsf{v}_1, \mathsf{v}_2 \in \Lambda_\alpha`$ | Lemma 6.1 |
| `reduced_basis_det` | $`\det \widetilde{G}_H = -H`$ for the reduced basis $`(\mathsf{v}_0, \mathsf{v}_0')`$ of $`\Lambda_\alpha`$ | Lemma 6.1 |
| `reduced_basis_rel_det` | $`\det(\widetilde{G}_H \mathsf{w}_1, \widetilde{G}_H \mathsf{w}_2) = -H \det(\mathsf{w}_1, \mathsf{w}_2)`$ | Lemma 6.1 |
| `transported_completion_param` | Exact identity for the transported completion parameter $\widetilde{r}_{\mathsf{v}'}$ | Lemma 6.1 |
| `linked_step_returning_prime_congruence` | Returning-prime congruence in relative coordinates | Section 6 (Item 3) |
| `linked_step_window_ratio` | Preservation of the linked-step window $j_1 = pU - c \equiv -c \pmod p$ | Section 6 (Item 3) |
| `active_prime_basis_invertible_mod_p` | Invertibility of $\widetilde{G}_H \pmod p$ for all active primes $p \nmid H$ | Lemma 6.1 |
| `fiber_bijection_mod_H` | Exact bijection $(\alpha, m) \mapsto \alpha + mH$ on fiber indices | Proposition 6.3 (Case 1) |
| `coprime_unique_fiber` | Uniqueness of fiber $\alpha \in \mathbb{Z}/H\mathbb{Z}$ for $\gcd(x, H) = 1$ | Lemma 6.1 |

#### `lean/GoldbachChowla/MajorArcAndSiegel.lean` (449 lines, 7 theorems)

| Theorem | Formalized Statement | Manuscript Reference |
| --- | --- | --- |
| `option2_mod_H_parseval` | Exact Parseval identity modulo $H$ on the fiber-locked major-arc kernel | Lemma 4.1 |
| `option2_mod_qH_cauchy_schwarz` | Exact Cauchy–Schwarz inequality across residue classes modulo $qH$ | Section 4 |
| `orthogonal_gcd_split` | Exact orthogonal partition by $g = \gcd(n, M)$ | Section 4 |
| `exists_odd_sq_mod_two_pow` | Hensel lifting: $\{u \equiv 1 \pmod 8\} \subseteq (\mathbb{Z}/2^k\mathbb{Z})^{\times 2}$ for all $k \ge 3$ | Lemma 5.3 |
| `real_char_two_pow_trivial_mod_eight` | Every quadratic character modulo $2^k$ ($k \ge 3$) is trivial on $\{u \equiv 1 \pmod 8\}$ (conductor $\mid 8$) | Lemma 5.3 |
| `siegel_zero_character_lock_identity` | Exact character-lock identity for $C_\lambda(2q)$ at odd conductor $q \ge 3$ | Theorem D(i) / Section 8 |
| `siegel_zero_perturbation_bound` | Deterministic perturbation bound $\lvert C_\lambda(2q) - 2\varphi(q)\chi(-1) \rvert \le 4\mathcal{D}(\chi; 2q)\cdot 2q$ | Theorem D(i) / Section 8 |

#### `lean/GoldbachChowla/LichtmanCore.lean` (361 lines, 5 theorems)

| Theorem | Formalized Statement | Manuscript Reference |
| --- | --- | --- |
| `typical_exceptional_reflected_split` | Three-way partition and $n \mapsto H - n$ involution split on $(0, H)$ | Section 3 |
| `ramare_exact_weight_identity` | Exact Ramaré partition of unity over $k$ disjoint active prime intervals | Section 3 / Lichtman Lemma 6.1 |
| `rough_mobius_divisor_identity` | Exact prime-by-prime rough-Möbius identity $\mu(n) R_z(n) = \sum_{a \mid n,\, P^+(a) \le z} \mu(n/a)$ | Section 5 / LWW (2.11) |
| `block_diagonal_cauchy_schwarz` | $H$-adic block-diagonal Cauchy–Schwarz interpolation inequality | Lemma 6.2 |
| `goldbach_chowla_conditional_assembly` | Hypothesis-explicit assembly from exceptional-pair and typical-cancellation bounds to the target bound on $C_f(H)$ | Theorems A–B |

#### `lean/GoldbachChowla/VerifiedHarvest.lean` & `Reductions/` + `GoldbachChowlaUpstream/` (End-to-End Closure)

| Theorem | Formalized Statement | Provenance / Status |
| --- | --- | --- |
| `chowla_reflected_exceptional_pairs` | Unconditional reflected exceptional-pair bound $\ll H / (\log H)^{1-\varepsilon}$ | Harvested (`ChowlaReflectedExceptionalPairs.lean`, pure Mathlib) |
| `chowla_hadic_fiber_equidistribution` | Unconditional $H$-adic primitive-vector fiber equidistribution across all $\Lambda_\alpha$ | Harvested (`ChowlaHadicFiberEquidistribution.lean` + `FareyHyperbolaRectangles.lean`, pure Mathlib) |
| `chowla_hadic_bad_state_removal` | Unconditional $H$-adic bad-state removal | Harvested (`ChowlaHadicBadStateRemoval.lean`, pure Mathlib) |
| `chowla_hadic_moment_transfer` | Unconditional $H$-adic moment transfer | Harvested (`ChowlaHadicMomentTransfer.lean`, pure Mathlib) |
| `chowla_relative_unlinked_operator_norm` | Unconditional enlarged unlinked Fourier operator norm | Harvested (`ChowlaRelativeUnlinkedOperatorNorm.lean`, pure Mathlib) |
| `chowla_relative_moment_contraction` | Unconditional relative prime-lifetime moment contraction | Harvested (`ChowlaRelativeMomentContraction.lean`, pure Mathlib) |
| **`chowla_minor_arc_determinant`** | **Complete unconditional closure of Stage-3 $H$-adic minor-arc determinant bound** | Assembled (`Stage3MinorSplit.lean` + 3 unconditional leaves, zero GRH) |
| `chowla_major_arc_rough_moebius_of_grh` | Macroscopic major-arc rough-Möbius bound on $Q \mid qH$ under explicit `DirichletGRH` | Harvested (`ChowlaMajorArcRoughMoebius.lean` + `MoebiusShiftedPrimesLargeShift.lean`) |
| `chowla_reflected_type_i_of_grh` | Reflected Type I cancellation under explicit `DirichletGRH` | Harvested (`ChowlaReflectedTypeICancellation.lean`) |
| `chowla_major_arc_bilinear_of_grh` | Fiber-locked major-arc bilinear bound under explicit `DirichletGRH` | Harvested (`ChowlaMajorArcBilinearForm.lean`) |
| `chowla_reflected_type_ii_of_grh` | Full reflected Type II bilinear bound under explicit `DirichletGRH` | Assembled (`Stage2TypicalSplit.lean`) |
| `chowla_typical_moebius_of_grh` / `chowla_typical_liouville_of_grh` | Full typical reflected cancellation for $\mu$ and $\lambda$ under explicit `DirichletGRH` | Assembled (`Stage2TypicalSplit.lean`) |
| **`binary_chowla_moebius_of_grh`** | **Full end-to-end single-point binary Goldbach–Chowla bound $\lvert C_\mu(H)\rvert \ll_\varepsilon H / (\log H)^{1-\varepsilon}$ under explicit `DirichletGRH`** | **Complete end-to-end Lean 4 proof** (`Stage1` + `Stage2` + `Stage3` + all leaves, 0 `sorry`) |
| **`binary_chowla_liouville_of_grh`** | **Full end-to-end single-point binary Goldbach–Chowla bound $\lvert C_\lambda(H)\rvert \ll_\varepsilon H / (\log H)^{1-\varepsilon}$ under explicit `DirichletGRH`** | **Complete end-to-end Lean 4 proof** (`Stage1` + `Stage2` + `Stage3` + all leaves, 0 `sorry`) |
| `moebius_shifted_primes_large_shift_of_quasi_rh` | Quasi-RH Möbius cancellation on large-shift shifted primes $p + h$ | Harvested (`MoebiusShiftedPrimesLargeShift.lean`) |

> **What remains manuscript-only (not yet formalized in Lean 4):** All 15 tasks of the GRH single-point binary Goldbach–Chowla blueprint (`C_μ(H)` and `C_λ(H)`, uniform over all even $H$ including primorials) are now **100% formally verified in Lean 4**. Only the GRH-free unconditional bounded-radical $H = 2^k$ closure (Theorem A), the Quasi-RH $\theta_0 < 1/2$ generalization of Theorem B, and the shifted-prime corollary (Theorem C) remain manuscript-only in `paper/main.tex`.

---

## 3. Inventory of Upstream Literature Lemmas Used

The table below lists every external result invoked in `paper/main.tex`, its publication status, where it enters the proof, and whether it is applied verbatim or extended for the Goldbach reflection $H - n$.

| External Result | Source & Location | Status | Role in `paper/main.tex` | Usage |
| --- | --- | --- | --- | --- |
| Fundamental lemma of sieve theory | Friedlander–Iwaniec (2010), *Opera de Cribro*, Theorem 6.9 | Peer-reviewed monograph | Reflected exceptional pairs (Sec. 3) and prime-exceptional bound (Sec. 7) | Verbatim (applied to $H$-coprime intervals $\mathcal{P}_j^{(H)}$) |
| Weighted Bombieri–Vinogradov for $\mu$ | Murty–Vatwani (2018), Proposition 3 | Peer-reviewed journal | Unconditional Type I cancellation for $\mu$, $\lambda$, and $\Lambda$ (Sec. 3, Sec. 7) | Verbatim (uniform over all residue classes $a \pmod m$) |
| Postnikov–Gallagher–Iwaniec short character sums | Gallagher (1972); Iwaniec (1974); Iwaniec–Kowalski (2004), Theorem 12.16 | Peer-reviewed | Short smooth-modulus character sums in bounded-radical closure (Sec. 5) | Verbatim (applied to $q_{\mathrm{sm}}^{\ast}$ with $\mathrm{rad}(q_{\mathrm{sm}}^{\ast}) \le R_0$) |
| Radical-dependent zero-free region for $L(s,\chi)$ | Iwaniec (1974), Theorem 2 | Peer-reviewed journal | Non-real characters in unconditional bounded-radical closure (Sec. 5) | Verbatim (combined with smooth-Mellin polynomial height $\lvert v \rvert \le \mathcal{L}^{A+20}$) |
| Siegel's theorem & logarithmic derivative near a real zero | Montgomery–Vaughan (2007), Theorems 11.4 & 11.14 | Peer-reviewed monograph | Real characters of conductor $\mid 8q_{\mathrm{odd}}$ (Sec. 5) and Siegel-zero lower bound (Sec. 8) | Verbatim |
| Hadamard three-circles / Littlewood $1/L$ bound under (Quasi-)RH | Montgomery–Vaughan (2007), Theorem 13.18 | Peer-reviewed monograph | Pointwise $\lvert 1/L(\sigma+it, \chi^{\ast}) \rvert \ll (Q(\lvert t \rvert + 2))^\eta$ on $\sigma = 1 - \theta_0/2$ (Sec. 5) | Verbatim (paired with explicit primorial Euler-factor bound) |
| Tao–Teräväinen Siegel-zero prime-pretentiousness localization | Tao–Teräväinen (2022), Proposition 3.4 | Peer-reviewed journal | Remark 8.1 distinguishing arbitrary slow Siegel zeros from maximal-bias Siegel zeros | Contextual / comparison |
| $z$-sifted Vaughan identity & rough-Möbius divisor identity | Lü–Wang–Wu (`arXiv:2610.20242v2`), Proposition 2.1 & (2.11) | Preprint (Nov. 2026) | Shifted-prime decomposition (Sec. 7) and rough-Möbius expansion (Sec. 5; (2.11) formalized in `LichtmanCore.lean`) | Verbatim |
| Unimodular primitive-vector equidistribution | Lü–Wang–Wu (`arXiv:2610.20242v2`), Appendix A Lemma A.1; Lichtman (`arXiv:2611.28392v1`), Corollary 10.1 | Preprints (Nov. 2026) | Benchmark for $H$-adic fiber equidistribution at determinant $-H$ (Prop. 6.3) | **Extended** from $H=1$ to arbitrary even $H$ (both aspect ratios) |
| Rough-Möbius character sum to polylogarithmic moduli | Lü–Wang–Wu (`arXiv:2610.20242v2`), Proposition 2.2 | Preprint (Nov. 2026) | Benchmark for macroscopic-modulus $Q \mid qH$ bound (Prop. 5.1–5.2) | **Extended** from $q \le (\log x)^B$ to $Q \mid qH$ |
| Parameter hierarchy, pattern partition, Brun/IE truncations, smooth-rough Vaughan, Ramaré identity | Lichtman (`arXiv:2611.28392v1`), Sec. 4–6, Prop. 5.2, Lemma 5.3, Lemma 6.1, (6.14)–(6.15), (7.11) | Preprint (Nov. 2026) | Type I/II setup and Ramaré cofactor extraction (Sec. 3; Ramaré identity formalized in `LichtmanCore.lean`) | Adapted to $H$-coprime intervals $\mathcal{P}_j^{(H)}$ and $(1+\kappa)$-adic boxes |
| Fixed-shift minor-arc kernel & enlarged Fourier operator norm | Lichtman (`arXiv:2611.28392v1`), (6.17), (9.10), (9.22)–(9.23), (11.12), Remark 11.1 | Preprint (Nov. 2026) | Fiber-locked minor-arc kernel and unlinked operator norm (Sec. 4, Sec. 6) | Verbatim after factoring out $-H$ via $\widetilde{G}_H$ |
| Relative prime-lifetime moment reduction & collision-rank contraction | Lichtman (`arXiv:2611.28392v1`), Sections 9–11 (Lemma 9.4, Prop. 9.6, Prop. 10.2, (11.13)–(11.15)), building on OpenAI `PD` (Sept. 2026) | Preprints (Sept.–Nov. 2026) | Closing the minor-arc averaged moment $\mathcal{M}_R \ll \mathcal{L}^{-2R(E_0+4)}$ (Sec. 6) | Applied verbatim on the relative Hilbert space at fixed $(\mathsf{x}, \mathsf{y}, \widetilde{r})$ after $H$-adic transport |

---

## 4. Numerical Sanity-Check Suite

The standalone, zero-dependency Python 3 script [`verification/verify_goldbach_chowla.py`](verification/verify_goldbach_chowla.py) runs 9 deterministic algebraic and numerical checks across composite, primorial ($H = 30, 210$), and prime-power ($H = 2^k$) targets:

| Test | Function | What It Checks |
| --- | --- | --- |
| Test 1 | `run_test1_lattice_and_transport` | $\det \widetilde{G}_H = -H$, relative determinant scaling, and exact transported completion parameter $\widetilde{r}$ |
| Test 2 | `run_test2_equidistribution` | Empirical convergence of $H$-adic fiber base-point equidistribution across $H$ and $S$ |
| Test 3 | `run_test3_parseval_and_orth_g` | Exact Option-2 Parseval identity modulo $H$ and orthogonal $g = \gcd(n, qH)$ splitting |
| Test 4 | `run_test4_character_expansion` | Exact Dirichlet character expansion of $e(-jb/q)$ in the major-arc bilinear form |
| Test 5 | `run_test5_case2_mobius_bijection` | Exact $e \mid H$ Möbius inversion identity $\sum_{e \mid H}\frac{\mu(e)}{e}\sum_{g_0 \mid H/e}\frac{1}{g_0} = 1$ (Case 2, $B_0 < A$) |
| Test 6 | `run_test6_linked_step_window` | Returning-prime congruence and linked-step window preservation under $\widetilde{G}_H$ |
| Test 7 | `run_test7_fiber_sizes` | Deterministic $R$-independent fiber box counts $\max_\alpha \lvert\Lambda_\alpha^{\ast} \cap B\rvert$ |
| Test 8 | `run_test8_prime_power_conductor8_and_postnikov` | Exact identity $(\mathbb{Z}/2^k\mathbb{Z})^{\times 2} = \{u \equiv 1 \pmod 8\}$ ($3 \le k \le 12$) and real-character conductor $\mid 8$ |
| Test 9 | `run_test9_true_values_and_siegel_demo` | Direct computation of $C_\mu(H)$, $C_\lambda(H)$ and validation of the deterministic Siegel-lock inequality at $H = 2q$ |

---

## 5. Reproducibility

### Prerequisites

- **Python 3.9+** (standard library only; no third-party packages required)
- **LaTeX** (`pdflatex` with `amsart`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `hyperref`, `booktabs`, `enumitem`, `xcolor`)
- **Lean 4** via [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.36.0` is selected automatically from `lean/lean-toolchain`)

### Step-by-Step Verification

```bash
# 1. Clone the repository
git clone https://github.com/Visio-Vanitas/goldbach-chowla.git
cd goldbach-chowla

# 2. Run the 9-test standalone Python verification suite (~0.2s)
python3 verification/verify_goldbach_chowla.py

# 3. Recompile the 22-page LaTeX manuscript (requires pdflatex)
make -C paper

# 4. Fetch precompiled Mathlib oleans and build all 22 Lean 4 theorems
cd lean
lake exe cache get
lake build
```

### Independent Axiom and `sorry` Audit (Lean 4)

From inside `lean/`, run `lake env lean AxiomsAudit.lean` (or inspect all exported declarations via `#print axioms`) to verify that all structural theorems, harvested analytic pillars, and 3-stage reductions compile with zero `sorry` and depend exclusively on `[propext, Classical.choice, Quot.sound]`:

```bash
cd lean
lake build GoldbachChowla
lake env lean AxiomsAudit.lean
```

---

## 6. Repository Layout

```text
.
├── LICENSE                                  # Apache License 2.0
├── README.md                                # This document
├── paper/
│   ├── Makefile                             # pdflatex build target
│   ├── main.tex                             # 22-page amsart manuscript source
│   └── main.pdf                             # Compiled manuscript PDF
├── verification/
│   └── verify_goldbach_chowla.py            # 9-test zero-dependency Python verifier
└── lean/
    ├── lean-toolchain                       # leanprover/lean4:v4.36.0
    ├── lakefile.toml                        # Lake package & Mathlib pin
    ├── lake-manifest.json                   # Pinned dependency manifest
    ├── AxiomsAudit.lean                     # Standalone #print axioms verification gate
    ├── GoldbachChowla.lean                  # Root re-export module
    ├── GoldbachChowla/
    │   ├── HAdicLattice.lean                # 10 theorems: Λ_α, G̃_H, transport, fibers
    │   ├── MajorArcAndSiegel.lean           # 7 theorems: Parseval, conductor-8, Siegel lock
    │   ├── LichtmanCore.lean                # 5 theorems: split, Ramaré, rough-μ, assembly
    │   ├── VerifiedHarvest.lean             # Harvested pillars & end-to-end 5-leaf reduction
    │   └── Reductions/                      # Zero-sorry 3-stage reductions (Stage1/2/3)
    └── GoldbachChowlaUpstream/              # Harvested verified community analytic proofs
```

---

## 7. References

1. M.-C. Chang, *Short character sums for composite moduli*, J. Anal. Math. **123** (2014), 1–33. DOI: [10.1007/s11854-014-0012-y](https://doi.org/10.1007/s11854-014-0012-y) · [arXiv:1201.0299](https://arxiv.org/abs/1201.0299)
2. J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications, Vol. 57, American Mathematical Society, Providence, RI, 2010. DOI: [10.1090/coll/057](https://doi.org/10.1090/coll/057)
3. P. X. Gallagher, *Primes in progressions to prime-power modulus*, Invent. Math. **16** (1972), 191–201. DOI: [10.1007/BF01425492](https://doi.org/10.1007/BF01425492)
4. D. R. Heath-Brown, *Prime twins and Siegel zeros*, Proc. London Math. Soc. (3) **47** (1983), no. 2, 193–224. DOI: [10.1112/plms/s3-47.2.193](https://doi.org/10.1112/plms/s3-47.2.193)
5. H. A. Helfgott and M. Radziwiłł, *Expansion, divisibility and parity*, Preprint (2021). [arXiv:2103.06853](https://arxiv.org/abs/2103.06853)
6. H. Iwaniec, *On zeros of Dirichlet's L-series*, Invent. Math. **23** (1974), 97–104. DOI: [10.1007/BF01405163](https://doi.org/10.1007/BF01405163)
7. H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications, Vol. 53, American Mathematical Society, Providence, RI, 2004. DOI: [10.1090/coll/053](https://doi.org/10.1090/coll/053)
8. J. D. Lichtman, *Improved bounds for the binary Chowla conjecture*, Preprint (November 2026). [arXiv:2611.28392v1](https://arxiv.org/abs/2611.28392v1) · [HTML](https://arxiv.org/html/2611.28392v1)
9. G. Lü, Z. Wang, and J. Wu, *On the Hardy–Littlewood–Chowla conjecture*, Preprint (November 2026). [arXiv:2610.20242v2](https://arxiv.org/abs/2610.20242v2) · [HTML](https://arxiv.org/html/2610.20242v2)
10. K. Matomäki, M. Radziwiłł, and T. Tao, *An averaged form of Chowla's conjecture*, Algebra Number Theory **9** (2015), no. 9, 2167–2196. [arXiv:1503.05121](https://arxiv.org/abs/1503.05121)
11. H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory. I. Classical Theory*, Cambridge Studies in Advanced Mathematics, Vol. 97, Cambridge University Press, 2007. DOI: [10.1017/CBO9780511618314](https://doi.org/10.1017/CBO9780511618314)
12. M. R. Murty and A. Vatwani, *A remark on a conjecture of Chowla*, J. Ramanujan Math. Soc. **33** (2018), no. 2, 111–123. [Journal page](https://www.mathjournals.org/jrms/2018-033-002/2018-033-002-003.html)
13. OpenAI, *Ordinary two-point correlations of multiplicative functions*, OpenAI Math Release Preprint (September 24, 2026). [GitHub PDF](https://github.com/openai/math/blob/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf)
14. OpenAI, *The Poisson–Dirichlet law for prime predecessors*, OpenAI Math Release Preprint (September 24, 2026). [GitHub PDF](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf)
15. C. Pilatte, *Improved bounds for the two-point logarithmic Chowla conjecture*, Preprint (2023; v3, August 2026). [arXiv:2310.19357](https://arxiv.org/abs/2310.19357)
16. T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*, Forum Math. Pi **4** (2016), e8. [arXiv:1509.05422](https://arxiv.org/abs/1509.05422)
17. T. Tao and J. Teräväinen, *The Hardy–Littlewood–Chowla conjecture in the presence of a Siegel zero*, J. London Math. Soc. (2) **106** (2022), no. 1, 1–52. [arXiv:2109.06291](https://arxiv.org/abs/2109.06291)

---

## 8. License

This repository (manuscript source, verification scripts, and Lean 4 formalization) is licensed under the **Apache License, Version 2.0**. See [`LICENSE`](LICENSE) for the full license text.
