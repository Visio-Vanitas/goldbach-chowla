# Single-Point Binary Goldbach–Chowla Correlations

**Repository for the manuscript, numerical verification suite, and Lean 4 (`v4.36.0`) formalization of:**
> *Single-Point Binary Goldbach–Chowla Correlations: Unconditional Bounds at Powers of Two, Quasi-RH Bounds for All Even Integers, and the Landau–Siegel Barrier*

## Main Results

For an even integer $H \ge 4$, define the single-point binary Goldbach–Chowla correlations
$$C_\mu(H) := \sum_{1 \le n < H} \mu(n)\,\mu(H - n), \qquad C_\lambda(H) := \sum_{1 \le n < H} \lambda(n)\,\lambda(H - n).$$

1. **Theorem A (Unconditional at Powers of Two and Bounded Radical — Zero GRH):**
   For every fixed $R_0 \ge 2$, $0 < \varepsilon < 1$, and every even integer $H \ge 4$ with $\operatorname{rad}(H) := \prod_{p \mid H} p \le R_0$ (in particular, every power of two $H = 2^k$), unconditionally:
   $$C_\mu(H) \ll_{R_0,\varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}, \qquad C_\lambda(H) \ll_{R_0,\varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}.$$
   In particular, $C_\mu(2^k) \ll_\varepsilon 2^k / k^{1-\varepsilon}$ and $C_\lambda(2^k) \ll_\varepsilon 2^k / k^{1-\varepsilon}$ unconditionally.

2. **Theorem B (All Even Integers Under Quasi-RH, Uniform Over Primorials):**
   Assume the Quasi-Riemann Hypothesis for Dirichlet $L$-functions (there exists $\theta_0 > 0$ such that no $L(s,\chi)$ vanishes in $\operatorname{Re}(s) > 1 - \theta_0$). Then for every fixed $0 < \varepsilon < 1$ and every sufficiently large even integer $H$:
   $$C_\mu(H) \ll_{\theta_0,\varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}, \qquad C_\lambda(H) \ll_{\theta_0,\varepsilon} \frac{H}{(\log H)^{1 - \varepsilon}}.$$

3. **Theorem C (Goldbach-Reflected Shifted Primes):**
   Unconditionally for all even $H$ with $\operatorname{rad}(H) \le R_0$ (in particular $H = 2^k$), and for all sufficiently large even $H$ under Quasi-RH:
   $$\sum_{p < H} \mu(H - p) \ll_\varepsilon \frac{\pi(H)}{(\log H)^{1/2 - \varepsilon}}, \qquad \sum_{p < H} \lambda(H - p) \ll_\varepsilon \frac{\pi(H)}{(\log H)^{1/2 - \varepsilon}}.$$

4. **Theorem D (Two-Part Landau–Siegel & Character-Lock Barrier):**
   - *(i) Deterministic character-lock at $H = 2q$:* For every odd-conductor real primitive character $\chi \pmod q$, $|C_\lambda(2q) - 2\varphi(q)\chi(-1)| \le 4\mathcal{D}(\chi; 2q)\cdot 2q$ where $\mathcal{D}(\chi; 2q) = \sum_{p \le 2q, \chi(p) \neq -1} 1/p$; whenever $\mathcal{D}(\chi_j; 2q_j) \to 0$ (in particular for maximal-bias Siegel zeros with $L(1, \chi_j) = (1 + o(1))(1 - \beta_j)$), $C_\lambda(2q_j) = (\chi_j(-1) + o(1)) 2q_j$ and $C_\mu(2q_j) = (\chi_j(-1) + o(1)) c_2(2q_j) 2q_j$.
   - *(ii) Unconditional barrier on the major-arc input:* Obtaining the uniform character-aspect Möbius bound $|\sum_{k \le X} \mu(k)\chi(k)| \ll X(\log X)^{-3}$ ($X \ge q^{\delta/2}$) unconditionally for all moduli would yield effective lower bounds $L(1,\chi) \ge (2\log q)^{-1}$ and $1 - \beta \gg (\log q)^{-3}$ for every primitive real character $\chi \pmod q$.

## Core Technical Innovations & Honest Preprint Context

The prime-list determinant expansion and prime-lifetime moment machinery originate in the November 2026 preprints of Lü–Wang–Wu (`arXiv:2610.20242v2`) and Lichtman (`arXiv:2611.28392v1`) for *fixed* shifts $n + h$ ($h = O(1)$), building on Helfgott–Radziwiłł (2021), Pilatte (2026), and OpenAI's `PD` preprint (Sept. 2026). Note that `PD`, `2610.20242v2`, and `2611.28392v1` are recent unrefereed preprints without full public Lean formalizations; our manuscript is self-contained on every Goldbach-reflection step while transparently citing those preprints for the unchanged relative prime-lifetime moment reduction.

Replacing $n + 1$ by the growing reflection $H - n$ ($H \asymp X$) breaks the Archimedean slope-block localization ($|\det(\mathsf{v},\mathsf{v}')| = |dH(b-a)| \asymp DYH \asymp \mathsf{x}\mathsf{y}'$) and alters the major arcs. Our proof resolves both via three new ingredients:

1. **$H$-adic Sublattice Decomposition $\Lambda_\alpha$ & Reduced Basis $\widetilde{G}_H$ ($\det \widetilde{G}_H = -H$):**
   Decomposes the determinant operator block-diagonally across the $H$ index-$H$ lattices $\Lambda_\alpha = \{(x, y) \in \mathbb{Z}^2 : y \equiv \alpha x \pmod{H}\}$, dividing $H$ cleanly out of $\det(\mathsf{v}, \mathsf{v}') = -H \det(\widetilde{\mathsf{w}}, \widetilde{\mathsf{w}}')$, upgrading block interpolation from $O(RDY)$ to an **$R$-independent deterministic bound** $|\Lambda_\alpha^* \cap B| \ll DY$, preserving the transported completion parameter $\widetilde{r}_{\mathsf{v}'} \equiv \tau(\widehat{\mathsf{w}})/\tau(\widetilde{\mathsf{w}}) \pmod{1}$ and Section 11 linked-step window $j_1 = pU - c \equiv -c \pmod{p}$, and extending congruence equidistribution (`Lemma A.1`) via an exact $e \mid H$ Möbius inversion.
2. **Fiber-Locked Major/Minor Arc Split & Character-Aspect Gram Duality:**
   Retains $\mathbf{1}_{H \mid t}$ inside both $\widetilde{H}^{\rm maj}$ and $\widetilde{H}^{\rm min}$, keeping the minor-arc kernel verbatim identical to the fixed-shift kernel while transforming $\widetilde{Q}_Y^{\rm maj}$ via Parseval modulo $H$, Cauchy–Schwarz modulo $qH$, character expansion of $e(-jb/q)$, and exact orthogonal splitting by $g = \gcd(n, qH)$ into character-aspect large-value + Gram-matrix duality bounds modulo $qH/g$ (with smooth dyadic cutoff keeping $|v|, |t| \le (\log H)^{A+15}$).
3. **Unconditional Bounded-Radical Closure ($H = 2^k$):**
   Applies Iwaniec's (1974) Theorem 2 radical-dependent zero-free region directly to $\operatorname{rad}(Q_g) \le R_0 (\log H)^{A_0}$ together with Siegel's theorem and the algebraic fact that every real character modulo $2^r$ has conductor dividing $8$.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/Makefile` — Complete LaTeX manuscript and compiled PDF.
- `verification/verify_goldbach_chowla.py` — Standalone 9-test zero-dependency Python 3 verification suite.
- `lean/GoldbachChowla/` — Lean 4 (`v4.36.0`, Mathlib) machine-checked formalization (**22 theorems**, `988` lines, `0` `sorry`, `0` warnings, strictly `[propext, Classical.choice, Quot.sound]`):
  - `HAdicLattice.lean` (`166` lines, 10 theorems) — $H$-adic sublattices $\Lambda_\alpha$, reduced basis $\widetilde{G}_H$, transported parameter $\widetilde{r}$, active-prime invertibility, returning-prime congruence & linked-step window, fiber bijection.
  - `MajorArcAndSiegel.lean` (`449` lines, 7 theorems) — Option-2 Parseval mod $H$, Cauchy–Schwarz mod $qH$, orthogonal $g$-split, Hensel's lemma proving $\{u \equiv 1 \pmod 8\} \subseteq (\mathbb{Z}/2^k\mathbb{Z})^{\times 2}$ & conductor-$\le 8$ theorem for real characters mod $2^k$, and the Siegel-zero lock & perturbation bounds.
  - `LichtmanCore.lean` (`361` lines, 5 theorems) — Reflected typical/exceptional splitting & involution symmetry, exact Ramaré partition of unity, exact rough-Möbius divisor identity (`LWW (2.11)`), $H$-adic block-diagonal Cauchy–Schwarz interpolation, and top-level hypothesis-explicit assembly.

## Verification Commands

```bash
# 1. Standalone 9-test pure-Python verification suite
python3 verification/verify_goldbach_chowla.py

# 2. Build LaTeX manuscript
make -C paper

# 3. Build Lean 4 formalization
cd lean && PATH="$HOME/.elan/bin:$PATH" lake build
```
