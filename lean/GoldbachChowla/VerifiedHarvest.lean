import GoldbachChowlaUpstream.ChowlaReflectedExceptionalPairs
import GoldbachChowlaUpstream.ChowlaHadicFiberEquidistribution
import GoldbachChowlaUpstream.ChowlaMajorArcRoughMoebius
import GoldbachChowlaUpstream.ChowlaReflectedTypeICancellation
import GoldbachChowlaUpstream.ChowlaMajorArcBilinearForm
import GoldbachChowlaUpstream.ChowlaHadicBadStateRemoval
import GoldbachChowlaUpstream.ChowlaHadicMomentTransfer
import GoldbachChowlaUpstream.ChowlaRelativeUnlinkedOperatorNorm
import GoldbachChowlaUpstream.ChowlaRelativeMomentContraction
import GoldbachChowla.Reductions.Stage1Split
import GoldbachChowla.Reductions.Stage2TypicalSplit
import GoldbachChowla.Reductions.Stage3MinorSplit

/-!
# Complete Formalization of Single-Point Binary Goldbach–Chowla Correlations under GRH

Integrates all nine formally verified analytic leaf modules harvested from
`CGandGameEngineLearner/goldbach-proofs` (`origin/main`, Lean 4 `v4.36.0`, Mathlib `fc4f59e5`)
with our three zero-`sorry` reduction stages (`Stage1Split`, `Stage2TypicalSplit`,
`Stage3MinorSplit`), closing the **entire 15-task Goldbach–Chowla blueprint end-to-end**:

### Unconditional Analytic Pillars (Zero GRH, Pure Mathlib)
- `chowla_reflected_exceptional_pairs`: reflected exceptional-pair bound.
- `chowla_hadic_fiber_equidistribution`: $H$-adic primitive-vector fiber equidistribution.
- `chowla_hadic_bad_state_removal`: $H$-adic bad-state removal.
- `chowla_hadic_moment_transfer`: $H$-adic moment transfer from fibers to relative prime-lifetime models.
- `chowla_relative_unlinked_operator_norm`: enlarged unlinked Fourier operator norm.
- `chowla_relative_moment_contraction`: relative prime-lifetime moment contraction.
- **`chowla_minor_arc_determinant`**: complete unconditional closure of the Stage-3 $H$-adic
  minor-arc determinant operator bound.

### End-to-End Theorems under Explicit `DirichletGRH` (Zero `Main` Import, Standard Axioms Only)
- `chowla_major_arc_rough_moebius_of_grh`: macroscopic rough-Möbius cancellation on $Q \mid qH$.
- `chowla_reflected_type_i_of_grh`: reflected Type I cancellation.
- `chowla_major_arc_bilinear_of_grh`: fiber-locked major-arc bilinear bound.
- `chowla_reflected_type_ii_of_grh`: full reflected Type II bilinear bound.
- `chowla_typical_moebius_of_grh` / `chowla_typical_liouville_of_grh`: typical cancellation.
- **`binary_chowla_moebius_of_grh`**: full single-point binary Goldbach–Chowla bound
  $|C_\mu(H)| \ll_\varepsilon H / (\log H)^{1-\varepsilon}$ for all sufficiently large even $H$.
- **`binary_chowla_liouville_of_grh`**: full single-point binary Goldbach–Chowla bound
  $|C_\lambda(H)| \ll_\varepsilon H / (\log H)^{1-\varepsilon}$ for all sufficiently large even $H$.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GoldbachChowla

/-- Dirichlet GRH (half-plane non-vanishing of `DirichletCharacter.LFunction`, matching
`lsernau/grh-lean`'s `DirichletLNonvanishingRightOfHalf`). -/
abbrev DirichletGRH : Prop := ChowlaMajorArcRM.DirichletGRH

/-! ### 1. Unconditional Analytic Pillars (Pure Mathlib, Zero GRH) -/

/-- Unconditional reflected exceptional-pair bound (`ChowlaReflectedExceptionalPairs`). -/
theorem chowla_reflected_exceptional_pairs :
    GoldbachChowlaSplit.ReflectedExceptionalPairs :=
  Conjectures.Goldbach.ChowlaReflectedExceptionalPairs

/-- Statement of $H$-adic primitive-vector fiber equidistribution across all fibers $\Lambda_\alpha$
modulo $H$. -/
abbrev HadicFiberEquidistribution : Prop :=
  by
    classical
    exact ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ A B₀ : ℝ, (H : ℝ) ^ ((1 : ℝ) / 100) ≤ A → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ B₀ →
        (H : ℝ) ≤ A * B₀ →
      ∀ S : ℕ, 1 ≤ S → Squarefree S → Nat.Coprime S H → (S : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) →
      ∀ ap bp : ℕ → ℤ, (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
        1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 →
        1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        let pts := ((Finset.range H) ×ˢ
          ((Finset.Icc (Nat.ceil (A * a₁)) (Nat.floor (A * a₂))) ×ˢ
            (Finset.Icc (Nat.ceil (B₀ * b₁)) (Nat.floor (B₀ * b₂))))).filter
          (fun t : ℕ × ℕ × ℕ =>
            let α : ℕ := t.1
            let x : ℕ := t.2.1
            let y : ℕ := t.2.2
            ∃ z : ℤ, (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z ∧ Nat.Coprime x z.natAbs ∧
              ∃ x₀ ∈ Finset.range x, (x : ℤ) ∣ z * (x₀ : ℤ) - 1 ∧
                c₁ * (x : ℝ) ≤ (x₀ : ℝ) ∧ (x₀ : ℝ) ≤ c₂ * (x : ℝ) ∧
                ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * (x : ℤ) + bp p * (x₀ : ℤ))
        |(pts.card : ℝ) / (A * B₀) -
          (6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))| ≤
          C * (S : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)

/-- Unconditional $H$-adic primitive-vector fiber equidistribution. -/
theorem chowla_hadic_fiber_equidistribution : HadicFiberEquidistribution :=
  Conjectures.Goldbach.ChowlaHadicFiberEquidistribution

/-- Unconditional $H$-adic bad-state removal (`ChowlaHadicBadStateRemoval`). -/
theorem chowla_hadic_bad_state_removal :
    GoldbachChowlaMinorSplit.HadicBadStateRemoval :=
  Conjectures.Goldbach.ChowlaHadicBadStateRemoval

/-- Unconditional $H$-adic moment transfer (`ChowlaHadicMomentTransfer`). -/
theorem chowla_hadic_moment_transfer :
    GoldbachChowlaMinorSplit.HadicMomentTransfer :=
  Conjectures.Goldbach.ChowlaHadicMomentTransfer

/-- Unconditional relative unlinked Fourier operator norm (`ChowlaRelativeUnlinkedOperatorNorm`). -/
theorem chowla_relative_unlinked_operator_norm :
    GoldbachChowlaMinorSplit.RelativeUnlinkedOperatorNorm :=
  Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm

/-- Unconditional relative prime-lifetime moment contraction (`ChowlaRelativeMomentContraction`). -/
theorem chowla_relative_moment_contraction :
    GoldbachChowlaMinorSplit.RelativeMomentContraction :=
  Conjectures.Goldbach.ChowlaRelativeMomentContraction

/-- **Unconditional closure of Stage 3**: complete $H$-adic minor-arc determinant operator bound
with zero GRH hypothesis and standard axioms only. -/
theorem chowla_minor_arc_determinant :
    GoldbachChowlaMinorSplit.MinorArcDeterminant :=
  GoldbachChowlaMinorSplit.minor_arc_determinant_of_split
    chowla_hadic_bad_state_removal
    chowla_hadic_moment_transfer
    chowla_relative_moment_contraction

/-! ### 2. Major-Arc & Type I Pillars under Explicit `DirichletGRH` -/

/-- Statement of macroscopic major-arc rough-Möbius cancellation on conductors $Q \mid qH$. -/
abbrev MajorArcRoughMoebius : Prop :=
  by
    classical
    exact ∀ A A₀ : ℝ, 0 < A → 0 < A₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log (H : ℝ)) ^ A₀ →
      ∀ Q : ℕ, [NeZero Q] → Q ∣ q * H →
      ∀ (χ : DirichletCharacter ℂ Q),
      ∀ τ : ℝ, |τ| ≤ 2 * (Real.log (H : ℝ)) ^ (A + 25) →
      ∀ U : ℕ, (H : ℝ) ^ ((1 : ℝ) / 200) ≤ (U : ℝ) → (U : ℝ) ≤ 2 * (H : ℝ) →
        let z := Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
        ‖∑ m ∈ (Finset.Icc 1 U).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * χ (m : ZMod Q) *
            ((m : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ≤
          C * (U : ℝ) / (Real.log (H : ℝ)) ^ A

/-- Macroscopic major-arc rough-Möbius cancellation under explicit `DirichletGRH`. -/
theorem chowla_major_arc_rough_moebius_of_grh (hGRH : DirichletGRH) : MajorArcRoughMoebius :=
  Conjectures.Goldbach.ChowlaMajorArcRoughMoebius hGRH

/-- Statement of Quasi-RH Möbius cancellation on large-shift shifted primes. -/
abbrev MoebiusShiftedPrimesLargeShiftQuasiRH : Prop :=
  by
    classical
    exact ∀ Θ : ℝ, 1 / 2 ≤ Θ → Θ < 1 →
      (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ),
        χ.IsPrimitive → 0 < z.re → z.re < 1 →
        DirichletCharacter.LFunction χ z = 0 → z.re ≤ Θ) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ, x ≤ h → h ≤ 2 * x →
        |∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (ArithmeticFunction.moebius (p + h) : ℝ)| ≤
          ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ)

/-- Harvested auxiliary theorem (conditional on Quasi-RH, zero custom axioms):
Möbius cancellation on large-shift shifted primes (`MoebiusShiftedPrimesLargeShift`). -/
theorem moebius_shifted_primes_large_shift_of_quasi_rh :
    MoebiusShiftedPrimesLargeShiftQuasiRH :=
  Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/-- Reflected Type I cancellation under explicit `DirichletGRH`. -/
theorem chowla_reflected_type_i_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaTypicalSplit.ReflectedTypeICancellation :=
  Conjectures.Goldbach.ChowlaReflectedTypeICancellation hGRH

/-- Fiber-locked major-arc bilinear bound under explicit `DirichletGRH`. -/
theorem chowla_major_arc_bilinear_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaTypicalSplit.MajorArcBilinear :=
  Conjectures.Goldbach.ChowlaMajorArcBilinearForm hGRH

/-! ### 3. End-to-End 3-Stage Closure of Single-Point Binary Goldbach–Chowla -/

/-- Parameterized 5-leaf reduction for `BinaryChowlaMoebius`. -/
theorem binary_chowla_moebius_of_five_leaves
    (hTypeI : GoldbachChowlaTypicalSplit.ReflectedTypeICancellation)
    (hMaj : GoldbachChowlaTypicalSplit.MajorArcBilinear)
    (hBad : GoldbachChowlaMinorSplit.HadicBadStateRemoval)
    (hTransfer : GoldbachChowlaMinorSplit.HadicMomentTransfer)
    (hContr : GoldbachChowlaMinorSplit.RelativeMomentContraction) :
    GoldbachChowlaSplit.BinaryChowlaMoebius := by
  have hMin : GoldbachChowlaMinorSplit.MinorArcDeterminant :=
    GoldbachChowlaMinorSplit.minor_arc_determinant_of_split hBad hTransfer hContr
  have hTypeII : GoldbachChowlaTypicalSplit.ReflectedTypeIIBilinear :=
    GoldbachChowlaTypicalSplit.typeII_bilinear_of_major_minor hMaj hMin
  have hTyp : GoldbachChowlaSplit.TypicalMoebiusCancellation :=
    GoldbachChowlaTypicalSplit.typical_moebius_of_split hTypeI hTypeII
  exact GoldbachChowlaSplit.binary_chowla_moebius_of_split
    chowla_reflected_exceptional_pairs hTyp

/-- Parameterized 5-leaf reduction for `BinaryChowlaLiouville`. -/
theorem binary_chowla_liouville_of_five_leaves
    (hTypeI : GoldbachChowlaTypicalSplit.ReflectedTypeICancellation)
    (hMaj : GoldbachChowlaTypicalSplit.MajorArcBilinear)
    (hBad : GoldbachChowlaMinorSplit.HadicBadStateRemoval)
    (hTransfer : GoldbachChowlaMinorSplit.HadicMomentTransfer)
    (hContr : GoldbachChowlaMinorSplit.RelativeMomentContraction) :
    GoldbachChowlaSplit.BinaryChowlaLiouville := by
  have hMin : GoldbachChowlaMinorSplit.MinorArcDeterminant :=
    GoldbachChowlaMinorSplit.minor_arc_determinant_of_split hBad hTransfer hContr
  have hTypeII : GoldbachChowlaTypicalSplit.ReflectedTypeIIBilinear :=
    GoldbachChowlaTypicalSplit.typeII_bilinear_of_major_minor hMaj hMin
  have hTyp : GoldbachChowlaSplit.TypicalLiouvilleCancellation :=
    GoldbachChowlaTypicalSplit.typical_liouville_of_split hTypeI hTypeII
  exact GoldbachChowlaSplit.binary_chowla_liouville_of_split
    chowla_reflected_exceptional_pairs hTyp

/-- Reflected Type II bilinear bound under explicit `DirichletGRH`. -/
theorem chowla_reflected_type_ii_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaTypicalSplit.ReflectedTypeIIBilinear :=
  GoldbachChowlaTypicalSplit.typeII_bilinear_of_major_minor
    (chowla_major_arc_bilinear_of_grh hGRH)
    chowla_minor_arc_determinant

/-- Typical reflected Möbius cancellation under explicit `DirichletGRH`. -/
theorem chowla_typical_moebius_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaSplit.TypicalMoebiusCancellation :=
  GoldbachChowlaTypicalSplit.typical_moebius_of_split
    (chowla_reflected_type_i_of_grh hGRH)
    (chowla_reflected_type_ii_of_grh hGRH)

/-- Typical reflected Liouville cancellation under explicit `DirichletGRH`. -/
theorem chowla_typical_liouville_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaSplit.TypicalLiouvilleCancellation :=
  GoldbachChowlaTypicalSplit.typical_liouville_of_split
    (chowla_reflected_type_i_of_grh hGRH)
    (chowla_reflected_type_ii_of_grh hGRH)

/-- **Main Theorem (Möbius, under GRH)**: for every `ε ∈ (0, 1)`, there exist `C > 0` and `H₀ ≥ 4`
such that for every even `H ≥ H₀`,
`|∑_{0 < n < H} μ(n) μ(H - n)| ≤ C * H / (log H)^(1 - ε)`.
Zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only). -/
theorem binary_chowla_moebius_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaSplit.BinaryChowlaMoebius :=
  binary_chowla_moebius_of_five_leaves
    (chowla_reflected_type_i_of_grh hGRH)
    (chowla_major_arc_bilinear_of_grh hGRH)
    chowla_hadic_bad_state_removal
    chowla_hadic_moment_transfer
    chowla_relative_moment_contraction

/-- **Main Theorem (Liouville, under GRH)**: for every `ε ∈ (0, 1)`, there exist `C > 0` and
`H₀ ≥ 4` such that for every even `H ≥ H₀`,
`|∑_{0 < n < H} λ(n) λ(H - n)| ≤ C * H / (log H)^(1 - ε)`.
Zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only). -/
theorem binary_chowla_liouville_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaSplit.BinaryChowlaLiouville :=
  binary_chowla_liouville_of_five_leaves
    (chowla_reflected_type_i_of_grh hGRH)
    (chowla_major_arc_bilinear_of_grh hGRH)
    chowla_hadic_bad_state_removal
    chowla_hadic_moment_transfer
    chowla_relative_moment_contraction

end GoldbachChowla
