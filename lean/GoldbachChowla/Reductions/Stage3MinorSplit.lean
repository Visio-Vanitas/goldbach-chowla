import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
Conditional reduction for the Stage-3 decomposition of the H-adic fiber-locked
minor-arc determinant difference `L-goldbach-chowla-minor-arc-determinant-form`
in `research/change-sets/goldbach-chowla-minor-arc-split.json`:

1. `minor_arc_determinant_of_split`:
   `HadicBadStateRemoval → HadicMomentTransfer → RelativeMomentContraction → MinorArcDeterminant`

Together with `RelativeUnlinkedOperatorNorm` (which feeds `RelativeMomentContraction`),
this decomposes all unformalized Lichtman (§9–11) and OpenAI (2026, Poisson–Dirichlet)
minor-arc inputs in their determinant-`(-H)` H-adic fiber form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachChowlaMinorSplit

open scoped BigOperators

/-! ## 1. Frozen Target & Sub-Task Propositions (Verbatim Catalogue Statements) -/

abbrev MinorArcDeterminant : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
        (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
          let z := Real.exp (L ^ ((3 : ℝ) / 4))
          let inInt := fun j p : ℕ =>
            p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
          ∀ Jp ∈ (Finset.range B).powersetCard k,
            (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
          ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
            (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
            M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
            N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
            M₂ * N₂ < H →
            1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
            (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
            (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
          ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
            let isActiveProd := fun a : ℕ =>
              ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
            let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
            let I_M := (Finset.Ioc M₁ M₂).filter
              (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
            let I_N := Finset.Ioc N₁ N₂
            let S_Y : ℝ :=
              ∑ q ∈ Finset.Icc 1 H,
                ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                  ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2
            let M_arc : Set ℝ :=
              {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
                ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                  Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
            let H_maj := fun (t : ℤ) (a b : ℕ) =>
              if (H : ℤ) ∣ t then
                ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                  MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                    (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                      (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
              else 0
            let S_Y_maj : ℂ :=
              ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
                ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
                  β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
            ‖(S_Y : ℂ) - S_Y_maj‖ ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q

abbrev HadicBadStateRemoval : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ C_β E : ℝ, 0 < C_β → 0 < E →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
        (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let J := ⌊L ^ (ε / 16)⌋₊
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
        let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        let V := ∏ j ∈ Jp, V_j j
        let isActiveProd := fun a : ℕ =>
          ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
            c = ∏ j ∈ Jp, ∏ p ∈ S j, p
        ∀ M N₀ M₁ M₂ N₁ N₂ Y D : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
          N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
          M₂ * N₂ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
          ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let I_M := (Finset.Ioc M₁ M₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
          let I_N := Finset.Ioc N₁ N₂
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (H : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
          let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
            (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
          let S_fiber := fun (α : ℕ) =>
            (B_D.filter (inFiber α)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
          let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
            (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
            ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
          let goodState := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
                (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := (2 : ℝ) ^ i_star * L ^ (ε / 8)
              let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
              let V_out := ∏ j ∈ Jp \ I, V_j j
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
          let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
            let d := Nat.gcd u.2 u'.2
            let b := u.2 / d
            let a := u'.2 / d
            let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
            if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
              (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                H_min (detv / (d : ℤ)) a b
            else 0
          let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
            if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
          let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
            if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
              ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
            else 0
          let pairT : ℂ :=
            ∑ α ∈ Finset.range H, (κ_J : ℂ) *
              ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
          let pairA : ℂ :=
            ∑ α ∈ Finset.range H, (κ_J : ℂ) *
              ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
          ‖pairT - pairA‖ ≤ C * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E

abbrev HadicMomentTransfer : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ E : ℝ, 0 < E →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
        (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let J := ⌊L ^ (ε / 16)⌋₊
        let R := 2 ^ ⌊((1 / 2 - ε / 16) * Real.log L / Real.log 2)⌋₊
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
        let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        let V := ∏ j ∈ Jp, V_j j
        let isActiveProd := fun a : ℕ =>
          ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
            c = ∏ j ∈ Jp, ∏ p ∈ S j, p
        ∀ M N₀ Y D : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M * N₀ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
          ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (H : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
          let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
            (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
          let S_fiber := fun (α : ℕ) =>
            (B_D.filter (inFiber α)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
          let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
            (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
            ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
          let goodState := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
                (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := (2 : ℝ) ^ i_star * L ^ (ε / 8)
              let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
              let V_out := ∏ j ∈ Jp \ I, V_j j
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
          let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
            let d := Nat.gcd u.2 u'.2
            let b := u.2 / d
            let a := u'.2 / d
            let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
            if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
              (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                H_min (detv / (d : ℤ)) a b
            else 0
          let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
            if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
          let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun α m =>
            Nat.rec
              (fun u u' => if u = u' then (1 : ℂ) else 0)
              (fun _ prev u u' => ∑ w ∈ S_fiber α, K_A α u w * prev w u')
              m
          let T_R : ℂ :=
            ∑ α ∈ Finset.range H, ∑ v ∈ B_D.filter (inFiber α), (κ_J : ℂ) *
              ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
                ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
                  A_pow α (2 * R) (v, c) (v, c')
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) (r_tilde : ℝ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let M_R := fun (s t₀ r_tilde : ℝ) =>
            let W_box :=
              ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
                (fun w =>
                  Int.gcd w.1 w.2 = 1 ∧
                  1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                  s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                  1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
                  t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
            let relStates := (W_box ×ˢ C_set).filter (fun sc => goodState sc.2 (r_rel sc.1 r_tilde))
            let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
              (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
              (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
              (∀ j : Fin (2 * R),
                let u := γ j.castSucc
                let u' := γ j.succ
                let d := Nat.gcd u.2 u'.2
                (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
                (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
              (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                  (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
            ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
              (κ_J : ℂ) *
                (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                  (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                (∏ j : Fin (2 * R),
                  let u := γ j.castSucc
                  let u' := γ j.succ
                  let d := Nat.gcd u.2 u'.2
                  let b := u.2 / d
                  let a := u'.2 / d
                  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                  (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                    η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                    H_min_rel ((-detw) / (d : ℤ)) a b)
          let avgM : ℂ :=
            ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
                (fun s : ℝ =>
                  MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
                    (fun t₀ : ℝ =>
                      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                        (fun r_tilde : ℝ => M_R s t₀ r_tilde)))
          ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM‖ ≤
            C * L ^ (-(2 * (R : ℝ)) * E)

abbrev RelativeUnlinkedOperatorNorm : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
        (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let J := ⌊L ^ (ε / 16)⌋₊
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
        let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        let V := ∏ j ∈ Jp, V_j j
        let isActiveProd := fun a : ℕ =>
          ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
            c = ∏ j ∈ Jp, ∏ p ∈ S j, p
        ∀ M N₀ Y D : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M * N₀ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
          ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
        ∀ d : ℕ, isProdCard J d → D ≤ d → d < 2 * D →
        ∀ v_d : ℤ × ℤ, Int.gcd v_d.1 v_d.2 = 1 →
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let A_d := A_Y.filter (fun a => Nat.Coprime a d)
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let r_rel := fun (w : ℤ × ℤ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let W_good :=
            ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
              (fun w =>
                Int.gcd w.1 w.2 = 1 ∧
                1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
                t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2 ∧
                (d : ℤ) ∣ (w.1 * v_d.2 - w.2 * v_d.1) ∧
                (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
                  (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * r_rel w)))
          let m_wt := fun (a : ℕ) =>
            (1 : ℝ) / (V * ∏ p ∈ a.primeFactors, ((p : ℝ) + 1))
          ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
            ‖∑ u ∈ W_good ×ˢ A_d, ∑ u' ∈ (W_good ×ˢ A_d).filter (fun u' => Nat.Coprime u.2 u'.2),
                star (g₁ u) * g₂ u' *
                  ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
                    Real.sqrt (m_wt u'.2 * m_wt u.2)) : ℂ) *
                  H_min_rel ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ)) u'.2 u.2‖ ≤
              C * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) *
                Real.sqrt (∑ u ∈ W_good ×ˢ A_d, ‖g₁ u‖ ^ 2) *
                Real.sqrt (∑ u' ∈ W_good ×ˢ A_d, ‖g₂ u'‖ ^ 2)

abbrev RelativeMomentContraction : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E₀ : ℝ, 0 < E₀ →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
        (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
          let J := ⌊L ^ (ε / 16)⌋₊
          let R := 2 ^ ⌊((1 / 2 - ε / 16) * Real.log L / Real.log 2)⌋₊
          let inInt := fun j p : ℕ =>
            p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
          let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
          let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
          ∀ Jp ∈ (Finset.range B).powersetCard k,
            (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
          let V := ∏ j ∈ Jp, V_j j
          let isActiveProd := fun a : ℕ =>
            ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
          let isProdCard := fun (m c : ℕ) =>
            ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
              c = ∏ j ∈ Jp, ∏ p ∈ S j, p
          ∀ M N₀ Y D : ℕ,
            (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
            M * N₀ < H →
            1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
            (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
            (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
            ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
            1 ≤ D → Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ (D : ℝ) →
            D ≤ (4 * Y) ^ (2 * J) →
          ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
            let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
            let M_arc : Set ℝ :=
              {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
                ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                  Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
            let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
            let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
              ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
            let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
            let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
              ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
            let goodState := fun (c : ℕ) (r : ℝ) =>
              (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
                ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
                  (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
              (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
                let i_star := I.max' hI
                let lam_star := (2 : ℝ) ^ i_star * L ^ (ε / 8)
                let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
                let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
                let V_out := ∏ j ∈ Jp \ I, V_j j
                let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                  (fun b => c / b)
                let badT := fun (Tf : ℕ) =>
                  ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                    d₁ * Z₁ ≠ d₂ * Z₂ ∧
                    distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                      100 * Real.exp (-lam_star)
                ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
            let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
            let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
            let r_rel := fun (w : ℤ × ℤ) =>
              ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
                ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
            let W_box :=
              ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
                (fun w =>
                  Int.gcd w.1 w.2 = 1 ∧
                  1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                  s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                  1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
                  t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
            let relStates := (W_box ×ˢ C_set).filter (fun sc => goodState sc.2 (r_rel sc.1))
            let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
              (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
              (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
              (∀ j : Fin (2 * R),
                let u := γ j.castSucc
                let u' := γ j.succ
                let d := Nat.gcd u.2 u'.2
                (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
                (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
              (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                  (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
            let M_R : ℂ :=
              ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
                (κ_J : ℂ) *
                  (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                    (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                  (∏ j : Fin (2 * R),
                    let u := γ j.castSucc
                    let u' := γ j.succ
                    let d := Nat.gcd u.2 u'.2
                    let b := u.2 / d
                    let a := u'.2 / d
                    let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                    (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                      H_min_rel ((-detw) / (d : ℤ)) a b)
            ‖M_R‖ ≤ C * L ^ (-(2 * (R : ℝ)) * E₀)

/-! ## 2. Elementary Real, Divisor, Chebyshev–Mertens & Prime-List Helpers -/

private lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma harmonic_le_log_add_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max N 1 : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hinv : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        rw [inv_div, hinv] at hlog
        exact hlog
      have hmax1 : max ((k + 1 : ℕ) : ℝ) 1 = ((k + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hmax2 : max ((k + 1 + 1 : ℕ) : ℝ) 1 = ((k + 2 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

private lemma rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x + 1 := by
  by_cases hx1 : x ≤ 1
  · have hle1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have hnonneg : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x := by positivity
    linarith
  · push Not at hx1
    set m : ℕ := Nat.ceil p
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1 : x ^ p ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpm
    rw [Real.rpow_natCast] at h1
    have h2 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have h3 : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    linarith

private lemma exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ P ≤ Real.exp (L ^ α) := by
  let Q : ℝ := P / α + 1
  have hQ0 : 0 ≤ Q := by simp only [Q]; positivity
  let M : ℝ := ((Nat.ceil Q).factorial : ℝ) + 1
  have hMpos : 0 < M := by simp only [M]; positivity
  refine ⟨max 1 (M ^ (1 / α)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
  have hLα_ge : M ≤ L ^ α := by
    have h1 : M ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL
    have h2 : (M ^ (1 / α)) ^ α ≤ L ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L ^ α) := Real.one_le_exp hLα_pos.le
  have hfac := rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
  have hmul : (L ^ α) ^ Q = L ^ P * L ^ α := by
    rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    simp only [Q]
    field_simp [hα.ne']
  have hstep : M * L ^ P ≤ M * Real.exp (L ^ α) := by
    calc
      M * L ^ P ≤ L ^ α * L ^ P := mul_le_mul_of_nonneg_right hLα_ge (Real.rpow_pos_of_pos hLpos P).le
      _ = (L ^ α) ^ Q := by rw [hmul, mul_comm]
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 := hfac
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 * Real.exp (L ^ α) := by linarith
      _ = M * Real.exp (L ^ α) := by simp only [M]; ring
  exact le_of_mul_le_mul_left hstep hMpos

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    set d₁ := Nat.gcd d a
    set d₂ := d / d₁
    have hd1_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd1_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hcop : Nat.Coprime d₂ (a / d₁) := by
      have hpos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
      exact Nat.coprime_div_gcd_div_gcd hpos
    have hd2_dvd_b : d₂ ∣ b := by
      have hmul : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [Nat.mul_div_cancel' hd1_dvd_d, ← mul_assoc, Nat.mul_div_cancel' hd1_dvd_a]
        exact hdvd
      have hd2_dvd : d₂ ∣ (a / d₁) * b :=
        (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)).ne').mp hmul
      exact hcop.dvd_of_dvd_mul_left hd2_dvd
    refine Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd1_dvd_a, ha⟩, Nat.mem_divisors.mpr ⟨hd2_dvd_b, hb⟩⟩,
      Nat.mul_div_cancel' hd1_dvd_d⟩
  calc
    (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

private lemma sum_divisors_sq_div_le (H : ℕ) :
    ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤
      (Real.log (max H 1 : ℝ) + 1) ^ 4 := by
  have hmap : ∀ r ∈ Finset.Icc 1 H,
      ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤
        ∑ t ∈ ((Finset.Icc 1 H ×ˢ Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H)).filter
          (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 = r), (1 : ℝ) / (r : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrH : r ≤ H := (Finset.mem_Icc.mp hr).2
    have hr0 : r ≠ 0 := by omega
    rw [sq, ← Nat.cast_mul, ← Finset.card_product, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show (r.divisors ×ˢ r.divisors).card ≤ _ by
      refine Finset.card_le_card_of_injOn
        (fun p : ℕ × ℕ =>
          let g := Nat.gcd p.1 p.2
          ((g, p.1 / g), (p.2 / g, r / Nat.lcm p.1 p.2))) ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have h1d := Nat.dvd_of_mem_divisors h1
        have h2d := Nat.dvd_of_mem_divisors h2
        have hp1pos : 0 < p.1 := Nat.pos_of_mem_divisors h1
        have hp2pos : 0 < p.2 := Nat.pos_of_mem_divisors h2
        have hgpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1pos
        have hgd1 : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
        have hgd2 : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
        have hlcm_dvd : Nat.lcm p.1 p.2 ∣ r := Nat.lcm_dvd h1d h2d
        have hlcm_pos : 0 < Nat.lcm p.1 p.2 := Nat.lcm_pos hp1pos hp2pos
        have hglcm : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) =
            Nat.lcm p.1 p.2 := by
          have h1e := Nat.mul_div_cancel' hgd1
          have h2e := Nat.mul_div_cancel' hgd2
          have hgl := Nat.gcd_mul_lcm p.1 p.2
          have hmul : Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
              (p.2 / Nat.gcd p.1 p.2)) = Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 := by
            calc
              Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
                  (p.2 / Nat.gcd p.1 p.2))
                  = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
                      (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by ring
              _ = p.1 * p.2 := by rw [h1e, h2e]
              _ = Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 := hgl.symm
          exact Nat.eq_of_mul_eq_mul_left hgpos hmul
        have hprod : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) *
            (r / Nat.lcm p.1 p.2) = r := by
          rw [hglcm, Nat.mul_div_cancel' hlcm_dvd]
        have hle1 : Nat.gcd p.1 p.2 ≤ H := (Nat.le_of_dvd hp1pos hgd1).trans ((Nat.le_of_dvd (by omega) h1d).trans hrH)
        have hle2 : p.1 / Nat.gcd p.1 p.2 ≤ H := (Nat.div_le_self _ _).trans ((Nat.le_of_dvd (by omega) h1d).trans hrH)
        have hle3 : p.2 / Nat.gcd p.1 p.2 ≤ H := (Nat.div_le_self _ _).trans ((Nat.le_of_dvd (by omega) h2d).trans hrH)
        have hle4 : r / Nat.lcm p.1 p.2 ≤ H := (Nat.div_le_self _ _).trans hrH
        have hpos2 : 0 < p.1 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.le_of_dvd hp1pos hgd1) hgpos
        have hpos3 : 0 < p.2 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.le_of_dvd hp2pos hgd2) hgpos
        have hpos4 : 0 < r / Nat.lcm p.1 p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hlcm_dvd) hlcm_pos
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, hle1⟩, ⟨by omega, hle2⟩⟩, ⟨⟨by omega, hle3⟩, ⟨by omega, hle4⟩⟩⟩, hprod⟩
      · intro p hp q hq heq
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hpg : Nat.gcd p.1 p.2 = Nat.gcd q.1 q.2 := congrArg (fun t => t.1.1) heq
        have hp1e : p.1 / Nat.gcd p.1 p.2 = q.1 / Nat.gcd q.1 q.2 := congrArg (fun t => t.1.2) heq
        have hp2e : p.2 / Nat.gcd p.1 p.2 = q.2 / Nat.gcd q.1 q.2 := congrArg (fun t => t.2.1) heq
        ext
        · calc p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            _ = Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) := by rw [hp1e, hpg]
            _ = q.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        · calc p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
            _ = Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) := by rw [hp2e, hpg]
            _ = q.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
  set Q := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H)
  calc
    ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)
        ≤ ∑ r ∈ Finset.Icc 1 H, ∑ t ∈ Q.filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 = r),
            (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun r hr => (hmap r hr).trans_eq ?_
          exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    _ = ∑ t ∈ Q.filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 ∈ Finset.Icc 1 H),
          (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Q.filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 ∈ Finset.Icc 1 H))
            (t := Finset.Icc 1 H)
            (g := fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2)
            (f := fun t => (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ))
            (fun t ht => (Finset.mem_filter.mp ht).2)
          rw [← hfib]
          refine Finset.sum_congr rfl fun r hr => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext t
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hr⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    _ ≤ ∑ t ∈ Q, (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ n ∈ Finset.Icc 1 H, (1 : ℝ) / (n : ℝ)) ^ 4 := by
          simp only [Q, Finset.sum_product, Nat.cast_mul]
          have hfact : ∀ a b c d : ℝ,
              (1 : ℝ) / (a * b * c * d) = (1 / a) * (1 / b) * (1 / c) * (1 / d) := by
            intro a b c d; ring
          simp_rw [hfact]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
          ring
    _ ≤ (Real.log (max H 1 : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (harmonic_le_log_add_one H) 4

private lemma sum_tau_sq_le (H : ℕ) :
    ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) ≤
      (H : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
  have hdiv := sum_divisors_sq_div_le H
  have hle : ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) ≤
      (H : ℝ) * ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) / (v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvH⟩
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hHge : (v : ℝ) ≤ (H : ℝ) := by exact_mod_cast hvH
    have h1 : (1 : ℝ) ≤ (H : ℝ) / (v : ℝ) := (one_le_div hvpos).mpr hHge
    have hnn : 0 ≤ (v.divisors.card : ℝ) ^ 2 := by positivity
    calc
      (v.divisors.card : ℝ) ^ 2 = 1 * (v.divisors.card : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ ((H : ℝ) / (v : ℝ)) * (v.divisors.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 hnn
      _ = (H : ℝ) * ((v.divisors.card : ℝ) ^ 2 / (v : ℝ)) := by ring
  exact le_trans hle (mul_le_mul_of_nonneg_left hdiv (by positivity))

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma inInt_disjoint {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂)
    (h1 : Real.exp ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8))))
    (h2 : Real.exp ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)))) :
    False := by
  have hLpos : 0 < Real.log (H : ℝ) := by linarith [one_lt_log_of_four_le hH]
  have hLeps : 0 < (Real.log (H : ℝ)) ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := by
      have : j₁ + 1 ≤ j₂ := hlt
      calc (2 : ℝ) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ (j₁ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps.le
      linarith
    linarith [h1.2, h2.1, hexp]
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ j₁ := by
      have : j₂ + 1 ≤ j₁ := hgt
      calc (2 : ℝ) * (2 : ℝ) ^ j₂ = (2 : ℝ) ^ (j₂ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₁ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps.le
      linarith
    linarith [h2.2, h1.1, hexp]

private lemma squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) := hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
    ext x; simp

private lemma activeProd_props {H k : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : 1 ≤ k) {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    {a : ℕ} :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    (∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j) →
    Squarefree a ∧
      Nat.Coprime a H ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp (L ^ (ε / 8)) < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
  classical
  intro L inInt ⟨f, hf, ha_eq⟩
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLeps : (0 : ℝ) < L ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hpf
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hcopH : Nat.Coprime a H := by
    rw [ha_eq]
    exact Nat.Coprime.prod_left fun j hj => (hf j hj).1.coprime_iff_not_dvd.mpr (hf j hj).2.1
  refine ⟨hsq, hcopH, ?_, ?_, ?_⟩
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    rw [hpf] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hf j hj⟩
  · have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hfj₀ : Real.exp (L ^ (ε / 8)) < (f j₀ : ℝ) := by
      have h1 := (hf j₀ hj₀).2.2.1
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
      have hexp : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j₀ * L ^ (ε / 8)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right h2j hLeps.le
        linarith
      linarith
    have hle_a : f j₀ ≤ a := by
      rw [ha_eq]
      exact Nat.le_of_dvd (Finset.prod_pos fun j hj => (hf j hj).1.pos)
        (Finset.dvd_prod_of_mem f hj₀)
    have hle_r : (f j₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_a
    linarith
  · set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    have hprod_le : (a : ℝ) ≤ Real.exp ((∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)) := by
      rw [ha_eq, Nat.cast_prod]
      calc
        ∏ j ∈ Jp, (f j : ℝ)
            ≤ ∏ j ∈ Jp, Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
              prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hf j hj).2.2.2)
        _ = Real.exp (∑ j ∈ Jp, 2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) := (Real.exp_sum _ _).symm
        _ = Real.exp ((∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)) := by
              congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_le : ∑ j ∈ Jp, 2 * (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ B := by
      have hsub : ∑ j ∈ Jp, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range B, (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJp_sub fun _ _ _ => by positivity
      have hgeom : ∑ j ∈ Finset.range B, (2 : ℝ) ^ j = (2 : ℝ) ^ B - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      rw [← Finset.mul_sum]
      linarith
    have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
      have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
      have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := Nat.floor_le (by positivity)
      have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := (le_div_iff₀ hlog2).mp hB
      calc (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
        _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
    calc
      (∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)
          ≤ (2 * (2 : ℝ) ^ B) * L ^ (ε / 8) := mul_le_mul_of_nonneg_right hsum_le hLeps.le
      _ ≤ (2 * L ^ (1 / 2 - ε / 4)) * L ^ (ε / 8) := by gcongr
      _ = 2 * (L ^ (1 / 2 - ε / 4) * L ^ (ε / 8)) := by ring
      _ = 2 * L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hLpos]; congr 2; ring

/-! ### Chebyshev–Mertens Upper and Lower Bounds on Active Prime Intervals -/

open Classical in
private lemma sum_inv_primes_dyadic_le {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      (2 * Real.log 4) / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsum :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
          Real.log (p : ℝ) / (x * Real.log x) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpf := (Finset.mem_filter.mp hp).2
    have hpx : x ≤ (p : ℝ) := hpf.2
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp : Real.log x ≤ Real.log (p : ℝ) := Real.log_le_log hxpos hpx
    rw [div_le_div_iff₀ hppos (mul_pos hxpos hlogx)]
    nlinarith
  have hsub :
      (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)) ⊆
        (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hI).2⟩, hpr⟩
  have htheta :
      ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (2 * x) :=
    (Chebyshev.theta_eq_sum_Icc (2 * x)).symm
  have hle_theta :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ) ≤
        Real.log 4 * (2 * x) := by
    calc
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = Chebyshev.theta (2 * x) := htheta
      _ ≤ Real.log 4 * (2 * x) := Chebyshev.theta_le_log4_mul_x (by linarith)
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ (∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)) /
            (x * Real.log x) := by
          simpa [Finset.sum_div] using hsum
    _ ≤ (Real.log 4 * (2 * x)) / (x * Real.log x) :=
          div_le_div_of_nonneg_right hle_theta (by positivity)
    _ = (2 * Real.log 4) / Real.log x := by field_simp [hxpos.ne', hlogx.ne']

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    exact le_trans hunion (add_le_add le_rfl ih)

open Classical in
private lemma sum_inv_primes_exp_interval_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 6 := by
  set m : ℕ := ⌊T / Real.log 2⌋₊ + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ))
  have hcov :
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) ⊆
        (Finset.range m).biUnion piece := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hratio_gt : 1 < (p : ℝ) / Real.exp T := (one_lt_div (Real.exp_pos T)).mpr hgt
    have hlog_nonneg : 0 ≤ Real.log ((p : ℝ) / Real.exp T) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hratio_gt.le) hlog2.le
    set r : ℕ := ⌊Real.log ((p : ℝ) / Real.exp T) / Real.log 2⌋₊
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hr_lt : r < m := by
      have hlog_le : Real.log ((p : ℝ) / Real.exp T) ≤ T := by
        rw [Real.log_div hp_pos.ne' (Real.exp_pos T).ne', Real.log_exp]
        have h1 : Real.log (p : ℝ) ≤ 2 * T := by
          rw [Real.log_le_iff_le_exp hp_pos]; exact hp_le
        linarith
      have hdiv_le : Real.log ((p : ℝ) / Real.exp T) / Real.log 2 ≤ T / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le hlog2.le
      have hfl : r ≤ ⌊T / Real.log 2⌋₊ := Nat.floor_mono hdiv_le
      omega
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hr_le : (r : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / Real.exp T) :=
      (le_div_iff₀ hlog2).mp (Nat.floor_le hlog_nonneg)
    have hr_gt : Real.log ((p : ℝ) / Real.exp T) < ((r : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
    have h2r_le : (2 : ℝ) ^ r ≤ (p : ℝ) / Real.exp T := by
      calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp (Real.log ((p : ℝ) / Real.exp T)) := Real.exp_le_exp.mpr hr_le
        _ = (p : ℝ) / Real.exp T := Real.exp_log (by linarith)
    have h2r_lt : (p : ℝ) / Real.exp T < 2 * (2 : ℝ) ^ r := by
      have h1 : (p : ℝ) / Real.exp T < Real.exp (((r : ℝ) + 1) * Real.log 2) := by
        rw [← Real.exp_log (by linarith : 0 < (p : ℝ) / Real.exp T)]
        exact Real.exp_lt_exp.mpr hr_gt
      have h2 : Real.exp (((r : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ r := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (r : ℝ),
          Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
      linarith
    have hlow : (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ) := (le_div_iff₀ (Real.exp_pos T)).mp h2r_le
    have hhi : (p : ℝ) ≤ 2 * ((2 : ℝ) ^ r * Real.exp T) := by
      have := (div_lt_iff₀ (Real.exp_pos T)).mp h2r_lt
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hlow⟩
    exact Nat.le_floor hhi
  have hexp4 : (4 : ℝ) ≤ Real.exp T := by
    have h1 : T + 1 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    linarith
  have hpiece_bd : ∀ r ∈ Finset.range m,
      ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) ≤ (2 * Real.log 4) / T := by
    intro r _
    have hx4 : (4 : ℝ) ≤ (2 : ℝ) ^ r * Real.exp T := by
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    have hlogx : T ≤ Real.log ((2 : ℝ) ^ r * Real.exp T) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos T).ne', Real.log_exp]
      have : 0 ≤ Real.log ((2 : ℝ) ^ r) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      linarith
    exact (sum_inv_primes_dyadic_le hx4).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hlogx)
  have hm_le : (m : ℝ) ≤ T / Real.log 2 + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ T) hlog2.le)]
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _r ∈ Finset.range m, (2 * Real.log 4) / T := Finset.sum_le_sum hpiece_bd
    _ = (m : ℝ) * ((2 * Real.log 4) / T) := by simp
    _ ≤ (T / Real.log 2 + 1) * ((2 * Real.log 4) / T) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 4 + (4 * Real.log 2) / T := by
          rw [hlog4]; field_simp [hlog2.ne', (by linarith : T ≠ 0)]; ring
    _ ≤ 6 := by
          have h1 : (4 * Real.log 2) / T ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith

open Classical in
private lemma sum_inv_primes_quad_ge {x : ℝ} (hx : (10 : ℝ) ^ 16 ≤ x) :
    (1 : ℝ) / (4 * Real.log (4 * x)) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hxpos : (0 : ℝ) < x := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 16 by norm_num]
  have hx16 : (10 : ℝ) ^ 16 ≤ x := hx
  have hlog2_ge : (6 : ℝ) / 10 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊4 * x⌋₊
  have hN_ge : 4 * x - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (4 * x)]
  have hN_le : (N : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (10 : ℝ) ^ 16 ≤ x := hx
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hN_le
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge : (10 : ℝ) ^ 8 ≤ Real.sqrt x := by
    have h1 : ((10 : ℝ) ^ 8) ^ 2 ≤ x := by norm_num at hx16 ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 8)] using Real.sqrt_le_sqrt h1
  have hq_ge : (10 : ℝ) ^ 4 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : ((10 : ℝ) ^ 4) ^ 2 ≤ Real.sqrt x := by norm_num at hsqrt_ge ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 4)] using Real.sqrt_le_sqrt h1
  have hlog4x : Real.log (4 * x) ≤ 8 * Real.sqrt (Real.sqrt x) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 4 * x) ((1 : ℝ) / 4))
    rw [Real.log_rpow (by linarith : 0 < 4 * x)] at h1
    have hpow4 : (4 * x) ^ ((1 : ℝ) / 4) ≤ 2 * Real.sqrt (Real.sqrt x) := by
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        have h4a : (4 : ℝ) ≤ 2 ^ 4 := by norm_num
        have h4b : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h4a (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h4b
        norm_num at h4b; exact h4b
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      have hxx : x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      rw [hxx]
      exact mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ 8 * Real.sqrt (Real.sqrt x) :=
    (Real.log_le_log hN_pos hN_le).trans hlog4x
  have hlogNp1_le : Real.log ((N : ℝ) + 1) ≤ 8 * Real.sqrt (Real.sqrt x) + 1 := by
    have h1 : (N : ℝ) + 1 ≤ 2 * (4 * x) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (4 * x)) := Real.log_le_log (by linarith) h1
      _ = Real.log 2 + Real.log (4 * x) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + 8 * Real.sqrt (Real.sqrt x) := by linarith
      _ = 8 * Real.sqrt (Real.sqrt x) + 1 := by ring
  have hsqrt_prod : 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ x / 100 := by
    have hsq1 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt (Real.sqrt_nonneg x)
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have h3200 : (3200 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
      have : (3200 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
      linarith
    have h1 : (3200 : ℝ) * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
      conv_rhs => rw [← hsq1]
      exact mul_le_mul_of_nonneg_right h3200 (Real.sqrt_nonneg _)
    have h2 : (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x * Real.sqrt x := by
      calc (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x)
          = Real.sqrt x * ((3200 : ℝ) * Real.sqrt (Real.sqrt x)) := by ring
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    rw [hsq2] at h2
    linarith
  have htheta_diff : x ≤ Chebyshev.theta (4 * x) - Chebyshev.theta x := by
    have hge := Chebyshev.theta_ge N
    rw [← Chebyshev.theta_eq_theta_coe_floor (4 * x)] at hge
    have hle := Chebyshev.theta_le_log4_mul_x hxpos.le
    rw [hlog4] at hle
    have h2s : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by
      have hnn2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
        linarith)
      calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ 2 * (2 * Real.sqrt x) * (8 * Real.sqrt (Real.sqrt x)) :=
            mul_le_mul (by linarith) hlogN_le hnn2 (by positivity)
        _ = 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by ring
    have hsmall : 8 * Real.sqrt (Real.sqrt x) + 1 ≤ x / 100 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt x := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        linarith
      nlinarith [hsqrt_prod, Real.sqrt_nonneg (Real.sqrt x)]
    have h1x : (1 : ℝ) ≤ x / 100 := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
      linarith
    nlinarith [hge, hle, hN_ge, hlog2_ge, hlog2_le, h2s, hsqrt_prod, hlogNp1_le, hsmall, h1x]
  have hdiff_eq : Chebyshev.theta (4 * x) - Chebyshev.theta x =
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc (4 * x), Chebyshev.theta_eq_sum_Icc x]
    have h0a : Finset.Icc 0 ⌊4 * x⌋₊ = insert 0 (Finset.Icc 1 ⌊4 * x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0b : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0a, h0b, Finset.filter_insert, Finset.filter_insert]
    simp only [Nat.not_prime_zero, ↓reduceIte]
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
        le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono (by linarith))⟩, hpr⟩
    rw [← Finset.sum_sdiff hsub]
    have hsdiff : (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnot⟩
        refine ⟨⟨h1, h2⟩, hpr, ?_⟩
        by_contra hle
        push Not at hle
        exact hnot ⟨h1, Nat.le_floor hle⟩ hpr
      · rintro ⟨⟨h1, h2⟩, hpr, hgt⟩
        refine ⟨⟨⟨h1, h2⟩, hpr⟩, fun hI _ => ?_⟩
        have hle : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hI.2) (Nat.floor_le hxpos.le)
        linarith
    rw [hsdiff]; ring
  have hlog4x_pos : (0 : ℝ) < Real.log (4 * x) := Real.log_pos (by
    have : (1 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
    linarith [hx16])
  have hterm :
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), Real.log (p : ℝ) ≤
        (4 * x * Real.log (4 * x)) *
          ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_le : (p : ℝ) ≤ 4 * x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) hN_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (4 * x) := Real.log_le_log hp_pos hp_le
    rw [mul_one_div, le_div_iff₀ hp_pos]
    nlinarith [Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (p : ℝ))]
  rw [hdiff_eq] at htheta_diff
  have h1 : x ≤ (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
    le_trans htheta_diff hterm
  rw [div_le_iff₀ (by positivity)]
  have h2 : (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) =
      x * ((4 * Real.log (4 * x)) *
        ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ)) := by
    ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left (by linarith) hxpos

open Classical in
private lemma sum_inv_primes_exp_interval_ge {T : ℝ} (hT : 40 ≤ T) :
    (1 : ℝ) / 24 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  set m : ℕ := ⌊T / Real.log 4⌋₊
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊4 * ((4 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (4 : ℝ) ^ r * Real.exp T < (p : ℝ))
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) piece := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_filter.mp hp1 with ⟨hI1, _, hgt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hI2, _, hgt2⟩
    have hle1 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₁ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI1).2) (Nat.floor_le (by positivity))
    have hle2 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₂ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI2).2) (Nat.floor_le (by positivity))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₁ ≤ (4 : ℝ) ^ r₂ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₁ = (4 : ℝ) ^ (r₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hlt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₂ ≤ (4 : ℝ) ^ r₁ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₂ = (4 : ℝ) ^ (r₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hgt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
  have hsub : (Finset.range m).biUnion piece ⊆
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rcases Finset.mem_filter.mp hpr with ⟨hI, hprime, hgt⟩
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 := by
      have : r + 1 ≤ m := hr_lt
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hgtT : Real.exp T < (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
      le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono h4r1)⟩, hprime, hgtT⟩
  have hexp40 : (10 : ℝ) ^ 16 ≤ Real.exp T := by
    have h1 : (10 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
      have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h5
      linarith
    calc (10 : ℝ) ^ 16 ≤ (Real.exp (5 / 2 : ℝ)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      _ = Real.exp (16 * (5 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp 40 := by norm_num
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hT
  have hpiece_ge : ∀ r ∈ Finset.range m, (1 : ℝ) / (8 * T) ≤ ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 :=
      le_trans (by exact_mod_cast hr_lt) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hx16 : (10 : ℝ) ^ 16 ≤ (4 : ℝ) ^ r * Real.exp T := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    have hlog_le : Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) ≤ 2 * T := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact h4r1
    have hlog_pos : 0 < Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) :=
      Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 16 by norm_num])
    exact le_trans (by
      rw [show (8 : ℝ) * T = 4 * (2 * T) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
      (sum_inv_primes_quad_ge hx16)
  have hm_ge : T / 3 ≤ (m : ℝ) := by
    have h1 : T / Real.log 4 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (T / Real.log 4)]
    have h2 : (2 : ℝ) / 3 * T ≤ T / Real.log 4 := by
      rw [le_div_iff₀ hlog4_pos]; nlinarith
    linarith
  calc
    (1 : ℝ) / 24 = (T / 3) * ((1 : ℝ) / (8 * T)) := by field_simp [(by linarith : T ≠ 0)]; ring
    _ ≤ (m : ℝ) * ((1 : ℝ) / (8 * T)) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
    _ = ∑ _r ∈ Finset.range m, (1 : ℝ) / (8 * T) := by simp
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hpiece_ge
    _ = ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

open Classical in
private lemma prodCard_sum_inv_le {H k m N : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤ V ^ m := by
  intro L inInt P_j V_j V isProdCard
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (V_j j) ^ m := by
    intro j _
    have hgen : ∀ (n : ℕ) (A : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ A, 0 ≤ f x) →
        (Nat.factorial n : ℝ) * ∑ S ∈ A.powersetCard n, ∏ x ∈ S, f x ≤ (∑ x ∈ A, f x) ^ n := by
      intro n
      induction n with
      | zero =>
        intro A f _
        simp [Finset.powersetCard_zero]
      | succ r ih =>
        intro A f hf
        have hstep :
            ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x ≤
              (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x := by
          have h1 : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
          rw [h1]
          have h2 : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mul_prod_erase S f hx]
          rw [h2]
          let dom := (A.powersetCard (r + 1)).sigma (fun S => S)
          have hsigma : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y =
              ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y :=
            (Finset.sum_sigma (A.powersetCard (r + 1)) (fun S => S)
              (fun u => f u.2 * ∏ y ∈ u.1.erase u.2, f y)).symm
          rw [hsigma]
          have hprod : (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ y ∈ T, f y =
              ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y := by
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          rw [hprod]
          let g : (Σ _ : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun u => (u.2, u.1.erase u.2)
          have hinj : Set.InjOn g (dom : Set _) := by
            intro u₁ hu₁ u₂ hu₂ heq
            rcases Finset.mem_sigma.mp hu₁ with ⟨_, hx1⟩
            rcases Finset.mem_sigma.mp hu₂ with ⟨_, hx2⟩
            have hfst : u₁.2 = u₂.2 := congrArg Prod.fst heq
            have hsnd : u₁.1.erase u₁.2 = u₂.1.erase u₂.2 := congrArg Prod.snd heq
            have hS : u₁.1 = u₂.1 := by
              calc u₁.1 = insert u₁.2 (u₁.1.erase u₁.2) := (Finset.insert_erase hx1).symm
                _ = insert u₂.2 (u₂.1.erase u₂.2) := by rw [hsnd, hfst]
                _ = u₂.1 := Finset.insert_erase hx2
            cases u₁; cases u₂; simp only at hS hfst; subst hS; subst hfst; rfl
          have hsub : dom.image g ⊆ A ×ˢ A.powersetCard r := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            rcases Finset.mem_sigma.mp hu with ⟨hS, hxS⟩
            rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
            refine Finset.mem_product.mpr ⟨hSA hxS, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · exact Finset.Subset.trans (Finset.erase_subset _ _) hSA
            · rw [Finset.card_erase_of_mem hxS, hScard]; omega
          calc
            ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y
                = ∑ p ∈ dom.image g, f p.1 * ∏ y ∈ p.2, f y :=
                  (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ y ∈ p.2, f y) hinj).symm
            _ ≤ ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
                    rcases Finset.mem_product.mp hp with ⟨hxA, hT⟩
                    exact mul_nonneg (hf p.1 hxA)
                      (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hT).1 hy))
        rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        calc
          ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x)
              = (Nat.factorial r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x) := by ring
          _ ≤ (Nat.factorial r : ℝ) * ((∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (∑ x ∈ A, f x) * ((Nat.factorial r : ℝ) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) := by ring
          _ ≤ (∑ x ∈ A, f x) * (∑ x ∈ A, f x) ^ r :=
                mul_le_mul_of_nonneg_left (ih A f hf) (Finset.sum_nonneg hf)
          _ = (∑ x ∈ A, f x) ^ (r + 1) := by rw [pow_succ']
    have hres := hgen m (P_j j) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    convert hres using 2
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  let piSet := Jp.pi (fun j => (P_j j).powersetCard m)
  have hsum_c :
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : ℕ) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (inInt j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 N).filter isProdCard,
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨S, hS, hc_eq⟩
      have hpf_c : c.primeFactors = Jp.biUnion S := by
        rw [hc_eq]
        have hpos : ∀ j ∈ Jp, (∏ p ∈ S j, p) ≠ 0 := fun j hj =>
          (Finset.prod_pos fun p hp =>
            (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.1.pos).ne'
        have hpf_prod : ∀ s : Finset ℕ, (∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0) →
            (∏ j ∈ s, ∏ p ∈ S j, p).primeFactors = s.biUnion (fun j => (∏ p ∈ S j, p).primeFactors) := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert j₀ s hj₀ ih =>
            intro hs_pos
            have hj₀_pos : (∏ p ∈ S j₀, p) ≠ 0 := hs_pos j₀ (Finset.mem_insert_self _ _)
            have hs_pos' : ∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0 := fun j hj => hs_pos j (Finset.mem_insert_of_mem hj)
            have hprod_s_pos : (∏ j ∈ s, ∏ p ∈ S j, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_pos'
            rw [Finset.prod_insert hj₀, Nat.primeFactors_mul hj₀_pos hprod_s_pos, ih hs_pos', Finset.biUnion_insert]
        rw [hpf_prod Jp hpos]
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hsq := squarefree_prod_distinct_primes (S j) id
          (fun p hp => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.1)
          (Set.injOn_id _)
        simpa using hsq.2
      have hrec : ∀ j (hj : j ∈ Jp), toPi c j hj = S j := by
        intro j hj
        ext p
        simp only [toPi, Finset.mem_filter, hpf_c, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j', hj', hpj'⟩, hpin⟩
          have heq : j' = j := by
            by_contra hne
            have h1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j' hj')).1 hpj')).2
            exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨hpin.2.2.1, hpin.2.2.2⟩
          rwa [heq] at hpj'
        · intro hpj
          exact ⟨⟨j, hj, hpj⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpj)).2⟩
      refine ⟨Finset.mem_pi.mpr fun j hj => by rw [hrec j hj]; exact hS j hj, ?_⟩
      conv_lhs => rw [hc_eq]
      rw [← Finset.prod_attach Jp]
      refine Finset.prod_congr rfl fun j _ => by rw [hrec j.1 j.2]
    let valPi : ((j : ℕ) → j ∈ Jp → Finset ℕ) → ℝ :=
      fun S => ∏ j ∈ Jp.attach, (1 : ℝ) / ((∏ p ∈ S j.1 j.2, p : ℕ) : ℝ)
    have hsum_pi :
        ∑ S ∈ piSet, valPi S =
          ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [valPi, piSet, Finset.prod_sum]
    have hinj : Set.InjOn toPi (((Finset.Icc 1 N).filter isProdCard : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 N).filter isProdCard).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 N).filter isProdCard).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (V_j j) ^ m :=
          prod_le_prod_nonneg (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]

/-! ## 3. Measure, Fourier Orthogonality, Minor-Arc Identity & Coprime Excision -/

private lemma fourier_orthogonality_Icc (k : ℤ) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
      if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right (fun h => (hk h).elim)]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hfn : (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
        (fun θ : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (θ : ℂ))) := by
      ext θ; congr 1; ring
    rw [hfn, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1]
    simp

private lemma major_arc_measurable_and_vol (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ}
    MeasurableSet M_arc ∧
      M_arc ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
  intro M_arc
  have hsub : M_arc ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  let cell := fun (q : ℕ) (j : ℤ) =>
    Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ)
  have hEq : M_arc = Set.Icc (0 : ℝ) 1 ∩
      ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
        ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
          cell q j := by
    ext θ
    simp only [M_arc, cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, abs_sub_le_iff]
    constructor
    · rintro ⟨h0, h1, q, hq, j, hj, hgcd, hle1, hle2⟩
      exact ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, hle1, hle2⟩
      exact ⟨h0, h1, q, hq, j, hj, hgcd, by linarith, by linarith⟩
  have hmeas : MeasurableSet M_arc := by
    rw [hEq]
    refine measurableSet_Icc.inter ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 Q)) fun q _ => ?_
    refine MeasurableSet.biUnion
      (Finset.countable_toSet ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)))
      fun j _ => measurableSet_Icc
  have hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
    rw [hEq]
    calc
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩
          ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
            ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
              cell q j)
          ≤ MeasureTheory.volume
              (⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
                ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                  cell q j) :=
            MeasureTheory.measure_mono Set.inter_subset_right
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            MeasureTheory.volume
              (⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                cell q j) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              MeasureTheory.volume (cell q j) :=
            Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ _j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              ENNReal.ofReal (2 * δ) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [cell, Real.volume_Icc]
            congr 1; ring
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ENNReal.ofReal ((3 * (Q : ℝ) + 1) * (2 * δ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith))
            have hcard : ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card ≤
                3 * Q + 1 := by
              calc
                ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card
                    ≤ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card := Finset.card_filter_le _ _
                _ = (2 * (q : ℤ) + 1 - -(q : ℤ)).toNat := Int.card_Icc _ _
                _ = 3 * q + 1 := by omega
                _ ≤ 3 * Q + 1 := by have := (Finset.mem_Icc.mp hq).2; omega
            exact_mod_cast hcard
      _ = ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q + 1 - 1 = Q by omega,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
  exact ⟨hmeas, hsub, hvol⟩

private lemma norm_H_maj_le {H Y : ℕ} {ψ : ℝ → ℝ} (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} {V_arc : ℝ} (hV0 : 0 ≤ V_arc)
    (hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc) (t : ℤ) (a b : ℕ) :
    ‖if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0‖ ≤ if (H : ℤ) ∣ t then V_arc else 0 := by
  split_ifs with hH
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ01 _).1]
    have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict M_arc) := by
      constructor
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
    have hint : ‖MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))‖ ≤ V_arc := by
      have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
        intro θ
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
            ((2 * Real.pi * θ * ((t / (H : ℤ) - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := MeasureTheory.volume.restrict M_arc) (C := (1 : ℝ))
        (MeasureTheory.ae_of_all _ hbd)
      rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
      have h2 : (MeasureTheory.volume M_arc).toReal ≤ V_arc := by
        calc (MeasureTheory.volume M_arc).toReal
            ≤ (ENNReal.ofReal V_arc).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
          _ = V_arc := ENNReal.toReal_ofReal hV0
      exact h1.trans h2
    calc ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) * ‖MeasureTheory.integral _ _‖
        ≤ 1 * V_arc := mul_le_mul (hψ01 _).2 hint (norm_nonneg _) zero_le_one
      _ = V_arc := one_mul _
  · simp

open Classical in
private lemma exact_arc_split_coprime {H Y a b m n r s : ℕ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hY : 1 ≤ Y) (hH : 1 ≤ H)
    (haY : Y ≤ a ∧ a ≤ 4 * Y) (hbY : Y ≤ b ∧ b ≤ 4 * Y)
    (hmn : m * n < H) (hrs : r * s < H) (hcop : Nat.Coprime a b) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
    let H_maj : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) -
        H_maj = H_min := by
  classical
  intro m_arc t H_maj H_min
  -- First show equivalence: (∃ q ∈ Icc 1 H, H - m*n = a*q ∧ H - r*s = b*q) ↔ t = H * (b - a)
  have hiff : (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) ↔
      t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    constructor
    · rintro ⟨q, _, h1, h2⟩
      have h1z : (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q := by
        have := congrArg (Nat.cast : ℕ → ℤ) h1
        rw [Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul] at this
        exact this
      have h2z : (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q := by
        have := congrArg (Nat.cast : ℕ → ℤ) h2
        rw [Nat.cast_sub hrs.le, Nat.cast_mul, Nat.cast_mul] at this
        exact this
      dsimp only [t]
      linear_combination (a : ℤ) * h2z - (b : ℤ) * h1z
    · intro ht
      have heq_z : (b : ℤ) * ((H : ℤ) - (m : ℤ) * n) = (a : ℤ) * ((H : ℤ) - (r : ℤ) * s) := by
        dsimp only [t] at ht; linear_combination -ht
      have heq_n : b * (H - m * n) = a * (H - r * s) := by
        have h1 : ((b * (H - m * n) : ℕ) : ℤ) = ((a * (H - r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrs.le,
            Nat.cast_mul]
          exact heq_z
        exact_mod_cast h1
      have ha_dvd : a ∣ H - m * n := hcop.dvd_of_dvd_mul_left ⟨H - r * s, heq_n⟩
      set q := (H - m * n) / a
      have haq : H - m * n = a * q := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_pos : 0 < a := by omega
      have hq_pos : 1 ≤ q := by
        refine Nat.pos_of_ne_zero fun hq0 => ?_
        rw [hq0, mul_zero] at haq
        exact (Nat.sub_pos_of_lt hmn).ne' haq
      have hq_le : q ≤ H := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      have hbq : H - r * s = b * q := by
        have hmul : a * (H - r * s) = a * (b * q) := by
          calc a * (H - r * s) = b * (H - m * n) := heq_n.symm
            _ = b * (a * q) := by rw [haq]
            _ = a * (b * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left ha_pos hmul
      exact ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, haq, hbq⟩
  have hdisj : Disjoint M_arc m_arc := disjoint_sdiff_self_right
  have hunion : M_arc ∪ m_arc = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hM_sub
  have hm_meas : MeasurableSet m_arc := measurableSet_Icc.diff hM_meas
  by_cases hH_dvd : (H : ℤ) ∣ t
  · set k_t : ℤ := t / (H : ℤ) - (b : ℤ) + (a : ℤ)
    have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) := by
      fun_prop
    have hint_Icc : MeasureTheory.IntegrableOn
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hcont.continuousOn.integrableOn_Icc
    have hsum_int :
        MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) +
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
          if k_t = 0 then 1 else 0 := by
      rw [← MeasureTheory.setIntegral_union hdisj hm_meas (hint_Icc.mono_set hM_sub)
          (hint_Icc.mono_set Set.sdiff_subset), hunion]
      exact fourier_orthogonality_Icc k_t
    have hk0 : k_t = 0 ↔ t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      rcases hH_dvd with ⟨w, hw⟩
      have hH0 : (H : ℤ) ≠ 0 := by omega
      have hdiv : t / (H : ℤ) = w := by rw [hw, Int.mul_ediv_cancel_left _ hH0]
      have hk_eq : k_t = w - (b : ℤ) + (a : ℤ) := by dsimp only [k_t]; rw [hdiv]
      rw [hk_eq, hw]
      constructor
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := by linarith
        rw [hw_eq]
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := mul_left_cancel₀ hH0 h
        linarith
    dsimp only [H_maj, H_min]
    simp only [hH_dvd, ↓reduceIte]
    by_cases hkt : k_t = 0
    · have ht_eq : t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := hk0.mp hkt
      have hcond : ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q := hiff.mpr ht_eq
      simp only [hcond, ↓reduceIte]
      have hψ_eq : ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) = 1 := by
        apply hψ1
        have ht_r : (t : ℝ) = (H : ℝ) * ((b : ℝ) - (a : ℝ)) := by exact_mod_cast ht_eq
        rw [ht_r]
        have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        have hsimp : (H : ℝ) * ((b : ℝ) - (a : ℝ)) / ((H : ℝ) * (Y : ℝ)) =
            ((b : ℝ) - (a : ℝ)) / (Y : ℝ) := by field_simp [hHpos.ne', hYpos.ne']
        rw [hsimp, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos, abs_le]
        have ha1 : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haY.1
        have ha2 : (a : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast haY.2
        have hb1 : (Y : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbY.1
        have hb2 : (b : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hbY.2
        constructor <;> linarith
      rw [hψ_eq]
      simp only [Complex.ofReal_one, one_mul]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hkt' : t / (H : ℤ) - (b : ℤ) + (a : ℤ) = 0 := hkt
      rw [hkt']
      linear_combination -hsum_int
    · have hnot : ¬ (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) := by
        intro hc; exact hkt (hk0.mpr (hiff.mp hc))
      simp only [hnot, ↓reduceIte]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hmul := congrArg (fun z : ℂ => ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) * z) hsum_int
      simp only [mul_add, mul_zero] at hmul
      change (0 : ℂ) - ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
      linear_combination -hmul
  · have hnot : ¬ (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) := by
      intro hc
      have ht := hiff.mp hc
      exact hH_dvd ⟨(b : ℤ) - (a : ℤ), ht⟩
    dsimp only [H_maj, H_min]
    simp only [hnot, hH_dvd, ↓reduceIte, sub_zero]

private lemma H_min_conj_symm {H Y : ℕ} {ψ : ℝ → ℝ} (hψ_even : ∀ u, ψ (-u) = ψ u)
    {m_arc : Set ℝ} (t : ℤ) (a b : ℕ) :
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    H_min (-t) b a = star (H_min t a b) := by
  intro H_min
  dsimp only [H_min]
  by_cases hH : (H : ℤ) ∣ t
  · have hHneg : (H : ℤ) ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : ψ (((-t : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) = ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ_even]
    have hdiv_neg : (-t) / (H : ℤ) = -(t / (H : ℤ)) := by
      rcases hH with ⟨w, rfl⟩
      by_cases hH0 : (H : ℤ) = 0
      · simp [hH0]
      · rw [show -((H : ℤ) * w) = (H : ℤ) * (-w) by ring, Int.mul_ediv_cancel_left _ hH0,
          Int.mul_ediv_cancel_left _ hH0]
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / (H : ℤ) - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ ((H : ℤ) ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

/-! ### Elementary Counting Bounds for Shared-Prime & Degenerate Coprime Excision -/

private lemma card_mod_class_Icc_le {X a r : ℕ} (ha : 1 ≤ a) (hXa : a ≤ X) :
    ((Finset.Icc 1 X).filter (fun n => n % a = r)).card ≤ 2 * X / a := by
  have ha0 : 0 < a := by omega
  have hsub : (Finset.Icc 1 X).filter (fun n => n % a = r) ⊆
      (Finset.range (X / a + 1)).image (fun q => a * q + r) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hmod⟩
    have hnX : n ≤ X := (Finset.mem_Icc.mp hI).2
    refine Finset.mem_image.mpr ⟨n / a, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hnX)
    · rw [← hmod, Nat.div_add_mod]
  calc
    ((Finset.Icc 1 X).filter (fun n => n % a = r)).card
        ≤ ((Finset.range (X / a + 1)).image (fun q => a * q + r)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (X / a + 1)).card := Finset.card_image_le
    _ = X / a + 1 := Finset.card_range _
    _ ≤ 2 * X / a := by
        have h1 : 1 ≤ X / a := Nat.div_pos hXa ha0
        have h2 : a * (X / a + 1) ≤ 2 * X := by
          have hdiv := Nat.div_mul_le_self X a
          nlinarith
        exact (Nat.le_div_iff_mul_le ha0).mpr (by linarith)

private lemma card_linear_congr_Icc_le {X a c H : ℕ} (ha : 1 ≤ a) (hXa : a ≤ X)
    (hcop : Nat.Coprime c a) :
    ((Finset.Icc 1 X).filter (fun n => a ∣ H - n * c ∧ n * c ≤ H)).card ≤ 2 * X / a := by
  by_cases hne : ((Finset.Icc 1 X).filter (fun n => a ∣ H - n * c ∧ n * c ≤ H)).Nonempty
  · rcases hne with ⟨n₀, hn₀⟩
    rcases Finset.mem_filter.mp hn₀ with ⟨_, hdvd₀, hle₀⟩
    have hsub : (Finset.Icc 1 X).filter (fun n => a ∣ H - n * c ∧ n * c ≤ H) ⊆
        (Finset.Icc 1 X).filter (fun n => n % a = n₀ % a) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hdvd, hle⟩
      refine Finset.mem_filter.mpr ⟨hI, ?_⟩
      have hdiff_z : (a : ℤ) ∣ ((n : ℤ) - (n₀ : ℤ)) * (c : ℤ) := by
        rcases hdvd with ⟨q, hq⟩
        rcases hdvd₀ with ⟨q₀, hq₀⟩
        have hz : (H : ℤ) - (n : ℤ) * (c : ℤ) = (a : ℤ) * (q : ℤ) := by
          have := congrArg (Nat.cast : ℕ → ℤ) hq
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul] at this
          exact this
        have hz₀ : (H : ℤ) - (n₀ : ℤ) * (c : ℤ) = (a : ℤ) * (q₀ : ℤ) := by
          have := congrArg (Nat.cast : ℕ → ℤ) hq₀
          rw [Nat.cast_sub hle₀, Nat.cast_mul, Nat.cast_mul] at this
          exact this
        refine ⟨(q₀ : ℤ) - (q : ℤ), ?_⟩
        linear_combination hz₀ - hz
      have hcop_z : IsCoprime (a : ℤ) (c : ℤ) := hcop.symm.isCoprime
      have hdvd_n : (a : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := hcop_z.dvd_of_dvd_mul_right hdiff_z
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by
        convert hdvd_n using 1; ring)))
    exact (Finset.card_le_card hsub).trans (card_mod_class_Icc_le ha hXa)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

open Classical in
private lemma cofactor_sq_sum_le {H M N₀ M₁ M₂ N₁ N₂ a : ℕ}
    (hH : 4 ≤ H) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀) (hMN : M₂ * N₂ < H)
    (ha : 1 ≤ a) (hcopH : Nat.Coprime a H) (ha_sq : a * a ≤ M) :
    let I_M := Finset.Ioc M₁ M₂
    let I_N := Finset.Ioc N₁ N₂
    ∑ q ∈ Finset.Icc 1 H,
      (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card : ℝ) ^ 2 ≤
        16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
  intro I_M I_N
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  -- Expand ∑_q |S_q|^2 = #{(m, n, r, s) ∈ I_M×I_N×I_M×I_N : m*n = r*s ∧ a ∣ H - m*n}
  let Quad := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter
    (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2 ∧ a ∣ H - p.1.1 * p.1.2)
  have hexpand :
      ∑ q ∈ Finset.Icc 1 H, (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card : ℝ) ^ 2 ≤
        (Quad.card : ℝ) := by
    have hnat : ∑ q ∈ Finset.Icc 1 H,
        ((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card ^ 2 ≤ Quad.card := by
      have hsq : ∀ q ∈ Finset.Icc 1 H,
          ((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card ^ 2 =
            (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)) ×ˢ
              ((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q))).card := fun q _ => by
        rw [Finset.card_product, sq]
      rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
      · refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
        rcases Finset.mem_product.mp hxq with ⟨hx1, hx2⟩
        rcases Finset.mem_filter.mp hx1 with ⟨hmem1, heq1⟩
        rcases Finset.mem_filter.mp hx2 with ⟨hmem2, heq2⟩
        have hlt1 : x.1.1 * x.1.2 < H := by
          rcases Finset.mem_product.mp hmem1 with ⟨hm, hn⟩
          have hmle := (Finset.mem_Ioc.mp hm).2
          have hnle := (Finset.mem_Ioc.mp hn).2
          exact lt_of_le_of_lt (Nat.mul_le_mul hmle hnle) hMN
        have hlt2 : x.2.1 * x.2.2 < H := by
          rcases Finset.mem_product.mp hmem2 with ⟨hr, hs⟩
          have hrle := (Finset.mem_Ioc.mp hr).2
          have hsle := (Finset.mem_Ioc.mp hs).2
          exact lt_of_le_of_lt (Nat.mul_le_mul hrle hsle) hMN
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1, hmem2⟩, ?_, ⟨q, heq1⟩⟩
        omega
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have heq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2
        have heq2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).2
        have : a * q₁ = a * q₂ := heq1.symm.trans heq2
        exact hne (Nat.eq_of_mul_eq_mul_left ha this)
    exact_mod_cast hnat
  -- Inject Quad into T1 ∪ T2 via (m, n, r, s) ↦ (g, m', r', t) with g = gcd(m, r)
  let phi : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) := fun x =>
    let g := Nat.gcd x.1.1 x.2.1
    ((g, x.1.1 / g), (x.2.1 / g, x.1.2 / (x.2.1 / g)))
  let Box1 := ((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * N₀))).biUnion (fun mt =>
    ((Finset.Icc 1 (2 * N₀ / mt.2)).biUnion (fun r' =>
      ((Finset.Icc 1 (2 * M / mt.1)).filter (fun g =>
        a ≤ g ∧ a ∣ H - g * (mt.1 * r' * mt.2) ∧ g * (mt.1 * r' * mt.2) ≤ H ∧
        Nat.Coprime (mt.1 * r' * mt.2) a)).image (fun g => ((g, mt.1), (r', mt.2))))))
  let Box2 := ((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * N₀))).biUnion (fun gt =>
    ((Finset.Icc 1 (2 * N₀ / gt.2)).biUnion (fun r' =>
      ((Finset.Icc 1 (2 * M / gt.1)).filter (fun m' =>
        a ≤ m' ∧ a ∣ H - m' * (gt.1 * r' * gt.2) ∧ m' * (gt.1 * r' * gt.2) ≤ H ∧
        Nat.Coprime (gt.1 * r' * gt.2) a)).image (fun m' => ((gt.1, m'), (r', gt.2))))))
  have hQuad_inj : Set.InjOn phi (Quad : Set _) := by
    intro x hx y hy hxy
    rcases Finset.mem_filter.mp hx with ⟨hmx, hprodx, _⟩
    rcases Finset.mem_filter.mp hy with ⟨hmy, hprody, _⟩
    rcases Finset.mem_product.mp hmx with ⟨hmx1, hmx2⟩
    rcases Finset.mem_product.mp hmy with ⟨hmy1, hmy2⟩
    have hx1_pos : 0 < x.1.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmx1).1).1.le)
    have hy1_pos : 0 < y.1.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmy1).1).1.le)
    have hx2_pos : 0 < x.2.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmx2).1).1.le)
    have hy2_pos : 0 < y.2.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmy2).1).1.le)
    -- Direct coordinate recovery using positive x.2.1 and y.2.1
    have hrec_x : x = (((phi x).1.1 * (phi x).1.2, (phi x).2.1 * (phi x).2.2),
        ((phi x).1.1 * (phi x).2.1, (phi x).1.2 * (phi x).2.2)) := by
      dsimp only [phi]
      set g := Nat.gcd x.1.1 x.2.1
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hx1_pos
      have hgm : g * (x.1.1 / g) = x.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgr : g * (x.2.1 / g) = x.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hr_pos : 0 < x.2.1 / g := Nat.div_pos (Nat.le_of_dvd hx2_pos (Nat.gcd_dvd_right _ _)) hg_pos
      have hcop : Nat.Coprime (x.1.1 / g) (x.2.1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul : (x.1.1 / g) * x.1.2 = (x.2.1 / g) * x.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * ((x.1.1 / g) * x.1.2) = x.1.1 * x.1.2 := by rw [← mul_assoc, hgm]
          _ = x.2.1 * x.2.2 := hprodx
          _ = g * ((x.2.1 / g) * x.2.2) := by rw [← mul_assoc, hgr]
      have hn_eq : (x.2.1 / g) * (x.1.2 / (x.2.1 / g)) = x.1.2 :=
        Nat.mul_div_cancel' (hcop.symm.dvd_of_dvd_mul_left ⟨x.2.2, hmul⟩)
      have hs_eq : (x.1.1 / g) * (x.1.2 / (x.2.1 / g)) = x.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hr_pos
        calc (x.2.1 / g) * ((x.1.1 / g) * (x.1.2 / (x.2.1 / g)))
            = (x.1.1 / g) * ((x.2.1 / g) * (x.1.2 / (x.2.1 / g))) := by ring
          _ = (x.1.1 / g) * x.1.2 := by rw [hn_eq]
          _ = (x.2.1 / g) * x.2.2 := hmul
      ext <;> simp [hgm, hgr, hn_eq, hs_eq]
    have hrec_y : y = (((phi y).1.1 * (phi y).1.2, (phi y).2.1 * (phi y).2.2),
        ((phi y).1.1 * (phi y).2.1, (phi y).1.2 * (phi y).2.2)) := by
      dsimp only [phi]
      set g := Nat.gcd y.1.1 y.2.1
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hy1_pos
      have hgm : g * (y.1.1 / g) = y.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgr : g * (y.2.1 / g) = y.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hr_pos : 0 < y.2.1 / g := Nat.div_pos (Nat.le_of_dvd hy2_pos (Nat.gcd_dvd_right _ _)) hg_pos
      have hcop : Nat.Coprime (y.1.1 / g) (y.2.1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul : (y.1.1 / g) * y.1.2 = (y.2.1 / g) * y.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * ((y.1.1 / g) * y.1.2) = y.1.1 * y.1.2 := by rw [← mul_assoc, hgm]
          _ = y.2.1 * y.2.2 := hprody
          _ = g * ((y.2.1 / g) * y.2.2) := by rw [← mul_assoc, hgr]
      have hn_eq : (y.2.1 / g) * (y.1.2 / (y.2.1 / g)) = y.1.2 :=
        Nat.mul_div_cancel' (hcop.symm.dvd_of_dvd_mul_left ⟨y.2.2, hmul⟩)
      have hs_eq : (y.1.1 / g) * (y.1.2 / (y.2.1 / g)) = y.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hr_pos
        calc (y.2.1 / g) * ((y.1.1 / g) * (y.1.2 / (y.2.1 / g)))
            = (y.1.1 / g) * ((y.2.1 / g) * (y.1.2 / (y.2.1 / g))) := by ring
          _ = (y.1.1 / g) * y.1.2 := by rw [hn_eq]
          _ = (y.2.1 / g) * y.2.2 := hmul
      ext <;> simp [hgm, hgr, hn_eq, hs_eq]
    rw [hrec_x, hrec_y, hxy]
  have hQuad_sub : Quad.image phi ⊆ Box1 ∪ Box2 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hmx, hprodx, ha_dvd⟩
    rcases Finset.mem_product.mp hmx with ⟨hmx1, hmx2⟩
    rcases Finset.mem_product.mp hmx1 with ⟨hm, hn⟩
    rcases Finset.mem_product.mp hmx2 with ⟨hr, _⟩
    have hm1 : M < x.1.1 := lt_of_le_of_lt hM1 (Finset.mem_Ioc.mp hm).1
    have hm2 : x.1.1 ≤ 2 * M := le_trans (Finset.mem_Ioc.mp hm).2 hM2
    have hr1 : M < x.2.1 := lt_of_le_of_lt hM1 (Finset.mem_Ioc.mp hr).1
    have hn2 : x.1.2 ≤ 2 * N₀ := le_trans (Finset.mem_Ioc.mp hn).2 hN2
    have hmn_lt : x.1.1 * x.1.2 < H :=
      lt_of_le_of_lt (Nat.mul_le_mul (Finset.mem_Ioc.mp hm).2 (Finset.mem_Ioc.mp hn).2) hMN
    set g := Nat.gcd x.1.1 x.2.1
    set m' := x.1.1 / g
    set r' := x.2.1 / g
    set t := x.1.2 / r'
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgm : g * m' = x.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgr : g * r' = x.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
    have hr'_pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
    have hcop_mr : Nat.Coprime m' r' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul : m' * x.1.2 = r' * x.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (m' * x.1.2) = x.1.1 * x.1.2 := by rw [← mul_assoc, hgm]
        _ = x.2.1 * x.2.2 := hprodx
        _ = g * (r' * x.2.2) := by rw [← mul_assoc, hgr]
    have hrt : r' * t = x.1.2 := Nat.mul_div_cancel' (hcop_mr.symm.dvd_of_dvd_mul_left ⟨x.2.2, hmul⟩)
    have ht_pos : 0 < t := by
      have hn_pos : 0 < x.1.2 := lt_of_le_of_lt (Nat.zero_le N₁) (Finset.mem_Ioc.mp hn).1
      refine Nat.pos_of_ne_zero fun ht0 => ?_
      rw [ht0, mul_zero] at hrt
      exact hn_pos.ne' hrt.symm
    have hprod_eq : g * (m' * r' * t) = x.1.1 * x.1.2 := by
      calc g * (m' * r' * t) = (g * m') * (r' * t) := by ring
        _ = x.1.1 * x.1.2 := by rw [hgm, hrt]
    have hcop_all : Nat.Coprime (x.1.1 * x.1.2) a := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (x.1.1 * x.1.2) a ∣ a := Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd (x.1.1 * x.1.2) a ∣ x.1.1 * x.1.2 := Nat.gcd_dvd_left _ _
      have hd3 : Nat.gcd (x.1.1 * x.1.2) a ∣ H - x.1.1 * x.1.2 := dvd_trans hd1 ha_dvd
      have hdH : Nat.gcd (x.1.1 * x.1.2) a ∣ H := by
        have hsum := Nat.dvd_add hd3 hd2
        rwa [Nat.sub_add_cancel hmn_lt.le] at hsum
      have hd_cop : Nat.gcd (x.1.1 * x.1.2) a ∣ Nat.gcd a H := Nat.dvd_gcd hd1 hdH
      rw [hcopH.gcd_eq_one] at hd_cop
      exact Nat.dvd_one.mp hd_cop
    have hgm_ge : a ≤ g ∨ a ≤ m' := by
      by_contra hboth
      push Not at hboth
      have : g * m' ≤ a * a := Nat.mul_le_mul hboth.1.le hboth.2.le
      omega
    rcases hgm_ge with hg_ge | hm'_ge
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(m', t), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm'_pos, le_trans (Nat.div_le_self _ _) hm2⟩,
         Finset.mem_Icc.mpr ⟨ht_pos, le_trans (Nat.div_le_self _ _) hn2⟩⟩, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨r', Finset.mem_Icc.mpr ⟨hr'_pos,
        (Nat.le_div_iff_mul_le ht_pos).mpr (by rw [hrt]; exact hn2)⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos,
        (Nat.le_div_iff_mul_le hm'_pos).mpr (by rw [hgm]; exact hm2)⟩, hg_ge,
        by rwa [hprod_eq], by rw [hprod_eq]; exact hmn_lt.le, ?_⟩, rfl⟩
      rw [← hprod_eq] at hcop_all
      exact (Nat.coprime_mul_iff_left.mp hcop_all).2
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(g, t), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hg_pos, le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hm2⟩,
         Finset.mem_Icc.mpr ⟨ht_pos, le_trans (Nat.div_le_self _ _) hn2⟩⟩, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨r', Finset.mem_Icc.mpr ⟨hr'_pos,
        (Nat.le_div_iff_mul_le ht_pos).mpr (by rw [hrt]; exact hn2)⟩, ?_⟩
      have hprod_eq2 : m' * (g * r' * t) = x.1.1 * x.1.2 := by
        calc m' * (g * r' * t) = (g * m') * (r' * t) := by ring
          _ = x.1.1 * x.1.2 := by rw [hgm, hrt]
      refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos,
        (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, hgm]; exact hm2)⟩, hm'_ge,
        by rwa [hprod_eq2], by rw [hprod_eq2]; exact hmn_lt.le, ?_⟩, rfl⟩
      rw [← hprod_eq2] at hcop_all
      exact (Nat.coprime_mul_iff_left.mp hcop_all).2
  -- Bound Box1.card and Box2.card identically
  have hbox_bd : ∀ (Box : Finset ((ℕ × ℕ) × (ℕ × ℕ))),
      (∀ (x : ℕ) (t : ℕ) (r' : ℕ), True) →
      (Box1.card : ℝ) ≤ 8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) ∧
      (Box2.card : ℝ) ≤ 8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
    intro _ _
    have hmain : ∀ (mk : ℕ → ℕ → ℕ → ℕ → ((ℕ × ℕ) × (ℕ × ℕ))),
        (((Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀)).biUnion (fun pt =>
          (Finset.Icc 1 (2 * N₀ / pt.2)).biUnion (fun r' =>
            ((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
              a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
              Nat.Coprime (pt.1 * r' * pt.2) a)).image (fun z => mk pt.1 pt.2 r' z)))).card : ℝ) ≤
          8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
      intro mk
      let B_mk := (Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀)).biUnion (fun pt =>
          (Finset.Icc 1 (2 * N₀ / pt.2)).biUnion (fun r' =>
            ((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
              a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
              Nat.Coprime (pt.1 * r' * pt.2) a)).image (fun z => mk pt.1 pt.2 r' z)))
      have hcard_le :
          B_mk.card ≤
            ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
              ∑ r' ∈ Finset.Icc 1 (2 * N₀ / pt.2),
                ((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                  a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                  Nat.Coprime (pt.1 * r' * pt.2) a)).card := by
        dsimp only [B_mk]
        calc
          _ ≤ ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀), _ := Finset.card_biUnion_le
          _ ≤ ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
                ∑ r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), _ :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
      have hcast : (B_mk.card : ℝ) ≤
          ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
            ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), (4 * (M : ℝ) / ((pt.1 : ℝ) * (a : ℝ))) := by
        calc
          (B_mk.card : ℝ) ≤ ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
              ∑ r' ∈ Finset.Icc 1 (2 * N₀ / pt.2),
                (((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                  a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                  Nat.Coprime (pt.1 * r' * pt.2) a)).card : ℝ) := by exact_mod_cast hcard_le
          _ ≤ _ := by
              refine Finset.sum_le_sum fun pt hpt => Finset.sum_le_sum fun r' _ => ?_
              have hp1 : 1 ≤ pt.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpt).1).1
              have hp1_pos : (0 : ℝ) < (pt.1 : ℝ) := by exact_mod_cast hp1
              by_cases hXa : a ≤ 2 * M / pt.1
              · by_cases hcop : Nat.Coprime (pt.1 * r' * pt.2) a
                · have hsub : (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                      a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                      Nat.Coprime (pt.1 * r' * pt.2) a) ⊆
                    (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                      a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H) :=
                    fun z hz => by
                      rcases Finset.mem_filter.mp hz with ⟨hI, _, h2, h3, _⟩
                      exact Finset.mem_filter.mpr ⟨hI, h2, h3⟩
                  have hc := (Finset.card_le_card hsub).trans (card_linear_congr_Icc_le ha hXa hcop)
                  have hdiv1 : ((2 * (2 * M / pt.1) / a : ℕ) : ℝ) ≤ (4 * (M : ℝ)) / ((pt.1 : ℝ) * (a : ℝ)) := by
                    have h1 : (2 * (2 * M / pt.1) / a : ℕ) * a ≤ 2 * (2 * M / pt.1) :=
                      Nat.div_mul_le_self _ _
                    have h2 : (2 * M / pt.1) * pt.1 ≤ 2 * M := Nat.div_mul_le_self _ _
                    have h1r : ((2 * (2 * M / pt.1) / a : ℕ) : ℝ) * (a : ℝ) ≤ 2 * ((2 * M / pt.1 : ℕ) : ℝ) := by
                      exact_mod_cast h1
                    have h2r : ((2 * M / pt.1 : ℕ) : ℝ) * (pt.1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2
                    rw [le_div_iff₀ (mul_pos hp1_pos ha_pos)]
                    nlinarith
                  exact le_trans (by exact_mod_cast hc) hdiv1
                · have hemp : (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                      a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                      Nat.Coprime (pt.1 * r' * pt.2) a) = ∅ := by
                    ext z; simp [hcop]
                  rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
              · have hemp : (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                    a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                    Nat.Coprime (pt.1 * r' * pt.2) a) = ∅ := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
                  omega
                rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      have hsum_eval :
          ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
            ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), (4 * (M : ℝ) / ((pt.1 : ℝ) * (a : ℝ))) ≤
            8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
        have hstep1 :
            ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
              ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), (4 * (M : ℝ) / ((pt.1 : ℝ) * (a : ℝ))) ≤
              (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) := by
          rw [Finset.sum_product]
          have hinner : ∀ p ∈ Finset.Icc 1 (2 * M),
              ∑ t ∈ Finset.Icc 1 (2 * N₀),
                ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / t), (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ))) ≤
                (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) *
                  ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) := by
            intro p hp
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
            have hdiv : ((2 * N₀ / t : ℕ) : ℝ) ≤ (2 * (N₀ : ℝ)) / (t : ℝ) := by
              rw [le_div_iff₀ ht_pos]
              exact_mod_cast Nat.div_mul_le_self (2 * N₀) t
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            calc
              ((2 * N₀ / t : ℕ) : ℝ) * (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ)))
                  ≤ ((2 * (N₀ : ℝ)) / (t : ℝ)) * (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ))) :=
                    mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (t : ℝ)) := by
                    ring
          calc
            ∑ p ∈ Finset.Icc 1 (2 * M), ∑ t ∈ Finset.Icc 1 (2 * N₀),
                ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / t), (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ)))
                ≤ ∑ p ∈ Finset.Icc 1 (2 * M),
                    (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) *
                      ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) := Finset.sum_le_sum hinner
            _ = (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                  (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                  (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hM_le_H : 2 * M ≤ 2 * H := by
          have h1 : M * 1 ≤ M₂ * N₂ := Nat.mul_le_mul (le_trans hM1 hM12) (le_trans hN₀ (le_trans hN01 hN12))
          omega
        have hN_le_H : 2 * N₀ ≤ 2 * H := by
          have h1 : 1 * N₀ ≤ M₂ * N₂ := Nat.mul_le_mul (le_trans hM (le_trans hM1 hM12)) (le_trans hN01 hN12)
          omega
        have hharm1 : ∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ) ≤ Real.log (2 * (H : ℝ)) + 1 := by
          refine (harmonic_le_log_add_one (2 * M)).trans ?_
          have hmax : max ((2 * M : ℕ) : ℝ) 1 ≤ 2 * (H : ℝ) := by
            rw [max_le_iff]
            exact ⟨by exact_mod_cast hM_le_H, by exact_mod_cast (by omega : 1 ≤ 2 * H)⟩
          linarith [Real.log_le_log (by positivity) hmax]
        have hharm2 : ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) ≤ Real.log (2 * (H : ℝ)) + 1 := by
          refine (harmonic_le_log_add_one (2 * N₀)).trans ?_
          have hmax : max ((2 * N₀ : ℕ) : ℝ) 1 ≤ 2 * (H : ℝ) := by
            rw [max_le_iff]
            exact ⟨by exact_mod_cast hN_le_H, by exact_mod_cast (by omega : 1 ≤ 2 * H)⟩
          linarith [Real.log_le_log (by positivity) hmax]
        have hnn1 : 0 ≤ ∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hnn2 : 0 ≤ ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hlog_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
          have : (1 : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * H)
          linarith [Real.log_nonneg this]
        calc
          _ ≤ (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) := hstep1
          _ ≤ (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) *
                (Real.log (2 * (H : ℝ)) + 1) := by
                have hprod : (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                    (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) ≤
                    (Real.log (2 * (H : ℝ)) + 1) * (Real.log (2 * (H : ℝ)) + 1) :=
                  mul_le_mul hharm1 hharm2 hnn2 hlog_nn
                have h8 : 0 ≤ 8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ) := by positivity
                calc
                  (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                      (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                      (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ))
                      = (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                          ((∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                           (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ))) := by ring
                  _ ≤ (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                        ((Real.log (2 * (H : ℝ)) + 1) * (Real.log (2 * (H : ℝ)) + 1)) :=
                      mul_le_mul_of_nonneg_left hprod h8
                  _ = _ := by ring
          _ = 8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by ring
      exact hcast.trans hsum_eval
    exact ⟨hmain (fun m' t r' g => ((g, m'), (r', t))),
           hmain (fun g t r' m' => ((g, m'), (r', t)))⟩
  have hQ_le : (Quad.card : ℝ) ≤ (Box1.card : ℝ) + (Box2.card : ℝ) := by
    have h1 : Quad.card ≤ Box1.card + Box2.card := by
      calc Quad.card = (Quad.image phi).card := (Finset.card_image_of_injOn hQuad_inj).symm
        _ ≤ (Box1 ∪ Box2).card := Finset.card_le_card hQuad_sub
        _ ≤ Box1.card + Box2.card := Finset.card_union_le _ _
    exact_mod_cast h1
  have hbb := hbox_bd Box1 (fun _ _ _ => trivial)
  have hsum16 :
      8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) +
        8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) =
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by ring
  linarith [hbb.1, hbb.2, hexpand, hQ_le, hsum16]

open Classical in
private lemma major_congr_count_le {H M N₀ M₁ M₂ N₁ N₂ a b p : ℕ}
    (_hH : 4 ≤ H) (hM2 : M₂ ≤ 2 * M) (hN2 : N₂ ≤ 2 * N₀) (hMN : M₂ * N₂ < H)
    (haH : Nat.Coprime a H) (hbH : Nat.Coprime b H) (hp : 1 ≤ p) :
    let I_M := Finset.Ioc M₁ M₂
    let I_N := Finset.Ioc N₁ N₂
    ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
      (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
      p ∣ x.2.1 * x.2.2)).card : ℝ) ≤
      4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
  intro I_M I_N
  set X : ℕ := M₂ * N₂
  have hXH : X ≤ H := hMN.le
  have hX_le : (X : ℝ) ≤ 4 * ((M : ℝ) * (N₀ : ℝ)) := by
    have : M₂ * N₂ ≤ 4 * (M * N₀) := by
      calc M₂ * N₂ ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hM2 hN2
        _ = 4 * (M * N₀) := by ring
    exact_mod_cast this
  -- Group pairs (m, n, r, s) by (k₀, l₀) = (m*n, r*s) ∈ (Icc 1 X)^2
  -- Notice: for fixed k₀ ∈ Icc 1 X, l₀ ∈ Icc 1 X is UNIQUELY determined by H ∣ (b*k₀ - a*l₀) because l₀ < H and gcd(a,H)=1!
  -- And for fixed l₀ ∈ Icc 1 X, k₀ ∈ Icc 1 X is UNIQUELY determined because k₀ < H and gcd(b,H)=1!
  have huniq_l : ∀ k₀ l₁ l₂ : ℕ, l₁ < H → l₂ < H →
      (H : ℤ) ∣ (b : ℤ) * k₀ - (a : ℤ) * l₁ →
      (H : ℤ) ∣ (b : ℤ) * k₀ - (a : ℤ) * l₂ → l₁ = l₂ := by
    intro k₀ l₁ l₂ hl1 hl2 h1 h2
    have hdiff : (H : ℤ) ∣ (a : ℤ) * ((l₂ : ℤ) - (l₁ : ℤ)) := by
      have hsub := dvd_sub h1 h2
      convert hsub using 1; ring
    have hcop_z : IsCoprime (H : ℤ) (a : ℤ) := haH.symm.isCoprime
    have hdvd : (H : ℤ) ∣ (l₂ : ℤ) - (l₁ : ℤ) := hcop_z.dvd_of_dvd_mul_left hdiff
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · exfalso; have : q ≤ -1 := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
      · rfl
      · exfalso; have : 1 ≤ q := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
    subst hq0; omega
  have huniq_k : ∀ l₀ k₁ k₂ : ℕ, k₁ < H → k₂ < H →
      (H : ℤ) ∣ (b : ℤ) * k₁ - (a : ℤ) * l₀ →
      (H : ℤ) ∣ (b : ℤ) * k₂ - (a : ℤ) * l₀ → k₁ = k₂ := by
    intro l₀ k₁ k₂ hk1 hk2 h1 h2
    have hdiff : (H : ℤ) ∣ (b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have hsub := dvd_sub h1 h2
      convert hsub using 1; ring
    have hcop_z : IsCoprime (H : ℤ) (b : ℤ) := hbH.symm.isCoprime
    have hdvd : (H : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := hcop_z.dvd_of_dvd_mul_left hdiff
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · exfalso; have : q ≤ -1 := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
      · rfl
      · exfalso; have : 1 ≤ q := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
    subst hq0; omega
  -- Count pairs (m, n) ∈ I_M × I_N with m * n = u is ≤ u.divisors.card
  have hfib_card : ∀ u : ℕ, 1 ≤ u →
      ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = u)).card ≤ u.divisors.card := by
    intro u hu
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro mn hmn
      rcases Finset.mem_filter.mp hmn with ⟨_, heq⟩
      exact Nat.mem_divisors.mpr ⟨⟨mn.2, heq.symm⟩, by omega⟩
    · intro x hx y hy hfst
      have hx_eq := (Finset.mem_filter.mp hx).2
      have hy_eq := (Finset.mem_filter.mp hy).2
      have hx1_pos : 0 < x.1 := by
        by_contra h0; have : x.1 = 0 := by omega
        rw [this, zero_mul] at hx_eq; omega
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx_eq.trans (by rw [hfst]; exact hy_eq.symm))
      exact Prod.ext hfst h2
  let Pairs := ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
    (fun kl => (H : ℤ) ∣ (b : ℤ) * kl.1 - (a : ℤ) * kl.2 ∧ p ∣ kl.2)
  have hcard_le_pairs :
      ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
        (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
        p ∣ x.2.1 * x.2.2)).card : ℝ) ≤
        ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) := by
    have hnat :
        (((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).card ≤
          ∑ kl ∈ Pairs, kl.1.divisors.card * kl.2.divisors.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2))
        (t := Pairs)
        (f := fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2))
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hmem, hdvd, hp_dvd⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          rcases Finset.mem_product.mp h1 with ⟨hm, hn⟩
          rcases Finset.mem_product.mp h2 with ⟨hr, hs⟩
          have hm1 : 1 ≤ x.1.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hn1 : 1 ≤ x.1.2 := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hr1 : 1 ≤ x.2.1 := by have := (Finset.mem_Ioc.mp hr).1; omega
          have hs1 : 1 ≤ x.2.2 := by have := (Finset.mem_Ioc.mp hs).1; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1,
            Nat.mul_le_mul (Finset.mem_Ioc.mp hm).2 (Finset.mem_Ioc.mp hn).2⟩,
            Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hs1,
            Nat.mul_le_mul (Finset.mem_Ioc.mp hr).2 (Finset.mem_Ioc.mp hs).2⟩⟩, ?_, hp_dvd⟩
          convert hdvd using 1; push_cast; ring)
      rw [hfib]
      refine Finset.sum_le_sum fun kl hkl => ?_
      have hk1 : 1 ≤ kl.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1).1
      have hl1 : 1 ≤ kl.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2).1
      have hsub : (((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).filter (fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2) = kl) ⊆
        ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)) ×ˢ
          ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2)) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx1, heq⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hx1).1 with ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, congrArg Prod.fst heq⟩,
          Finset.mem_filter.mpr ⟨h2, congrArg Prod.snd heq⟩⟩
      calc _ ≤ (((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)) ×ˢ
              ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2))).card := Finset.card_le_card hsub
        _ = ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)).card *
              ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2)).card := Finset.card_product _ _
        _ ≤ kl.1.divisors.card * kl.2.divisors.card :=
              Nat.mul_le_mul (hfib_card kl.1 hk1) (hfib_card kl.2 hl1)
    exact_mod_cast hnat
  -- Apply Cauchy–Schwarz on Pairs!
  have hcs :
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2 ≤
        (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2) *
          (∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Pairs (fun kl => (kl.1.divisors.card : ℝ)) (fun kl => (kl.2.divisors.card : ℝ))
  -- Projection kl ↦ kl.1 is injective on Pairs!
  have hinj1 : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (Pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy hfst
    have hxm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hym := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    have hl1 : x.2 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hxm.2).2 hMN
    have hl2 : y.2 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hym.2).2 hMN
    have hd1 := (Finset.mem_filter.mp hx).2.1
    have hd2 := (Finset.mem_filter.mp hy).2.1
    rw [← hfst] at hd2
    exact Prod.ext hfst (huniq_l x.1 x.2 y.2 hl1 hl2 hd1 hd2)
  have hinj2 : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (Pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy hsnd
    have hxm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hym := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    have hk1 : x.1 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hxm.1).2 hMN
    have hk2 : y.1 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hym.1).2 hMN
    have hd1 := (Finset.mem_filter.mp hx).2.1
    have hd2 := (Finset.mem_filter.mp hy).2.1
    rw [← hsnd] at hd2
    exact Prod.ext (huniq_k x.2 x.1 y.1 hk1 hk2 hd1 hd2) hsnd
  have hsum1 : ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2 ≤
      (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
    have hsub1 : Pairs.image Prod.fst ⊆ Finset.Icc 1 X := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨kl, hkl, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1
    calc
      ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2
          = ∑ k ∈ Pairs.image Prod.fst, (k.divisors.card : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun k : ℕ => (k.divisors.card : ℝ) ^ 2) hinj1).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity
      _ ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := sum_tau_sq_le X
      _ ≤ (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
            have hlogX : Real.log (max (X : ℝ) 1) ≤ Real.log (max (H : ℝ) 1) :=
              Real.log_le_log (by positivity) (max_le_max_right 1 (by exact_mod_cast hXH))
            have hnnX : 0 ≤ Real.log (max (X : ℝ) 1) + 1 := by
              linarith [Real.log_nonneg (le_max_right (X : ℝ) 1)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hnnX (by linarith) 4) (Nat.cast_nonneg X)
  have hsum2 : ∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2 ≤
      ((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
    have hsub2 : Pairs.image (fun kl => kl.2 / p) ⊆ Finset.Icc 1 (X / p) := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨kl, hkl, rfl⟩
      have hlI := (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2
      have hpd := (Finset.mem_filter.mp hkl).2.2
      have hl1 : 1 ≤ kl.2 := (Finset.mem_Icc.mp hlI).1
      have hlX : kl.2 ≤ X := (Finset.mem_Icc.mp hlI).2
      have hu1 : 1 ≤ kl.2 / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp
      exact Finset.mem_Icc.mpr ⟨hu1, Nat.div_le_div_right hlX⟩
    have hinj2' : Set.InjOn (fun kl : ℕ × ℕ => kl.2 / p) (Pairs : Set (ℕ × ℕ)) := by
      intro x hx y hy hdiv
      dsimp only at hdiv
      have hx_dvd := (Finset.mem_filter.mp hx).2.2
      have hy_dvd := (Finset.mem_filter.mp hy).2.2
      have hsnd : x.2 = y.2 := by
        calc x.2 = p * (x.2 / p) := (Nat.mul_div_cancel' hx_dvd).symm
          _ = p * (y.2 / p) := by rw [hdiv]
          _ = y.2 := Nat.mul_div_cancel' hy_dvd
      exact hinj2 hx hy hsnd
    have hXp_le : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
      exact_mod_cast Nat.div_mul_le_self X p
    have hlogXp : Real.log (max ((X / p : ℕ) : ℝ) 1) ≤ Real.log (max (H : ℝ) 1) :=
      Real.log_le_log (by positivity)
        (max_le_max_right 1 (by exact_mod_cast (Nat.div_le_self X p).trans hXH))
    have hnnXp : 0 ≤ Real.log (max ((X / p : ℕ) : ℝ) 1) + 1 := by
      linarith [Real.log_nonneg (le_max_right ((X / p : ℕ) : ℝ) 1)]
    have hnnH : 0 ≤ Real.log (max (H : ℝ) 1) + 1 := by
      linarith [Real.log_nonneg (le_max_right (H : ℝ) 1)]
    calc
      ∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2
          ≤ ∑ kl ∈ Pairs, ((p.divisors.card : ℝ) ^ 2) * (((kl.2 / p).divisors.card : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun kl hkl => ?_
            have hpd := (Finset.mem_filter.mp hkl).2.2
            have hmul : kl.2.divisors.card ≤ p.divisors.card * (kl.2 / p).divisors.card := by
              conv_lhs => rw [← Nat.mul_div_cancel' hpd]
              exact card_divisors_mul_le p (kl.2 / p)
            have hmulr : (kl.2.divisors.card : ℝ) ≤ (p.divisors.card : ℝ) * ((kl.2 / p).divisors.card : ℝ) := by
              exact_mod_cast hmul
            calc (kl.2.divisors.card : ℝ) ^ 2
                ≤ ((p.divisors.card : ℝ) * ((kl.2 / p).divisors.card : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hmulr 2
              _ = (p.divisors.card : ℝ) ^ 2 * ((kl.2 / p).divisors.card : ℝ) ^ 2 := mul_pow _ _ 2
      _ = (p.divisors.card : ℝ) ^ 2 * ∑ kl ∈ Pairs, ((kl.2 / p).divisors.card : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (p.divisors.card : ℝ) ^ 2 * ∑ u ∈ Pairs.image (fun kl => kl.2 / p), (u.divisors.card : ℝ) ^ 2 := by
            rw [Finset.sum_image (f := fun u : ℕ => (u.divisors.card : ℝ) ^ 2) hinj2']
      _ ≤ (p.divisors.card : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 (X / p), (u.divisors.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ (p.divisors.card : ℝ) ^ 2 * (((X / p : ℕ) : ℝ) * (Real.log (max ((X / p : ℕ) : ℝ) 1) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left (sum_tau_sq_le (X / p)) (sq_nonneg _)
      _ ≤ (p.divisors.card : ℝ) ^ 2 * (((X : ℝ) / (p : ℝ)) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hXp_le (pow_le_pow_left₀ hnnXp (by linarith) 4)
                (pow_nonneg hnnXp 4) (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg p)))
              (sq_nonneg _)
      _ = ((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by ring
  have hlogH_nn : 0 ≤ Real.log (max (H : ℝ) 1) + 1 := by
    linarith [Real.log_nonneg (le_max_right (H : ℝ) 1)]
  set B_rhs : ℝ := (X : ℝ) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
    (Real.log (max (H : ℝ) 1) + 1) ^ 4
  have hB_nn : 0 ≤ B_rhs :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
      (pow_nonneg hlogH_nn 4)
  have hsq_bd :
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2 ≤ B_rhs ^ 2 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
    calc
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2
          ≤ (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2) *
              (∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2) := hcs
      _ ≤ ((X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) *
            (((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) :=
            mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg hlogH_nn 4))
      _ = B_rhs ^ 2 := by
            simp only [B_rhs, mul_pow, div_pow, hsqrt_sq]; ring
  have hsqrt_out :
      ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) ≤ B_rhs := by
    have hsum_nn : 0 ≤ ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hsq_bd, hB_nn, hsum_nn]
  have hfac_nn : 0 ≤ (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hlogH_nn 4)
  calc
    _ ≤ ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) := hcard_le_pairs
    _ ≤ B_rhs := hsqrt_out
    _ = (X : ℝ) * ((p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) := by
          simp only [B_rhs]; ring
    _ ≤ (4 * ((M : ℝ) * (N₀ : ℝ))) *
          ((p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_right hX_le hfac_nn
    _ = 4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
          (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by ring

/-! ## 4. H-adic Block-Diagonal Spectral Hölder & Deterministic Fiber Bound (Lemma 6.2 / 9.5) -/

section SpectralHolder

variable {ι : Type*} [DecidableEq ι]

private def matPow (S : Finset ι) (K : ι → ι → ℂ) : ℕ → ι → ι → ℂ
  | 0 => fun u u' => if u = u' then 1 else 0
  | n + 1 => fun u u' => ∑ w ∈ S, K u w * matPow S K n w u'

private lemma matPow_eq_natRec (S : Finset ι) (K : ι → ι → ℂ) (m : ℕ) :
    matPow S K m =
      Nat.rec (fun u u' => if u = u' then (1 : ℂ) else 0)
        (fun _ prev u u' => ∑ w ∈ S, K u w * prev w u') m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    ext u u'
    simp only [matPow, ih]

private lemma matPow_add (S : Finset ι) (K : ι → ι → ℂ) (m n : ℕ) {u : ι} (hu : u ∈ S) (u' : ι) :
    matPow S K (m + n) u u' = ∑ w ∈ S, matPow S K m u w * matPow S K n w u' := by
  induction m generalizing u with
  | zero =>
    simp only [zero_add, matPow, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq S u (fun w => matPow S K n w u')]
    simp only [hu, ↓reduceIte]
  | succ r ih =>
    rw [Nat.succ_add]
    simp only [matPow]
    calc
      ∑ w ∈ S, K u w * matPow S K (r + n) w u'
          = ∑ w ∈ S, K u w * ∑ z ∈ S, matPow S K r w z * matPow S K n z u' :=
            Finset.sum_congr rfl fun w hw => by rw [ih hw]
      _ = ∑ w ∈ S, ∑ z ∈ S, K u w * matPow S K r w z * matPow S K n z u' :=
            Finset.sum_congr rfl fun w _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z ∈ S, ∑ w ∈ S, K u w * matPow S K r w z * matPow S K n z u' := Finset.sum_comm
      _ = ∑ z ∈ S, (∑ w ∈ S, K u w * matPow S K r w z) * matPow S K n z u' :=
            Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm

private lemma matPow_succ_right (S : Finset ι) (K : ι → ι → ℂ) (m : ℕ)
    {u u' : ι} (hu : u ∈ S) (hu' : u' ∈ S) :
    matPow S K (m + 1) u u' = ∑ w ∈ S, matPow S K m u w * K w u' := by
  rw [matPow_add S K m 1 hu u']
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  simp only [matPow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' S u' (fun z => K w z)]
  simp only [hu', ↓reduceIte]

private lemma matPow_herm (S : Finset ι) (K : ι → ι → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (m : ℕ)
    {u u' : ι} (hu : u ∈ S) (hu' : u' ∈ S) :
    matPow S K m u' u = star (matPow S K m u u') := by
  induction m generalizing u u' with
  | zero =>
    simp only [matPow]
    by_cases h : u' = u
    · subst h; simp
    · have h' : u ≠ u' := Ne.symm h
      simp [h, h']
  | succ r ih =>
    rw [matPow_succ_right S K r hu' hu]
    simp only [matPow, star_sum, star_mul']
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ih hw hu', hK u hu w hw, mul_comm]

private lemma hermitian_normSq_applyK_eq (S : Finset ι) (K : ι → ι → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (κ : ℝ) (r : ℕ) (f : ι → ℂ) :
    ((κ * ∑ w ∈ S, ‖∑ u' ∈ S, matPow S K r w u' * f u'‖ ^ 2 : ℝ) : ℂ) =
      (κ : ℂ) * ∑ u ∈ S, ∑ u' ∈ S, star (f u) * matPow S K (2 * r) u u' * f u' := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  calc
    ∑ w ∈ S, ((‖∑ u' ∈ S, matPow S K r w u' * f u'‖ ^ 2 : ℝ) : ℂ)
        = ∑ w ∈ S, star (∑ u ∈ S, matPow S K r w u * f u) *
            (∑ u' ∈ S, matPow S K r w u' * f u') :=
          Finset.sum_congr rfl fun w _ => hnorm _
    _ = ∑ w ∈ S, ∑ u ∈ S, ∑ u' ∈ S,
          star (f u) * (star (matPow S K r w u) * matPow S K r w u') * f u' := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [star_mul']
          ring
    _ = ∑ u ∈ S, ∑ w ∈ S, ∑ u' ∈ S,
          star (f u) * (matPow S K r u w * matPow S K r w u') * f u' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw =>
            Finset.sum_congr rfl fun u' _ => ?_
          rw [matPow_herm S K hK r hw hu]
    _ = ∑ u ∈ S, ∑ u' ∈ S, ∑ w ∈ S,
          star (f u) * (matPow S K r u w * matPow S K r w u') * f u' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u ∈ S, ∑ u' ∈ S, star (f u) * matPow S K (2 * r) u u' * f u' := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun u' _ => ?_
          rw [show 2 * r = r + r by omega, matPow_add S K r r hu u', Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq ι] in
private lemma hermitian_cauchy_schwarz (S : Finset ι) (κ : ℝ) (hκ : 0 ≤ κ) (g h : ι → ℂ) :
    ‖(κ : ℂ) * ∑ u ∈ S, star (g u) * h u‖ ^ 2 ≤
      (κ * ∑ u ∈ S, ‖g u‖ ^ 2) * (κ * ∑ u ∈ S, ‖h u‖ ^ 2) := by
  have htri : ‖(κ : ℂ) * ∑ u ∈ S, star (g u) * h u‖ ≤ κ * ∑ u ∈ S, ‖g u‖ * ‖h u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    calc
      ‖∑ u ∈ S, star (g u) * h u‖ ≤ ∑ u ∈ S, ‖star (g u) * h u‖ := norm_sum_le _ _
      _ = ∑ u ∈ S, ‖g u‖ * ‖h u‖ := Finset.sum_congr rfl fun u _ => by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun u => ‖g u‖) (fun u => ‖h u‖)
  calc
    ‖(κ : ℂ) * ∑ u ∈ S, star (g u) * h u‖ ^ 2
        ≤ (κ * ∑ u ∈ S, ‖g u‖ * ‖h u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = κ ^ 2 * (∑ u ∈ S, ‖g u‖ * ‖h u‖) ^ 2 := mul_pow _ _ 2
    _ ≤ κ ^ 2 * ((∑ u ∈ S, ‖g u‖ ^ 2) * (∑ u ∈ S, ‖h u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg κ)
    _ = (κ * ∑ u ∈ S, ‖g u‖ ^ 2) * (κ * ∑ u ∈ S, ‖h u‖ ^ 2) := by ring

/-- Power-of-two spectral Hölder inequality for finite Hermitian matrices (10-line induction,
no eigenvalues or spectral measures needed). -/
private lemma hermitian_spectral_holder_pow2 (S : Finset ι) (K : ι → ι → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (κ : ℝ) (hκ : 0 ≤ κ)
    (f : ι → ℂ) (m : ℕ) :
    let R := 2 ^ m
    let pair1 : ℂ := (κ : ℂ) * ∑ u ∈ S, ∑ u' ∈ S, star (f u) * K u u' * f u'
    let normSqF : ℝ := κ * ∑ u ∈ S, ‖f u‖ ^ 2
    let normSqKR : ℝ := κ * ∑ w ∈ S, ‖∑ u' ∈ S, matPow S K R w u' * f u'‖ ^ 2
    ‖pair1‖ ^ (2 * R) ≤ normSqF ^ (2 * R - 1) * normSqKR := by
  induction m with
  | zero =>
    intro R pair1 normSqF normSqKR
    have hR : R = 1 := rfl
    have hpair : pair1 = (κ : ℂ) * ∑ u ∈ S, star (f u) * (∑ u' ∈ S, matPow S K 1 u u' * f u') := by
      dsimp only [pair1]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' hu' => ?_
      have h1 : matPow S K 1 u u' = K u u' := by
        rw [matPow_succ_right S K 0 hu hu']
        simp only [matPow, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq S u (fun w => K w u')]
        simp only [hu, ↓reduceIte]
      rw [h1]; ring
    simp only [hR, mul_one, show 2 - 1 = 1 by omega, pow_one]
    dsimp only [normSqF, normSqKR]
    rw [hpair]
    exact hermitian_cauchy_schwarz S κ hκ f (fun u => ∑ u' ∈ S, matPow S K 1 u u' * f u')
  | succ n ih =>
    intro R pair1 normSqF normSqKR
    set R0 : ℕ := 2 ^ n
    have hR : R = 2 * R0 := by simp only [R, R0, pow_succ, mul_comm]
    have hR0_pos : 1 ≤ R0 := Nat.one_le_pow n 2 (by norm_num)
    set normSqKR0 : ℝ := κ * ∑ w ∈ S, ‖∑ u' ∈ S, matPow S K R0 w u' * f u'‖ ^ 2
    have hnormSq0_nn : 0 ≤ normSqKR0 :=
      mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnormSqF_nn : 0 ≤ normSqF :=
      mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hstep_cs : normSqKR0 ^ 2 ≤ normSqF * normSqKR := by
      have heq := hermitian_normSq_applyK_eq S K hK κ R0 f
      have hnorm_eq : normSqKR0 =
          ‖(κ : ℂ) * ∑ u ∈ S, star (f u) * (∑ u' ∈ S, matPow S K (2 * R0) u u' * f u')‖ := by
        have h1 : normSqKR0 = ‖(normSqKR0 : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnormSq0_nn]
        rw [h1, heq]
        congr 2
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => by ring
      rw [hnorm_eq, show 2 * R0 = R from hR.symm]
      exact hermitian_cauchy_schwarz S κ hκ f (fun u => ∑ u' ∈ S, matPow S K R u u' * f u')
    have hih_sq : (‖pair1‖ ^ (2 * R0)) ^ 2 ≤ (normSqF ^ (2 * R0 - 1) * normSqKR0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    have hexp1 : 2 * R = (2 * R0) * 2 := by omega
    have hexp2 : (2 * R0 - 1) * 2 + 1 = 2 * R - 1 := by omega
    calc
      ‖pair1‖ ^ (2 * R) = (‖pair1‖ ^ (2 * R0)) ^ 2 := by rw [hexp1, pow_mul]
      _ ≤ (normSqF ^ (2 * R0 - 1) * normSqKR0) ^ 2 := hih_sq
      _ = normSqF ^ ((2 * R0 - 1) * 2) * normSqKR0 ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ normSqF ^ ((2 * R0 - 1) * 2) * (normSqF * normSqKR) :=
            mul_le_mul_of_nonneg_left hstep_cs (pow_nonneg hnormSqF_nn _)
      _ = normSqF ^ ((2 * R0 - 1) * 2 + 1) * normSqKR := by rw [pow_succ]; ring
      _ = normSqF ^ (2 * R - 1) * normSqKR := by rw [hexp2]

private lemma holder_sum_rpow {α : Type*} (A : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ A, 0 ≤ a x) (hb : ∀ x ∈ A, 0 ≤ b x) {R : ℕ} (hR : 1 ≤ R) :
    ∑ x ∈ A, (a x) ^ (1 - 1 / (2 * (R : ℝ))) * (b x) ^ (1 / (2 * (R : ℝ))) ≤
      (∑ x ∈ A, a x) ^ (1 - 1 / (2 * (R : ℝ))) * (∑ x ∈ A, b x) ^ (1 / (2 * (R : ℝ))) := by
  have h2R_gt1 : (1 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by linarith
  have h2Rm1_pos : (0 : ℝ) < 2 * (R : ℝ) - 1 := by linarith
  set q : ℝ := 2 * (R : ℝ)
  set p : ℝ := q / (q - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · simp only [p]; rw [one_lt_div h2Rm1_pos]; linarith
    · simp only [p]; field_simp [h2R_pos.ne', h2Rm1_pos.ne']; ring
  have h1p : 1 / p = 1 - 1 / q := by
    simp only [p]; field_simp [h2R_pos.ne', h2Rm1_pos.ne']
  have hinner := Real.inner_le_Lp_mul_Lq_of_nonneg (s := A)
    (f := fun x => (a x) ^ (1 / p)) (g := fun x => (b x) ^ (1 / q)) hpq
    (fun x hx => Real.rpow_nonneg (ha x hx) _) (fun x hx => Real.rpow_nonneg (hb x hx) _)
  have hf_eq : ∀ x ∈ A, ((a x) ^ (1 / p)) ^ p = a x := fun x hx => by
    rw [← Real.rpow_mul (ha x hx), one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
  have hg_eq : ∀ x ∈ A, ((b x) ^ (1 / q)) ^ q = b x := fun x hx => by
    rw [← Real.rpow_mul (hb x hx), one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hf_eq, Finset.sum_congr rfl hg_eq, h1p] at hinner
  exact hinner

/-- Deterministic R-independent H-adic fiber box cardinality bound (Goldbach Lemma 6.2):
`max_α |Λ_α^* ∩ B_D| ≤ 1040 * D * Y`. -/
private lemma fiber_box_card_le {H D Y M N₀ α : ℕ}
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hMN : M * N₀ < H) :
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    (B_D.filter inFiber).card ≤ 1040 * D * Y := by
  intro B_D inFiber
  by_cases hne : (B_D.filter inFiber).Nonempty
  · rcases hne with ⟨v₀, hv₀⟩
    rcases Finset.mem_filter.mp hv₀ with ⟨hv₀B, hv₀_dvd, hv₀_gcd⟩
    rcases Finset.mem_product.mp hv₀B with ⟨hx₀I, hy₀I⟩
    set x₀ : ℤ := (v₀.1 : ℤ)
    set y₀ : ℤ := (v₀.2 : ℤ)
    set z₀ : ℤ := (y₀ - (α : ℤ) * x₀) / (H : ℤ)
    have hH0 : (H : ℤ) ≠ 0 := by omega
    have hHpos : (0 : ℤ) < (H : ℤ) := by omega
    have hy₀_eq : y₀ = (α : ℤ) * x₀ + (H : ℤ) * z₀ := by
      rcases hv₀_dvd with ⟨w, hw⟩
      have hz₀ : z₀ = w := by dsimp only [z₀]; rw [hw, Int.mul_ediv_cancel_left _ hH0]
      rw [hz₀]; linarith
    -- Build reduced basis (x', y') with det = -H using Int.gcd_eq_gcd_ab
    set x' : ℤ := Int.gcdB x₀ z₀
    set z' : ℤ := -Int.gcdA x₀ z₀
    set y' : ℤ := (α : ℤ) * x' + (H : ℤ) * z'
    have hbez : z₀ * x' - x₀ * z' = 1 := by
      have hg := Int.gcd_eq_gcd_ab x₀ z₀
      rw [hv₀_gcd] at hg
      push_cast at hg
      dsimp only [x', z']
      linarith
    have hdet : x₀ * y' - y₀ * x' = -(H : ℤ) := by
      linear_combination x₀ * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hy₀_eq - (H : ℤ) * hbez
    -- Define coordinate map v ↦ (w₁, w₂)
    let w2 : ℕ × ℕ → ℤ := fun v => -((x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) / (H : ℤ))
    let w1 : ℕ × ℕ → ℤ := fun v => -((y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) / (H : ℤ))
    have hcoords : ∀ v ∈ B_D.filter inFiber,
        (v.1 : ℤ) = x₀ * w1 v + x' * w2 v ∧
        (v.2 : ℤ) = y₀ * w1 v + y' * w2 v ∧
        |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvB, hv_dvd, _⟩
      rcases Finset.mem_product.mp hvB with ⟨hxI, hyI⟩
      rcases hv_dvd with ⟨zv, hzv⟩
      have hyv : (v.2 : ℤ) = (α : ℤ) * (v.1 : ℤ) + (H : ℤ) * zv := by linarith
      have hdvd2 : (H : ℤ) ∣ x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ) := by
        refine ⟨x₀ * zv - z₀ * (v.1 : ℤ), ?_⟩
        linear_combination x₀ * hyv - (v.1 : ℤ) * hy₀_eq
      have hdvd1 : (H : ℤ) ∣ y' * (v.1 : ℤ) - x' * (v.2 : ℤ) := by
        refine ⟨z' * (v.1 : ℤ) - x' * zv, ?_⟩
        linear_combination (v.1 : ℤ) * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hyv
      have hw2_mul : (H : ℤ) * w2 v = -(x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) := by
        dsimp only [w2]; rw [mul_neg, Int.mul_ediv_cancel' hdvd2]
      have hw1_mul : (H : ℤ) * w1 v = -(y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) := by
        dsimp only [w1]; rw [mul_neg, Int.mul_ediv_cancel' hdvd1]
      have hx_eq : (v.1 : ℤ) = x₀ * w1 v + x' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -x₀ * hw1_mul - x' * hw2_mul + (v.1 : ℤ) * hdet
      have hy_eq : (v.2 : ℤ) = y₀ * w1 v + y' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -y₀ * hw1_mul - y' * hw2_mul + (v.2 : ℤ) * hdet
      have hw2_bd : |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
        have hx₀_nn : (0 : ℤ) ≤ x₀ := Nat.cast_nonneg _
        have hy₀_nn : (0 : ℤ) ≤ y₀ := Nat.cast_nonneg _
        have hx_nn : (0 : ℤ) ≤ (v.1 : ℤ) := Nat.cast_nonneg _
        have hy_nn : (0 : ℤ) ≤ (v.2 : ℤ) := Nat.cast_nonneg _
        have hx₀_le : x₀ ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).2
        have hy₀_le : y₀ ≤ 2 * (N₀ : ℤ) := by
          dsimp only [y₀]; exact_mod_cast (Finset.mem_Icc.mp hy₀I).2
        have hx_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hxI).2
        have hy_le : (v.2 : ℤ) ≤ 2 * (N₀ : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hyI).2
        have hMN_z : (M : ℤ) * (N₀ : ℤ) ≤ (H : ℤ) := by exact_mod_cast hMN.le
        have hprod1 : x₀ * (v.2 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : x₀ * (v.2 : ℤ) ≤ (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) :=
            mul_le_mul hx₀_le hy_le hy_nn (by positivity)
          have h2 : (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have hprod2 : y₀ * (v.1 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : y₀ * (v.1 : ℤ) ≤ (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) :=
            mul_le_mul hy₀_le hx_le hx_nn (by positivity)
          have h2 : (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have habs_mul : (H : ℤ) * |w2 v| ≤ (H : ℤ) * (32 * (D : ℤ) * (Y : ℤ)) := by
          rw [← abs_of_pos hHpos, ← abs_mul, abs_of_pos hHpos, hw2_mul, abs_neg, abs_le]
          constructor <;> nlinarith [mul_nonneg hx₀_nn hy_nn, mul_nonneg hy₀_nn hx_nn]
        exact le_of_mul_le_mul_left habs_mul hHpos
      exact ⟨hx_eq, hy_eq, hw2_bd⟩
    -- Count by fibers over w2 ∈ Icc (-32*D*Y) (32*D*Y): each fiber has ≤ 16 elements!
    let W2Set := Finset.Icc (-(32 * (D : ℤ) * (Y : ℤ))) (32 * (D : ℤ) * (Y : ℤ))
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B_D.filter inFiber) (t := W2Set) (f := w2)
      (fun v hv => Finset.mem_Icc.mpr (abs_le.mp (hcoords v hv).2.2))
    rw [hfib]
    have hper_w2 : ∀ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card ≤ 16 := by
      intro k _
      by_cases hkne : ((B_D.filter inFiber).filter (fun v => w2 v = k)).Nonempty
      · rcases hkne with ⟨v₁, hv₁⟩
        obtain ⟨vmin, hvmin_mem, hvmin_le⟩ :=
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).exists_min_image w1 ⟨v₁, hv₁⟩
        have hvmin_in := (Finset.mem_filter.mp hvmin_mem).1
        have hvmin_w2 := (Finset.mem_filter.mp hvmin_mem).2
        have hDYM_pos : (0 : ℤ) < (D : ℤ) * (Y : ℤ) * (M : ℤ) := by positivity
        have hx₀_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ x₀ := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).1
        have hmap_to : ∀ v ∈ (B_D.filter inFiber).filter (fun v => w2 v = k),
            (w1 v - w1 vmin).toNat ∈ Finset.range 16 := by
          intro v hv
          have hv_in := (Finset.mem_filter.mp hv).1
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge : w1 vmin ≤ w1 v := hvmin_le v hv
          have hxv := (hcoords v hv_in).1
          have hxvm := (hcoords vmin hvmin_in).1
          have hdiff : (v.1 : ℤ) - (vmin.1 : ℤ) = x₀ * (w1 v - w1 vmin) := by
            rw [hxv, hxvm, hv_w2, hvmin_w2]; ring
          have hv1_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv_in).1).1).2
            exact_mod_cast this
          have hvm1_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ (vmin.1 : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hvmin_in).1).1).1
            exact_mod_cast this
          have hlt16 : w1 v - w1 vmin < 16 := by
            by_contra hge16
            push Not at hge16
            have h1 : 16 * ((D : ℤ) * (Y : ℤ) * (M : ℤ)) ≤ x₀ * (w1 v - w1 vmin) := by
              nlinarith only [hx₀_ge, hge16, hDYM_pos]
            linarith only [hdiff, hv1_le, hvm1_ge, h1, hDYM_pos]
          rw [Finset.mem_range]
          omega
        have hinj : Set.InjOn (fun v => (w1 v - w1 vmin).toNat)
            (((B_D.filter inFiber).filter (fun v => w2 v = k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro u hu v hv huv
          have hu_in := (Finset.mem_filter.mp hu).1
          have hv_in := (Finset.mem_filter.mp hv).1
          have hu_w2 := (Finset.mem_filter.mp hu).2
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge_u : w1 vmin ≤ w1 u := hvmin_le u hu
          have hge_v : w1 vmin ≤ w1 v := hvmin_le v hv
          dsimp only at huv
          have hw1_eq : w1 u = w1 v := by omega
          have hx_eq : (u.1 : ℤ) = (v.1 : ℤ) := by
            rw [(hcoords u hu_in).1, (hcoords v hv_in).1, hw1_eq, hu_w2, hv_w2]
          have hy_eq : (u.2 : ℤ) = (v.2 : ℤ) := by
            rw [(hcoords u hu_in).2.1, (hcoords v hv_in).2.1, hw1_eq, hu_w2, hv_w2]
          exact Prod.ext (by exact_mod_cast hx_eq) (by exact_mod_cast hy_eq)
        calc
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
              ≤ (Finset.range 16).card := Finset.card_le_card_of_injOn _ hmap_to hinj
          _ = 16 := Finset.card_range 16
      · rw [Finset.not_nonempty_iff_eq_empty.mp hkne, Finset.card_empty]
        exact Nat.zero_le 16
    calc
      ∑ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
          ≤ ∑ _k ∈ W2Set, 16 := Finset.sum_le_sum hper_w2
      _ = W2Set.card * 16 := by simp
      _ ≤ (65 * D * Y) * 16 := by
            refine Nat.mul_le_mul_right 16 ?_
            have hW2 : W2Set.card = 64 * D * Y + 1 := by
              dsimp only [W2Set]
              rw [Int.card_Icc]
              have hval : 32 * (D : ℤ) * (Y : ℤ) + 1 - -(32 * (D : ℤ) * (Y : ℤ)) =
                  ((64 * D * Y + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [hval, Int.toNat_natCast]
            have hDY : 1 ≤ D * Y := Nat.mul_pos hD hY
            rw [hW2]
            nlinarith only [hDY]
      _ = 1040 * D * Y := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

end SpectralHolder

/-! ## 5. Prime-Interval Bounds, Coprime Excision, Lemma 9.3 & Spectral Reduction -/

section ReductionAssembly

private lemma primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hprod_le : 2 ^ n.primeFactors.card ≤ n := by
    have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p :=
              Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    exact h1.trans h2
  have hreal : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast hprod_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hlog : Real.log ((2 : ℝ) ^ n.primeFactors.card) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hreal
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

open Classical in
private lemma Vj_bounds {H k : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hT40 : 40 ≤ (Real.log (H : ℝ)) ^ (ε / 8))
    (hExpH : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) ≤ Real.log (H : ℝ))
    (hHsub : 2 * Real.log (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (ε / 8))) ≤ 1 / 120) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j ∧ V_j j ≤ 6) ∧
      ((1 : ℝ) / 30) ^ k ≤ V ∧ V ≤ (6 : ℝ) ^ k := by
  intro L inInt P_j V_j V
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hper : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j ∧ V_j j ≤ 6 := by
    intro j hj
    have hjB : j < ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ :=
      Finset.mem_range.mp (hJp_sub hj)
    set T : ℝ := (2 : ℝ) ^ j * L ^ (ε / 8)
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hT_ge : 40 ≤ T := by
      have h1 : L ^ (ε / 8) ≤ T := by
        simpa [T, one_mul] using mul_le_mul_of_nonneg_right h2j_ge1 (Real.rpow_nonneg hLpos.le _)
      linarith
    have h2j_le : (2 : ℝ) ^ j ≤ L ^ (1 / 2 - ε / 4) := by
      have hj_le : (j : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by
        have hlt : (j : ℝ) < (⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) := by exact_mod_cast hjB
        have hfl := Nat.floor_le (a := (1 / 2 - ε / 4) * Real.log L / Real.log 2)
          (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL.le)) hlog2_pos.le)
        linarith
      have h1 : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have h2 : L ^ (1 / 2 - ε / 4) = Real.exp ((1 / 2 - ε / 4) * Real.log L) := by
        rw [Real.rpow_def_of_pos hLpos, mul_comm]
      rw [h1, h2]
      exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hj_le)
    have h2T_le : 2 * T ≤ L := by
      have hmul : 2 * T ≤ 2 * (L ^ (1 / 2 - ε / 4) * L ^ (ε / 8)) := by
        dsimp only [T]
        have hLe : 0 ≤ L ^ (ε / 8) := Real.rpow_nonneg hLpos.le _
        nlinarith [mul_le_mul_of_nonneg_right h2j_le hLe]
      rw [← Real.rpow_add hLpos] at hmul
      have hexp_eq : (1 : ℝ) / 2 - ε / 4 + ε / 8 = 1 / 2 - ε / 8 := by ring
      rw [hexp_eq] at hmul
      linarith
    have hexp2T_le_H : Real.exp (2 * T) ≤ (H : ℝ) := by
      calc Real.exp (2 * T) ≤ Real.exp L := Real.exp_le_exp.mpr h2T_le
        _ = (H : ℝ) := Real.exp_log (by positivity)
    set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ))
    have hPsub : P_j j ⊆ Full := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, hgt, hle⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt⟩
      exact Nat.le_floor hle
    have hFsub : Full ⊆ P_j j ∪ (H.primeFactors.filter (fun p : ℕ => Real.exp T < (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
      have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
      have hp_le_H : p ≤ H := by
        have : (p : ℝ) ≤ (H : ℝ) := hp_le_exp.trans hexp2T_le_H
        exact_mod_cast this
      by_cases hdvd : p ∣ H
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hgt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, hpr, hdvd, hgt, hp_le_exp⟩)
    have hupper : V_j j ≤ 6 := by
      calc V_j j ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
        _ ≤ 6 := sum_inv_primes_exp_interval_le (by linarith : 4 ≤ T)
    set Hbad : Finset ℕ := H.primeFactors.filter (fun p : ℕ => Real.exp T < (p : ℝ))
    have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
      have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-L ^ (ε / 8)) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hge : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
          have h1 : Real.exp (L ^ (ε / 8)) ≤ Real.exp T := by
            apply Real.exp_le_exp.mpr
            simpa [T, one_mul] using mul_le_mul_of_nonneg_right h2j_ge1 (Real.rpow_nonneg hLpos.le _)
          linarith
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hge.le
      calc
        ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Hbad, Real.exp (-L ^ (ε / 8)) := Finset.sum_le_sum hterm
        _ = (Hbad.card : ℝ) * Real.exp (-L ^ (ε / 8)) := by simp
        _ ≤ (H.primeFactors.card : ℝ) * Real.exp (-L ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ (2 * L) * Real.exp (-L ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log (by omega)) (by positivity)
        _ ≤ 1 / 120 := hHsub
    have hlower : (1 : ℝ) / 30 ≤ V_j j := by
      have hF_ge := sum_inv_primes_exp_interval_ge hT_ge
      have hF_le : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ V_j j + ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) := by
        have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_j j ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
        have hunion := Finset.sum_union_inter (s₁ := P_j j) (s₂ := Hbad) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hinter : 0 ≤ ∑ p ∈ P_j j ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      linarith
    exact ⟨hlower, hupper⟩
  refine ⟨hper, ?_, ?_⟩
  · calc ((1 : ℝ) / 30) ^ k = ∏ _j ∈ Jp, ((1 : ℝ) / 30) := by rw [Finset.prod_const, hJp_card]
      _ ≤ ∏ j ∈ Jp, V_j j := prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hper j hj).1)
  · calc ∏ j ∈ Jp, V_j j ≤ ∏ _j ∈ Jp, (6 : ℝ) :=
          prod_le_prod_nonneg (fun j hj => by linarith [(hper j hj).1]) (fun j hj => (hper j hj).2)
      _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, hJp_card]

private lemma inInt_lt_z {H j p : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hjB : j < ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (h2z : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) < (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
    (hp : p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))) :
    (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) := by
  set L := Real.log (H : ℝ)
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2j_le : (2 : ℝ) ^ j ≤ L ^ (1 / 2 - ε / 4) := by
    have hj_le : (j : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by
      have hlt : (j : ℝ) < (⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) := by exact_mod_cast hjB
      have hfl := Nat.floor_le (a := (1 / 2 - ε / 4) * Real.log L / Real.log 2)
        (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL.le)) hlog2_pos.le)
      linarith
    have h1 : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have h2 : L ^ (1 / 2 - ε / 4) = Real.exp ((1 / 2 - ε / 4) * Real.log L) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    rw [h1, h2]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hj_le)
  have h2T : 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) ≤ 2 * L ^ (1 / 2 - ε / 8) := by
    have h1 : (2 : ℝ) ^ j * L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) :=
      mul_le_mul_of_nonneg_right h2j_le (Real.rpow_nonneg hLpos.le _)
    rw [← Real.rpow_add hLpos, show (1 : ℝ) / 2 - ε / 4 + ε / 8 = 1 / 2 - ε / 8 by ring] at h1
    linarith
  calc (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) := hp.2.2.2
    _ ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := Real.exp_le_exp.mpr h2T
    _ < Real.exp (L ^ ((3 : ℝ) / 4)) := Real.exp_lt_exp.mpr h2z

private lemma coprime_of_lt_z_rough {c m : ℕ} {z : ℝ}
    (hc : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) < z)
    (hm : m = 1 ∨ z < (m.minFac : ℝ)) : Nat.Coprime c m := by
  by_contra hnc
  have hgcd_ne1 : Nat.gcd c m ≠ 1 := hnc
  set p := (Nat.gcd c m).minFac
  have hp_pr : p.Prime := Nat.minFac_prime hgcd_ne1
  have hp_dvd_g : p ∣ Nat.gcd c m := Nat.minFac_dvd _
  have hp_dvd_c : p ∣ c := dvd_trans hp_dvd_g (Nat.gcd_dvd_left c m)
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_g (Nat.gcd_dvd_right c m)
  have hp_lt : (p : ℝ) < z := hc p hp_pr hp_dvd_c
  rcases hm with rfl | hgt
  · exact hp_pr.ne_one (Nat.dvd_one.mp hp_dvd_m)
  · have hmf : m.minFac ≤ p := Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd_m
    have hmf_r : (m.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmf
    linarith

open Classical in
private lemma prodCard_props {H k m c : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hk : 1 ≤ k)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    isProdCard c →
      Squarefree c ∧
      Nat.Coprime c H ∧
      c.primeFactors.card = k * m ∧
      (∀ p : ℕ, p.Prime → p ∣ c → ∃ j ∈ Jp, p ∈ P_j j) ∧
      Real.exp ((m : ℝ) * L ^ (ε / 8)) ≤ (c : ℝ) := by
  intro L inInt P_j isProdCard ⟨S, hS, hc_eq⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hdisj : Set.PairwiseDisjoint (Jp : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₁ hj₁)).1 hp1)
    have hp2' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₂ hj₂)).1 hp2)
    exact inInt_disjoint hH hne ⟨hp1'.2.2.2.1, hp1'.2.2.2.2⟩ ⟨hp2'.2.2.2.1, hp2'.2.2.2.2⟩
  set U : Finset ℕ := Jp.biUnion S
  have hc_U : c = ∏ p ∈ U, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU_pr : ∀ p ∈ U, p.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2.1
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes U id hU_pr (fun _ _ _ _ h => h)
  dsimp only [id] at hsq hpf
  rw [Finset.image_id] at hpf
  rw [← hc_U] at hsq hpf
  have hc0 : c ≠ 0 := hsq.ne_zero
  have hcopH : Nat.Coprime c H := by
    rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    have hfilt := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2
    exact hfilt.1.coprime_iff_not_dvd.mpr hfilt.2.1
  have hcard : c.primeFactors.card = k * m := by
    rw [hpf, Finset.card_biUnion hdisj]
    have hsum : ∑ j ∈ Jp, (S j).card = ∑ _j ∈ Jp, m :=
      Finset.sum_congr rfl fun j hj => (Finset.mem_powersetCard.mp (hS j hj)).2
    rw [hsum, Finset.sum_const, smul_eq_mul, hJp_card]
  have hmemP : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j ∈ Jp, p ∈ P_j j := by
    intro p hp hpc
    have hmem : p ∈ U := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hpS⟩
    exact ⟨j, hj, (Finset.mem_powersetCard.mp (hS j hj)).1 hpS⟩
  have hge : Real.exp ((m : ℝ) * L ^ (ε / 8)) ≤ (c : ℝ) := by
    have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hSj₀_sub : S j₀ ⊆ U := Finset.subset_biUnion_of_mem S hj₀
    have hdiv : (∏ p ∈ S j₀, p) ∣ c := by
      rw [hc_U]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hSj₀_sub
    have hle_c : ((∏ p ∈ S j₀, p : ℕ) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdiv
    have hprod_ge : Real.exp ((m : ℝ) * L ^ (ε / 8)) ≤ ((∏ p ∈ S j₀, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hcard_j₀ : (S j₀).card = m := (Finset.mem_powersetCard.mp (hS j₀ hj₀)).2
      calc
        Real.exp ((m : ℝ) * L ^ (ε / 8))
            = (Real.exp (L ^ (ε / 8))) ^ m := by rw [← Real.exp_nat_mul]
        _ = ∏ _p ∈ S j₀, Real.exp (L ^ (ε / 8)) := by rw [Finset.prod_const, hcard_j₀]
        _ ≤ ∏ p ∈ S j₀, (p : ℝ) := by
              refine prod_le_prod_nonneg (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
              have hp_in := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₀ hj₀)).1 hp)).2
              have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
              have hexp_le : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j₀ * L ^ (ε / 8)) := by
                apply Real.exp_le_exp.mpr
                simpa [one_mul] using mul_le_mul_of_nonneg_right h2j (Real.rpow_nonneg hLpos.le _)
              linarith [hp_in.2.2.1]
    exact hprod_ge.trans hle_c
  exact ⟨hsq, hcopH, hcard, hmemP, hge⟩

open Classical in
private lemma prodCard_bounds_of_nonempty {H k m Y d : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hk : 1 ≤ k)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
      isProdCard d →
      Real.exp ((m : ℝ) * L ^ (ε / 8)) ≤ (d : ℝ) ∧ d ≤ (4 * Y) ^ (2 * m) := by
  intro L inInt P_j isActiveProd isProdCard hAY_ne hd
  have hge := (prodCard_props hH hk hJp_card hd).2.2.2.2
  rcases hAY_ne with ⟨a₀, ha₀⟩
  rcases Finset.mem_filter.mp ha₀ with ⟨ha₀I, f, hf, ha₀_eq⟩
  have ha₀_le : a₀ ≤ 4 * Y := (Finset.mem_Icc.mp ha₀I).2
  rcases hd with ⟨S, hS, hd_eq⟩
  have hd_le_a₀ : d ≤ a₀ ^ (2 * m) := by
    rw [hd_eq, ha₀_eq, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun j hj => ?_
    have hcard_j : (S j).card = m := (Finset.mem_powersetCard.mp (hS j hj)).2
    have hfj_gt : Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (f j : ℝ) := (hf j hj).2.2.1
    have hp_le : ∀ p ∈ S j, p ≤ (f j) ^ 2 := by
      intro p hp
      have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.2.2.2
      have hsq : Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) =
          (Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8))) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; rfl
      have hreal : (p : ℝ) ≤ ((f j : ℝ)) ^ 2 := by
        calc (p : ℝ) ≤ (Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8))) ^ 2 := by rw [← hsq]; exact hp_le_exp
          _ ≤ (f j : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hfj_gt.le 2
      exact_mod_cast hreal
    calc ∏ p ∈ S j, p ≤ ∏ _p ∈ S j, (f j) ^ 2 := Finset.prod_le_prod hp_le
      _ = ((f j) ^ 2) ^ m := by rw [Finset.prod_const, hcard_j]
      _ = (f j) ^ (2 * m) := by rw [← pow_mul]
  exact ⟨hge, hd_le_a₀.trans (Nat.pow_le_pow_left ha₀_le (2 * m))⟩

private lemma abs_moebius_real_le_one (x : ℕ) : |(ArithmeticFunction.moebius x : ℝ)| ≤ 1 := by
  have hi : |(ArithmeticFunction.moebius x : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast hi

open Classical in
private lemma SY_expand_eq_sum6 (H Y : ℕ) (η : ℝ → ℝ) (β : ℕ → ℂ)
    (A_Y I_M I_N : Finset ℕ) (hAY_pos : ∀ a ∈ A_Y, 0 < a) :
    ((∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
          β n * star (β s) *
          (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) := by
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_sum]
  have hq_exp : ∀ q ∈ Finset.Icc 1 H,
      ((‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
          β n * star (β s) * (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) := by
    intro q _
    rw [hnormSq]
    have hrewrite :
        (∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n) =
        ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N,
          (if H - m * n = a * q then
            ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
    rw [hrewrite, star_sum]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hswap1 : ∀ m ∈ I_M,
        (∑ n ∈ I_N, ∑ b ∈ A_Y, ∑ r ∈ I_M, ∑ s ∈ I_N,
          (if H - m * n = a * q then ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n else 0) *
            star (if H - r * s = b * q then ((η ((b : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) * β s else 0)) =
        ∑ b ∈ A_Y, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) := by
      intro m _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : H - m * n = a * q <;> by_cases h2 : H - r * s = b * q <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, star_zero, mul_zero,
          zero_mul, mul_one, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
  rw [Finset.sum_congr rfl hq_exp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have ha0 : 0 < a := hAY_pos a ha
  by_cases hex : ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q
  · rcases hex with ⟨q₀, hq₀, h1, h2⟩
    have hex' : ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q := ⟨q₀, hq₀, h1, h2⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single q₀]
    · simp only [h1, h2, and_self, ↓reduceIte]
    · intro q _ hqne
      split_ifs with hq
      · exact absurd (Nat.eq_of_mul_eq_mul_left ha0 (hq.1.symm.trans h1)) hqne
      · rfl
    · intro hnot; exact absurd hq₀ hnot
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun q hq => ?_
    split_ifs with hc
    · exact absurd ⟨q, hq, hc⟩ hex
    · rfl

open Classical in
private lemma diag_bmn_eq_ars_count_le
    {H M N₀ M₁ M₂ N₁ N₂ Y a b : ℕ} (I_M : Finset ℕ)
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀)
    (hMN : M₂ * N₂ < H) (hY2 : 2 ≤ Y)
    (haY : Y ≤ a) (hbY : Y ≤ b) (hcop : Nat.Coprime a b)
    (hcop_am : ∀ m ∈ I_M, Nat.Coprime a m) (hcop_br : ∀ r ∈ I_M, Nat.Coprime b r) :
    let I_N := Finset.Ioc N₁ N₂
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if b * m * n = a * r * s then (1 : ℝ) else 0)) ≤
      4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
  intro I_N
  set X' : ℕ := 4 * M * N₀ / Y
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hX'_le : (X' : ℝ) ≤ 4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) := by
    calc (X' : ℝ) ≤ ((4 * M * N₀ : ℕ) : ℝ) / (Y : ℝ) := Nat.cast_div_le
      _ = 4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) := by push_cast; ring
  let Sol := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x => b * x.1.1 * x.1.2 = a * x.2.1 * x.2.2)
  have hsum_eq :
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if b * m * n = a * r * s then (1 : ℝ) else 0)) = (Sol.card : ℝ) := by
    dsimp only [Sol]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  rw [hsum_eq]
  have hSol_card : Sol.card ≤ ∑ k ∈ Finset.Icc 1 X', (k.divisors.card) ^ 2 := by
    have hmap : ∀ x ∈ Sol, x.1.1 * (x.1.2 / a) ∈ Finset.Icc 1 X' := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxP, heq⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, _⟩
      rcases Finset.mem_product.mp hx1 with ⟨hm, hn⟩
      have ha_dvd_n : a ∣ x.1.2 :=
        (hcop.mul_right (hcop_am x.1.1 hm)).dvd_of_dvd_mul_left ⟨x.2.1 * x.2.2, by linarith⟩
      have hmI := Finset.mem_Ioc.mp (hIM_sub hm)
      have hnI := Finset.mem_Ioc.mp hn
      have hm_pos : 1 ≤ x.1.1 := by omega
      have hm_le : x.1.1 ≤ 2 * M := le_trans hmI.2 hM2
      have hn_pos : 1 ≤ x.1.2 := by omega
      have hn_le : x.1.2 ≤ 2 * N₀ := le_trans hnI.2 hN2
      have ha_pos : 0 < a := by omega
      have hna_pos : 1 ≤ x.1.2 / a := by
        rcases ha_dvd_n with ⟨q, hq⟩
        rw [hq, Nat.mul_div_cancel_left _ ha_pos]
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp at hq; omega
        · exact hqpos
      have hprod_le : x.1.1 * (x.1.2 / a) ≤ X' := by
        have h1 : Y * (x.1.1 * (x.1.2 / a)) ≤ a * (x.1.1 * (x.1.2 / a)) :=
          Nat.mul_le_mul_right _ haY
        have h2 : a * (x.1.1 * (x.1.2 / a)) = x.1.1 * x.1.2 := by
          calc a * (x.1.1 * (x.1.2 / a)) = x.1.1 * (a * (x.1.2 / a)) := by ring
            _ = x.1.1 * x.1.2 := by rw [Nat.mul_div_cancel' ha_dvd_n]
        have h4 : x.1.1 * x.1.2 ≤ 4 * M * N₀ := by
          calc x.1.1 * x.1.2 ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hm_le hn_le
            _ = 4 * M * N₀ := by ring
        exact (Nat.le_div_iff_mul_le (by omega : 0 < Y)).mpr (by rw [mul_comm]; omega)
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm_pos hna_pos, hprod_le⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun (x : (ℕ × ℕ) × (ℕ × ℕ)) => x.1.1 * (x.1.2 / a)) hmap]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hdiv_props : ∀ x ∈ Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k),
        a ∣ x.1.2 ∧ b ∣ x.2.2 ∧ x.2.1 * (x.2.2 / b) = k := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxk := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_filter.mp hxS with ⟨hxP, heq⟩
      have hm := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1
      have hr := (Finset.mem_product.mp (Finset.mem_product.mp hxP).2).1
      have ha_dvd : a ∣ x.1.2 :=
        (hcop.mul_right (hcop_am x.1.1 hm)).dvd_of_dvd_mul_left ⟨x.2.1 * x.2.2, by linarith⟩
      have hb_dvd : b ∣ x.2.2 :=
        (hcop.symm.mul_right (hcop_br x.2.1 hr)).dvd_of_dvd_mul_left ⟨x.1.1 * x.1.2, by linarith⟩
      have hxk2 : x.2.1 * (x.2.2 / b) = k := by
        have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
        apply Nat.eq_of_mul_eq_mul_left hab_pos
        calc (a * b) * (x.2.1 * (x.2.2 / b))
            = a * x.2.1 * (b * (x.2.2 / b)) := by ring
          _ = a * x.2.1 * x.2.2 := by rw [Nat.mul_div_cancel' hb_dvd]
          _ = b * x.1.1 * x.1.2 := heq.symm
          _ = b * x.1.1 * (a * (x.1.2 / a)) := by rw [Nat.mul_div_cancel' ha_dvd]
          _ = (a * b) * (x.1.1 * (x.1.2 / a)) := by ring
          _ = (a * b) * k := by rw [hxk]
      exact ⟨ha_dvd, hb_dvd, hxk2⟩
    have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.2.1))
        ((Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k) : Finset _) : Set _) := by
      intro x hx y hy hxy
      obtain ⟨hax, hbx, hxk2⟩ := hdiv_props x hx
      obtain ⟨hay, hby, hyk2⟩ := hdiv_props y hy
      have hxk := (Finset.mem_filter.mp hx).2
      have hyk := (Finset.mem_filter.mp hy).2
      dsimp only at hxy
      rcases Prod.mk.inj hxy with ⟨hm_eq, hr_eq⟩
      have hm_pos : 0 < x.1.1 := by
        have hxP := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have := (Finset.mem_Ioc.mp (hIM_sub (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1)).1; omega
      have hr_pos : 0 < x.2.1 := by
        have hxP := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have := (Finset.mem_Ioc.mp (hIM_sub (Finset.mem_product.mp (Finset.mem_product.mp hxP).2).1)).1; omega
      have hna_eq : x.1.2 / a = y.1.2 / a :=
        Nat.eq_of_mul_eq_mul_left hm_pos (hxk.trans (hyk.symm.trans (by rw [hm_eq])))
      have hn_eq : x.1.2 = y.1.2 := by
        rw [← Nat.mul_div_cancel' hax, ← Nat.mul_div_cancel' hay, hna_eq]
      have hsb_eq : x.2.2 / b = y.2.2 / b :=
        Nat.eq_of_mul_eq_mul_left hr_pos (hxk2.trans (hyk2.symm.trans (by rw [hr_eq])))
      have hs_eq : x.2.2 = y.2.2 := by
        rw [← Nat.mul_div_cancel' hbx, ← Nat.mul_div_cancel' hby, hsb_eq]
      exact Prod.ext (Prod.ext hm_eq hn_eq) (Prod.ext hr_eq hs_eq)
    have hmaps : ∀ x ∈ Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k),
        (x.1.1, x.2.1) ∈ k.divisors ×ˢ k.divisors := by
      intro x hx
      obtain ⟨_, _, hxk2⟩ := hdiv_props x hx
      have hxk := (Finset.mem_filter.mp hx).2
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨x.1.2 / a, hxk.symm⟩, hk0⟩,
        Nat.mem_divisors.mpr ⟨⟨x.2.2 / b, hxk2.symm⟩, hk0⟩⟩
    calc (Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k)).card
        ≤ (k.divisors ×ˢ k.divisors).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (k.divisors.card) ^ 2 := by rw [Finset.card_product, sq]
  have htau := sum_tau_sq_le X'
  have hlogX : Real.log (max (X' : ℝ) 1) + 1 ≤ Real.log (2 * (H : ℝ)) + 1 := by
    have hmax_le : max (X' : ℝ) 1 ≤ 2 * (H : ℝ) := by
      have hH1 : 1 ≤ H := by omega
      refine max_le ?_ (by exact_mod_cast (by omega : 1 ≤ 2 * H))
      have hX_le2H : X' ≤ 2 * H := by
        have hMN_lt : M * N₀ < H := lt_of_le_of_lt (Nat.mul_le_mul hM1 hN01)
          (lt_of_le_of_lt (Nat.mul_le_mul hM12 hN12) hMN)
        have h1 : 4 * M * N₀ / Y ≤ 4 * M * N₀ / 2 := Nat.div_le_div_left hY2 (by omega)
        have h4MN : 4 * M * N₀ = 2 * (2 * (M * N₀)) := by ring
        have h2 : 4 * M * N₀ / 2 = 2 * (M * N₀) := by
          rw [h4MN, Nat.mul_div_cancel_left _ (by omega)]
        dsimp only [X']
        omega
      exact_mod_cast hX_le2H
    have hlg := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
    linarith
  have hpow4 : (Real.log (max (X' : ℝ) 1) + 1) ^ 4 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
    pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (max (X' : ℝ) 1) := Real.log_nonneg (le_max_right _ _); linarith)
      hlogX 4
  calc (Sol.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 X', ((k.divisors.card : ℝ)) ^ 2 := by
          have : (Sol.card : ℝ) ≤ ((∑ k ∈ Finset.Icc 1 X', (k.divisors.card) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hSol_card
          simpa [Nat.cast_sum, Nat.cast_pow] using this
    _ ≤ (X' : ℝ) * (Real.log (max (X' : ℝ) 1) + 1) ^ 4 := htau
    _ ≤ (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
          mul_le_mul hX'_le hpow4 (by positivity) (by positivity)

open Classical in
private lemma excision_core_pt {H Y a b m r n s : ℕ} {z V_arc : ℝ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hV_arc_nn : 0 ≤ V_arc) (hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc)
    (hH : 1 ≤ H) (hY2 : 2 ≤ Y)
    (haY : Y ≤ a ∧ a ≤ 4 * Y) (hbY : Y ≤ b ∧ b ≤ 4 * Y)
    (haH : Nat.Coprime a H) (hbH : Nat.Coprime b H)
    (hm_rough : m = 1 ∨ z < (m.minFac : ℝ)) (hmH : Nat.Coprime m H)
    (hr_rough : r = 1 ∨ z < (r.minFac : ℝ)) (hrH : Nat.Coprime r H)
    (hmn : m * n < H) (hrs : r * s < H) (h5Yz : 5 * (Y : ℝ) < z) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
    let H_maj : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let indQ : ℂ := if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then 1 else 0
    let indQR : ℝ := if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then 1 else 0
    let isPrim : Prop := Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    ‖indQ - H_maj - (if isPrim then H_min else 0)‖ ≤
      (if ¬ Nat.Coprime a b then indQR else 0) +
      (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ t then V_arc else 0) +
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ t then V_arc else 0) +
      (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ t then V_arc else 0) +
      (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0) := by
  intro m_arc t H_maj H_min indQ indQR isPrim
  have hY1 : 1 ≤ Y := by omega
  have hnn1 : 0 ≤ (if ¬ Nat.Coprime a b then indQR else 0) := by dsimp only [indQR]; split_ifs <;> linarith
  have hnn2 : 0 ≤ (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ t then V_arc else 0) := by split_ifs <;> linarith
  have hnn3 : 0 ≤ (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ t then V_arc else 0) := by split_ifs <;> linarith
  have hnn4 : 0 ≤ (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ t then V_arc else 0) := by split_ifs <;> linarith
  have hnn5 : 0 ≤ (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0) := by split_ifs <;> linarith
  have hmaj_bd : ‖H_maj‖ ≤ if (H : ℤ) ∣ t then V_arc else 0 :=
    norm_H_maj_le hψ01 hV_arc_nn hM_vol t a b
  have hrough_diag : ∀ (p : ℕ), p.Prime → z < (p : ℝ) → Nat.Coprime p H → (p : ℤ) ∣ t →
      H_min ≠ 0 → Nat.Coprime a b →
      ‖indQ - H_maj‖ ≤ (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0) := by
    intro p hp_pr hp_gt_z hp_copH hp_dvd_t hHmin0 hcop
    have hHdvd : (H : ℤ) ∣ t := by
      by_contra hnd; exact hHmin0 (by dsimp only [H_min]; simp [hnd])
    have hlt5 : |t| < 5 * (H : ℤ) * (Y : ℤ) := by
      by_contra hge5
      push Not at hge5
      have hge5r : 5 ≤ |(t : ℝ) / ((H : ℝ) * (Y : ℝ))| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (H : ℝ) * (Y : ℝ)),
          le_div_iff₀ (by positivity)]
        have hge5r' : (5 * (H : ℤ) * (Y : ℤ) : ℝ) ≤ (|t| : ℝ) := by exact_mod_cast hge5
        push_cast at hge5r'; linarith only [hge5r']
      have hψz : ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) = 0 := hψ0 _ hge5r
      exact hHmin0 (by dsimp only [H_min]; simp [hHdvd, hψz])
    have hpH_dvd : ((p : ℤ) * (H : ℤ)) ∣ t := hp_copH.isCoprime.mul_dvd hp_dvd_t hHdvd
    have h5Y_lt_p : 5 * (Y : ℤ) < (p : ℤ) := by
      have : (5 * (Y : ℝ)) < (p : ℝ) := h5Yz.trans hp_gt_z
      exact_mod_cast this
    have ht0 : t = 0 := by
      rcases hpH_dvd with ⟨w, hw⟩
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pr.pos
      have hH_pos : (0 : ℤ) < (H : ℤ) := by omega
      have hpH_pos : (0 : ℤ) < (p : ℤ) * (H : ℤ) := mul_pos hp_pos hH_pos
      have hw0 : w = 0 := by
        rcases lt_trichotomy w 0 with hlt | rfl | hgt
        · have hwle : w ≤ -1 := by omega
          have h1 : (p : ℤ) * (H : ℤ) ≤ -((p : ℤ) * (H : ℤ) * w) := by
            nlinarith only [hpH_pos, hwle]
          have h2 : 5 * (H : ℤ) * (Y : ℤ) < (p : ℤ) * (H : ℤ) := by nlinarith only [h5Y_lt_p, hH_pos]
          have h3 := (abs_lt.mp (hw ▸ hlt5)).1; linarith only [h1, h2, h3]
        · rfl
        · have hwge : 1 ≤ w := by omega
          have h1 : (p : ℤ) * (H : ℤ) ≤ (p : ℤ) * (H : ℤ) * w := by
            nlinarith only [hpH_pos, hwge]
          have h2 : 5 * (H : ℤ) * (Y : ℤ) < (p : ℤ) * (H : ℤ) := by nlinarith only [h5Y_lt_p, hH_pos]
          have h3 := (abs_lt.mp (hw ▸ hlt5)).2; linarith only [h1, h2, h3]
      rw [hw, hw0, mul_zero]
    have hbmneq : b * m * n = a * r * s := by
      have : (b : ℤ) * m * n = (a : ℤ) * r * s := sub_eq_zero.mp ht0
      exact_mod_cast this
    have hind0 : indQ = 0 := by
      dsimp only [indQ]; split_ifs with hex
      · exfalso
        rcases hex with ⟨q, _, h1, h2⟩
        have h1z : (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q := by
          have := congrArg (Nat.cast : ℕ → ℤ) h1
          rw [Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul] at this; exact this
        have h2z : (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q := by
          have := congrArg (Nat.cast : ℕ → ℤ) h2
          rw [Nat.cast_sub hrs.le, Nat.cast_mul, Nat.cast_mul] at this; exact this
        have hba0 : (H : ℤ) * ((b : ℤ) - (a : ℤ)) = 0 := by
          linear_combination (b : ℤ) * h1z - (a : ℤ) * h2z + ht0
        have hba : b = a := by
          have hsub0 : (b : ℤ) - (a : ℤ) = 0 := (mul_eq_zero.mp hba0).resolve_left (by omega)
          exact_mod_cast sub_eq_zero.mp hsub0
        rw [hba, Nat.coprime_self] at hcop; omega
      · rfl
    rw [hind0, zero_sub, norm_neg]
    simp only [eq_true hcop, hbmneq, and_self, ↓reduceIte]
    have hmb : ‖H_maj‖ ≤ V_arc := by
      have h1 := hmaj_bd; simp only [hHdvd, ↓reduceIte] at h1; exact h1
    exact hmb
  by_cases hcop : Nat.Coprime a b
  · have hsplit := exact_arc_split_coprime hψ1 hM_meas hM_sub hY1 hH haY hbY hmn hrs hcop
    by_cases hpr : isPrim
    · simp only [hpr, ↓reduceIte]
      have hzero : indQ - H_maj - H_min = 0 := by
        dsimp only [indQ, H_maj, H_min]; rw [hsplit, sub_self]
      rw [hzero, norm_zero]; linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
    · simp only [hpr, ↓reduceIte, sub_zero]
      have hnot_all : ¬ Nat.Coprime b s ∨ ¬ Nat.Coprime a n ∨ ¬ Nat.Coprime m s ∨ ¬ Nat.Coprime r n := by
        dsimp only [isPrim] at hpr; tauto
      rcases hnot_all with hbs | han | hms | hrn
      · have hind0 : indQ = 0 := by
          dsimp only [indQ]; split_ifs with hex
          · exfalso
            rcases hex with ⟨q, _, _, h2⟩
            set p := (Nat.gcd b s).minFac
            have hp_pr : p.Prime := Nat.minFac_prime hbs
            have hp_b : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left b s)
            have hp_s : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right b s)
            have hp_H : p ∣ H := by
              have hHeq : H = r * s + b * q := by omega
              rw [hHeq]; exact dvd_add (dvd_mul_of_dvd_right hp_s r) (dvd_mul_of_dvd_left hp_b q)
            exact hp_pr.not_dvd_one (hbH ▸ Nat.dvd_gcd hp_b hp_H)
          · rfl
        rw [hind0, zero_sub, norm_neg]
        have h3 : (if (H : ℤ) ∣ t then V_arc else 0) = (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ t then V_arc else 0) := by
          simp only [eq_false hbs, not_false_eq_true, true_and]
        linarith only [hmaj_bd, h3, hnn1, hnn2, hnn4, hnn5]
      · have hind0 : indQ = 0 := by
          dsimp only [indQ]; split_ifs with hex
          · exfalso
            rcases hex with ⟨q, _, h1, _⟩
            set p := (Nat.gcd a n).minFac
            have hp_pr : p.Prime := Nat.minFac_prime han
            have hp_a : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a n)
            have hp_n : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a n)
            have hp_H : p ∣ H := by
              have hHeq : H = m * n + a * q := by omega
              rw [hHeq]; exact dvd_add (dvd_mul_of_dvd_right hp_n m) (dvd_mul_of_dvd_left hp_a q)
            exact hp_pr.not_dvd_one (haH ▸ Nat.dvd_gcd hp_a hp_H)
          · rfl
        rw [hind0, zero_sub, norm_neg]
        have h4 : (if (H : ℤ) ∣ t then V_arc else 0) = (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ t then V_arc else 0) := by
          simp only [eq_false han, not_false_eq_true, true_and]
        linarith only [hmaj_bd, h4, hnn1, hnn2, hnn3, hnn5]
      · by_cases hHmin0 : H_min = 0
        · rw [show indQ - H_maj = H_min from hsplit, hHmin0, norm_zero]
          linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
        · set p := (Nat.gcd m s).minFac
          have hp_pr : p.Prime := Nat.minFac_prime hms
          have hp_m : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left m s)
          have hp_s : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right m s)
          have hp_gt : z < (p : ℝ) := by
            rcases hm_rough with rfl | hgt
            · exact absurd (Nat.dvd_one.mp hp_m) hp_pr.ne_one
            · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp_pr.two_le hp_m)
          have hp_t : (p : ℤ) ∣ t :=
            dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_m) _) _)
              (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_s) _)
          have h5 := hrough_diag p hp_pr hp_gt (Nat.Coprime.coprime_dvd_left hp_m hmH) hp_t hHmin0 hcop
          linarith only [h5, hnn1, hnn2, hnn3, hnn4]
      · by_cases hHmin0 : H_min = 0
        · rw [show indQ - H_maj = H_min from hsplit, hHmin0, norm_zero]
          linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
        · set p := (Nat.gcd r n).minFac
          have hp_pr : p.Prime := Nat.minFac_prime hrn
          have hp_r : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left r n)
          have hp_n : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right r n)
          have hp_gt : z < (p : ℝ) := by
            rcases hr_rough with rfl | hgt
            · exact absurd (Nat.dvd_one.mp hp_r) hp_pr.ne_one
            · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp_pr.two_le hp_r)
          have hp_t : (p : ℤ) ∣ t :=
            dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_n) _)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_r) _) _)
          have h5 := hrough_diag p hp_pr hp_gt (Nat.Coprime.coprime_dvd_left hp_r hrH) hp_t hHmin0 hcop
          linarith only [h5, hnn1, hnn2, hnn3, hnn4]
  · have hnotpr : ¬ isPrim := fun h => hcop h.1
    simp only [hnotpr, ↓reduceIte, sub_zero]
    have htri : ‖indQ - H_maj‖ ≤ ‖indQ‖ + ‖H_maj‖ := norm_sub_le _ _
    have hind_norm : ‖indQ‖ = indQR := by dsimp only [indQ, indQR]; split_ifs <;> simp
    have h1 : (if ¬ Nat.Coprime a b then indQR else 0) = indQR := by
      simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
    have h2 : (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ t then V_arc else 0) = (if (H : ℤ) ∣ t then V_arc else 0) := by
      simp only [eq_false hcop, not_false_eq_true, true_and]
    linarith only [htri, hind_norm, hmaj_bd, h1, h2, hnn3, hnn4, hnn5]

open Classical in
private lemma excision_B3_per_ab {H k M N₀ a b : ℕ} {T : ℝ}
    (I_M I_N : Finset ℕ) (hb0 : b ≠ 0) (hb_card : b.primeFactors.card = k)
    (hb_primes : ∀ p : ℕ, p.Prime → p ∣ b → Real.exp T < (p : ℝ))
    (hcongr : ∀ p : ℕ, 1 ≤ p →
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
      4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 4) :
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0)) ≤
      8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
  have hpt : ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0) ≤
        ∑ p ∈ b.primeFactors,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
    intro m _ r _ n _ s _
    split_ifs with hcond
    · set p := (Nat.gcd b s).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hcond.1
      have hp_dvd : p ∣ Nat.gcd b s := Nat.minFac_dvd _
      have hp_mem : p ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd (Nat.gcd_dvd_left b s), hb0⟩
      have hp_rs : p ∣ r * s := dvd_mul_of_dvd_right (dvd_trans hp_dvd (Nat.gcd_dvd_right b s)) r
      have hp_val : (1 : ℝ) = (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
        split_ifs with h
        · rfl
        · exact absurd ⟨hcond.2, hp_rs⟩ h
      calc (1 : ℝ)
          = (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := hp_val
        _ ≤ ∑ q ∈ b.primeFactors,
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ q ∣ r * s then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q =>
              if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ q ∣ r * s then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> linarith) hp_mem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hswap :
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ p ∈ b.primeFactors,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) =
      ∑ p ∈ b.primeFactors, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
    calc
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ p ∈ b.primeFactors,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0))
          = ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ p ∈ b.primeFactors, ∑ s ∈ I_N,
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ p ∈ b.primeFactors, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ I_M, ∑ p ∈ b.primeFactors, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ b.primeFactors, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_comm
  have hper_p : ∀ p ∈ b.primeFactors,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
        8 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt : Real.exp T < (p : ℝ) := hb_primes p hp_pr (Nat.dvd_of_mem_primeFactors hp)
    have hdiv_card : p.divisors.card = 2 := by rw [hp_pr.divisors, Finset.card_pair hp_pr.ne_one.symm]
    have hsqrt_inv : (2 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.exp (-T / 2) := by
      have hsqrt_ge : Real.exp (T / 2) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine Real.sqrt_le_sqrt ?_
        have : (2 : ℕ) * (T / 2) = T := by push_cast; ring
        rw [this]; exact hp_gt.le
      have h1 : (2 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 / Real.exp (T / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsqrt_ge
      have h2 : (2 : ℝ) / Real.exp (T / 2) = 2 * Real.exp (-T / 2) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]
      linarith
    have hbase := hcongr p hp_pr.one_le
    rw [hdiv_card] at hbase
    have hmul : 4 * ((M : ℝ) * (N₀ : ℝ)) * ((2 : ℕ) : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤
        8 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
      push_cast
      have hrew2 : 4 * ((M : ℝ) * (N₀ : ℝ)) * 2 / Real.sqrt (p : ℝ) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 =
          (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) * (2 / Real.sqrt (p : ℝ)) := by ring
      rw [hrew2]
      calc (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) * (2 / Real.sqrt (p : ℝ))
          ≤ (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) * (2 * Real.exp (-T / 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_inv (by positivity)
        _ = 8 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by ring
    exact hbase.trans hmul
  calc
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0))
        ≤ ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ p ∈ b.primeFactors,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
            Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => hpt m hm r hr n hn s hs
    _ = ∑ p ∈ b.primeFactors, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := hswap
    _ ≤ ∑ _p ∈ b.primeFactors,
          (8 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2)) :=
          Finset.sum_le_sum hper_p
    _ = 8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hb_card]; ring

open Classical in
private lemma excision_abs_part
    {H M N₀ Y : ℕ} {L C_β A₀ V_arc : ℝ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hV_arc_nn : 0 ≤ V_arc) (hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc)
    (hV_eq : V_arc = 16 * L ^ (3 * A₀) / (Y : ℝ))
    (hH1 : 1 ≤ H) (hY1 : 1 ≤ Y) (hLpos : 0 < L) (hL3A₀_ge1 : 1 ≤ L ^ (3 * A₀))
    (hlog2H_sq_le4 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4)
    (A_Y I_M I_N : Finset ℕ)
    (hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ))
    (hAY_range : ∀ a ∈ A_Y, Y ≤ a ∧ a ≤ 4 * Y)
    (hmn_lt_H : ∀ m ∈ I_M, ∀ n ∈ I_N, m * n < H)
    (wt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (hwt_bd : ∀ a b m r n s, ‖wt a b m r n s‖ ≤ L ^ (2 * C_β))
    (N_q : ℕ → ℕ → ℝ)
    (hNq_sq_le : ∀ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 ≤
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))
    (hindQ_sum : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0)) =
      ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q)
    (hcongr_1 : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0)) ≤
      4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4)
    (isPrim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hisPrim_cop : ∀ a b m r n s, isPrim a b m r n s → Nat.Coprime a b) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0) ≤
      1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
  intro m_arc H_min
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hL2β3A : L ^ (2 * C_β) * L ^ (3 * A₀) = L ^ (2 * C_β + 3 * A₀) := (Real.rpow_add hLpos _ _).symm
  let indQR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b m r n s =>
    if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then 1 else 0
  have habs_pt : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      (if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ else 0) ≤
      L ^ (2 * C_β) * (indQR a b m r n s +
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) := by
    intro a ha b hb m hm r hr n hn s hs
    by_cases hpr : isPrim a b m r n s
    · simp only [hpr, ↓reduceIte, norm_mul]
      have hsplit := exact_arc_split_coprime hψ1 hM_meas hM_sub hY1 hH1
        (hAY_range a ha) (hAY_range b hb) (hmn_lt_H m hm n hn) (hmn_lt_H r hr s hs)
        (hisPrim_cop a b m r n s hpr)
      have hmin_bd : ‖H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ ≤
          indQR a b m r n s + (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) := by
        have h1 : H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b =
            (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) -
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then
              ((ψ ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0) := hsplit.symm
        rw [h1]
        have htri := norm_sub_le
          (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0)
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then
            ((ψ ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0)
        have hind_norm : ‖if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0‖ =
            indQR a b m r n s := by dsimp only [indQR]; split_ifs <;> simp
        have hmaj := norm_H_maj_le (H := H) (Y := Y) hψ01 hV_arc_nn hM_vol
          ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        linarith only [htri, hind_norm, hmaj]
      exact mul_le_mul (hwt_bd a b m r n s) hmin_bd (norm_nonneg _) hL2β_nn
    · simp only [hpr, ↓reduceIte]
      have h1 : 0 ≤ indQR a b m r n s := by dsimp only [indQR]; split_ifs <;> linarith
      have h2 : 0 ≤ (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) := by
        split_ifs <;> linarith only [hV_arc_nn]
      exact mul_nonneg hL2β_nn (add_nonneg h1 h2)
  have hA1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) ≤
        256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 := by
    have hrew : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) =
        ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hindQ_sum a ha b hb
    rw [hrew]
    have hamgm : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q ≤
          (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 +
          (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 := fun a _ b _ => by
      calc ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q
          ≤ ∑ q ∈ Finset.Icc 1 H, ((1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2) :=
            Finset.sum_le_sum fun q _ => by nlinarith only [sq_nonneg (N_q a q - N_q b q)]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q
          ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
              ((1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 +
               (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hamgm a ha b hb
      _ = (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : ∑ a ∈ A_Y, ∑ _b ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 =
                (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 := by
              simp [Finset.mul_sum]
            have h2 : ∑ _a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 =
                (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 := by simp
            linarith only [h1, h2]
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))) := by
            have hsum_a : ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 ≤
                (4 * (Y : ℝ)) * (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) := by
              calc ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2
                  ≤ ∑ _a ∈ A_Y, (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) :=
                    Finset.sum_le_sum hNq_sq_le
                _ = (A_Y.card : ℝ) * _ := by simp
                _ ≤ (4 * (Y : ℝ)) * _ := mul_le_mul_of_nonneg_right hAY_card
                      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M))
                        (Nat.cast_nonneg N₀)) (sq_nonneg _)) hYpos.le)
            exact mul_le_mul hAY_card hsum_a
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 := by
            field_simp [hYpos.ne']; ring
  have hA2 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) := by
      intro a ha b hb
      have hrew : (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
          V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp only [one_dvd, and_true]; split_ifs <;> ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hcongr_1 a ha b hb) hV_arc_nn
    have hfac_nn : 0 ≤ V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
      mul_nonneg hV_arc_nn (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
        (pow_nonneg (by have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H)); linarith) 4))
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
              V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card hfac_nn
            exact mul_le_mul hAY_card h1 (mul_nonneg (Nat.cast_nonneg _) hfac_nn) (by positivity)
      _ = 1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
            rw [hV_eq]; field_simp [hYpos.ne']; ring
  have hlog4_nn : 0 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    exact pow_nonneg (by linarith) 4
  have hA1' :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) ≤
        256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    refine hA1.trans ?_
    have h1 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
      calc (Real.log (2 * (H : ℝ)) + 1) ^ 2
          ≤ 1 * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by linarith only [hlog2H_sq_le4]
        _ ≤ L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
              mul_le_mul_of_nonneg_right hL3A₀_ge1 hlog4_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 256) (Nat.cast_nonneg M)) (Nat.cast_nonneg N₀)) hYpos.le)
    linarith only [h2]
  have h_nn_term : 0 ≤ (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)) hYpos.le)
      (Real.rpow_nonneg hLpos.le _)) hlog4_nn
  calc
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0)
        ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            L ^ (2 * C_β) * (indQR a b m r n s +
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
              Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
                habs_pt a ha b hb m hm r hr n hn s hs
    _ = L ^ (2 * C_β) * (
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ L ^ (2 * C_β) * (1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith only [hA1', hA2, h_nn_term]) hL2β_nn
    _ = 1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
          calc L ^ (2 * C_β) * (1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
                  (Real.log (2 * (H : ℝ)) + 1) ^ 4)
              = 1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β) * L ^ (3 * A₀)) *
                  (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by ring
            _ = _ := by rw [hL2β3A]

private lemma sum6_mul_add5 {α : Type*} (s1 s2 s3 s4 s5 s6 : Finset α) (c : ℝ)
    (f1 f2 f3 f4 f5 : α → α → α → α → α → α → ℝ) :
    (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6,
      c * (f1 a b m r n s + f2 a b m r n s + f3 a b m r n s + f4 a b m r n s + f5 a b m r n s)) =
    c * ((∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f1 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f2 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f3 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f4 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f5 a b m r n s)) := by
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]

open Classical in
private lemma excision_B1_bound {H k M N₀ Y : ℕ} {T : ℝ}
    (hYpos : (0 : ℝ) < (Y : ℝ)) (A_Y I_M I_N : Finset ℕ) (N_q : ℕ → ℕ → ℝ)
    (hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ))
    (hcount_div : ∀ a ∈ A_Y,
      ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤ 4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T))
    (hNq_sq : ∀ a ∈ A_Y, ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 ≤
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))
    (hindQ : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0)) =
      ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q) :
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime a b then
        (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0)
      else 0)) ≤
      256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
  have hstep1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then
          (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0)
        else 0)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y,
        (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q else 0) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      exact hindQ a ha b hb
  rw [hstep1]
  have hamgm : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q else 0) ≤
        (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0) +
        (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 else 0) := by
    intro a _ b _
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      have hq : ∀ q ∈ Finset.Icc 1 H, N_q a q * N_q b q ≤
          (1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2 :=
        fun q _ => by nlinarith only [sq_nonneg (N_q a q - N_q b q)]
      calc ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q
          ≤ ∑ q ∈ Finset.Icc 1 H, ((1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2) :=
            Finset.sum_le_sum hq
        _ = (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 +
              (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhalf :
      ∑ a ∈ A_Y, ∑ b ∈ A_Y,
        (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0) ≤
      256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
    have hper_a : ∀ a ∈ A_Y,
        ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0) ≤
          64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hprod := mul_le_mul (hcount_div a ha) (hNq_sq a ha)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have heq : (4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T)) *
          (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) =
          64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
        field_simp [hYpos.ne']; ring
      linarith only [hprod, heq]
    calc
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0)
          ≤ ∑ _a ∈ A_Y, (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
              (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) := Finset.sum_le_sum hper_a
      _ = (A_Y.card : ℝ) * (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) := by simp
      _ ≤ (4 * (Y : ℝ)) * (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) :=
            mul_le_mul_of_nonneg_right hAY_card (by positivity)
      _ = 256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by ring
  have hsym :
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Nat.coprime_comm]
  calc
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q else 0)
        ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
            ((1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0) +
             (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 else 0)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hamgm a ha b hb
    _ = (1 / 2 : ℝ) * (∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0)) +
        (1 / 2 : ℝ) * (∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q b q) ^ 2 else 0)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 else 0) := by
          rw [hsym]; ring
    _ ≤ _ := hhalf

open Classical in
private lemma excision_and_abs_bound
    {H k M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {ε C_β A₀ : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k) (hCβ : 0 < C_β)
    {η ψ : ℝ → ℝ}
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀)
    (hMN : M₂ * N₂ < H)
    (hY2 : 2 ≤ Y)
    (hY_lo : Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) / 4 ≤ (Y : ℝ))
    (h2z : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) < (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
    (h5Yz : 5 * (Y : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)))
    (h4Y_sq : (4 * Y) * (4 * Y) ≤ M)
    {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_β) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let S_Y : ℝ :=
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_maj := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let S_Y_maj : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
          β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let S_Y_min_prim : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        else 0
    let S_Y_abs_prim : ℝ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0
    ‖(S_Y : ℂ) - S_Y_maj - S_Y_min_prim‖ ≤
        10000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) ∧
      S_Y_abs_prim ≤
        1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
  intro L z inInt isActiveProd A_Y I_M I_N S_Y M_arc m_arc H_maj H_min S_Y_maj isPrim
    S_Y_min_prim S_Y_abs_prim
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hY1 : 1 ≤ Y := by omega
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hLβ_ge1 : (1 : ℝ) ≤ L ^ C_β := Real.one_le_rpow hL.le hCβ.le
  have hLA₀_ge1 : (1 : ℝ) ≤ L ^ A₀ := Real.one_le_rpow hL.le hA₀.le
  have hL3A₀_ge1 : (1 : ℝ) ≤ L ^ (3 * A₀) := Real.one_le_rpow hL.le (by linarith)
  have hL2β_eq : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hL2β3A : L ^ (2 * C_β) * L ^ (3 * A₀) = L ^ (2 * C_β + 3 * A₀) := by
    rw [← Real.rpow_add hLpos]
  have hlog_le : Real.log (max (H : ℝ) 1) + 1 ≤ Real.log (2 * (H : ℝ)) + 1 := by
    have hmax : max (H : ℝ) 1 = (H : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ H))
    rw [hmax]
    have hlogH : Real.log (H : ℝ) ≤ Real.log (2 * (H : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlog2H_ge1 : (1 : ℝ) ≤ Real.log (2 * (H : ℝ)) + 1 := by
    have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    linarith
  have hlog2H_sq_le4 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    have hsq : (1 : ℝ) ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 2 := one_le_pow₀ hlog2H_ge1
    nlinarith only [hsq, sq_nonneg (Real.log (2 * (H : ℝ)) + 1)]
  -- Volume of M_arc: ≤ 16 * L^(3 * A₀) / Y
  set Q : ℕ := ⌊L ^ A₀⌋₊
  set δ : ℝ := 2 * L ^ A₀ / (Y : ℝ)
  have hδ_nn : 0 ≤ δ := by positivity
  obtain ⟨hM_meas, hM_sub, hM_vol0⟩ := major_arc_measurable_and_vol Q δ hδ_nn
  set V_arc : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ)
  have hV_arc_nn : 0 ≤ V_arc := by positivity
  have hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc := by
    have hQ_le : (Q : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
    have hvol_le : (Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ) ≤ V_arc := by
      have h3Q : 3 * (Q : ℝ) + 1 ≤ 4 * L ^ A₀ := by linarith
      have h1 : (Q : ℝ) * (3 * (Q : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
        mul_le_mul hQ_le h3Q (by positivity) (by positivity)
      have h2 : (Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ) ≤ (L ^ A₀ * (4 * L ^ A₀)) * (2 * δ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (L ^ A₀ * (4 * L ^ A₀)) * (2 * δ) = V_arc := by
        dsimp only [δ, V_arc]
        have hpow : L ^ A₀ * L ^ A₀ * L ^ A₀ = L ^ (3 * A₀) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1; ring
        calc (L ^ A₀ * (4 * L ^ A₀)) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
            = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring
          _ = 16 * L ^ (3 * A₀) / (Y : ℝ) := by rw [hpow]
      linarith
    exact hM_vol0.trans (ENNReal.ofReal_le_ofReal hvol_le)
  -- Basic properties of A_Y, I_M, I_N, coefficients
  have hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) := by
    have h1 : A_Y.card ≤ (Finset.Icc Y (4 * Y)).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc Y (4 * Y)).card ≤ 4 * Y := by rw [Nat.card_Icc]; omega
    exact_mod_cast h1.trans h2
  have hAY_props : ∀ a ∈ A_Y,
      (Y ≤ a ∧ a ≤ 4 * Y) ∧ Nat.Coprime a H ∧ a.primeFactors.card = k ∧
      (∀ p : ℕ, p.Prime → p ∣ a → Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ (p : ℝ) < z) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, haAct⟩
    obtain ⟨hsq, hcopH, hmem, _, _⟩ := activeProd_props hH hε0 hε1 hk hJp haAct
    rcases haAct with ⟨f, hf, ha_eq⟩
    have hinj : Set.InjOn f (Jp : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ hfeq
      by_contra hne
      have h1 := hf j₁ hj₁; have h2 := hf j₂ hj₂; rw [hfeq] at h1
      exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
    obtain ⟨_, hpf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
    rw [← ha_eq] at hpf
    have hcard : a.primeFactors.card = k := by
      rw [hpf, Finset.card_image_of_injOn hinj, hJp_card]
    refine ⟨Finset.mem_Icc.mp haI, hcopH, hcard, fun p hp hpa => ?_⟩
    rcases hmem p hp hpa with ⟨j, hj, hjp⟩
    have hjB : j < ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ := Finset.mem_range.mp (hJp_sub hj)
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hgt : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
      have hexp_le : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) := by
        apply Real.exp_le_exp.mpr
        simpa [one_mul] using mul_le_mul_of_nonneg_right h2j (Real.rpow_nonneg hLpos.le _)
      linarith [hjp.2.2.1]
    exact ⟨hgt, inInt_lt_z hH hε0 hε1 hjB h2z hjp⟩
  have hcop_a_m : ∀ a ∈ A_Y, ∀ m ∈ I_M, Nat.Coprime a m := fun a ha m hm =>
    coprime_of_lt_z_rough (fun p hp hpa => ((hAY_props a ha).2.2.2 p hp hpa).2)
      (Finset.mem_filter.mp hm).2.1
  have hmn_lt_H : ∀ m ∈ I_M, ∀ n ∈ I_N, m * n < H := by
    intro m hm n hn
    have hm2 : m ≤ M₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    have hn2 : n ≤ N₂ := (Finset.mem_Ioc.mp hn).2
    exact lt_of_le_of_lt (Nat.mul_le_mul hm2 hn2) hMN
  let wt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s =>
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
      β n * star (β s)
  have hwt_bd : ∀ a b m r n s, ‖wt a b m r n s‖ ≤ L ^ (2 * C_β) := by
    intro a b m r n s
    dsimp only [wt]
    have hηa : 0 ≤ η ((a : ℝ) / (Y : ℝ)) ∧ η ((a : ℝ) / (Y : ℝ)) ≤ 1 := hη01 _
    have hηb : 0 ≤ η ((b : ℝ) / (Y : ℝ)) ∧ η ((b : ℝ) / (Y : ℝ)) ≤ 1 := hη01 _
    have hμm : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := abs_moebius_real_le_one m
    have hμr : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := abs_moebius_real_le_one r
    have h1 : η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) ≤ 1 := by nlinarith only [hηa, hηb]
    have h2 : η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) * |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      have hnn : 0 ≤ η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) := mul_nonneg hηa.1 hηb.1
      nlinarith only [h1, hnn, hμm, abs_nonneg (ArithmeticFunction.moebius m : ℝ)]
    have h3 : η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) * |(ArithmeticFunction.moebius m : ℝ)| *
        |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      have hnn : 0 ≤ η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) * |(ArithmeticFunction.moebius m : ℝ)| :=
        mul_nonneg (mul_nonneg hηa.1 hηb.1) (abs_nonneg _)
      nlinarith only [h2, hnn, hμr, abs_nonneg (ArithmeticFunction.moebius r : ℝ)]
    have hreal_bd : ‖((η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ)) *
        ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ((ArithmeticFunction.moebius r : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hηa.1, abs_of_nonneg hηb.1]
      exact h3
    rw [norm_mul, norm_mul, norm_star]
    have h4 := mul_le_mul hreal_bd (hβ n) (norm_nonneg _) zero_le_one
    have h5 := mul_le_mul h4 (hβ s) (norm_nonneg _) (by positivity)
    calc ‖((η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ)) *
            ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ((ArithmeticFunction.moebius r : ℝ) : ℂ)‖ *
            ‖β n‖ * ‖β s‖
        ≤ 1 * L ^ C_β * L ^ C_β := h5
      _ = (L ^ C_β) ^ 2 := by ring
      _ = L ^ (2 * C_β) := hL2β_eq
  -- Indicator function for (∃ q ∈ Icc 1 H, H - m*n = a*q ∧ H - r*s = b*q)
  let indQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s =>
    if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0
  have hSY_expand : (S_Y : ℂ) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        wt a b m r n s * indQ a b m r n s :=
    SY_expand_eq_sum6 H Y η β A_Y I_M I_N fun a ha =>
      lt_of_lt_of_le (by omega : 0 < Y) (hAY_props a ha).1.1
  -- Helper: count of b ∈ A_Y divisible by a prime p > exp(L^(ε/8))
  have hcount_div_AY : ∀ a ∈ A_Y,
      ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤
        4 * (k : ℝ) * (Y : ℝ) * Real.exp (-L ^ (ε / 8)) := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (hAY_props a ha).1.1; omega
    have hsub : A_Y.filter (fun b => ¬ Nat.Coprime a b) ⊆
        a.primeFactors.biUnion (fun p => A_Y.filter (fun b => p ∣ b)) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbA, hnc⟩
      have hgcd_ne1 : Nat.gcd a b ≠ 1 := hnc
      set p := (Nat.gcd a b).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hgcd_ne1
      have hp_dvd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
      exact Finset.mem_biUnion.mpr ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd (Nat.gcd_dvd_left a b), ha0⟩,
        Finset.mem_filter.mpr ⟨hbA, dvd_trans hp_dvd (Nat.gcd_dvd_right a b)⟩⟩
    have hper_p : ∀ p ∈ a.primeFactors,
        ((A_Y.filter (fun b => p ∣ b)).card : ℝ) ≤ 4 * (Y : ℝ) * Real.exp (-L ^ (ε / 8)) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      have hp_gt : Real.exp (L ^ (ε / 8)) < (p : ℝ) := ((hAY_props a ha).2.2.2 p hp_pr hp_dvd).1
      have hsub_p : A_Y.filter (fun b => p ∣ b) ⊆
          (Finset.Icc 1 (4 * Y / p)).image (fun q => p * q) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbA, hpb⟩
        rcases hpb with ⟨q, hq⟩
        have hbY := (hAY_props b hbA).1
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq; omega
          · exact hpos
        have hqle : q ≤ 4 * Y / p :=
          (Nat.le_div_iff_mul_le hp_pr.pos).mpr (by rw [mul_comm, ← hq]; exact hbY.2)
        exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, hq.symm⟩
      have hcard_p : (A_Y.filter (fun b => p ∣ b)).card ≤ 4 * Y / p := by
        calc (A_Y.filter (fun b => p ∣ b)).card
            ≤ ((Finset.Icc 1 (4 * Y / p)).image (fun q => p * q)).card := Finset.card_le_card hsub_p
          _ ≤ (Finset.Icc 1 (4 * Y / p)).card := Finset.card_image_le
          _ = 4 * Y / p := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc ((A_Y.filter (fun b => p ∣ b)).card : ℝ)
          ≤ ((4 * Y / p : ℕ) : ℝ) := by exact_mod_cast hcard_p
        _ ≤ ((4 * Y : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
        _ = 4 * (Y : ℝ) * ((p : ℝ)⁻¹) := by push_cast; ring
        _ ≤ 4 * (Y : ℝ) * Real.exp (-L ^ (ε / 8)) := by
              rw [Real.exp_neg]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hp_gt.le) (by positivity)
    calc ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ)
        ≤ ((a.primeFactors.biUnion (fun p => A_Y.filter (fun b => p ∣ b))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ (∑ p ∈ a.primeFactors, (A_Y.filter (fun b => p ∣ b)).card : ℕ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ a.primeFactors, ((A_Y.filter (fun b => p ∣ b)).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _p ∈ a.primeFactors, (4 * (Y : ℝ) * Real.exp (-L ^ (ε / 8))) :=
            Finset.sum_le_sum hper_p
      _ = (a.primeFactors.card : ℝ) * (4 * (Y : ℝ) * Real.exp (-L ^ (ε / 8))) := by simp
      _ = 4 * (k : ℝ) * (Y : ℝ) * Real.exp (-L ^ (ε / 8)) := by
            rw [(hAY_props a ha).2.2.1]; ring
  -- Helper: ∑_q (#{(m,n) ∈ I_M×I_N : H - m*n = a*q})^2 ≤ 16*M*N₀*(log(2H)+1)^2 / Y for a ∈ A_Y
  let N_q : ℕ → ℕ → ℝ := fun a q =>
    (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card : ℝ)
  have hNq_sq_le : ∀ a ∈ A_Y,
      ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 ≤
        16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ) := by
    intro a ha
    have haY := (hAY_props a ha).1
    have ha_copH := (hAY_props a ha).2.1
    have ha_sq : a * a ≤ M := (Nat.mul_le_mul haY.2 haY.2).trans h4Y_sq
    have hsub_IM : I_M ⊆ Finset.Ioc M₁ M₂ := Finset.filter_subset _ _
    have hstep1 : ∑ q ∈ Finset.Icc 1 H, (N_q a q) ^ 2 ≤
        ∑ q ∈ Finset.Icc 1 H,
          ((((Finset.Ioc M₁ M₂ ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
      dsimp only [N_q]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_subset_product_left hsub_IM))
    have hcof := cofactor_sq_sum_le hH hM hN₀ hM1 hM12 hM2 hN01 hN12 hN2 hMN
      (by omega : 1 ≤ a) ha_copH ha_sq
    have hdiv_le : 16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) ≤
        16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) hYpos (by exact_mod_cast haY.1)
    exact (hstep1.trans hcof).trans hdiv_le
  -- Real indicator for (∃ q ∈ Icc 1 H, H - m*n = a*q ∧ H - r*s = b*q)
  let indQR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b m r n s =>
    if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then 1 else 0
  have hindQ_sum : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s =
        ∑ q ∈ Finset.Icc 1 H, N_q a q * N_q b q := by
    intro a ha b _
    have ha0 : 0 < a := lt_of_lt_of_le (by omega : 0 < Y) (hAY_props a ha).1.1
    have hpt : ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
        indQR a b m r n s =
          ∑ q ∈ Finset.Icc 1 H, (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0) := by
      intro m _ r _ n _ s _
      dsimp only [indQR]
      by_cases hex : ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q
      · rcases hex with ⟨q₀, hq₀, h1, h2⟩
        simp only [show ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q from ⟨q₀, hq₀, h1, h2⟩,
          ↓reduceIte]
        rw [Finset.sum_eq_single q₀]
        · simp only [h1, h2, and_self, ↓reduceIte]
        · intro q _ hqne
          split_ifs with hq
          · exact absurd (Nat.eq_of_mul_eq_mul_left ha0 (hq.1.symm.trans h1)) hqne
          · rfl
        · intro hnot; exact absurd hq₀ hnot
      · simp only [hex, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun q hq => ?_
        split_ifs with hc
        · exact absurd ⟨q, hq, hc⟩ hex
        · rfl
    have hrew : ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s =
        ∑ q ∈ Finset.Icc 1 H, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0) := by
      calc
        ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s
            = ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ q ∈ Finset.Icc 1 H,
                (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr =>
                Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => hpt m hm r hr n hn s hs
        _ = ∑ q ∈ Finset.Icc 1 H, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0) := by
              trans (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ q ∈ Finset.Icc 1 H, ∑ s ∈ I_N,
                (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              trans (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ q ∈ Finset.Icc 1 H, ∑ n ∈ I_N, ∑ s ∈ I_N,
                (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              trans (∑ m ∈ I_M, ∑ q ∈ Finset.Icc 1 H, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
                (if H - m * n = a * q ∧ H - r * s = b * q then (1 : ℝ) else 0))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              exact Finset.sum_comm
    rw [hrew]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hfactor : ∀ (c : ℕ), N_q c q =
        ∑ m ∈ I_M, ∑ n ∈ I_N, (if H - m * n = c * q then (1 : ℝ) else 0) := fun c => by
      dsimp only [N_q]
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hfactor a, hfactor b]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : H - m * n = a * q <;> by_cases h2 : H - r * s = b * q <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  -- Helper: major congruence count bound over I_M × I_M × I_N × I_N
  have hcongr_le : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ p : ℕ, 1 ≤ p →
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
        4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    intro a ha b hb p hp
    have hsub_IM : I_M ⊆ Finset.Ioc M₁ M₂ := Finset.filter_subset _ _
    have hrew :
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
        ((((Finset.Ioc M₁ M₂ ×ˢ I_N) ×ˢ (Finset.Ioc M₁ M₂ ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).card : ℝ) := by
      have hcard_eq :
          ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
            (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
            p ∣ x.2.1 * x.2.2)).card : ℝ) =
          ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, Finset.sum_product]
        simp_rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
          Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [← hcard_eq]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_subset_product (Finset.product_subset_product_left hsub_IM)
          (Finset.product_subset_product_left hsub_IM)))
    have hm := major_congr_count_le (M₁ := M₁) (N₁ := N₁) hH hM2 hN2 hMN (hAY_props a ha).2.1 (hAY_props b hb).2.1 hp
    have hpow4 : (Real.log (max (H : ℝ) 1) + 1) ^ 4 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
      pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (max (H : ℝ) 1) := Real.log_nonneg (le_max_right _ _); linarith)
        hlog_le 4
    have hbase_nn : 0 ≤ 4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) := by positivity
    exact (hrew.trans hm).trans (mul_le_mul_of_nonneg_left hpow4 hbase_nn)
  -- Bound the 5 excision sums and the 2 absolute sums!
  -- Bound 1: S_indQ_nc := ∑_{a, b ∈ A_Y, ¬ Coprime a b} ∑_{m,r,n,s} indQR
  have hB1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then indQR a b m r n s else 0)) ≤
        256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-L ^ (ε / 8)) :=
    excision_B1_bound hYpos A_Y I_M I_N N_q hAY_card hcount_div_AY hNq_sq_le hindQ_sum
  -- Bound 2: S_maj_nc := ∑_{a,b, ¬ Coprime a b} ∑_{m,r,n,s} (if H ∣ t then V_arc else 0)
  have hB2 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        1024 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8)) := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          if ¬ Nat.Coprime a b then
            V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) else 0 := by
      intro a ha b hb
      by_cases hcop : Nat.Coprime a b
      · simp only [eq_true hcop, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
      · simp only [eq_false hcop, not_false_eq_true, true_and, ↓reduceIte]
        have hrew : (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
            V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [one_dvd, and_true]; split_ifs <;> ring
        rw [hrew]
        have hc1 := hcongr_le a ha b hb 1 le_rfl
        simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one, Real.sqrt_one,
          div_one] at hc1
        exact mul_le_mul_of_nonneg_left hc1 hV_arc_nn
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
              (if ¬ Nat.Coprime a b then
                V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) else 0) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = ∑ a ∈ A_Y, ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _a ∈ A_Y, (4 * (k : ℝ) * (Y : ℝ) * Real.exp (-L ^ (ε / 8))) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4)) :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hcount_div_AY a ha) (by positivity)
      _ = (A_Y.card : ℝ) * ((4 * (k : ℝ) * (Y : ℝ) * Real.exp (-L ^ (ε / 8))) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (k : ℝ) * (Y : ℝ) * Real.exp (-L ^ (ε / 8))) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) :=
            mul_le_mul_of_nonneg_right hAY_card (by positivity)
      _ = 1024 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8)) := by
            dsimp only [V_arc]; field_simp [hYpos.ne']; ring
  -- Bound 3: S_maj_bs := ∑_{a,b,m,r,n,s} (if ¬ Coprime b s ∧ H ∣ t then V_arc else 0)
  have hB3 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        2048 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          V_arc * (8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
            Real.exp (-L ^ (ε / 8) / 2)) := by
      intro a ha b hb
      have hpull :
          (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
          V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hpull]
      have hb0 : b ≠ 0 := by have := (hAY_props b hb).1.1; omega
      exact mul_le_mul_of_nonneg_left
        (excision_B3_per_ab I_M I_N hb0 (hAY_props b hb).2.2.1
          (fun p hp hpb => ((hAY_props b hb).2.2.2 p hp hpb).1) (hcongr_le a ha b hb))
        hV_arc_nn
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
              V_arc * (8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
                Real.exp (-L ^ (ε / 8) / 2)) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
              Real.exp (-L ^ (ε / 8) / 2)))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
              Real.exp (-L ^ (ε / 8) / 2)))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card (by positivity : 0 ≤ V_arc *
              (8 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
                Real.exp (-L ^ (ε / 8) / 2)))
            exact mul_le_mul hAY_card h1 (by positivity) (by positivity)
      _ = 2048 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by
            dsimp only [V_arc]; field_simp [hYpos.ne']; ring
  -- Bound 4: S_maj_an := ∑_{a,b,m,r,n,s} (if ¬ Coprime a n ∧ H ∣ t then V_arc else 0) (by symmetry with hB3!)
  have hB4 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        2048 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by
    have heq :
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      have hdvd_iff : ((H : ℤ) ∣ (a : ℤ) * r * s - (b : ℤ) * m * n) ↔
          ((H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s) := by
        rw [show (a : ℤ) * r * s - (b : ℤ) * m * n = -((b : ℤ) * m * n - (a : ℤ) * r * s) by ring,
          dvd_neg]
      simp only [hdvd_iff]
    rw [heq]; exact hB3
  -- Bound 5: S_diag := ∑_{a,b,m,r,n,s} (if Coprime a b ∧ b*m*n = a*r*s then V_arc else 0)
  have hB5 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)) ≤
        4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8)) := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if Nat.Coprime a b ∧ b * m * n = a * r * s then (1 : ℝ) else 0)) ≤
          4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
      intro a ha b hb
      by_cases hcop : Nat.Coprime a b
      · simp_rw [eq_true hcop, true_and]
        exact diag_bmn_eq_ars_count_le I_M (Finset.filter_subset _ _) hM1 hM12 hM2
          hN01 hN12 hN2 hMN hY2 (hAY_props a ha).1.1 (hAY_props b hb).1.1 hcop
          (fun m hm => hcop_a_m a ha m hm) (fun r hr => hcop_a_m b hb r hr)
      · simp only [eq_false hcop, false_and, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hN₀pos.le) hYpos.le)
          (pow_nonneg (by linarith only [hlog2H_ge1]) 4)
    have hY_inv_le : (1 : ℝ) / (Y : ℝ) ≤ 4 * Real.exp (-L ^ (ε / 8)) := by
      have h1 : Real.exp (L ^ (ε / 8)) ≤ 4 * (Y : ℝ) := by linarith only [hY_lo]
      rw [Real.exp_neg, one_div]
      calc (Y : ℝ)⁻¹ = 4 * (4 * (Y : ℝ))⁻¹ := by field_simp [hYpos.ne']
        _ ≤ 4 * (Real.exp (L ^ (ε / 8)))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) h1) (by norm_num)
    have hB5_fac_nn : 0 ≤ V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
      mul_nonneg hV_arc_nn (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hN₀pos.le) hYpos.le)
        (pow_nonneg (by linarith only [hlog2H_ge1]) 4))
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0))
          = ∑ a ∈ A_Y, ∑ b ∈ A_Y, V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              (if Nat.Coprime a b ∧ b * m * n = a * r * s then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
            V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_left (hper_ab a ha b hb) hV_arc_nn
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card hB5_fac_nn
            exact mul_le_mul hAY_card h1 (mul_nonneg (Nat.cast_nonneg _) hB5_fac_nn) (mul_nonneg (by norm_num) hYpos.le)
      _ = (1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4) * (1 / (Y : ℝ)) := by
            dsimp only [V_arc]; field_simp [hYpos.ne']; ring
      _ ≤ (1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4) * (4 * Real.exp (-L ^ (ε / 8))) :=
            mul_le_mul_of_nonneg_left hY_inv_le
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hN₀pos.le) hYpos.le)
                (Real.rpow_nonneg hLpos.le _)) (pow_nonneg (by linarith only [hlog2H_ge1]) 4))
      _ = 4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8)) := by ring
  -- Pointwise domination for (S_Y : ℂ) - S_Y_maj - S_Y_min_prim
  have hdiff_eq : (S_Y : ℂ) - S_Y_maj - S_Y_min_prim =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
          (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0)) := by
    rw [hSY_expand]
    dsimp only [S_Y_maj, S_Y_min_prim]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [wt]
    split_ifs <;> ring
  have hdiff_pt : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      ‖wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
          (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ ≤
        L ^ (2 * C_β) * (
          (if ¬ Nat.Coprime a b then indQR a b m r n s else 0) +
          (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) +
          (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) +
          (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) +
          (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)) := by
    intro a ha b hb m hm r hr n hn s hs
    rw [norm_mul]
    have hcore := excision_core_pt hψ1 hψ0 hψ01 hM_meas hM_sub hV_arc_nn hM_vol
      (by omega : 1 ≤ H) hY2 (hAY_props a ha).1 (hAY_props b hb).1
      (hAY_props a ha).2.1 (hAY_props b hb).2.1
      (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2
      (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      (hmn_lt_H m hm n hn) (hmn_lt_H r hr s hs) h5Yz
    exact mul_le_mul (hwt_bd a b m r n s) hcore (norm_nonneg _) (by positivity)
  -- Assemble Part 1: ‖(S_Y : ℂ) - S_Y_maj - S_Y_min_prim‖
  have hpart1 : ‖(S_Y : ℂ) - S_Y_maj - S_Y_min_prim‖ ≤
      10000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by
    rw [hdiff_eq]
    have hnorm_sum :
        ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
            (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ ≤
        L ^ (2 * C_β) * (
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime a b then indQR a b m r n s else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0))) := by
      have htri6 :
          ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
              (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ ≤
          ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            ‖wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
              (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      refine htri6.trans ?_
      have hdom := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
            hdiff_pt a ha b hb m hm r hr n hn s hs
      refine hdom.trans (le_of_eq ?_)
      exact sum6_mul_add5 A_Y A_Y I_M I_M I_N I_N (L ^ (2 * C_β))
        (fun a b m r n s => if ¬ Nat.Coprime a b then indQR a b m r n s else 0)
        (fun a b m r n s => if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)
        (fun a b m r n s => if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)
        (fun a b m r n s => if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)
        (fun a b m r n s => if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)
    have hexp_le : Real.exp (-L ^ (ε / 8)) ≤ Real.exp (-L ^ (ε / 8) / 2) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ L ^ (ε / 8) := Real.rpow_nonneg hLpos.le _
      linarith
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog4_nn : 0 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 := pow_nonneg (by linarith only [hlog2H_ge1]) 4
    have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
    have hL3A₀_nn : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hLpos.le _
    set U : ℝ := (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
      (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2)
    have hU_nn : 0 ≤ U :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg k) hMpos.le) hN₀pos.le) hYpos.le) hL3A₀_nn) hlog4_nn) (Real.exp_pos _).le
    have hB1' : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then indQR a b m r n s else 0)) ≤ 256 * U := by
      refine hB1.trans ?_
      have hbase_nn : 0 ≤ 256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hMpos.le) hN₀pos.le) hYpos.le
      have h1 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-L ^ (ε / 8)) ≤
          L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by
        have ha1 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
          calc (Real.log (2 * (H : ℝ)) + 1) ^ 2
              ≤ 1 * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by linarith only [hlog2H_sq_le4]
            _ ≤ L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_right hL3A₀_ge1 hlog4_nn
        exact mul_le_mul ha1 hexp_le (Real.exp_pos _).le (mul_nonneg hL3A₀_nn hlog4_nn)
      have h2 := mul_le_mul_of_nonneg_left h1 hbase_nn
      dsimp only [U]; linarith only [h2]
    have hB2' : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤ 1024 * U := by
      refine hB2.trans ?_
      have hbase_nn : 0 ≤ 1024 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num) (Nat.cast_nonneg k)) hMpos.le) hN₀pos.le) hYpos.le) hL3A₀_nn) hlog4_nn
      have h2 := mul_le_mul_of_nonneg_left hexp_le hbase_nn
      dsimp only [U]; linarith only [h2]
    have hB5' : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)) ≤ 4096 * U := by
      refine hB5.trans ?_
      have hbase_nn : 0 ≤ 4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num) hMpos.le) hN₀pos.le) hYpos.le) hL3A₀_nn) hlog4_nn
      have h1 : Real.exp (-L ^ (ε / 8)) ≤ (k : ℝ) * Real.exp (-L ^ (ε / 8) / 2) := by
        calc Real.exp (-L ^ (ε / 8)) ≤ 1 * Real.exp (-L ^ (ε / 8) / 2) := by linarith only [hexp_le]
          _ ≤ (k : ℝ) * Real.exp (-L ^ (ε / 8) / 2) := mul_le_mul_of_nonneg_right hk_ge1 (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 hbase_nn
      dsimp only [U]; linarith only [h2]
    calc
      ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, _‖
          ≤ L ^ (2 * C_β) * (256 * U + 1024 * U + 2048 * U + 2048 * U + 4096 * U) := by
            refine hnorm_sum.trans (mul_le_mul_of_nonneg_left ?_ hL2β_nn)
            linarith only [hB1', hB2', hB3, hB4, hB5']
      _ ≤ L ^ (2 * C_β) * (10000 * U) :=
            mul_le_mul_of_nonneg_left (by linarith only [hU_nn]) hL2β_nn
      _ = 10000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by
            dsimp only [U]
            calc L ^ (2 * C_β) * (10000 * ((k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
                    (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2)))
                = 10000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β) * L ^ (3 * A₀)) *
                    (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2) := by ring
              _ = _ := by rw [hL2β3A]
  -- Assemble Part 2: S_Y_abs_prim
  have hpart2 : S_Y_abs_prim ≤
      1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    have hcongr_1 : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0)) ≤
        4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
      intro a ha b hb
      have hc1 := hcongr_le a ha b hb 1 le_rfl
      simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one, Real.sqrt_one,
        div_one] at hc1
      exact hc1
    have hbound := excision_abs_part (H := H) (M := M) (N₀ := N₀) (Y := Y) (L := L) (C_β := C_β)
      (A₀ := A₀) (V_arc := V_arc) hψ1 hψ01 hM_meas hM_sub hV_arc_nn hM_vol rfl
      (by omega : 1 ≤ H) hY1 hLpos hL3A₀_ge1 hlog2H_sq_le4
      A_Y I_M I_N hAY_card (fun a ha => (hAY_props a ha).1) hmn_lt_H
      wt hwt_bd N_q hNq_sq_le hindQ_sum hcongr_1
      isPrim (fun _ _ _ _ _ _ h => h.1)
    refine le_trans (le_of_eq ?_) hbound
    dsimp only [S_Y_abs_prim]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : isPrim a b m r n s
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]
  exact ⟨hpart1, hpart2⟩

/-! ### 5B. Prime-List Averaging (Lichtman Lemma 9.3) & Exact Bijection with `pairT_D` -/

private lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha01 := hf a (Finset.mem_insert_self a t)
    have ht01 : ∀ i ∈ t, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih ht01
    have hprod_le1 : ∏ i ∈ t, f i ≤ 1 := by
      calc ∏ i ∈ t, f i ≤ ∏ _i ∈ t, (1 : ℝ) :=
            prod_le_prod_nonneg (fun i hi => (ht01 i hi).1) (fun i hi => (ht01 i hi).2)
        _ = 1 := by simp
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => (ht01 i hi).1
    nlinarith only [ha01, hih, hprod_le1, hprod_nn]

private lemma pow_sub_pow_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    b ^ m - a ^ m ≤ (m : ℝ) * (b - a) * b ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ q =>
      have hbq_nn : 0 ≤ b ^ (q + 1) := pow_nonneg (ha.trans hab) _
      have ha_pow_le : a ^ (q + 1) ≤ b ^ (q + 1) := pow_le_pow_left₀ ha hab _
      have hstep : b ^ (q + 2) - a ^ (q + 2) =
          b * (b ^ (q + 1) - a ^ (q + 1)) + (b - a) * a ^ (q + 1) := by ring
      have h1 : b * (b ^ (q + 1) - a ^ (q + 1)) ≤ b * (((q + 1 : ℕ) : ℝ) * (b - a) * b ^ q) :=
        mul_le_mul_of_nonneg_left ih (ha.trans hab)
      have h2 : (b - a) * a ^ (q + 1) ≤ (b - a) * b ^ (q + 1) :=
        mul_le_mul_of_nonneg_left ha_pow_le (sub_nonneg.mpr hab)
      have h3 : b * (((q + 1 : ℕ) : ℝ) * (b - a) * b ^ q) + (b - a) * b ^ (q + 1) =
          ((q + 2 : ℕ) : ℝ) * (b - a) * b ^ (q + 1) := by push_cast; ring
      have hsub : q + 1 + 1 - 1 = q + 1 := by omega
      rw [hsub]
      linarith only [hstep, h1, h2, h3]

open Classical in
private lemma powersetCard_sum_prod_step (m : ℕ) (A : Finset ℕ) (f : ℕ → ℝ) :
    ((m + 1 : ℕ) : ℝ) * ∑ T ∈ A.powersetCard (m + 1), ∏ x ∈ T, f x =
      ∑ S ∈ A.powersetCard m, (∏ x ∈ S, f x) * ∑ y ∈ A \ S, f y := by
  -- Expand RHS as sum over pairs (S, y) ∈ (A.powersetCard m).sigma (fun S => A \ S)
  let Pairs := (A.powersetCard m).sigma (fun S => A \ S)
  have hRHS :
      ∑ S ∈ A.powersetCard m, (∏ x ∈ S, f x) * ∑ y ∈ A \ S, f y =
        ∑ p ∈ Pairs, ∏ x ∈ insert p.2 p.1, f x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    rw [Finset.prod_insert hyS, mul_comm]
  rw [hRHS]
  have hmaps : ∀ p ∈ Pairs, insert p.2 p.1 ∈ A.powersetCard (m + 1) := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hS, hy⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyS⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hyA hSA, ?_⟩
    rw [Finset.card_insert_of_notMem hyS, hScard]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases Finset.mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
  have hconst : ∀ p ∈ Pairs.filter (fun p => insert p.2 p.1 = T),
      (∏ x ∈ insert p.2 p.1, f x) = ∏ x ∈ T, f x := fun p hp => by
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfib_card : (Pairs.filter (fun p => insert p.2 p.1 = T)).card = m + 1 := by
    have hbij : (Pairs.filter (fun p => insert p.2 p.1 = T)).card = T.card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        have hEq := (Finset.mem_filter.mp hp).2
        rw [← hEq]; exact Finset.mem_insert_self _ _
      · intro p₁ hp₁ p₂ hp₂ h2
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hEq₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hEq₂⟩
        have hnot1 : p₁.2 ∉ p₁.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₁P).2).2
        have hnot2 : p₂.2 ∉ p₂.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₂P).2).2
        have h1 : p₁.1 = p₂.1 := by
          calc p₁.1 = (insert p₁.2 p₁.1).erase p₁.2 := (Finset.erase_insert hnot1).symm
            _ = T.erase p₁.2 := by rw [hEq₁]
            _ = T.erase p₂.2 := by rw [h2]
            _ = (insert p₂.2 p₂.1).erase p₂.2 := by rw [hEq₂]
            _ = p₂.1 := Finset.erase_insert hnot2
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro y hy
        refine ⟨⟨T.erase y, y⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, Finset.insert_erase hy⟩
        · refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset y T).trans hTA, ?_⟩
          rw [Finset.card_erase_of_mem hy, hTcard]; omega
        · exact Finset.mem_sdiff.mpr ⟨hTA hy, Finset.notMem_erase y T⟩
    rw [hbij, hTcard]
  exact_mod_cast hfib_card.symm

open Classical in
private lemma powersetCard_sum_prod_bounds (m : ℕ) {A A' : Finset ℕ} (hsub : A' ⊆ A)
    (f : ℕ → ℝ) {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ M_f) :
    let V := ∑ x ∈ A, f x
    let V' := ∑ x ∈ A', f x
    let S_m := (Nat.factorial m : ℝ) * ∑ T ∈ A'.powersetCard m, ∏ x ∈ T, f x
    0 ≤ S_m ∧ S_m ≤ V' ^ m ∧
      V ^ m - S_m ≤ ((m : ℝ) ^ 2 * M_f + (m : ℝ) * (V - V')) * V ^ (m - 1) := by
  intro V V' S_m
  have hf' : ∀ x ∈ A', 0 ≤ f x ∧ f x ≤ M_f := fun x hx => hf x (hsub hx)
  have hV'_nn : 0 ≤ V' := Finset.sum_nonneg fun x hx => (hf' x hx).1
  have hV'_le_V : V' ≤ V :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => (hf x hx).1
  have hV_nn : 0 ≤ V := hV'_nn.trans hV'_le_V
  have hcore : ∀ n : ℕ,
      let S_n := (Nat.factorial n : ℝ) * ∑ T ∈ A'.powersetCard n, ∏ x ∈ T, f x
      0 ≤ S_n ∧ S_n ≤ V' ^ n ∧ V' ^ n - S_n ≤ (n : ℝ) ^ 2 * M_f * V' ^ (n - 1) := by
    intro n
    induction n with
    | zero =>
      dsimp only
      simp [Finset.powersetCard_zero]
    | succ r ih =>
      dsimp only at ih ⊢
      set S_r : ℝ := (Nat.factorial r : ℝ) * ∑ T ∈ A'.powersetCard r, ∏ x ∈ T, f x
      set S_r1 : ℝ := (Nat.factorial (r + 1) : ℝ) * ∑ T ∈ A'.powersetCard (r + 1), ∏ x ∈ T, f x
      have hS_r1_eq : S_r1 = (Nat.factorial r : ℝ) *
          ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y := by
        dsimp only [S_r1]
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((r + 1 : ℕ) : ℝ), mul_assoc,
          powersetCard_sum_prod_step]
      have hS_r1_nn : 0 ≤ S_r1 :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun T hT =>
          Finset.prod_nonneg fun x hx => (hf' x ((Finset.mem_powersetCard.mp hT).1 hx)).1)
      have hS_r1_le : S_r1 ≤ V' * S_r := by
        rw [hS_r1_eq]
        have hper : ∀ S ∈ A'.powersetCard r,
            (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y ≤ (∏ x ∈ S, f x) * V' := fun S hS =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => (hf' x hx).1)
            (Finset.prod_nonneg fun x hx => (hf' x ((Finset.mem_powersetCard.mp hS).1 hx)).1)
        calc (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y
            ≤ (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * V' :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (Nat.cast_nonneg _)
          _ = V' * S_r := by rw [← Finset.sum_mul]; dsimp only [S_r]; ring
      have hS_r1_pow : S_r1 ≤ V' ^ (r + 1) := by
        calc S_r1 ≤ V' * S_r := hS_r1_le
          _ ≤ V' * V' ^ r := mul_le_mul_of_nonneg_left ih.2.1 hV'_nn
          _ = V' ^ (r + 1) := by rw [pow_succ']
      have hS_r1_ge : (V' - (r : ℝ) * M_f) * S_r ≤ S_r1 := by
        rw [hS_r1_eq]
        have hper : ∀ S ∈ A'.powersetCard r,
            (∏ x ∈ S, f x) * (V' - (r : ℝ) * M_f) ≤ (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y := by
          intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨hSA', hScard⟩
          have hsdiff : ∑ y ∈ A' \ S, f y + ∑ y ∈ S, f y = V' := Finset.sum_sdiff hSA'
          have hS_le : ∑ y ∈ S, f y ≤ (r : ℝ) * M_f := by
            calc ∑ y ∈ S, f y ≤ ∑ _y ∈ S, M_f := Finset.sum_le_sum fun y hy => (hf' y (hSA' hy)).2
              _ = (S.card : ℝ) * M_f := by simp
              _ = (r : ℝ) * M_f := by rw [hScard]
          exact mul_le_mul_of_nonneg_left (by linarith only [hsdiff, hS_le])
            (Finset.prod_nonneg fun x hx => (hf' x (hSA' hx)).1)
        calc (V' - (r : ℝ) * M_f) * S_r
            = (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * (V' - (r : ℝ) * M_f) := by
              rw [← Finset.sum_mul]; dsimp only [S_r]; ring
          _ ≤ (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (Nat.cast_nonneg _)
      have hdiff_le : V' ^ (r + 1) - S_r1 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ r := by
        cases r with
        | zero =>
          have hS1_eq : S_r1 = V' := by
            rw [hS_r1_eq]
            simp [Finset.powersetCard_zero, V']
          rw [pow_one, hS1_eq, sub_self]
          positivity
        | succ q =>
          have h1 : V' ^ (q + 2) - S_r1 ≤ V' * (V' ^ (q + 1) - S_r) + ((q + 1 : ℕ) : ℝ) * M_f * S_r := by
            have heq : V' ^ (q + 2) - (V' - ((q + 1 : ℕ) : ℝ) * M_f) * S_r =
                V' * (V' ^ (q + 1) - S_r) + ((q + 1 : ℕ) : ℝ) * M_f * S_r := by ring
            linarith only [hS_r1_ge, heq]
          have h2 : V' * (V' ^ (q + 1) - S_r) ≤ V' * (((q + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ q) :=
            mul_le_mul_of_nonneg_left ih.2.2 hV'_nn
          have h3 : ((q + 1 : ℕ) : ℝ) * M_f * S_r ≤ ((q + 1 : ℕ) : ℝ) * M_f * V' ^ (q + 1) :=
            mul_le_mul_of_nonneg_left ih.2.1 (mul_nonneg (Nat.cast_nonneg _) hM_nn)
          have h4 : V' * (((q + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ q) +
              ((q + 1 : ℕ) : ℝ) * M_f * V' ^ (q + 1) ≤
              ((q + 2 : ℕ) : ℝ) ^ 2 * M_f * V' ^ (q + 1) := by
            have hcoeff : ((q + 1 : ℕ) : ℝ) ^ 2 + ((q + 1 : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
            have hpow_nn : 0 ≤ M_f * V' ^ (q + 1) := mul_nonneg hM_nn (pow_nonneg hV'_nn _)
            have hmul := mul_le_mul_of_nonneg_right hcoeff hpow_nn
            have hrew : V' * (((q + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ q) +
                ((q + 1 : ℕ) : ℝ) * M_f * V' ^ (q + 1) =
                (((q + 1 : ℕ) : ℝ) ^ 2 + ((q + 1 : ℕ) : ℝ)) * (M_f * V' ^ (q + 1)) := by ring
            linarith only [hmul, hrew]
          linarith only [h1, h2, h3, h4]
      exact ⟨hS_r1_nn, hS_r1_pow, by simpa using hdiff_le⟩
  obtain ⟨h0, h1, h2⟩ := hcore m
  refine ⟨h0, h1, ?_⟩
  have hpow_diff := pow_sub_pow_le_mul hV'_nn hV'_le_V m
  have hV'pow_le : V' ^ (m - 1) ≤ V ^ (m - 1) := pow_le_pow_left₀ hV'_nn hV'_le_V _
  have h2' : V' ^ m - S_m ≤ (m : ℝ) ^ 2 * M_f * V ^ (m - 1) :=
    h2.trans (mul_le_mul_of_nonneg_left hV'pow_le (mul_nonneg (sq_nonneg _) hM_nn))
  have hadd : V ^ m - S_m = (V ^ m - V' ^ m) + (V' ^ m - S_m) := by ring
  linarith only [hadd, hpow_diff, h2']

open Classical in
private lemma primeList_union_bound {H k J Y M_bad : ℕ} {ε : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hJ : 1 ≤ J) (hM_pos : 1 ≤ M_bad) (hM_le : M_bad ≤ 16 * H ^ 4)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k)
    (hVj_lo : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤
      ∑ p ∈ (Finset.Icc 1 H).filter (fun p => p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))), (1 : ℝ) / (p : ℝ)) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard J) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
      let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter isProdCard
      let W : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
        ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
      0 ≤ 1 - W ∧
        1 - W ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) := by
  intro L inInt P_j V_j V isActiveProd isProdCard hAY_ne D_J W
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hVj_pos : ∀ j ∈ Jp, 0 < V_j j := fun j hj => lt_of_lt_of_le (by norm_num) (hVj_lo j hj)
  have hV_pos : 0 < V := Finset.prod_pos hVj_pos
  -- Factor W across j ∈ Jp
  let P'_j : ℕ → Finset ℕ := fun j => (P_j j).filter (fun p => ¬ p ∣ M_bad)
  let w_j : ℕ → ℝ := fun j =>
    ((Nat.factorial J : ℝ) / (V_j j) ^ J) *
      ∑ S ∈ (P'_j j).powersetCard J, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hW_eq_prod : W = ∏ j ∈ Jp, w_j j := by
    have hprod_sum :
        ∏ j ∈ Jp, w_j j =
          ∑ S ∈ Fintype.piFinset (fun j : Jp => (P'_j j.1).powersetCard J),
            ∏ j : Jp, (((Nat.factorial J : ℝ) / (V_j j.1) ^ J) * ∏ p ∈ S j, (1 : ℝ) / (p : ℝ)) := by
      calc ∏ j ∈ Jp, w_j j
          = ∏ j : Jp, w_j j.1 := (Finset.prod_coe_sort Jp w_j).symm
        _ = ∏ j : Jp, ∑ T ∈ (P'_j j.1).powersetCard J,
              (((Nat.factorial J : ℝ) / (V_j j.1) ^ J) * ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) :=
            Finset.prod_congr rfl fun j _ => by dsimp only [w_j]; rw [Finset.mul_sum]
        _ = ∑ S ∈ Fintype.piFinset (fun j : Jp => (P'_j j.1).powersetCard J),
              ∏ j : Jp, (((Nat.factorial J : ℝ) / (V_j j.1) ^ J) * ∏ p ∈ S j, (1 : ℝ) / (p : ℝ)) :=
            Finset.prod_univ_sum _ _
    rw [hprod_sum]
    dsimp only [W]
    symm
    refine Finset.sum_nbij (fun S => ∏ j : Jp, ∏ p ∈ S j, p) ?_ ?_ ?_ ?_
    · intro S hS
      have hS_mem : ∀ j : Jp, S j ∈ (P'_j j.1).powersetCard J := Fintype.mem_piFinset.mp hS
      let S_ext : ℕ → Finset ℕ := fun j => if h : j ∈ Jp then S ⟨j, h⟩ else ∅
      have hS_ext : ∀ j ∈ Jp, S_ext j ∈ (P_j j).powersetCard J := by
        intro j hj
        have h1 := Finset.mem_powersetCard.mp (hS_mem ⟨j, hj⟩)
        refine Finset.mem_powersetCard.mpr ⟨?_, by simp only [S_ext, hj, ↓reduceDIte]; exact h1.2⟩
        simp only [S_ext, hj, ↓reduceDIte]
        exact h1.1.trans (Finset.filter_subset _ _)
      have hd_eq : (∏ j : Jp, ∏ p ∈ S j, p) = ∏ j ∈ Jp, ∏ p ∈ S_ext j, p := by
        rw [← Finset.prod_coe_sort Jp (fun j => ∏ p ∈ S_ext j, p)]
        refine Finset.prod_congr rfl fun j _ => by simp only [S_ext, j.2, ↓reduceDIte]
      have hisP : isProdCard (∏ j : Jp, ∏ p ∈ S j, p) := ⟨S_ext, hS_ext, hd_eq⟩
      obtain ⟨hge, hle⟩ := prodCard_bounds_of_nonempty hH hk hJp_card hAY_ne hisP
      have hd_pos : 1 ≤ ∏ j : Jp, ∏ p ∈ S j, p := by
        have : (1 : ℝ) ≤ ((∏ j : Jp, ∏ p ∈ S j, p : ℕ) : ℝ) :=
          le_trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg J) (Real.rpow_nonneg hLpos.le _))) hge
        exact_mod_cast this
      have hcop : Nat.Coprime (∏ j : Jp, ∏ p ∈ S j, p) M_bad := by
        refine Nat.Coprime.prod_left fun j _ => Nat.Coprime.prod_left fun p hp => ?_
        have hp' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS_mem j)).1 hp)
        exact (Finset.mem_filter.mp hp'.1).2.1.coprime_iff_not_dvd.mpr hp'.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle⟩, hisP⟩, hcop⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hS₁' := Fintype.mem_piFinset.mp hS₁
      have hS₂' := Fintype.mem_piFinset.mp hS₂
      have hpf_eq : ∀ (S : (j : Jp) → Finset ℕ),
          (∀ j : Jp, S j ∈ (P'_j j.1).powersetCard J) →
          (∏ j : Jp, ∏ p ∈ S j, p).primeFactors = Finset.univ.biUnion S := by
        intro S hSm
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Jp) S := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hSm j₁)).1 hp1)).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hSm j₂)).1 hp2)).1).2
          exact inInt_disjoint hH (fun h => hne (Subtype.ext h)) ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
        have hprodU : ∏ j : Jp, ∏ p ∈ S j, p = ∏ p ∈ Finset.univ.biUnion S, p :=
          (Finset.prod_biUnion hdisj).symm
        have hUpr : ∀ p ∈ Finset.univ.biUnion S, p.Prime := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hSm j)).1 hpj)).1).2.1
        obtain ⟨_, hpf⟩ := squarefree_prod_distinct_primes (Finset.univ.biUnion S) id hUpr (fun _ _ _ _ h => h)
        dsimp only [id] at hpf; rw [Finset.image_id, ← hprodU] at hpf; exact hpf
      have hUeq : Finset.univ.biUnion S₁ = Finset.univ.biUnion S₂ := by
        dsimp only at hEq
        rw [← hpf_eq S₁ hS₁', ← hpf_eq S₂ hS₂', hEq]
      funext j
      ext p
      constructor
      · intro hp
        have hmem : p ∈ Finset.univ.biUnion S₂ := by rw [← hUeq]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨j₂, _, hp₂⟩
        by_cases hj : j = j₂
        · subst hj; exact hp₂
        · exfalso
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS₁' j)).1 hp)).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS₂' j₂)).1 hp₂)).1).2
          exact inInt_disjoint hH (fun h => hj (Subtype.ext h)) ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
      · intro hp
        have hmem : p ∈ Finset.univ.biUnion S₁ := by rw [hUeq]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨j₁, _, hp₁⟩
        by_cases hj : j = j₁
        · subst hj; exact hp₁
        · exfalso
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS₁' j₁)).1 hp₁)).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS₂' j)).1 hp)).1).2
          exact inInt_disjoint hH (fun h => hj (Subtype.ext h.symm)) ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hcop⟩
      rcases (Finset.mem_filter.mp hdD).2 with ⟨S, hS, hd_eq⟩
      refine ⟨fun j : Jp => S j.1, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · rcases Finset.mem_powersetCard.mp (hS j.1 j.2) with ⟨hSP, hScard⟩
        refine Finset.mem_powersetCard.mpr ⟨fun p hp => Finset.mem_filter.mpr ⟨hSP hp, ?_⟩, hScard⟩
        intro hpM
        have hp_pr := (Finset.mem_filter.mp (hSP hp)).2.1
        have hp_dvd_d : p ∣ d := by
          rw [hd_eq]
          exact dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ j.2)
        exact hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_d hpM)
      · rw [hd_eq]; exact Finset.prod_coe_sort Jp (fun j => ∏ p ∈ S j, p)
    · intro S _
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hJp_card]
      have hVprod : ∏ j : Jp, (V_j j.1) ^ J = V ^ J := by
        rw [Finset.prod_pow, Finset.prod_coe_sort Jp V_j]
      have hPprod : (∏ j : Jp, ∏ p ∈ S j, (1 : ℝ) / (p : ℝ)) =
          1 / ((∏ j : Jp, ∏ p ∈ S j, p : ℕ) : ℝ) := by
        simp_rw [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
      rw [hVprod, hPprod]; ring
  -- Bound each factor w_j j
  have hM_pf : (M_bad.primeFactors.card : ℝ) ≤ 8 * L + 6 := by
    have h1 := primeFactors_card_le_two_log hM_pos
    have h2 : Real.log (M_bad : ℝ) ≤ Real.log (16 * (H : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hM_le)
    have h3 : Real.log (16 * (H : ℝ) ^ 4) = Real.log 16 + 4 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
    have h16 : Real.log 16 ≤ 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    linarith only [h1, h2, h3, h16]
  have hw_bounds : ∀ j ∈ Jp, 0 ≤ w_j j ∧ w_j j ≤ 1 ∧
      1 - w_j j ≤ 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) := by
    intro j hj
    have hVj_p := hVj_pos j hj
    have hM_f : ∀ p ∈ P_j j, 0 ≤ (1 : ℝ) / (p : ℝ) ∧ (1 : ℝ) / (p : ℝ) ≤ Real.exp (-L ^ (ε / 8)) := by
      intro p hp
      have hp_in := (Finset.mem_filter.mp hp).2
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hgt : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
        have h1 : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) := by
          apply Real.exp_le_exp.mpr
          simpa [one_mul] using mul_le_mul_of_nonneg_right h2j (Real.rpow_nonneg hLpos.le _)
        linarith [hp_in.2.2.1]
      refine ⟨by positivity, ?_⟩
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hgt.le
    obtain ⟨hS0, hS1, hS2⟩ := powersetCard_sum_prod_bounds J
      (Finset.filter_subset (fun p : ℕ => ¬ p ∣ M_bad) (P_j j))
      (fun p => (1 : ℝ) / (p : ℝ)) (Real.exp_pos _).le hM_f
    set V'_j : ℝ := ∑ p ∈ P'_j j, (1 : ℝ) / (p : ℝ)
    set S_J : ℝ := (Nat.factorial J : ℝ) * ∑ T ∈ (P'_j j).powersetCard J, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)
    have hw_eq : w_j j = S_J / (V_j j) ^ J := by dsimp only [w_j, S_J]; ring
    have hV'_le : V'_j ≤ V_j j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hV_sub_V' : V_j j - V'_j ≤ (8 * L + 6) * Real.exp (-L ^ (ε / 8)) := by
      have hsdiff : ∑ p ∈ P_j j \ P'_j j, (1 : ℝ) / (p : ℝ) + V'_j = V_j j :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      have hsub_pf : P_j j \ P'_j j ⊆ M_bad.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpnot⟩
        have hp_pr := (Finset.mem_filter.mp hpP).2.1
        have hpdvd : p ∣ M_bad := by
          by_contra hnd; exact hpnot (Finset.mem_filter.mpr ⟨hpP, hnd⟩)
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd, by omega⟩
      have hsum_le : ∑ p ∈ P_j j \ P'_j j, (1 : ℝ) / (p : ℝ) ≤ (8 * L + 6) * Real.exp (-L ^ (ε / 8)) := by
        calc ∑ p ∈ P_j j \ P'_j j, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ P_j j \ P'_j j, Real.exp (-L ^ (ε / 8)) :=
              Finset.sum_le_sum fun p hp => (hM_f p (Finset.mem_sdiff.mp hp).1).2
          _ = ((P_j j \ P'_j j).card : ℝ) * Real.exp (-L ^ (ε / 8)) := by simp
          _ ≤ (M_bad.primeFactors.card : ℝ) * Real.exp (-L ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_pf) (Real.exp_pos _).le
          _ ≤ (8 * L + 6) * Real.exp (-L ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_right hM_pf (Real.exp_pos _).le
      linarith only [hsdiff, hsum_le]
    have hw_nn : 0 ≤ w_j j := by rw [hw_eq]; exact div_nonneg hS0 (pow_nonneg hVj_p.le J)
    have hw_le1 : w_j j ≤ 1 := by
      rw [hw_eq, div_le_one (pow_pos hVj_p J)]
      exact hS1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hV'_le J)
    have hw_sub : 1 - w_j j ≤ 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) := by
      have hpow_split : (V_j j) ^ J = (V_j j) * (V_j j) ^ (J - 1) := by
        have hJeq : J = (J - 1) + 1 := by omega
        conv_lhs => rw [hJeq, pow_succ']
      have hdiv_eq : 1 - w_j j = ((V_j j) ^ J - S_J) / (V_j j) ^ J := by
        rw [hw_eq]; field_simp [(pow_pos hVj_p J).ne']
      have hnum_le : (V_j j) ^ J - S_J ≤
          (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) * (V_j j) ^ (J - 1) := by
        have hstep : (J : ℝ) ^ 2 * Real.exp (-L ^ (ε / 8)) + (J : ℝ) * (V_j j - V'_j) ≤
            ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) := by
          have h1 := mul_le_mul_of_nonneg_left hV_sub_V' (Nat.cast_nonneg J)
          linarith only [h1]
        exact hS2.trans (mul_le_mul_of_nonneg_right hstep (pow_nonneg hVj_p.le _))
      rw [hdiv_eq]
      have hinv_le : (1 : ℝ) / V_j j ≤ 30 := by
        rw [div_le_iff₀ hVj_p]; linarith [hVj_lo j hj]
      calc ((V_j j) ^ J - S_J) / (V_j j) ^ J
          = ((V_j j) ^ J - S_J) / (V_j j * (V_j j) ^ (J - 1)) := by rw [hpow_split]
        _ ≤ ((((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) * (V_j j) ^ (J - 1)) /
              (V_j j * (V_j j) ^ (J - 1)) :=
            div_le_div_of_nonneg_right hnum_le (mul_nonneg hVj_p.le (pow_nonneg hVj_p.le _))
        _ = (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) * (1 / V_j j) := by
            field_simp [hVj_p.ne', (pow_pos hVj_p (J - 1)).ne']
        _ ≤ (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) * 30 :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) := by ring
    exact ⟨hw_nn, hw_le1, hw_sub⟩
  rw [hW_eq_prod]
  refine ⟨?_, ?_⟩
  · have hprod_le1 : ∏ j ∈ Jp, w_j j ≤ 1 := by
      calc ∏ j ∈ Jp, w_j j ≤ ∏ _j ∈ Jp, (1 : ℝ) :=
            prod_le_prod_nonneg (fun j hj => (hw_bounds j hj).1) (fun j hj => (hw_bounds j hj).2.1)
        _ = 1 := by simp
    linarith only [hprod_le1]
  · calc 1 - ∏ j ∈ Jp, w_j j
        ≤ ∑ j ∈ Jp, (1 - w_j j) :=
          one_sub_prod_le_sum Jp w_j fun j hj => ⟨(hw_bounds j hj).1, (hw_bounds j hj).2.1⟩
      _ ≤ ∑ _j ∈ Jp, (30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) :=
          Finset.sum_le_sum fun j hj => (hw_bounds j hj).2.2
      _ = (Jp.card : ℝ) * (30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) := by simp
      _ = 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) := by
          rw [hJp_card]; ring

private lemma inFiber_gcd_iff_coprime {H x y α : ℕ} (hH : 1 ≤ H) (hxH : Nat.Coprime x H)
    (hdvd : (H : ℤ) ∣ (y : ℤ) - (α : ℤ) * (x : ℤ)) :
    Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ)) = 1 ↔ Nat.Coprime x y := by
  have hH0 : (H : ℤ) ≠ 0 := by omega
  rcases hdvd with ⟨z, hz⟩
  have hdiv : ((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ) = z := by
    rw [hz, Int.mul_ediv_cancel_left _ hH0]
  rw [hdiv]
  have hy_eq : (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z := by linarith
  constructor
  · intro hg
    by_contra hnc
    set p := (Nat.gcd x y).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hnc
    have hp_x : p ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left x y)
    have hp_y : p ∣ y := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right x y)
    have hp_Hz : (p : ℤ) ∣ (H : ℤ) * z := by
      have : (H : ℤ) * z = (y : ℤ) - (α : ℤ) * (x : ℤ) := by linarith
      rw [this]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hp_y)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_x) _)
    have hp_copH : IsCoprime (p : ℤ) (H : ℤ) := (Nat.Coprime.coprime_dvd_left hp_x hxH).isCoprime
    have hp_z : (p : ℤ) ∣ z := hp_copH.dvd_of_dvd_mul_left hp_Hz
    have hp_g : p ∣ Int.gcd (x : ℤ) z :=
      Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hp_x) hp_z
    rw [hg] at hp_g
    exact hp_pr.not_dvd_one hp_g
  · intro hcop
    by_contra hng
    set p := (Int.gcd (x : ℤ) z).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hng
    have hp_g : p ∣ Int.gcd (x : ℤ) z := Nat.minFac_dvd _
    have hp_x : p ∣ x := by
      have h1 : (p : ℤ) ∣ (x : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr hp_g) (Int.gcd_dvd_left _ _)
      exact Int.natCast_dvd_natCast.mp h1
    have hp_z : (p : ℤ) ∣ z := dvd_trans (Int.natCast_dvd_natCast.mpr hp_g) (Int.gcd_dvd_right _ _)
    have hp_y : p ∣ y := by
      have h1 : (p : ℤ) ∣ (y : ℤ) := by
        rw [hy_eq]
        exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_x) _) (dvd_mul_of_dvd_right hp_z _)
      exact Int.natCast_dvd_natCast.mp h1
    exact hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_x hp_y)

open Classical in
private lemma activeProd_mul_prodCard {H k J b d : ℕ} {ε : ℝ}
    (_hH : 4 ≤ H) (_hk : 1 ≤ k) {Jp : Finset ℕ} (_hJp_card : Jp.card = k) (hb_le_H : b ≤ H) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    isActiveProd b → isProdCard J d → Nat.Coprime b d → isProdCard (J + 1) (b * d) := by
  intro L inInt P_j isActiveProd isProdCard ⟨f, hf, hb_eq⟩ ⟨S, hS, hd_eq⟩ hcop
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact Finset.prod_pos fun j hj => (hf j hj).1.pos
  refine ⟨fun j => insert (f j) (S j), fun j hj => ?_, ?_⟩
  · rcases Finset.mem_powersetCard.mp (hS j hj) with ⟨hSP, hScard⟩
    have hfj_dvd_b : f j ∣ b := by rw [hb_eq]; exact Finset.dvd_prod_of_mem f hj
    have hfj_le_H : f j ≤ H := (Nat.le_of_dvd hb_pos hfj_dvd_b).trans hb_le_H
    have hfj_mem : f j ∈ P_j j :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hf j hj).1.one_le, hfj_le_H⟩, hf j hj⟩
    have hfj_not : f j ∉ S j := by
      intro hmem
      have hfj_dvd_d : f j ∣ d := by
        rw [hd_eq]; exact dvd_trans (Finset.dvd_prod_of_mem id hmem) (Finset.dvd_prod_of_mem _ hj)
      exact (hf j hj).1.not_dvd_one (hcop ▸ Nat.dvd_gcd hfj_dvd_b hfj_dvd_d)
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hfj_mem hSP, ?_⟩
    rw [Finset.card_insert_of_notMem hfj_not, hScard]
  · rw [hb_eq, hd_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hfj_dvd_b : f j ∣ b := by rw [hb_eq]; exact Finset.dvd_prod_of_mem f hj
    have hfj_not : f j ∉ S j := by
      intro hmem
      have hfj_dvd_d : f j ∣ d := by
        rw [hd_eq]; exact dvd_trans (Finset.dvd_prod_of_mem id hmem) (Finset.dvd_prod_of_mem _ hj)
      exact (hf j hj).1.not_dvd_one (hcop ▸ Nat.dvd_gcd hfj_dvd_b hfj_dvd_d)
    rw [Finset.prod_insert hfj_not]

open Classical in
private lemma prodCard_div_activeProd {H k J c b : ℕ} {ε : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    isProdCard (J + 1) c → isActiveProd b → b ∣ c →
      isProdCard J (c / b) ∧ Nat.Coprime b (c / b) := by
  intro L inInt P_j isActiveProd isProdCard hc ⟨f, hf, hb_eq⟩ hbc
  obtain ⟨hsq_c, _, _, _, _⟩ := prodCard_props hH hk hJp_card hc
  rcases hc with ⟨S, hS, hc_eq⟩
  have hcop : Nat.Coprime b (c / b) := by
    have hmul : b * (c / b) = c := Nat.mul_div_cancel' hbc
    rw [← hmul] at hsq_c
    exact (Nat.squarefree_mul_iff.mp hsq_c).1
  have hfj_mem : ∀ j ∈ Jp, f j ∈ S j := by
    intro j hj
    have hfj_pr : (f j).Prime := (hf j hj).1
    have hfj_dvd_c : f j ∣ c := dvd_trans (by rw [hb_eq]; exact Finset.dvd_prod_of_mem f hj) hbc
    rw [hc_eq] at hfj_dvd_c
    rcases prime_dvd_finset_prod hfj_pr hfj_dvd_c with ⟨j', hj', hdvd'⟩
    rcases prime_dvd_finset_prod hfj_pr hdvd' with ⟨p, hpS, hp_dvd⟩
    have hp_pr := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j' hj')).1 hpS)).2.1
    have hp_eq : f j = p := (Nat.prime_dvd_prime_iff_eq hfj_pr hp_pr).mp hp_dvd
    have hj_eq : j = j' := by
      by_contra hne
      have h1 := hf j hj
      have h2 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j' hj')).1 hpS)).2
      rw [hp_eq] at h1
      exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
    subst hj_eq; rw [hp_eq]; exact hpS
  have hprod_eq : b * (∏ j ∈ Jp, ∏ p ∈ (S j).erase (f j), p) = c := by
    rw [hb_eq, hc_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => Finset.mul_prod_erase (S j) id (hfj_mem j hj)
  have hdiv_eq : c / b = ∏ j ∈ Jp, ∏ p ∈ (S j).erase (f j), p := by
    have hb_pos : 0 < b := by rw [hb_eq]; exact Finset.prod_pos fun j hj => (hf j hj).1.pos
    rw [← hprod_eq, Nat.mul_div_cancel_left _ hb_pos]
  refine ⟨⟨fun j => (S j).erase (f j), fun j hj => ?_, hdiv_eq⟩, hcop⟩
  rcases Finset.mem_powersetCard.mp (hS j hj) with ⟨hSP, hScard⟩
  refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hSP, ?_⟩
  rw [Finset.card_erase_of_mem (hfj_mem j hj), hScard]; omega

open Classical in
private lemma bijection_pairT_single_scale
    {H k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ε A₀ : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hD : 1 ≤ D)
    {η ψ : ℝ → ℝ}
    {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hY1 : 1 ≤ Y) (h4Y_le_H : 4 * Y ≤ H)
    (h2z : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) < (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
    (hV_pos : 0 < ∏ j ∈ Jp, ∑ p ∈ (Finset.Icc 1 H).filter (fun p => p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))), (1 : ℝ) / (p : ℝ))
    (β : ℕ → ℂ) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
      else 0
    let pairT : ℂ :=
      ∑ α ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let D_J_D := (Finset.Icc D (2 * D - 1)).filter (isProdCard J)
    ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
  intro L z inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber K_T f_D pairT isPrim D_J_D
  have : NeZero H := ⟨by omega⟩
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  -- Helper: coprimality of any prodCard with I_M
  have hcop_pc_IM : ∀ m₀ c m, isProdCard m₀ c → m ∈ I_M → Nat.Coprime c m := by
    intro m₀ c m hc hm
    refine coprime_of_lt_z_rough (fun p hp hpc => ?_) (Finset.mem_filter.mp hm).2.1
    rcases (prodCard_props hH hk hJp_card hc).2.2.2.1 p hp hpc with ⟨j, hj, hpP⟩
    exact inInt_lt_z hH hε0 hε1 (Finset.mem_range.mp (hJp_sub hj)) h2z (Finset.mem_filter.mp hpP).2
  -- Flatten LHS onto Cod and RHS onto Dom
  let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  let State := B_D ×ˢ C_set
  have hSf_sub : ∀ α, S_fiber α ⊆ State := by
    intro α u hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.mp hc with ⟨hc_dvd, hc_le, hc_pc⟩
    have hc_pos : 1 ≤ c :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc_dvd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hc_dvd).2)
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).1,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pc⟩⟩
  let Cod := (Finset.range H ×ˢ (State ×ˢ State)).filter (fun x =>
    let α := x.1; let u := x.2.1; let u' := x.2.2
    let d := Nat.gcd u.2 u'.2
    let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    u ∈ S_fiber α ∧ u' ∈ S_fiber α ∧
    (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
    (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv)
  let Dom := (((A_Y ×ˢ A_Y) ×ˢ (I_M ×ˢ I_M)) ×ˢ ((I_N ×ˢ I_N) ×ˢ D_J_D)).filter (fun x =>
    let a := x.1.1.1; let b := x.1.1.2; let m := x.1.2.1; let r := x.1.2.2
    let n := x.2.1.1; let s := x.2.1.2; let d := x.2.2
    isPrim a b m r n s ∧ Nat.Coprime d (a * b * n * s) ∧
    (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s)
  -- Rewrite LHS as sum over Cod
  have hLHS : ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ x ∈ Cod, ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
        star (f_D x.2.1) * K_T x.2.1 x.2.2 * f_D x.2.2 := by
    dsimp only [pairT, Cod]
    rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_product, ← mul_assoc]
    have h1 : ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α,
        ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
        ∑ u ∈ State, ∑ u' ∈ State,
          if u ∈ S_fiber α ∧ u' ∈ S_fiber α ∧
              (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
              (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y ∧
              D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * D ∧
              ((Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ))
          then ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
      have hsub1 : ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α,
          ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
          ∑ u ∈ State, ∑ u' ∈ State,
            if u ∈ S_fiber α ∧ u' ∈ S_fiber α then
              ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
        rw [← Finset.sum_subset (hSf_sub α) (fun u _ hu => by
          refine Finset.sum_eq_zero fun u' _ => ?_; simp only [hu, false_and, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (hSf_sub α) (fun u' _ hu' => by simp only [hu', and_false, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u' hu' => by simp only [hu, hu', and_self, ↓reduceIte]; ring
      rw [hsub1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      split_ifs with h1 h2 h3
      · rfl
      · have hzero : star (f_D u) * K_T u u' * f_D u' = 0 := by
          by_cases hfu : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N
          · by_cases hfu' : (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N
            · have hKT0 : K_T u u' = 0 := by
                dsimp only [K_T]; split_ifs with hKT
                · exfalso; exact h2 ⟨h1.1, h1.2, hfu.1, hfu.2, hfu'.1, hfu'.2, hKT⟩
                · rfl
              rw [hKT0, mul_zero, zero_mul]
            · have hf0 : f_D u' = 0 := by dsimp only [f_D]; simp only [hfu', ↓reduceIte]
              rw [hf0, mul_zero]
          · have hf0 : f_D u = 0 := by dsimp only [f_D]; simp only [hfu, ↓reduceIte]
            rw [hf0, star_zero, zero_mul, zero_mul]
        calc ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u'
            = ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') := by ring
          _ = 0 := by rw [hzero, mul_zero]
      · exfalso; exact h1 ⟨h3.1, h3.2.1⟩
      · rfl
    calc ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
        = ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α,
            ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = _ := h1
  -- Rewrite RHS as sum over Dom
  have hRHS :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0) =
      ∑ x ∈ Dom,
        ((η ((x.1.1.1 : ℝ) / (Y : ℝ)) * η ((x.1.1.2 : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius x.1.2.1 : ℝ) * (ArithmeticFunction.moebius x.1.2.2 : ℝ)) : ℂ) *
          β x.2.1.1 * star (β x.2.1.2) *
          H_min ((x.1.1.2 : ℤ) * x.1.2.1 * x.2.1.1 - (x.1.1.1 : ℤ) * x.1.2.2 * x.2.1.2) x.1.1.1 x.1.1.2 *
          ((((Nat.factorial J : ℝ) ^ k) / ((x.2.2 : ℝ) * V ^ J) : ℝ) : ℂ) := by
    symm
    dsimp only [Dom]
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hpr : isPrim a b m r n s
    · simp only [hpr, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hcd : Nat.Coprime d (a * b * n * s)
      · simp only [eq_true hcd, true_and, ↓reduceIte]
        by_cases hHd : (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s
        · simp only [hHd, ↓reduceIte]
        · simp only [hHd, ↓reduceIte]
          have hH0 : H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b = 0 := by
            dsimp only [H_min]; simp only [hHd, ↓reduceIte]
          rw [hH0, mul_zero, zero_mul]
      · simp only [eq_false hcd, false_and, ↓reduceIte, mul_zero]
    · simp only [hpr, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hLHS, hRHS]
  -- Define mutual inverse maps fwd : Dom → Cod and inv : Cod → Dom
  let fwd : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) := fun x =>
    let a := x.1.1.1; let b := x.1.1.2; let m := x.1.2.1; let r := x.1.2.2
    let n := x.2.1.1; let s := x.2.1.2; let d := x.2.2
    let c := b * d; let c' := a * d
    let v := (c * m, s); let v' := (c' * r, n)
    let α := ((s : ZMod H) * ((v.1 : ZMod H)⁻¹)).val
    (α, ((v, c), (v', c')))
  let inv : ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) := fun y =>
    let u := y.2.1; let u' := y.2.2
    let d := Nat.gcd u.2 u'.2
    let b := u.2 / d; let a := u'.2 / d
    let m := u.1.1 / u.2; let r := u'.1.1 / u'.2
    let s := u.1.2; let n := u'.1.2
    (((a, b), (m, r)), ((n, s), d))
  symm
  refine Finset.sum_nbij' fwd inv ?_ ?_ ?_ ?_ ?_
  · -- fwd maps Dom into Cod
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, hcop_d, hHdvd⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨hab, hmr⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
    rcases Finset.mem_product.mp hx2 with ⟨hns, hdD⟩
    rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
    rcases Finset.mem_filter.mp hdD with ⟨hdI, hd_pc⟩
    set a := x.1.1.1; set b := x.1.1.2; set m := x.1.2.1; set r := x.1.2.2
    set n := x.2.1.1; set s := x.2.1.2; set d := x.2.2
    set c := b * d; set c' := a * d
    set v : ℕ × ℕ := (c * m, s); set v' : ℕ × ℕ := (c' * r, n)
    set α : ℕ := ((s : ZMod H) * ((v.1 : ZMod H)⁻¹)).val
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hnI := Finset.mem_Ioc.mp hn
    have hsI := Finset.mem_Ioc.mp hs
    have hd_rng : D ≤ d ∧ d < 2 * D := by
      have := Finset.mem_Icc.mp hdI; omega
    have ha_copH : Nat.Coprime a H := (activeProd_props hH hε0 hε1 hk hJp (Finset.mem_filter.mp ha).2).2.1
    have hb_copH : Nat.Coprime b H := (activeProd_props hH hε0 hε1 hk hJp (Finset.mem_filter.mp hb).2).2.1
    have hd_copH : Nat.Coprime d H := (prodCard_props hH hk hJp_card hd_pc).2.1
    have hm_copH : Nat.Coprime m H := (Finset.mem_filter.mp hm).2.2
    have hr_copH : Nat.Coprime r H := (Finset.mem_filter.mp hr).2.2
    have hv1_copH : Nat.Coprime v.1 H := (hb_copH.mul_left hd_copH).mul_left hm_copH
    have hv'1_copH : Nat.Coprime v'.1 H := (ha_copH.mul_left hd_copH).mul_left hr_copH
    have hcop_da : Nat.Coprime d a :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) n) s) hcop_d
    have hcop_db : Nat.Coprime d b :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) n) s) hcop_d
    have hcop_dn : Nat.Coprime d n :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left n (a * b)) s) hcop_d
    have hcop_ds : Nat.Coprime d s :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_left s (a * b * n)) hcop_d
    have hc_pc : isProdCard (J + 1) c :=
      activeProd_mul_prodCard hH hk hJp_card (hbI.2.trans h4Y_le_H) (Finset.mem_filter.mp hb).2 hd_pc hcop_db.symm
    have hc'_pc : isProdCard (J + 1) c' :=
      activeProd_mul_prodCard hH hk hJp_card (haI.2.trans h4Y_le_H) (Finset.mem_filter.mp ha).2 hd_pc hcop_da.symm
    have hc_le : c ≤ 8 * D * Y := by
      calc b * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul hbI.2 hd_rng.2.le
        _ = 8 * D * Y := by ring
    have hc'_le : c' ≤ 8 * D * Y := by
      calc a * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul haI.2 hd_rng.2.le
        _ = 8 * D * Y := by ring
    have hc_pos : 0 < c := Nat.mul_pos (by omega) (by omega)
    have hc'_pos : 0 < c' := Nat.mul_pos (by omega) (by omega)
    have hv_BD : v ∈ B_D := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨hN01.trans hsI.1.le, hsI.2.trans hN2⟩⟩
      · calc D * Y * M = Y * D * M := by ring
          _ ≤ b * d * m := Nat.mul_le_mul (Nat.mul_le_mul hbI.1 hd_rng.1) (hM1.trans hmI.1.le)
      · calc b * d * m ≤ (4 * Y) * (2 * D) * (2 * M) :=
              Nat.mul_le_mul (Nat.mul_le_mul hbI.2 hd_rng.2.le) (hmI.2.trans hM2)
          _ = 16 * D * Y * M := by ring
    have hv'_BD : v' ∈ B_D := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨hN01.trans hnI.1.le, hnI.2.trans hN2⟩⟩
      · calc D * Y * M = Y * D * M := by ring
          _ ≤ a * d * r := Nat.mul_le_mul (Nat.mul_le_mul haI.1 hd_rng.1) (hM1.trans hrI.1.le)
      · calc a * d * r ≤ (4 * Y) * (2 * D) * (2 * M) :=
              Nat.mul_le_mul (Nat.mul_le_mul haI.2 hd_rng.2.le) (hrI.2.trans hM2)
          _ = 16 * D * Y * M := by ring
    have hα_lt : α < H := ZMod.val_lt _
    have hv_dvdH : (H : ℤ) ∣ (s : ℤ) - (α : ℤ) * (v.1 : ℤ) := by
      have hzmod : (((s : ℤ) - (α : ℤ) * (v.1 : ℤ) : ℤ) : ZMod H) = 0 := by
        push_cast
        have hval : ((α : ℕ) : ZMod H) = (s : ZMod H) * ((v.1 : ZMod H)⁻¹) := ZMod.natCast_zmod_val _
        rw [hval, mul_assoc, ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime v.1 H |>.mpr hv1_copH),
          mul_one, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ H).mp hzmod
    have hv'_dvdH : (H : ℤ) ∣ (n : ℤ) - (α : ℤ) * (v'.1 : ℤ) := by
      have hident : (v.1 : ℤ) * ((n : ℤ) - (α : ℤ) * (v'.1 : ℤ)) =
          (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) + (v'.1 : ℤ) * ((s : ℤ) - (α : ℤ) * (v.1 : ℤ)) := by
        dsimp only [v, v', c, c']; push_cast; ring
      have hdvd_prod : (H : ℤ) ∣ (v.1 : ℤ) * ((n : ℤ) - (α : ℤ) * (v'.1 : ℤ)) := by
        rw [hident]
        exact dvd_add (dvd_mul_of_dvd_right hHdvd _) (dvd_mul_of_dvd_right hv_dvdH _)
      exact hv1_copH.symm.isCoprime.dvd_of_dvd_mul_left hdvd_prod
    have hv_fib : inFiber α v := by
      refine ⟨hv_dvdH, (inFiber_gcd_iff_coprime (by omega) hv1_copH hv_dvdH).mpr ?_⟩
      exact (hpr.2.1.mul_left hcop_ds).mul_left hpr.2.2.2.1
    have hv'_fib : inFiber α v' := by
      refine ⟨hv'_dvdH, (inFiber_gcd_iff_coprime (by omega) hv'1_copH hv'_dvdH).mpr ?_⟩
      exact (hpr.2.2.1.mul_left hcop_dn).mul_left hpr.2.2.2.2
    have hu_sf : (v, c) ∈ S_fiber α := by
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_BD, hv_fib⟩,
        Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c m, ?_⟩,
          hc_le, hc_pc⟩, rfl⟩⟩
      exact Nat.ne_of_gt (Nat.mul_pos hc_pos (by omega))
    have hu'_sf : (v', c') ∈ S_fiber α := by
      refine Finset.mem_biUnion.mpr ⟨v', Finset.mem_filter.mpr ⟨hv'_BD, hv'_fib⟩,
        Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c' r, ?_⟩,
          hc'_le, hc'_pc⟩, rfl⟩⟩
      exact Nat.ne_of_gt (Nat.mul_pos hc'_pos (by omega))
    have hgcd_cc' : Nat.gcd c c' = d := by
      dsimp only [c, c']
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    have hdet_eq : (v.1 : ℤ) * (v'.2 : ℤ) - (v.2 : ℤ) * (v'.1 : ℤ) =
        (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by
      dsimp only [v, v', c, c']; push_cast; ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hα_lt,
      Finset.mem_product.mpr ⟨hSf_sub α hu_sf, hSf_sub α hu'_sf⟩⟩, ?_⟩
    dsimp only [fwd]
    refine ⟨hu_sf, hu'_sf, ?_, hs, ?_, hn, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hc_pos]; exact hm
    · rw [Nat.mul_div_cancel_left _ hc'_pos]; exact hr
    · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact hb
    · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact ha
    · rw [hgcd_cc']; exact hd_rng.1
    · rw [hgcd_cc']; exact hd_rng.2
    · rw [hgcd_cc', hdet_eq]; exact dvd_mul_right _ _
  · -- inv maps Cod into Dom
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, hu_sf, hu'_sf, hm, hs, hr, hn, hb, ha, hd1, hd2, hd_det⟩
    rcases Finset.mem_biUnion.mp hu_sf with ⟨v₀, hv₀, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c₀, hc₀, hu_eq⟩
    rcases Finset.mem_biUnion.mp hu'_sf with ⟨v'₀, hv'₀, hu'_img⟩
    rcases Finset.mem_image.mp hu'_img with ⟨c'₀, hc'₀, hu'_eq⟩
    have hv_eq : y.2.1.1 = v₀ := congrArg Prod.fst hu_eq.symm
    have hc_eq : y.2.1.2 = c₀ := congrArg Prod.snd hu_eq.symm
    have hv'_eq : y.2.2.1 = v'₀ := congrArg Prod.fst hu'_eq.symm
    have hc'_eq : y.2.2.2 = c'₀ := congrArg Prod.snd hu'_eq.symm
    set α := y.1; set u := y.2.1; set u' := y.2.2
    set d := Nat.gcd u.2 u'.2
    set b := u.2 / d; set a := u'.2 / d
    set m := u.1.1 / u.2; set r := u'.1.1 / u'.2
    set s := u.1.2; set n := u'.1.2
    have hc_dvd_v1 : u.2 ∣ u.1.1 := by
      rw [hv_eq, hc_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc₀).1).1
    have hc'_dvd_v'1 : u'.2 ∣ u'.1.1 := by
      rw [hv'_eq, hc'_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc'₀).1).1
    have hc_pc : isProdCard (J + 1) u.2 := by rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
    have hc'_pc : isProdCard (J + 1) u'.2 := by rw [hc'_eq]; exact (Finset.mem_filter.mp hc'₀).2.2
    have hu_fib : inFiber α u.1 := by rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2
    have hu'_fib : inFiber α u'.1 := by rw [hv'_eq]; exact (Finset.mem_filter.mp hv'₀).2
    have hd_pos : 0 < d := by omega
    have hcop_ab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
    have hb_dvd_c : b ∣ u.2 := ⟨d, (Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)).symm⟩
    have ha_dvd_c' : a ∣ u'.2 := ⟨d, (Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)).symm⟩
    have hb_pos : 0 < b := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1; omega
    have ha_pos : 0 < a := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
    have hcb_eq : u.2 / b = d := by
      have h1 : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)
      rw [← h1, Nat.mul_div_cancel_left _ hb_pos]
    have hc'a_eq : u'.2 / a = d := by
      have h1 : a * d = u'.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)
      rw [← h1, Nat.mul_div_cancel_left _ ha_pos]
    obtain ⟨hd_pc, hcop_bd⟩ := prodCard_div_activeProd hH hk hJp_card hc_pc (Finset.mem_filter.mp hb).2 hb_dvd_c
    rw [hcb_eq] at hd_pc hcop_bd
    obtain ⟨_, hcop_ad⟩ := prodCard_div_activeProd hH hk hJp_card hc'_pc (Finset.mem_filter.mp ha).2 ha_dvd_c'
    rw [hc'a_eq] at hcop_ad
    have hu1_eq : u.1.1 = b * d * m := by
      calc u.1.1 = u.2 * m := (Nat.mul_div_cancel' hc_dvd_v1).symm
        _ = b * d * m := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)]
    have hu'1_eq : u'.1.1 = a * d * r := by
      calc u'.1.1 = u'.2 * r := (Nat.mul_div_cancel' hc'_dvd_v'1).symm
        _ = a * d * r := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)]
    have hu1_copH : Nat.Coprime u.1.1 H := by
      rw [← Nat.mul_div_cancel' hc_dvd_v1]
      exact (prodCard_props hH hk hJp_card hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
    have hu'1_copH : Nat.Coprime u'.1.1 H := by
      rw [← Nat.mul_div_cancel' hc'_dvd_v'1]
      exact (prodCard_props hH hk hJp_card hc'_pc).2.1.mul_left (Finset.mem_filter.mp hr).2.2
    have hcop_u1s : Nat.Coprime (b * d * m) s := by
      rw [← hu1_eq]; exact (inFiber_gcd_iff_coprime (by omega) hu1_copH hu_fib.1).mp hu_fib.2
    have hcop_u'1n : Nat.Coprime (a * d * r) n := by
      rw [← hu'1_eq]; exact (inFiber_gcd_iff_coprime (by omega) hu'1_copH hu'_fib.1).mp hu'_fib.2
    have hcop_bs : Nat.Coprime b s := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right b d) m) hcop_u1s
    have hcop_ds : Nat.Coprime d s := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d b) m) hcop_u1s
    have hcop_ms : Nat.Coprime m s := Nat.Coprime.coprime_dvd_left (dvd_mul_left m (b * d)) hcop_u1s
    have hcop_an : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a d) r) hcop_u'1n
    have hcop_dn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d a) r) hcop_u'1n
    have hcop_rn : Nat.Coprime r n := Nat.Coprime.coprime_dvd_left (dvd_mul_left r (a * d)) hcop_u'1n
    have hHdvd : (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s := by
      have hdet_dvdH : (H : ℤ) ∣ (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) := by
        have hident : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
            (u.1.1 : ℤ) * ((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) -
            ((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) * (u'.1.1 : ℤ) := by ring
        rw [hident]
        exact dvd_sub (dvd_mul_of_dvd_right hu'_fib.1 _) (dvd_mul_of_dvd_left hu_fib.1 _)
      have hdet_fac : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
          (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by
        rw [hu1_eq, hu'1_eq]; dsimp only [n, s]; push_cast; ring
      rw [hdet_fac] at hdet_dvdH
      exact (prodCard_props hH hk hJp_card hd_pc).2.1.symm.isCoprime.dvd_of_dvd_mul_left hdet_dvdH
    have hd_mem : d ∈ D_J_D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, by omega⟩, hd_pc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hm, hr⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hn, hs⟩, hd_mem⟩⟩, ?_⟩
    exact ⟨⟨hcop_ab, hcop_bs, hcop_an, hcop_ms, hcop_rn⟩,
      ((hcop_ad.symm.mul_right hcop_bd.symm).mul_right hcop_dn).mul_right hcop_ds, hHdvd⟩
  · -- inv (fwd x) = x
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, _, _⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1).1).1).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1).1).2).1
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx2).2).1
    have hd_pos : 0 < x.2.2 := by omega
    have hbd_pos : 0 < x.1.1.2 * x.2.2 := Nat.mul_pos (by omega) hd_pos
    have had_pos : 0 < x.1.1.1 * x.2.2 := Nat.mul_pos (by omega) hd_pos
    have hgcd : Nat.gcd (x.1.1.2 * x.2.2) (x.1.1.1 * x.2.2) = x.2.2 := by
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    dsimp only [inv, fwd]
    rw [hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos,
      Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos]
  · -- fwd (inv y) = y
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, hu_sf, hu'_sf, hm, _, _, _, _, _, _, _, _⟩
    have hα_lt : y.1 < H := Finset.mem_range.mp (Finset.mem_product.mp hyP).1
    rcases Finset.mem_biUnion.mp hu_sf with ⟨v₀, hv₀, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c₀, hc₀, hu_eq⟩
    rcases Finset.mem_biUnion.mp hu'_sf with ⟨v'₀, hv'₀, hu'_img⟩
    rcases Finset.mem_image.mp hu'_img with ⟨c'₀, hc'₀, hu'_eq⟩
    have hv_eq : y.2.1.1 = v₀ := congrArg Prod.fst hu_eq.symm
    have hc_eq : y.2.1.2 = c₀ := congrArg Prod.snd hu_eq.symm
    have hv'_eq : y.2.2.1 = v'₀ := congrArg Prod.fst hu'_eq.symm
    have hc'_eq : y.2.2.2 = c'₀ := congrArg Prod.snd hu'_eq.symm
    have hc_dvd : y.2.1.2 ∣ y.2.1.1.1 := by
      rw [hv_eq, hc_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc₀).1).1
    have hc'_dvd : y.2.2.2 ∣ y.2.2.1.1 := by
      rw [hv'_eq, hc'_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc'₀).1).1
    have hu_c : (y.2.1.2 / Nat.gcd y.2.1.2 y.2.2.2) * Nat.gcd y.2.1.2 y.2.2.2 = y.2.1.2 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hu'_c : (y.2.2.2 / Nat.gcd y.2.1.2 y.2.2.2) * Nat.gcd y.2.1.2 y.2.2.2 = y.2.2.2 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hu_v1 : y.2.1.2 * (y.2.1.1.1 / y.2.1.2) = y.2.1.1.1 := Nat.mul_div_cancel' hc_dvd
    have hu'_v1 : y.2.2.2 * (y.2.2.1.1 / y.2.2.2) = y.2.2.1.1 := Nat.mul_div_cancel' hc'_dvd
    have hu1_copH : Nat.Coprime y.2.1.1.1 H := by
      rw [← hu_v1]
      have hc_pc : isProdCard (J + 1) y.2.1.2 := by rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
      exact (prodCard_props hH hk hJp_card hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
    have hα_eq : ((y.2.1.1.2 : ZMod H) * ((y.2.1.1.1 : ZMod H)⁻¹)).val = y.1 := by
      have hu_dvdH : (H : ℤ) ∣ (y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) := by
        rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2.1
      have hz0 : (((y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) : ℤ) : ZMod H) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ H).mpr hu_dvdH
      push_cast at hz0
      have hseq : (y.2.1.1.2 : ZMod H) = (y.1 : ZMod H) * (y.2.1.1.1 : ZMod H) := sub_eq_zero.mp hz0
      rw [hseq, mul_assoc, ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.mpr hu1_copH),
        mul_one, ZMod.val_natCast_of_lt hα_lt]
    dsimp only [fwd, inv]
    rw [hu_c, hu'_c, hu_v1, hu'_v1, hα_eq]
  · -- Term equality on Dom
    rintro ⟨⟨⟨a, b⟩, ⟨m, r⟩⟩, ⟨⟨n, s⟩, d⟩⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, _, _⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨hab, hmr⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
    rcases Finset.mem_product.mp hx2 with ⟨hns, hdD⟩
    rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
    rcases Finset.mem_filter.mp hdD with ⟨hdI, _⟩
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hdI' := Finset.mem_Icc.mp hdI
    dsimp only at haI hbI hdI'
    have hd_rng : D ≤ d ∧ d < 2 * D := by omega
    have hd_pos : 0 < d := by omega
    have hbd_pos : 0 < b * d := Nat.mul_pos (by omega) hd_pos
    have had_pos : 0 < a * d := Nat.mul_pos (by omega) hd_pos
    have hgcd : Nat.gcd (b * d) (a * d) = d := by
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    have hdet : ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) =
        (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by push_cast; ring
    have hdet_div : (((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ)) / (d : ℤ) =
        (b : ℤ) * m * n - (a : ℤ) * r * s := by
      rw [hdet, Int.mul_ediv_cancel_left _ (by omega)]
    dsimp only [fwd, f_D, K_T]
    rw [Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos,
      hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos, hdet_div]
    have hKT_cond : b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) :=
      ⟨hb, ha, hd_rng.1, hd_rng.2, hdet ▸ dvd_mul_right _ _⟩
    simp only [hm, hs, hr, hn, hKT_cond, and_self, ↓reduceIte, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have hscalar :
        (V ^ 2 / (D : ℝ)) * κ_J * ((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ))) =
        ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) := by
      dsimp only [κ_J]
      have hfac : (Nat.factorial (J + 1) : ℝ) ^ k = ((J + 1 : ℝ) ^ k) * ((Nat.factorial J : ℝ) ^ k) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; rfl
      have hVpow : V ^ (J + 1) = V ^ J * V := pow_succ V J
      have hJ1_ne : ((J + 1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by positivity)
      have hV_ne : V ≠ 0 := hV_pos.ne'
      have hVJ_ne : V ^ J ≠ 0 := pow_ne_zero _ hV_ne
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hD_ne : (D : ℝ) ≠ 0 := hDpos.ne'
      rw [hfac, hVpow]
      field_simp [hJ1_ne, hV_ne, hVJ_ne, hd_ne, hD_ne]
    have hscalarC :
        ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
          (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ) =
        ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hscalar]
    -- Align the real/complex product factors cleanly
    have hrew_r :
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) =
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
          (η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hrew_r]
    calc
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
          β n * (starRingEnd ℂ) (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
          ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          = ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) *
              ((η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ) *
                ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ((ArithmeticFunction.moebius r : ℝ) : ℂ) *
                β n * (starRingEnd ℂ) (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) := by
            push_cast; ring
      _ = (((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
              (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ)) *
              ((η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ) *
                ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ((ArithmeticFunction.moebius r : ℝ) : ℂ) *
                β n * (starRingEnd ℂ) (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) := by
            rw [← hscalarC]
      _ = _ := by ring

open Classical in
private lemma lemma93_dyadic_sum_bound
    {H k J M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {ε A₀ : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    {η ψ : ℝ → ℝ}
    {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hN2_le_H : N₂ ≤ H)
    (hY1 : 1 ≤ Y) (h4Y_le_H : 4 * Y ≤ H)
    (h2z : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) < (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
    (hVj_lo : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤
      ∑ p ∈ (Finset.Icc 1 H).filter (fun p => p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))), (1 : ℝ) / (p : ℝ))
    (β : ℕ → ℂ) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let pairT_of := fun (D : ℕ) =>
      let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
      let S_fiber := fun (α : ℕ) =>
        (B_D.filter (inFiber α)).biUnion (fun v =>
          (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
            (fun c => (v, c)))
      let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
        if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
          (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
            η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
            H_min (detv / (d : ℤ)) a b
        else 0
      let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
        if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
          ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
        else 0
      ∑ α ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let S_Y_min_prim : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        else 0
    let S_Y_abs_prim : ℝ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0
    A_Y.Nonempty →
      let DyadicR := (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
        (fun r => Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ ((2 ^ r : ℕ) : ℝ))
      ‖S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)‖ ≤
        30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) * S_Y_abs_prim := by
  intro L z inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J inFiber
    pairT_of isPrim S_Y_min_prim S_Y_abs_prim hAY_ne DyadicR
  rcases Finset.mem_powersetCard.mp hJp with ⟨_, hJp_card⟩
  have hV_pos : 0 < V := Finset.prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hVj_lo j hj)
  let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCard J)
  -- Partition D_J across r ∈ DyadicR
  have hpart_DJ : ∀ M_bad : ℕ,
      (∑ r ∈ DyadicR, ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
          (fun d => Nat.Coprime d M_bad), ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) =
      ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
        ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
    intro M_bad
    let piece := fun r : ℕ => ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
      (fun d => Nat.Coprime d M_bad)
    have hdisj : Set.PairwiseDisjoint (DyadicR : Set ℕ) piece := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun, piece]
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1).1
      have h2r1 : 1 ≤ 2 ^ r₁ := Nat.one_le_pow r₁ 2 (by norm_num)
      have h2r2 : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by norm_num)
      have hlt1 : d < 2 ^ (r₁ + 1) := by rw [pow_succ']; omega
      have hlt2 : d < 2 ^ (r₂ + 1) := by rw [pow_succ']; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, piece,
      DyadicR, D_J]
    constructor
    · rintro ⟨r, _, ⟨⟨hd1, _⟩, hd_pc⟩, hcop⟩
      obtain ⟨_, hd_le⟩ := prodCard_bounds_of_nonempty hH hk hJp_card hAY_ne hd_pc
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      exact ⟨⟨⟨by omega, hd_le⟩, hd_pc⟩, hcop⟩
    · rintro ⟨⟨⟨hd1, hd2⟩, hd_pc⟩, hcop⟩
      obtain ⟨hd_ge, _⟩ := prodCard_bounds_of_nonempty hH hk hJp_card hAY_ne hd_pc
      refine ⟨Nat.log 2 d, ⟨Nat.lt_succ_of_le (Nat.log_mono_right hd2), ?_⟩, ⟨⟨?_, ?_⟩, hd_pc⟩, hcop⟩
      · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        have hltr : (d : ℝ) < 2 * ((2 ^ Nat.log 2 d : ℕ) : ℝ) := by
          have : d < 2 * 2 ^ Nat.log 2 d := by rw [← pow_succ']; exact hlt
          exact_mod_cast this
        linarith only [hd_ge, hltr]
      · exact Nat.pow_log_le_self 2 (by omega)
      · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        rw [pow_succ'] at hlt; omega
  -- Sum bijection_pairT_single_scale over r ∈ DyadicR
  have hsum_pairT :
      (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
    have hstep :
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) =
        ∑ r ∈ DyadicR, ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r' ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          if isPrim a b m r' n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r' : ℝ)) : ℂ) *
              β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r' * s) a b *
              ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
                (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0 :=
      Finset.sum_congr rfl fun r _ =>
        bijection_pairT_single_scale hH hε0 hε1 hk (Nat.one_le_pow r 2 (by norm_num)) hJp
          hM1 hM2 hN01 hN2 hY1 h4Y_le_H h2z hV_pos β
    rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hpr : isPrim a b m r' n s
    · simp only [hpr, ↓reduceIte, ← Finset.mul_sum, hpart_DJ]
    · simp only [hpr, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum_pairT]
  dsimp only [S_Y_min_prim, S_Y_abs_prim]
  simp_rw [← Finset.sum_sub_distrib]
  have htri :
      ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
              β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          else 0) -
         (if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
              β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
              ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0))‖ ≤
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ‖(if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
              β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          else 0) -
         (if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
              β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
              ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  refine htri.trans ?_
  set errC : ℝ := 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))
  have hmul_sum : errC * ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if isPrim a b m r n s then
        ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
          β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        errC * (if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0) := by
    simp_rw [Finset.mul_sum]
  rw [hmul_sum]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
  by_cases hpr : isPrim a b m r n s
  · simp only [hpr, ↓reduceIte]
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hnI := Finset.mem_Ioc.mp hn
    have hsI := Finset.mem_Ioc.mp hs
    have hM_pos : 1 ≤ a * b * n * s :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hM_le : a * b * n * s ≤ 16 * H ^ 4 := by
      have haH : a ≤ H := haI.2.trans h4Y_le_H
      have hbH : b ≤ H := hbI.2.trans h4Y_le_H
      have hnH : n ≤ H := hnI.2.trans hN2_le_H
      have hsH : s ≤ H := hsI.2.trans hN2_le_H
      calc a * b * n * s ≤ H * H * H * H :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul haH hbH) hnH) hsH
        _ ≤ 16 * H ^ 4 := by ring_nf; omega
    obtain ⟨h0, h1⟩ := primeList_union_bound hH hk hJ hM_pos hM_le hJp_card hVj_lo hAY_ne
    set W_real : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
      ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
    have hW_cast :
        (∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
          ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) = (W_real : ℂ) := by
      dsimp only [W_real]; rw [Complex.ofReal_sum]
    set Z : ℂ := ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
      β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
    rw [hW_cast, show Z - Z * (W_real : ℂ) = ((1 - W_real : ℝ) : ℂ) * Z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg Z)
  · simp only [hpr, ↓reduceIte, sub_self, norm_zero, mul_zero, le_rfl]

/-! ### Section 5C: Unique-`c` Fiber Lifting & Block-Diagonal Spectral Reduction (`pairA_D_le_of_TR`) -/

open Classical in
private lemma unique_c_in_fiber_of_rough
    {H k J x c₀ c : ℕ} {ε : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k)
    {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (h2z : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) < (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    c₀ ∣ x → c ∣ x → isProdCard (J + 1) c₀ → isProdCard (J + 1) c →
      (x / c₀ = 1 ∨ z < ((x / c₀).minFac : ℝ)) → c = c₀ := by
  intro L z inInt P_j isProdCard hc₀_dvd hc_dvd hc₀_pc hc_pc hm₀
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  obtain ⟨hsq0, _, hcard0, _, _⟩ := prodCard_props (ε := ε) hH hk hJp_card hc₀_pc
  obtain ⟨hsq, _, hcard, hpf_c, _⟩ := prodCard_props (ε := ε) hH hk hJp_card hc_pc
  have hc_lt_z : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) < z := by
    intro p hp hpc
    rcases hpf_c p hp hpc with ⟨j, hj, hpP⟩
    exact inInt_lt_z hH hε0 hε1 (Finset.mem_range.mp (hJp_sub hj)) h2z (Finset.mem_filter.mp hpP).2
  have hcop : Nat.Coprime c (x / c₀) := coprime_of_lt_z_rough hc_lt_z hm₀
  have hc_dvd_c₀ : c ∣ c₀ := by
    have hmul : c ∣ c₀ * (x / c₀) := by rwa [Nat.mul_div_cancel' hc₀_dvd]
    exact hcop.dvd_of_dvd_mul_right hmul
  have hsub_pf : c.primeFactors ⊆ c₀.primeFactors := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_c, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_c hc_dvd_c₀, hsq0.ne_zero⟩
  have hpf_eq : c.primeFactors = c₀.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub_pf (by rw [hcard, hcard0])
  rcases hc_dvd_c₀ with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_contra hq_ne
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hsq0.ne_zero hq
    set p := q.minFac
    have hp_pr : p.Prime := Nat.minFac_prime hq_ne
    have hp_q : p ∣ q := Nat.minFac_dvd q
    have hp_c₀ : p ∈ c₀.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_pr, hq ▸ dvd_mul_of_dvd_right hp_q c, hsq0.ne_zero⟩
    rw [← hpf_eq] at hp_c₀
    have hp_c : p ∣ c := (Nat.mem_primeFactors.mp hp_c₀).2.1
    have hpsq : p * p ∣ c₀ := by rw [hq]; exact mul_dvd_mul hp_c hp_q
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsq0 p hpsq))
  rw [hq, hq1, mul_one]

open Classical in
private lemma KA_herm {J k D Y : ℕ} {V : ℝ} {η : ℝ → ℝ}
    (_hD : 1 ≤ D)
    {A_Y : Finset ℕ}
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
    {goodState : ℕ → ℝ → Prop} [∀ c r, Decidable (goodState c r)] {r_fib : (ℕ × ℕ) → ℝ}
    (u u' : (ℕ × ℕ) × ℕ) :
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState u.2 (r_fib u.1) ∧ goodState u'.2 (r_fib u'.1) then K_T u u' else 0
    K_A u' u = star (K_A u u') := by
  intro K_T K_A
  dsimp only [K_A, K_T]
  by_cases hg : goodState u.2 (r_fib u.1) ∧ goodState u'.2 (r_fib u'.1)
  · simp only [hg.1, hg.2, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      dsimp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ A_Y ∧ u'.2 / d ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hd0 : (d : ℤ) ≠ 0 := by have := hcond.2.2.1; omega
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := by
        rcases hcond.2.2.2.2 with ⟨w, hw⟩
        rw [hw, show -((d : ℤ) * w) = (d : ℤ) * (-w) by ring,
          Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0]
      rw [hdiv_neg, hHmin_symm (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ A_Y ∧ u.2 / d ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodState u'.2 (r_fib u'.1) ∧ goodState u.2 (r_fib u.1)) :=
      fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

open Classical in
private lemma sum_normSqF_le
    {H k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ε C_β : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (_hCβ : 0 < C_β)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k)
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (_hY1 : 1 ≤ Y) (_hD1 : 1 ≤ D)
    (hV_pos : 0 < ∏ j ∈ Jp, ∑ p ∈ (Finset.Icc 1 H).filter (fun p =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))), (1 : ℝ) / (p : ℝ))
    {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_β) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
      else 0
    ∑ α ∈ Finset.range H, (κ_J * ∑ u ∈ S_fiber α, ‖f_D u‖ ^ 2) ≤
      8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β) := by
  intro L z inInt P_j V_j V isProdCard I_M I_N κ_J B_D inFiber S_fiber f_D
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2β : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  let Active := (Finset.range H).sigma fun α =>
    (S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)
  have hsum_le_card :
      ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, ‖f_D u‖ ^ 2 ≤
        (Active.card : ℝ) * L ^ (2 * C_β) := by
    have hsplit : ∀ α ∈ Finset.range H,
        ∑ u ∈ S_fiber α, ‖f_D u‖ ^ 2 ≤
          (((S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ) * L ^ (2 * C_β) := by
      intro α _
      rw [← Finset.sum_filter_add_sum_filter_not (S_fiber α) (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)]
      have hzero : ∑ u ∈ (S_fiber α).filter (fun u => ¬ ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)),
          ‖f_D u‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnot := (Finset.mem_filter.mp hu).2
        dsimp only [f_D]
        simp only [hnot, ↓reduceIte, norm_zero, sq, mul_zero]
      rw [hzero, add_zero]
      calc ∑ u ∈ (S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N), ‖f_D u‖ ^ 2
          ≤ ∑ _u ∈ (S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N), L ^ (2 * C_β) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hcond := (Finset.mem_filter.mp hu).2
            dsimp only [f_D]
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |(ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ)| * ‖β u.1.2‖ ≤ 1 * L ^ C_β :=
              mul_le_mul (abs_moebius_real_le_one _) (hβ u.1.2) (norm_nonneg _) zero_le_one
            rw [one_mul] at h1
            calc (|(ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ)| * ‖β u.1.2‖) ^ 2
                ≤ (L ^ C_β) ^ 2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h1 2
              _ = L ^ (2 * C_β) := hL2β
        _ = (((S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ) * L ^ (2 * C_β) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, ‖f_D u‖ ^ 2
        ≤ ∑ α ∈ Finset.range H,
            (((S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ) * L ^ (2 * C_β) :=
          Finset.sum_le_sum hsplit
      _ = (∑ α ∈ Finset.range H,
            (((S_fiber α).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ)) * L ^ (2 * C_β) :=
          (Finset.sum_mul _ _ _).symm
      _ = (Active.card : ℝ) * L ^ (2 * C_β) := by
          dsimp only [Active]; rw [Finset.card_sigma, Nat.cast_sum]
  -- Inject Active into C_set ×ˢ (I_M ×ˢ I_N)
  have hActive_card : Active.card ≤ C_set.card * (I_M.card * I_N.card) := by
    rw [← Finset.card_product, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => (x.2.2, (x.2.1.1 / x.2.2, x.2.1.2))) ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hu_filt⟩
      rcases Finset.mem_filter.mp hu_filt with ⟨hu_S, hm_in, hn_in⟩
      rcases Finset.mem_biUnion.mp hu_S with ⟨v, _, hu_img⟩
      rcases Finset.mem_image.mp hu_img with ⟨c, hc_filt, hvc⟩
      rcases Finset.mem_filter.mp hc_filt with ⟨hc_div, hc_le, hc_pc⟩
      have hc_pos : 1 ≤ c := Nat.pos_of_mem_divisors hc_div
      have hxu : x.2 = (v, c) := hvc.symm
      dsimp only
      rw [hxu]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pc⟩,
        Finset.mem_product.mpr ⟨by simpa [hxu] using hm_in, by simpa [hxu] using hn_in⟩⟩
    · intro x hx y hy hxy
      have hc_eq : x.2.2 = y.2.2 := congrArg Prod.fst hxy
      have hm_eq : x.2.1.1 / x.2.2 = y.2.1.1 / y.2.2 := congrArg (fun p => p.2.1) hxy
      have hv2_eq : x.2.1.2 = y.2.1.2 := congrArg (fun p => p.2.2) hxy
      rcases Finset.mem_sigma.mp hx with ⟨hxα, hxu_filt⟩
      rcases Finset.mem_sigma.mp hy with ⟨hyα, hyu_filt⟩
      rcases Finset.mem_filter.mp hxu_filt with ⟨hxu_S, hxm_in, _⟩
      rcases Finset.mem_filter.mp hyu_filt with ⟨hyu_S, _, _⟩
      rcases Finset.mem_biUnion.mp hxu_S with ⟨vx, hvx_fib, hvx_img⟩
      rcases Finset.mem_biUnion.mp hyu_S with ⟨vy, hvy_fib, hvy_img⟩
      rcases Finset.mem_image.mp hvx_img with ⟨cx, hcx_filt, hvx_eq⟩
      rcases Finset.mem_image.mp hvy_img with ⟨cy, hcy_filt, hvy_eq⟩
      have hcx_dvd : x.2.2 ∣ x.2.1.1 := by
        rw [← hvx_eq]; exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hcx_filt).1
      have hcy_dvd : y.2.2 ∣ y.2.1.1 := by
        rw [← hvy_eq]; exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hcy_filt).1
      have hv1_eq : x.2.1.1 = y.2.1.1 := by
        calc x.2.1.1 = x.2.2 * (x.2.1.1 / x.2.2) := (Nat.mul_div_cancel' hcx_dvd).symm
          _ = y.2.2 * (y.2.1.1 / y.2.2) := by rw [hm_eq, hc_eq]
          _ = y.2.1.1 := Nat.mul_div_cancel' hcy_dvd
      have hu_eq : x.2 = y.2 := Prod.ext (Prod.ext hv1_eq hv2_eq) hc_eq
      -- Unique α ∈ range H because Nat.Coprime x.2.1.1 H
      have hcop_cxH : Nat.Coprime x.2.2 H := by
        have hpc := (Finset.mem_filter.mp hcx_filt).2.2
        rw [← hvx_eq]
        exact (prodCard_props (ε := ε) hH hk hJp_card hpc).2.1
      have hcop_mH : Nat.Coprime (x.2.1.1 / x.2.2) H := (Finset.mem_filter.mp hxm_in).2.2
      have hcop_v1H : Nat.Coprime x.2.1.1 H := by
        rw [← Nat.mul_div_cancel' hcx_dvd]
        exact hcop_cxH.mul_left hcop_mH
      have hdvd_x : (H : ℤ) ∣ (x.2.1.2 : ℤ) - (x.1 : ℤ) * (x.2.1.1 : ℤ) := by
        have h := (Finset.mem_filter.mp hvx_fib).2.1
        have h1 : x.2.1 = vx := by rw [← hvx_eq]
        rwa [h1]
      have hdvd_y : (H : ℤ) ∣ (x.2.1.2 : ℤ) - (y.1 : ℤ) * (x.2.1.1 : ℤ) := by
        have h := (Finset.mem_filter.mp hvy_fib).2.1
        have h1 : y.2.1 = vy := by rw [← hvy_eq]
        rw [hv1_eq, hv2_eq, h1]; exact h
      have hdvd_diff : (H : ℤ) ∣ ((y.1 : ℤ) - (x.1 : ℤ)) * (x.2.1.1 : ℤ) := by
        have hsub := dvd_sub hdvd_x hdvd_y
        convert hsub using 1; ring
      have hcop_z : IsCoprime (H : ℤ) (x.2.1.1 : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop_v1H.symm
      have hdvd_α : (H : ℤ) ∣ (y.1 : ℤ) - (x.1 : ℤ) := hcop_z.dvd_of_dvd_mul_right hdvd_diff
      have hxlt : x.1 < H := Finset.mem_range.mp hxα
      have hylt : y.1 < H := Finset.mem_range.mp hyα
      have hα_eq : x.1 = y.1 := by
        rcases hdvd_α with ⟨k', hk'⟩
        have hk0 : k' = 0 := by nlinarith only [hk', hxlt, hylt]
        rw [hk0, mul_zero] at hk'
        omega
      cases x; cases y; simp only at hα_eq hu_eq; subst hα_eq; subst hu_eq; rfl
  have hIM_card : I_M.card ≤ M := by
    calc I_M.card ≤ (Finset.Ioc M₁ M₂).card := Finset.card_filter_le _ _
      _ = M₂ - M₁ := Nat.card_Ioc M₁ M₂
      _ ≤ M := by omega
  have hIN_card : I_N.card ≤ N₀ := by
    rw [Nat.card_Ioc]; omega
  have hCset_card : (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) := by
    rw [Finset.mul_sum]
    calc (C_set.card : ℝ) = ∑ _c ∈ C_set, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ C_set, 8 * (D : ℝ) * (Y : ℝ) * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1 with ⟨hc1, hcle⟩
          have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have hcle_r : (c : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) := by exact_mod_cast hcle
          rw [mul_one_div, one_le_div hcpos]
          exact hcle_r
  have hκ_sum : κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 := by
    have hinv := prodCard_sum_inv_le (ε := ε) (m := J + 1) (N := 8 * D * Y) hH hJp_card
    have hVpow_pos : 0 < V ^ (J + 1) := pow_pos hV_pos _
    dsimp only [κ_J, C_set]
    rw [div_mul_eq_mul_div, div_le_one hVpow_pos]
    exact hinv
  have hActive_r : (Active.card : ℝ) ≤ (C_set.card : ℝ) * ((M : ℝ) * (N₀ : ℝ)) := by
    have h1 : Active.card ≤ C_set.card * (M * N₀) :=
      hActive_card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hIM_card hIN_card))
    exact_mod_cast h1
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hMN_nn : 0 ≤ (M : ℝ) * (N₀ : ℝ) := mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)
  have hDY_nn : 0 ≤ 8 * (D : ℝ) * (Y : ℝ) := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D)) (Nat.cast_nonneg Y)
  rw [← Finset.mul_sum]
  calc κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, ‖f_D u‖ ^ 2
      ≤ κ_J * ((Active.card : ℝ) * L ^ (2 * C_β)) := mul_le_mul_of_nonneg_left hsum_le_card hκ_nn
    _ ≤ κ_J * (((C_set.card : ℝ) * ((M : ℝ) * (N₀ : ℝ))) * L ^ (2 * C_β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hActive_r hL2β_nn) hκ_nn
    _ ≤ κ_J * (((8 * (D : ℝ) * (Y : ℝ) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) * ((M : ℝ) * (N₀ : ℝ))) * L ^ (2 * C_β)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCset_card hMN_nn) hL2β_nn) hκ_nn
    _ = (κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) * (8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β)) := by ring
    _ ≤ 1 * (8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β)) :=
        mul_le_mul_of_nonneg_right hκ_sum
          (mul_nonneg (mul_nonneg (mul_nonneg hDY_nn (Nat.cast_nonneg M)) (Nat.cast_nonneg N₀)) hL2β_nn)
    _ = 8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β) := one_mul _

open Classical in
private lemma pairA_D_le_of_TR
    {H k J m_exp M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ε C_β : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hCβ : 0 < C_β)
    {η : ℝ → ℝ}
    {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hMN : M * N₀ < H) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (h2z : 2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) < (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
    (hV_pos : 0 < ∏ j ∈ Jp, ∑ p ∈ (Finset.Icc 1 H).filter (fun p =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))), (1 : ℝ) / (p : ℝ))
    {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_β)
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
    (goodState : ℕ → ℝ → Prop) [∀ c r, Decidable (goodState c r)] (r_fib : ℕ → (ℕ × ℕ) → ℝ) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let R := 2 ^ m_exp
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
      else 0
    let pairA : ℂ :=
      ∑ α ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
    let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun α m =>
      Nat.rec
        (fun u u' => if u = u' then (1 : ℂ) else 0)
        (fun _ prev u u' => ∑ w ∈ S_fiber α, K_A α u w * prev w u')
        m
    let T_R : ℂ :=
      ∑ α ∈ Finset.range H, ∑ v ∈ B_D.filter (inFiber α), (κ_J : ℂ) *
        ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
          ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
            A_pow α (2 * R) (v, c) (v, c')
    ‖pairA‖ ≤
      1040 * ((D : ℝ) * (Y : ℝ)) ^ (1 / (2 * (R : ℝ))) * L ^ (2 * C_β) *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ (1 / (2 * (R : ℝ))) := by
  intro L z R inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N κ_J B_D inFiber S_fiber
    K_T K_A f_D pairA A_pow T_R
  rcases Finset.mem_powersetCard.mp hJp with ⟨_, hJp_card⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2β_eq : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ))
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    linarith
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ_le1]
  have hDY_pos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
  set X : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  -- Helper: sum over S_fiber α = ∑ v ∈ B_D.filter (inFiber α), ∑ c ∈ C_v v
  let C_v := fun (v : ℕ × ℕ) => v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)
  have hsum_Sfiber : ∀ (α : ℕ) (g : ((ℕ × ℕ) × ℕ) → ℂ),
      ∑ u ∈ S_fiber α, g u = ∑ v ∈ B_D.filter (inFiber α), ∑ c ∈ C_v v, g (v, c) := by
    intro α g
    dsimp only [S_fiber]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_image fun c₁ _ c₂ _ h => congrArg Prod.snd h
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  -- Unique-c fiber collapsing: f_D (v, c) = f_vec v for all c ∈ C_v v
  let f_vec : ℕ × ℕ → ℂ := fun v =>
    if h : ∃ c ∈ C_v v, (v.1 / c) ∈ I_M ∧ v.2 ∈ I_N then
      ((ArithmeticFunction.moebius (v.1 / h.choose) : ℝ) : ℂ) * β v.2
    else 0
  have hfD_eq_fvec : ∀ (v : ℕ × ℕ) (c : ℕ), c ∈ C_v v → f_D (v, c) = f_vec v := by
    intro v c hc
    dsimp only [f_D, f_vec]
    split_ifs with h1 h2 h3
    · have hch_mem : h2.choose ∈ C_v v := h2.choose_spec.1
      have hch_IM : v.1 / h2.choose ∈ I_M := h2.choose_spec.2.1
      have hc_eq : c = h2.choose :=
        unique_c_in_fiber_of_rough hH hε0 hε1 hk hJp h2z
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      rw [hc_eq]
    · exact absurd ⟨c, hc, h1⟩ h2
    · have hch_mem : h3.choose ∈ C_v v := h3.choose_spec.1
      have hch_IM : v.1 / h3.choose ∈ I_M := h3.choose_spec.2.1
      have hch_IN : v.2 ∈ I_N := h3.choose_spec.2.2
      have hc_eq : c = h3.choose :=
        unique_c_in_fiber_of_rough hH hε0 hε1 hk hJp h2z
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      exact absurd ⟨hc_eq.symm ▸ hch_IM, hch_IN⟩ h1
    · rfl
  have hfvec_bd : ∀ v, ‖f_vec v‖ ≤ L ^ C_β := by
    intro v
    dsimp only [f_vec]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |(ArithmeticFunction.moebius (v.1 / h.choose) : ℝ)| * ‖β v.2‖
          ≤ 1 * L ^ C_β := mul_le_mul (abs_moebius_real_le_one _) (hβ v.2) (norm_nonneg _) zero_le_one
        _ = L ^ C_β := one_mul _
    · rw [norm_zero]; exact Real.rpow_nonneg hLpos.le _
  -- Per-fiber Hermitian spectral quantities
  let pair1 : ℕ → ℂ := fun α =>
    (κ_J : ℂ) * ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
  let normSqF : ℕ → ℝ := fun α => κ_J * ∑ u ∈ S_fiber α, ‖f_D u‖ ^ 2
  let normSqKR : ℕ → ℝ := fun α =>
    κ_J * ∑ w ∈ S_fiber α, ‖∑ u' ∈ S_fiber α, matPow (S_fiber α) (K_A α) R w u' * f_D u'‖ ^ 2
  let T_R_α : ℕ → ℝ := fun α =>
    ∑ v ∈ B_D.filter (inFiber α),
      κ_J * ∑ w ∈ S_fiber α, ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2
  have hKA_herm : ∀ α u u', K_A α u' u = star (K_A α u u') :=
    fun α u u' => KA_herm hD1 hHmin_symm u u'
  -- Step 1: normSqKR α ≤ (1040 * D * Y * L^(2*C_β)) * T_R_α α
  have hnormSqKR_le : ∀ α, normSqKR α ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) * T_R_α α := by
    intro α
    have hF_card : ((B_D.filter (inFiber α)).card : ℝ) ≤ 1040 * (D : ℝ) * (Y : ℝ) := by
      exact_mod_cast fiber_box_card_le (α := α) (by omega : 1 ≤ H) hD1 hY1 hM hN₀ hMN
    have hper_w : ∀ w ∈ S_fiber α,
        ‖∑ u' ∈ S_fiber α, matPow (S_fiber α) (K_A α) R w u' * f_D u'‖ ^ 2 ≤
          (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber α), ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2 := by
      intro w _
      have hrew : ∑ u' ∈ S_fiber α, matPow (S_fiber α) (K_A α) R w u' * f_D u' =
          ∑ v ∈ B_D.filter (inFiber α), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c) := by
        rw [hsum_Sfiber α]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hfD_eq_fvec v c hc, mul_comm]
      rw [hrew]
      have htri : ‖∑ v ∈ B_D.filter (inFiber α),
            f_vec v * ∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ≤
          ∑ v ∈ B_D.filter (inFiber α),
            ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ := by
        calc ‖∑ v ∈ B_D.filter (inFiber α), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖
            ≤ ∑ v ∈ B_D.filter (inFiber α), ‖f_vec v * ∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ :=
              norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun v _ => norm_mul _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B_D.filter (inFiber α))
        (fun v => ‖f_vec v‖) (fun v => ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖)
      have hfsum : ∑ v ∈ B_D.filter (inFiber α), ‖f_vec v‖ ^ 2 ≤ 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) := by
        calc ∑ v ∈ B_D.filter (inFiber α), ‖f_vec v‖ ^ 2
            ≤ ∑ _v ∈ B_D.filter (inFiber α), L ^ (2 * C_β) := Finset.sum_le_sum fun v _ => by
              rw [← hL2β_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (hfvec_bd v) 2
          _ = ((B_D.filter (inFiber α)).card : ℝ) * L ^ (2 * C_β) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1040 * (D : ℝ) * (Y : ℝ)) * L ^ (2 * C_β) := mul_le_mul_of_nonneg_right hF_card hL2β_nn
      calc ‖∑ v ∈ B_D.filter (inFiber α), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2
          ≤ (∑ v ∈ B_D.filter (inFiber α), ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ v ∈ B_D.filter (inFiber α), ‖f_vec v‖ ^ 2) *
              (∑ v ∈ B_D.filter (inFiber α), ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2) := hcs
        _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
              ∑ v ∈ B_D.filter (inFiber α), ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [normSqKR, T_R_α]
    calc κ_J * ∑ w ∈ S_fiber α, ‖∑ u' ∈ S_fiber α, matPow (S_fiber α) (K_A α) R w u' * f_D u'‖ ^ 2
        ≤ κ_J * ∑ w ∈ S_fiber α, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber α), ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w) hκ_nn
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            (κ_J * ∑ w ∈ S_fiber α, ∑ v ∈ B_D.filter (inFiber α),
              ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber α),
              κ_J * ∑ w ∈ S_fiber α, ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  -- Step 2: ((∑ α ∈ range H, T_R_α α : ℝ) : ℂ) = T_R, hence ∑ α, T_R_α α = ‖T_R‖
  have hTR_cast : ((∑ α ∈ Finset.range H, T_R_α α : ℝ) : ℂ) = T_R := by
    dsimp only [T_R_α, T_R]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    let u_v : ((ℕ × ℕ) × ℕ) → ℂ := fun u => if u.1 = v then 1 else 0
    have happly_eq : ∀ w ∈ S_fiber α,
        ∑ u' ∈ S_fiber α, matPow (S_fiber α) (K_A α) R w u' * u_v u' =
          ∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c) := by
      intro w _
      rw [hsum_Sfiber α]
      have hterm : ∀ v' ∈ B_D.filter (inFiber α),
          (∑ c ∈ C_v v', matPow (S_fiber α) (K_A α) R w (v', c) * u_v (v', c)) =
          if v' = v then ∑ c ∈ C_v v', matPow (S_fiber α) (K_A α) R w (v', c) else 0 := by
        intro v' _
        dsimp only [u_v]
        by_cases h : v' = v
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (B_D.filter (inFiber α)) v _]
      simp only [hv, ↓reduceIte]
    have hnormSq_eq :
        ((κ_J * ∑ w ∈ S_fiber α, ‖∑ c ∈ C_v v, matPow (S_fiber α) (K_A α) R w (v, c)‖ ^ 2 : ℝ) : ℂ) =
        ((κ_J * ∑ w ∈ S_fiber α, ‖∑ u' ∈ S_fiber α, matPow (S_fiber α) (K_A α) R w u' * u_v u'‖ ^ 2 : ℝ) : ℂ) := by
      congr 2; refine Finset.sum_congr rfl fun w hw => by rw [happly_eq w hw]
    rw [hnormSq_eq, hermitian_normSq_applyK_eq (S_fiber α) (K_A α) (fun u _ u' _ => hKA_herm α u u') κ_J R u_v]
    congr 1
    rw [hsum_Sfiber α]
    have houter : ∀ v₁ ∈ B_D.filter (inFiber α),
        (∑ c ∈ C_v v₁, ∑ u' ∈ S_fiber α, star (u_v (v₁, c)) * matPow (S_fiber α) (K_A α) (2 * R) (v₁, c) u' * u_v u') =
        if v₁ = v then ∑ c ∈ C_v v₁, ∑ c' ∈ C_v v, matPow (S_fiber α) (K_A α) (2 * R) (v₁, c) (v, c') else 0 := by
      intro v₁ _
      by_cases h1 : v₁ = v
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hsum_Sfiber α]
        have hinner : ∀ v₂ ∈ B_D.filter (inFiber α),
            (∑ c' ∈ C_v v₂, star (u_v (v, c)) * matPow (S_fiber α) (K_A α) (2 * R) (v, c) (v₂, c') * u_v (v₂, c')) =
            if v₂ = v then ∑ c' ∈ C_v v₂, matPow (S_fiber α) (K_A α) (2 * R) (v, c) (v₂, c') else 0 := by
          intro v₂ _
          dsimp only [u_v]
          by_cases h2 : v₂ = v
          · simp only [h2, ↓reduceIte, star_one, one_mul, mul_one]
          · simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (B_D.filter (inFiber α)) v _]
        simp only [hv, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun u' _ => ?_
        dsimp only [u_v]; simp only [h1, ↓reduceIte, star_zero, zero_mul]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq' (B_D.filter (inFiber α)) v _]
    simp only [hv, ↓reduceIte]
    have hpow_eq : matPow (S_fiber α) (K_A α) (2 * R) = A_pow α (2 * R) :=
      matPow_eq_natRec (S_fiber α) (K_A α) (2 * R)
    rw [hpow_eq]
  have hTR_nn : ∀ α, 0 ≤ T_R_α α := fun α =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hTR_sum_eq : ∑ α ∈ Finset.range H, T_R_α α = ‖T_R‖ := by
    have hnn : 0 ≤ ∑ α ∈ Finset.range H, T_R_α α := Finset.sum_nonneg fun α _ => hTR_nn α
    rw [← hTR_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  -- Step 3: Per-fiber spectral Hölder + cross-fiber Hölder over α ∈ range H
  have hper_α : ∀ α ∈ Finset.range H,
      ‖pair1 α‖ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
        ((normSqF α) ^ (1 - θ) * (T_R_α α) ^ θ) := by
    intro α _
    have hsp := hermitian_spectral_holder_pow2 (S_fiber α) (K_A α)
      (fun u _ u' _ => hKA_herm α u u') κ_J hκ_nn f_D m_exp
    have hnormF_nn : 0 ≤ normSqF α := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnormKR_nn : 0 ≤ normSqKR α := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (‖pair1 α‖ ^ (2 * R)) ^ θ ≤ (normSqF α ^ (2 * R - 1) * normSqKR α) ^ θ :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hsp hθ_pos.le
    have hlhs : (‖pair1 α‖ ^ (2 * R)) ^ θ = ‖pair1 α‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : ((2 * R : ℕ) : ℝ) * θ = 1 := by
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp, Real.rpow_one]
    have hfac1 : (normSqF α ^ (2 * R - 1)) ^ θ = (normSqF α) ^ (1 - θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnormF_nn]
      have hexp : ((2 * R - 1 : ℕ) : ℝ) * θ = 1 - θ := by
        have h2R1 : 1 ≤ 2 * R := by omega
        rw [Nat.cast_sub h2R1]
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp]
    have hfac2 : (normSqKR α) ^ θ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α α) ^ θ := by
      rw [← Real.mul_rpow (by positivity) (hTR_nn α)]
      exact Real.rpow_le_rpow hnormKR_nn (hnormSqKR_le α) hθ_pos.le
    rw [hlhs, Real.mul_rpow (pow_nonneg hnormF_nn _) hnormKR_nn, hfac1] at h1
    calc ‖pair1 α‖ ≤ (normSqF α) ^ (1 - θ) * (normSqKR α) ^ θ := h1
      _ ≤ (normSqF α) ^ (1 - θ) * ((1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α α) ^ θ) :=
          mul_le_mul_of_nonneg_left hfac2 (Real.rpow_nonneg hnormF_nn _)
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * ((normSqF α) ^ (1 - θ) * (T_R_α α) ^ θ) := by ring
  have hsumF_bd : ∑ α ∈ Finset.range H, normSqF α ≤ 1040 * X * L ^ (2 * C_β) := by
    have h8 := sum_normSqF_le (J := J) (ε := ε) (C_β := C_β) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂)
      hH hk hCβ hJp_card hM1 hM2 hN01 hN2 hY1 hD1 hV_pos hβ
    have hXL_nn : 0 ≤ X * L ^ (2 * C_β) := mul_nonneg hX_pos.le hL2β_nn
    refine h8.trans ?_
    dsimp only [X]; nlinarith only [hXL_nn]
  have hhold := holder_sum_rpow (Finset.range H) normSqF T_R_α
    (fun α _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun α _ => hTR_nn α) hR_ge1
  have hsum_normF_nn : 0 ≤ ∑ α ∈ Finset.range H, normSqF α :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC1_nn : 0 ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ :=
    Real.rpow_nonneg (by positivity) _
  -- Combine everything with exact exponent algebra
  calc ‖pairA‖ ≤ ∑ α ∈ Finset.range H, ‖pair1 α‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ Finset.range H, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((normSqF α) ^ (1 - θ) * (T_R_α α) ^ θ) := Finset.sum_le_sum hper_α
    _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ∑ α ∈ Finset.range H, (normSqF α) ^ (1 - θ) * (T_R_α α) ^ θ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((∑ α ∈ Finset.range H, normSqF α) ^ (1 - θ) * (∑ α ∈ Finset.range H, T_R_α α) ^ θ) :=
        mul_le_mul_of_nonneg_left hhold hC1_nn
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((1040 * X * L ^ (2 * C_β)) ^ (1 - θ) * ‖T_R‖ ^ θ) := by
        rw [hTR_sum_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsum_normF_nn hsumF_bd h1mθ_nn)
            (Real.rpow_nonneg (norm_nonneg _) _)) hC1_nn
    _ = 1040 * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β) * X * (‖T_R‖ / X) ^ θ := by
        have h1 : (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ =
            (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * (L ^ (2 * C_β)) ^ θ := by
          rw [show 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) = (1040 * ((D : ℝ) * (Y : ℝ))) * L ^ (2 * C_β) by ring,
            Real.mul_rpow (by positivity) hL2β_nn, Real.mul_rpow (by norm_num) hDY_pos.le]
        have h2 : (1040 * X * L ^ (2 * C_β)) ^ (1 - θ) =
            (1040 : ℝ) ^ (1 - θ) * X ^ (1 - θ) * (L ^ (2 * C_β)) ^ (1 - θ) := by
          rw [Real.mul_rpow (by positivity) hL2β_nn, Real.mul_rpow (by norm_num) hX_pos.le]
        have h3 : (1040 : ℝ) ^ θ * (1040 : ℝ) ^ (1 - θ) = 1040 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1040), add_sub_cancel, Real.rpow_one]
        have h4 : (L ^ (2 * C_β)) ^ θ * (L ^ (2 * C_β)) ^ (1 - θ) = L ^ (2 * C_β) := by
          rw [← Real.rpow_add (Real.rpow_pos_of_pos hLpos _), add_sub_cancel, Real.rpow_one]
        have h5 : X ^ (1 - θ) * ‖T_R‖ ^ θ = X * (‖T_R‖ / X) ^ θ := by
          rw [Real.div_rpow (norm_nonneg _) hX_pos.le,
            Real.rpow_sub hX_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hX_pos θ).ne']
        rw [h1, h2]
        calc (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * (L ^ (2 * C_β)) ^ θ *
              ((1040 : ℝ) ^ (1 - θ) * X ^ (1 - θ) * (L ^ (2 * C_β)) ^ (1 - θ) * ‖T_R‖ ^ θ)
            = ((1040 : ℝ) ^ θ * (1040 : ℝ) ^ (1 - θ)) * ((D : ℝ) * (Y : ℝ)) ^ θ *
              ((L ^ (2 * C_β)) ^ θ * (L ^ (2 * C_β)) ^ (1 - θ)) * (X ^ (1 - θ) * ‖T_R‖ ^ θ) := by ring
          _ = 1040 * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β) * (X * (‖T_R‖ / X) ^ θ) := by rw [h3, h4, h5]
          _ = _ := by ring

end ReductionAssembly

/-! ## 6. Main Stage-3 Conditional Reduction Theorem (`minor_arc_determinant_of_split`) -/

private lemma norm_avgM_le {B : ℝ} (_hB : 0 ≤ B) (M_R : ℝ → ℝ → ℝ → ℂ)
    (hMR : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
      ‖M_R s t₀ r_tilde‖ ≤ B) :
    ‖((6 / Real.pi ^ 2 : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
        (fun s : ℝ =>
          MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
            (fun t₀ : ℝ =>
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                (fun r_tilde : ℝ => M_R s t₀ r_tilde)))‖ ≤ 15 * B := by
  have hpi_le : |6 / Real.pi ^ 2| ≤ 1 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith only [hpi3]
    rw [abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg _)), div_le_one (by linarith only [hpi2])]
    linarith only [hpi2]
  have hinner1 : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2,
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun r_tilde : ℝ => M_R s t₀ r_tilde)‖ ≤ B := by
    intro s hs t₀ ht₀
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (C := B)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (hMR s hs t₀ ht₀))
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one] at h1
    exact h1
  have hinner2 : ∀ s ∈ Set.Icc (1 : ℝ) 16,
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
        (fun t₀ : ℝ =>
          MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
            (fun r_tilde : ℝ => M_R s t₀ r_tilde))‖ ≤ B := by
    intro s hs
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2)) (C := B)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (hinner1 s hs))
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one,
      mul_one] at h1
    exact h1
  have houter :
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
        (fun s : ℝ =>
          MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
            (fun t₀ : ℝ =>
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                (fun r_tilde : ℝ => M_R s t₀ r_tilde)))‖ ≤ 15 * B := by
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16)) (C := B)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hinner2)
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Icc, show (16 : ℝ) - 1 = 15 by norm_num,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 15), mul_comm] at h1
    exact h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |6 / Real.pi ^ 2| * ‖MeasureTheory.integral _ _‖
      ≤ 1 * (15 * B) := mul_le_mul hpi_le houter (norm_nonneg _) zero_le_one
    _ = 15 * B := one_mul _

private lemma piece4_single_scale_bound
    {L C_β A_Q E₀ C₂ C₄ V ε : ℝ} {D Y M N₀ J R : ℕ} {pairA T_R avgM : ℂ}
    (hL : 1 < L) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hE₀ : E₀ = A_Q + 2 * C_β + 2)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM1 : 1 ≤ M) (hN₀1 : 1 ≤ N₀) (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R)
    (hD_hi : D ≤ (4 * Y) ^ (2 * J))
    (hJ_le : (J : ℝ) ≤ L ^ (ε / 16))
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * L ^ (1 / 2 - ε / 8))
    (h2R_gt : L ^ (1 / 2 - ε / 16) < 2 * (R : ℝ))
    (hpairA : ‖pairA‖ ≤ 1040 * ((D : ℝ) * (Y : ℝ)) ^ (1 / (2 * (R : ℝ))) * L ^ (2 * C_β) *
      ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
      (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ (1 / (2 * (R : ℝ))))
    (htrans : ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM‖ ≤
      C₂ * L ^ (-(2 * (R : ℝ)) * E₀))
    (havg : ‖avgM‖ ≤ 15 * (C₄ * L ^ (-(2 * (R : ℝ)) * E₀))) :
    ‖((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairA‖ ≤
      V ^ 2 * (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) /
        (L ^ A_Q * (L * L)) := by
  have hLpos : 0 < L := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ))
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  have hTR_div_bd :
      ‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) ≤
        (C₂ + 15 * C₄) * L ^ (-(2 * (R : ℝ)) * E₀) := by
    have hnorm_div : ‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) =
        ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ)‖ := by
      rw [norm_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos]
    rw [hnorm_div]
    have htri := (norm_add_le (T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM) avgM).trans
      (add_le_add htrans havg)
    rw [sub_add_cancel] at htri
    exact htri.trans_eq (by ring)
  have hC24_rpow : (C₂ + 15 * C₄) ^ θ ≤ C₂ + 15 * C₄ + 1 := by
    have hnn : 0 ≤ C₂ + 15 * C₄ := by linarith only [hC₂, hC₄]
    by_cases h1 : C₂ + 15 * C₄ ≤ 1
    · exact (Real.rpow_le_one hnn h1 hθ_pos.le).trans (by linarith only [hnn])
    · push Not at h1
      have h2 : (C₂ + 15 * C₄) ^ θ ≤ (C₂ + 15 * C₄) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1.le hθ_le1
      rw [Real.rpow_one] at h2
      linarith only [h2]
  have hTR_rpow :
      (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ θ ≤
        (C₂ + 15 * C₄ + 1) * L ^ (-E₀) := by
    have hstep := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hX_pos.le) hTR_div_bd hθ_pos.le
    rw [Real.mul_rpow (by linarith only [hC₂, hC₄]) (Real.rpow_nonneg hLpos.le _),
      ← Real.rpow_mul hLpos.le] at hstep
    have hexp : -(2 * (R : ℝ)) * E₀ * θ = -E₀ := by
      dsimp only [θ]; field_simp [h2R_pos.ne']
    rw [hexp] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hC24_rpow (Real.rpow_nonneg hLpos.le _))
  have hDY_rpow : ((D : ℝ) * (Y : ℝ)) ^ θ ≤ Real.exp 9 := by
    have hDY_le : D * Y ≤ (4 * Y) ^ (2 * J + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hD_hi (by omega : Y ≤ 4 * Y)
    have hlogDY : Real.log ((D : ℝ) * (Y : ℝ)) ≤ 9 * L ^ (1 / 2 - ε / 16) := by
      have h1 : Real.log ((D : ℝ) * (Y : ℝ)) ≤ ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := by
        calc Real.log ((D : ℝ) * (Y : ℝ))
            ≤ Real.log (((4 * Y : ℕ) : ℝ) ^ (2 * J + 1)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hDY_le)
          _ = ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := Real.log_pow _ _
      have h2J1 : ((2 * J + 1 : ℕ) : ℝ) ≤ 3 * L ^ (ε / 16) := by
        push_cast
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        linarith only [hJ_le, hJ1r]
      have h2 : ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (3 * L ^ (ε / 16)) * (3 * L ^ (1 / 2 - ε / 8)) :=
        mul_le_mul h2J1 hlog4Y (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
      have h3 : (3 * L ^ (ε / 16)) * (3 * L ^ (1 / 2 - ε / 8)) = 9 * L ^ (1 / 2 - ε / 16) := by
        calc (3 * L ^ (ε / 16)) * (3 * L ^ (1 / 2 - ε / 8))
            = 9 * (L ^ (ε / 16) * L ^ (1 / 2 - ε / 8)) := by ring
          _ = 9 * L ^ (ε / 16 + (1 / 2 - ε / 8)) := by rw [← Real.rpow_add hLpos]
          _ = 9 * L ^ (1 / 2 - ε / 16) := by congr 2; ring
      linarith only [h1, h2, h3]
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    dsimp only [θ]
    rw [mul_one_div, div_le_iff₀ h2R_pos]
    linarith only [hlogDY, h2R_gt]
  have hscal_nn : 0 ≤ V ^ 2 / (D : ℝ) := div_nonneg (sq_nonneg V) hD_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
  have hA_bound : ‖pairA‖ ≤
      1040 * Real.exp 9 * L ^ (2 * C_β) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        ((C₂ + 15 * C₄ + 1) * L ^ (-E₀)) := by
    refine hpairA.trans ?_
    have h1 : 1040 * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) ≤
        1040 * Real.exp 9 * L ^ (2 * C_β) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDY_rpow (by norm_num)) (Real.rpow_nonneg hLpos.le _)) hX_pos.le
    exact mul_le_mul h1 hTR_rpow (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hX_pos.le) _) (by positivity)
  have hL_cancel : L ^ (2 * C_β) * L ^ (-E₀) = 1 / (L ^ A_Q * (L * L)) := by
    rw [← Real.rpow_add hLpos]
    have hexp : 2 * C_β + -E₀ = -(A_Q + 2) := by rw [hE₀]; ring
    rw [hexp, Real.rpow_neg hLpos.le, Real.rpow_add hLpos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, one_div]
  calc (V ^ 2 / (D : ℝ)) * ‖pairA‖
      ≤ (V ^ 2 / (D : ℝ)) *
          (1040 * Real.exp 9 * L ^ (2 * C_β) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
            ((C₂ + 15 * C₄ + 1) * L ^ (-E₀))) :=
        mul_le_mul_of_nonneg_left hA_bound hscal_nn
    _ = V ^ 2 * (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) *
          (L ^ (2 * C_β) * L ^ (-E₀)) := by
        field_simp [hD_pos.ne']
    _ = V ^ 2 * (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) /
          (L ^ A_Q * (L * L)) := by rw [hL_cancel]; ring

private lemma exists_H_aux {ε A₀ C_β A_Q : ℝ} {k : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k) (hCβ : 0 < C_β) (hAQ : 0 < A_Q) :
    ∃ H_aux : ℕ, 4 ≤ H_aux ∧ ∀ H ≥ H_aux,
      let L := Real.log (H : ℝ)
      (40 ≤ L ^ (ε / 8)) ∧
      (2 * L ^ (1 / 2 - ε / 8) ≤ L) ∧
      (2 * L * Real.exp (-L ^ (ε / 8)) ≤ 1 / 120) ∧
      (2 * L ^ (1 / 2 - ε / 8) < L ^ ((3 : ℝ) / 4)) ∧
      (5 * Real.exp (2 * L ^ (1 / 2 - ε / 8)) < Real.exp (L ^ ((3 : ℝ) / 4))) ∧
      (16 * Real.exp (4 * L ^ (1 / 2 - ε / 8)) ≤ (H : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (1 ≤ L ^ (ε / 16)) ∧
      (2 ≤ L ^ (1 / 2 - ε / 8)) ∧
      (12 * L ^ (1 / 2 - ε / 16) + 1 ≤ L) ∧
      ((6 : ℝ) ^ (2 * k) ≤ L) ∧
      (10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
        Real.exp (-L ^ (ε / 8) / 2) ≤ 1) ∧
      (30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * 1536 *
        L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
        Real.exp (-L ^ (ε / 8)) ≤ 1) := by
  set P : ℝ := 2 * C_β + 3 * A₀ + A_Q + 10
  have hP0 : 0 ≤ P := by dsimp only [P]; linarith
  obtain ⟨L₀_exp, hL₀_ge1, hL₀_exp⟩ := exists_rpow_le_exp_rpow (α := ε / 16) (P := P) (by linarith) hP0
  set L_thr : ℝ := max (max (1000000 : ℝ) ((6 : ℝ) ^ (2 * k)))
    (max ((40 : ℝ) ^ (16 / ε)) (max (1000000000 * (k : ℝ)) L₀_exp))
  refine ⟨max 4 (Nat.ceil (Real.exp L_thr)), le_max_left _ _, fun H hH => ?_⟩
  intro L
  have hH4 : 4 ≤ H := le_trans (le_max_left _ _) hH
  have hH_exp : Real.exp L_thr ≤ (H : ℝ) := by
    have h1 : Nat.ceil (Real.exp L_thr) ≤ H := le_trans (le_max_right _ _) hH
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL_ge_thr : L_thr ≤ L := by
    dsimp only [L]
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hH_exp
  have hL_1e6 : (1000000 : ℝ) ≤ L :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge_thr
  have hL_6k : (6 : ℝ) ^ (2 * k) ≤ L :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge_thr
  have hL_40 : (40 : ℝ) ^ (16 / ε) ≤ L :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge_thr
  have hL_kbig : 1000000000 * (k : ℝ) ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hL_ge_thr
  have hL_exp_ge : L₀_exp ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hL_ge_thr
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL_1e6]
  have hLpos : (0 : ℝ) < L := by linarith only [hL_1e6]
  -- Basic powers of L from L ≥ 10^6 and L ≥ 40^(16/ε)
  have hL_14 : (10 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    have h1 : ((10 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ L ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by norm_num; linarith only [hL_1e6]) (by norm_num)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  have hL_12 : (1000 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
    have h1 : ((1000 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by norm_num; linarith only [hL_1e6]) (by norm_num)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  have hL_12_pos : 0 < L ^ ((1 : ℝ) / 2) := by linarith only [hL_12]
  have hL_e16 : (40 : ℝ) ≤ L ^ (ε / 16) := by
    have h1 : ((40 : ℝ) ^ (16 / ε)) ^ (ε / 16) ≤ L ^ (ε / 16) :=
      Real.rpow_le_rpow (by positivity) hL_40 (by linarith)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 40),
      show (16 / ε) * (ε / 16) = 1 by field_simp [hε0.ne'], Real.rpow_one] at h1
    exact h1
  have hL_e8_eq : L ^ (ε / 8) = L ^ (ε / 16) * L ^ (ε / 16) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hL_e8_ge : 40 ≤ L ^ (ε / 8) := by nlinarith only [hL_e16, hL_e8_eq]
  have hL_half_e8 : L ^ (ε / 16) ≤ L ^ (ε / 8) / 2 := by nlinarith only [hL_e16, hL_e8_eq]
  have hL_12_le_L : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hLpos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hL_34_eq : L ^ ((3 : ℝ) / 4) = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hLpos]; congr 1; norm_num
  have hL_m8_le : L ^ (1 / 2 - ε / 8) ≤ L ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL_m16_le : L ^ (1 / 2 - ε / 16) ≤ L ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL_m8_ge : (10 : ℝ) ≤ L ^ (1 / 2 - ε / 8) :=
    hL_14.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  -- Core exponential beats polynomial L^P
  have hLP_le : L ^ P ≤ Real.exp (L ^ (ε / 16)) := hL₀_exp L hL_exp_ge
  have hexp_half_inv : Real.exp (-L ^ (ε / 8) / 2) ≤ L ^ (-P) := by
    have h1 : Real.exp (L ^ (ε / 16)) ≤ Real.exp (L ^ (ε / 8) / 2) := Real.exp_le_exp.mpr hL_half_e8
    have h2 : L ^ P ≤ Real.exp (L ^ (ε / 8) / 2) := hLP_le.trans h1
    rw [show -L ^ (ε / 8) / 2 = -(L ^ (ε / 8) / 2) by ring, Real.exp_neg, Real.rpow_neg hLpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hLpos P) h2
  have hexp_full_inv : Real.exp (-L ^ (ε / 8)) ≤ L ^ (-P) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp_half_inv
    linarith only [hL_e8_ge]
  -- Bound (Real.log (2 * H) + 1) ^ 4 ≤ 81 * L ^ 4
  have hlog2H_le : Real.log (2 * (H : ℝ)) + 1 ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    dsimp only [L]; linarith only [hlog2, hL_1e6]
  have hlog2H_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
    have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    linarith
  have hlog2H_4 : (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤ 81 * L ^ 4 := by
    calc (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤ (3 * L) ^ 4 := pow_le_pow_left₀ hlog2H_nn hlog2H_le 4
      _ = 81 * L ^ 4 := by ring
  refine ⟨hL_e8_ge, ?_, ?_, ?_, ?_, ?_, by linarith only [hL_e16], by linarith only [hL_m8_ge],
    ?_, hL_6k, ?_, ?_⟩
  · nlinarith only [hL_m8_le, hL_12, hL_12_le_L]
  · -- 2 * L * exp (-L^(ε/8)) ≤ 1/120
    have hP_ge2 : (2 : ℝ) ≤ P := by dsimp only [P]; linarith
    have hL2_le_LP : L ^ (2 : ℝ) ≤ L ^ P := Real.rpow_le_rpow_of_exponent_le hL1 hP_ge2
    have hL_inv : L ^ (-P) ≤ L ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hLpos.le, Real.rpow_neg hLpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hLpos 2) hL2_le_LP
    have h1 : 2 * L * Real.exp (-L ^ (ε / 8)) ≤ 2 * L * L ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hexp_full_inv.trans hL_inv) (by positivity)
    have h2 : 2 * L * L ^ (-(2 : ℝ)) = 2 / L := by
      rw [Real.rpow_neg hLpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hLpos.ne']
    rw [h2] at h1
    have h3 : 2 / L ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith only [hL_1e6]
    exact h1.trans h3
  · nlinarith only [hL_m8_le, hL_14, hL_34_eq, hL_12_pos]
  · -- 5 * exp(2 * L^(1/2 - ε/8)) < exp(L^(3/4))
    have h5_lt : (5 : ℝ) < Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he, hsq]
    calc 5 * Real.exp (2 * L ^ (1 / 2 - ε / 8))
        < Real.exp 2 * Real.exp (2 * L ^ (1 / 2 - ε / 8)) :=
          mul_lt_mul_of_pos_right h5_lt (Real.exp_pos _)
      _ = Real.exp (2 + 2 * L ^ (1 / 2 - ε / 8)) := (Real.exp_add _ _).symm
      _ < Real.exp (L ^ ((3 : ℝ) / 4)) := by
          apply Real.exp_lt_exp.mpr
          nlinarith only [hL_m8_le, hL_14, hL_12, hL_34_eq]
  · -- 16 * exp(4 * L^(1/2 - ε/8)) ≤ H^(1/100)
    have h16_le : (16 : ℝ) ≤ Real.exp 3 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hcu : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith only [he, hcu]
    have hH100 : (H : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (L / 100) := by
      rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [L]; ring_nf
    rw [hH100]
    calc 16 * Real.exp (4 * L ^ (1 / 2 - ε / 8))
        ≤ Real.exp 3 * Real.exp (4 * L ^ (1 / 2 - ε / 8)) :=
          mul_le_mul_of_nonneg_right h16_le (Real.exp_pos _).le
      _ = Real.exp (3 + 4 * L ^ (1 / 2 - ε / 8)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L / 100) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hL_m8_le, hL_12, hL_12_le_L]
  · nlinarith only [hL_m16_le, hL_12, hL_12_le_L]
  · -- Piece 1 error ≤ 1
    set Q := 2 * C_β + 3 * A₀ + A_Q
    have hQ_nn : 0 ≤ L ^ Q := Real.rpow_nonneg hLpos.le _
    have h1 : 10000 * (k : ℝ) * 81 ≤ L := by linarith only [hL_kbig]
    have h2 : L * L ^ Q * L ^ 4 * L ^ (-P) = L ^ (-(5 : ℝ)) := by
      calc L * L ^ Q * L ^ 4 * L ^ (-P)
          = L ^ (1 : ℝ) * L ^ Q * L ^ ((4 : ℕ) : ℝ) * L ^ (-P) := by
              rw [Real.rpow_one, Real.rpow_natCast]
        _ = L ^ (1 + Q + ((4 : ℕ) : ℝ) + -P) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        _ = L ^ (-(5 : ℝ)) := by congr 1; dsimp only [P, Q]; push_cast; ring
    calc 10000 * (k : ℝ) * L ^ Q * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8) / 2)
        ≤ 10000 * (k : ℝ) * L ^ Q * (81 * L ^ 4) * L ^ (-P) := by
          have ha : 10000 * (k : ℝ) * L ^ Q * (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤
              10000 * (k : ℝ) * L ^ Q * (81 * L ^ 4) :=
            mul_le_mul_of_nonneg_left hlog2H_4 (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hQ_nn)
          exact mul_le_mul ha hexp_half_inv (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hQ_nn) (by positivity))
      _ = (10000 * (k : ℝ) * 81) * L ^ Q * L ^ 4 * L ^ (-P) := by ring
      _ ≤ L * L ^ Q * L ^ 4 * L ^ (-P) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hQ_nn) (pow_nonneg hLpos.le 4)) (Real.rpow_nonneg hLpos.le _)
      _ = L ^ (-(5 : ℝ)) := h2
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  · -- Piece 2 error ≤ 1
    set Q := 2 * C_β + 3 * A₀ + A_Q
    have hQ_nn : 0 ≤ L ^ Q := Real.rpow_nonneg hLpos.le _
    have hLe8_le_L : L ^ (ε / 8) ≤ L := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (show ε / 8 ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hLe16_le_L : L ^ (ε / 16) ≤ L := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (show ε / 16 ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hJpoly : L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6) ≤ 15 * L ^ 2 := by
      have h1 : L ^ (ε / 16) * (8 * L + 6) ≤ L * (14 * L) :=
        mul_le_mul hLe16_le_L (by linarith only [hL_1e6]) (by linarith only [hL_1e6]) hLpos.le
      nlinarith only [hLe8_le_L, h1, hL_1e6]
    have hconst : 30 * (k : ℝ) * 15 * 1536 * 81 ≤ L := by linarith only [hL_kbig]
    have h2 : L * L ^ 2 * L ^ Q * L ^ 4 * L ^ (-P) = L ^ (-(3 : ℝ)) := by
      calc L * L ^ 2 * L ^ Q * L ^ 4 * L ^ (-P)
          = L ^ (1 : ℝ) * L ^ ((2 : ℕ) : ℝ) * L ^ Q * L ^ ((4 : ℕ) : ℝ) * L ^ (-P) := by
              rw [Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast]
        _ = L ^ (1 + ((2 : ℕ) : ℝ) + Q + ((4 : ℕ) : ℝ) + -P) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
                ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        _ = L ^ (-(3 : ℝ)) := by congr 1; dsimp only [P, Q]; push_cast; ring
    have hJpoly_nn : 0 ≤ L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6) := by positivity
    calc 30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * 1536 *
            L ^ Q * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-L ^ (ε / 8))
        ≤ 30 * (k : ℝ) * (15 * L ^ 2) * 1536 * L ^ Q * (81 * L ^ 4) * L ^ (-P) := by
          have ha : 30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * 1536 * L ^ Q ≤
              30 * (k : ℝ) * (15 * L ^ 2) * 1536 * L ^ Q := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hJpoly (by positivity)) (by norm_num)) hQ_nn
          have hb : 30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * 1536 *
              L ^ Q * (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤
              30 * (k : ℝ) * (15 * L ^ 2) * 1536 * L ^ Q * (81 * L ^ 4) :=
            mul_le_mul ha hlog2H_4 (pow_nonneg hlog2H_nn 4) (by positivity)
          exact mul_le_mul hb hexp_full_inv (Real.exp_pos _).le (by positivity)
      _ = (30 * (k : ℝ) * 15 * 1536 * 81) * L ^ 2 * L ^ Q * L ^ 4 * L ^ (-P) := by ring
      _ ≤ L * L ^ 2 * L ^ Q * L ^ 4 * L ^ (-P) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (pow_nonneg hLpos.le 2)) hQ_nn)
            (pow_nonneg hLpos.le 4)) (Real.rpow_nonneg hLpos.le _)
      _ = L ^ (-(3 : ℝ)) := h2
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)

theorem minor_arc_determinant_of_split
    (hBad : HadicBadStateRemoval)
    (hTransfer : HadicMomentTransfer)
    (hContr : RelativeMomentContraction) :
    MinorArcDeterminant := by
  classical
  intro ε hε0 hε1 C_β A_Q hCβ hAQ η hη_sm hη_supp hη01 ψ hψ_sm hψ1 hψ0 hψ_even hψ01
  set E₀ : ℝ := A_Q + 2 * C_β + 2
  have hE₀ : 0 < E₀ := by dsimp only [E₀]; linarith
  set E_bad : ℝ := A_Q + 2
  have hE_bad : 0 < E_bad := by dsimp only [E_bad]; linarith
  -- Instantiate the three Stage-3 sub-tasks in dependency order
  obtain ⟨A₀, hA₀, k, hk, C₄, hC₄, H₀_4, hH₀_4, hContr_app⟩ :=
    hContr ε hε0 hε1 E₀ hE₀ η hη_sm hη_supp hη01 ψ hψ_sm hψ1 hψ0 hψ_even hψ01
  obtain ⟨C₂, hC₂, H₀_2, hH₀_2, hTrans_app⟩ :=
    hTransfer ε hε0 hε1 A₀ hA₀ k hk E₀ hE₀ η hη_sm hη_supp hη01 ψ hψ_sm hψ1 hψ0 hψ_even hψ01
  obtain ⟨C₁, hC₁, H₀_1, hH₀_1, hBad_app⟩ :=
    hBad ε hε0 hε1 A₀ hA₀ k hk C_β E_bad hCβ hE_bad η hη_sm hη_supp hη01 ψ hψ_sm hψ1 hψ0 hψ_even hψ01
  obtain ⟨H_aux, hH_aux, hAux⟩ := exists_H_aux hε0 hε1 hA₀ hk hCβ hAQ
  set C_tot : ℝ := 2 + C₁ + 1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)
  have hC_tot : 0 < C_tot := by dsimp only [C_tot]; positivity
  refine ⟨A₀, hA₀, k, hk, C_tot, hC_tot, max (max H₀_4 H₀_2) (max H₀_1 H_aux),
    le_trans hH₀_4 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro H hH hHeven L B z inInt Jp hJp hJp_sp M N₀ M₁ M₂ N₁ N₂ Y
    hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hY_lo hY_hi hHYMN β hβ
    isActiveProd A_Y I_M I_N S_Y M_arc H_maj S_Y_maj
  have hH_4 : H₀_4 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH_2 : H₀_2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH_1 : H₀_1 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH_aux' : H_aux ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hH4 : 4 ≤ H := le_trans hH_aux hH_aux'
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  -- Degenerate case A_Y = ∅
  by_cases hAY_ne : A_Y.Nonempty
  swap
  · have hAY_empty : A_Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAY_ne
    have hSY0 : S_Y = 0 := by
      dsimp only [S_Y]; rw [hAY_empty]
      simp only [Finset.sum_empty, norm_zero, sq, mul_zero, Finset.sum_const_zero]
    have hSYmaj0 : S_Y_maj = 0 := by
      dsimp only [S_Y_maj]; rw [hAY_empty]; simp only [Finset.sum_empty]
    rw [hSY0, hSYmaj0, Complex.ofReal_zero, sub_zero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hC_tot.le (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
      (Nat.cast_nonneg Y)) (Real.rpow_nonneg hLpos.le _)
  -- Main non-empty case: unpack all 12 auxiliary inequalities for H ≥ H_aux
  obtain ⟨hT40, hExpH, hHsub, h2z, h5exp_z, h16exp_H, hJ_ge1_r, h2_le_Lm8, hDy_card_r, h6k_le_L,
    hErr1_le1, hErr2_le1⟩ := hAux H hH_aux'
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
    have h2 : (1 : ℝ) ≤ (M : ℝ) := h1.trans hM_lo
    exact_mod_cast h2
  have hN₀_ge1 : 1 ≤ N₀ := by
    have h1 : (1 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
    have h2 : (1 : ℝ) ≤ (N₀ : ℝ) := h1.trans hN₀_lo
    exact_mod_cast h2
  have hMN_lt : M * N₀ < H := lt_of_le_of_lt (Nat.mul_le_mul (hM1.trans hM12) (hN01.trans hN12)) hMN
  have hN2_le_H : N₂ ≤ H := by
    have hM2_ge1 : 1 ≤ M₂ := by omega
    calc N₂ = 1 * N₂ := (one_mul N₂).symm
      _ ≤ M₂ * N₂ := Nat.mul_le_mul_right N₂ hM2_ge1
      _ ≤ H := hMN.le
  have hY2 : 2 ≤ Y := by
    have hexp40 : (8 : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
      calc (8 : ℝ) ≤ 40 + 1 := by norm_num
        _ ≤ L ^ (ε / 8) + 1 := by linarith only [hT40]
        _ ≤ Real.exp (L ^ (ε / 8)) := Real.add_one_le_exp _
    have hY_ge2 : (2 : ℝ) ≤ (Y : ℝ) := by linarith only [hexp40, hY_lo]
    exact_mod_cast hY_ge2
  have h5Yz : 5 * (Y : ℝ) < Real.exp (L ^ ((3 : ℝ) / 4)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hY_hi (by norm_num)) h5exp_z
  have h4Y_sq : (4 * Y) * (4 * Y) ≤ M := by
    have h1 : ((4 * Y : ℕ) : ℝ) * ((4 * Y : ℕ) : ℝ) ≤ 16 * Real.exp (4 * L ^ (1 / 2 - ε / 8)) := by
      have hsq : (Y : ℝ) * (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) * Real.exp (2 * L ^ (1 / 2 - ε / 8)) :=
        mul_le_mul hY_hi hY_hi (Nat.cast_nonneg Y) (Real.exp_pos _).le
      rw [← Real.exp_add, show 2 * L ^ (1 / 2 - ε / 8) + 2 * L ^ (1 / 2 - ε / 8) = 4 * L ^ (1 / 2 - ε / 8) by ring] at hsq
      push_cast; linarith only [hsq]
    have h2 : ((4 * Y) * (4 * Y) : ℕ) ≤ M := by
      have hr : (((4 * Y) * (4 * Y) : ℕ) : ℝ) ≤ (M : ℝ) := by
        rw [Nat.cast_mul]; exact (h1.trans h16exp_H).trans hM_lo
      exact_mod_cast hr
    exact h2
  have h4Y_le_H : 4 * Y ≤ H := by
    have h1 : 4 * Y ≤ (4 * Y) * (4 * Y) := Nat.le_mul_self (4 * Y)
    have h2 : M ≤ M * N₀ := Nat.le_mul_of_pos_right M (by omega)
    omega
  -- Setup V_j, V, J, R, DyadicR, and prime-interval bounds
  let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
  let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
  let V := ∏ j ∈ Jp, V_j j
  let J := ⌊L ^ (ε / 16)⌋₊
  let m_exp := ⌊((1 / 2 - ε / 16) * Real.log L / Real.log 2)⌋₊
  let R := 2 ^ m_exp
  have hJ_ge1 : 1 ≤ J := Nat.le_floor (by exact_mod_cast hJ_ge1_r)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  obtain ⟨hVj_bds, hV_lo, hV_hi⟩ := Vj_bounds (ε := ε) hH4 hε0 hε1 hJp hT40 hExpH hHsub
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hVsq_le_L : V ^ 2 ≤ L := by
    calc V ^ 2 ≤ ((6 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
      _ = (6 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ L := h6k_le_L
  let isProdCard := fun (m c : ℕ) =>
    ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
      c = ∏ j ∈ Jp, ∏ p ∈ S j, p
  let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
  let H_min := fun (t : ℤ) (a b : ℕ) =>
    if (H : ℤ) ∣ t then
      ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
        MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
          (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
    else 0
  let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
  let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
    (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
      Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
  let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
    (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
  let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
  let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
    ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
  let goodState_of := fun (D : ℕ) (c : ℕ) (r : ℝ) =>
    (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
    (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
      let i_star := I.max' hI
      let lam_star := (2 : ℝ) ^ i_star * L ^ (ε / 8)
      let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
      let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
      let V_out := ∏ j ∈ Jp \ I, V_j j
      let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
        (fun b => c / b)
      let badT := fun (Tf : ℕ) =>
        ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
          d₁ * Z₁ ≠ d₂ * Z₂ ∧
          distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
            100 * Real.exp (-lam_star)
      ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
  let pairT_of := fun (D : ℕ) =>
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
      else 0
    ∑ α ∈ Finset.range H, (κ_J : ℂ) *
      ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
  let pairA_of := fun (D : ℕ) =>
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState_of D u.2 (r_fib α u.1) ∧ goodState_of D u'.2 (r_fib α u'.1) then K_T u u' else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
      else 0
    ∑ α ∈ Finset.range H, (κ_J : ℂ) *
      ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
  let isPrim := fun (a b m r n s : ℕ) =>
    Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  let S_Y_min_prim : ℂ :=
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
          β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
      else 0
  let DyadicR := (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
    (fun r => Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ ((2 ^ r : ℕ) : ℝ))
  -- Bounds on log(4*Y), DyadicR.card, and 2 * R
  have hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * L ^ (1 / 2 - ε / 8) := by
    have h4_le : (4 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)) := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4_e2 : (4 : ℝ) ≤ Real.exp 2 := by nlinarith only [he, hsq]
      exact h4_e2.trans (Real.exp_le_exp.mpr h2_le_Lm8)
    have h4Y_le : ((4 * Y : ℕ) : ℝ) ≤ Real.exp (3 * L ^ (1 / 2 - ε / 8)) := by
      push_cast
      calc (4 : ℝ) * (Y : ℝ)
          ≤ Real.exp (L ^ (1 / 2 - ε / 8)) * Real.exp (2 * L ^ (1 / 2 - ε / 8)) :=
            mul_le_mul h4_le hY_hi (Nat.cast_nonneg Y) (Real.exp_pos _).le
        _ = Real.exp (3 * L ^ (1 / 2 - ε / 8)) := by rw [← Real.exp_add]; ring_nf
    exact (Real.log_le_log (by positivity) h4Y_le).trans_eq (Real.log_exp _)
  have hJ_le_r : (J : ℝ) ≤ L ^ (ε / 16) := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hDyadic_card : (DyadicR.card : ℝ) ≤ L := by
    have hcard1 : DyadicR.card ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hlog_bd : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) ≤ 12 * L ^ (1 / 2 - ε / 16) := by
      have hpow_le : ((2 : ℝ) ^ Nat.log 2 ((4 * Y) ^ (2 * J))) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0))
      have hlog_ineq : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * Real.log 2 ≤
          (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
        exact h1
      have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hprod : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤ 6 * L ^ (1 / 2 - ε / 16) := by
        have h1 : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤
            (2 * L ^ (ε / 16)) * (3 * L ^ (1 / 2 - ε / 8)) :=
          mul_le_mul (by linarith only [hJ_le_r]) hlog4Y
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
        have h2 : (2 * L ^ (ε / 16)) * (3 * L ^ (1 / 2 - ε / 8)) = 6 * L ^ (1 / 2 - ε / 16) := by
          calc (2 * L ^ (ε / 16)) * (3 * L ^ (1 / 2 - ε / 8))
              = 6 * (L ^ (ε / 16) * L ^ (1 / 2 - ε / 8)) := by ring
            _ = 6 * L ^ (ε / 16 + (1 / 2 - ε / 8)) := by rw [← Real.rpow_add hLpos]
            _ = 6 * L ^ (1 / 2 - ε / 16) := by congr 2; ring
        linarith only [h1, h2]
      have h3 : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * (1 / 2) ≤ 6 * L ^ (1 / 2 - ε / 16) := by
        have := mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg (Nat.log 2 ((4 * Y) ^ (2 * J))))
        linarith only [this, hlog_ineq, hprod]
      linarith only [h3]
    have hcard_r : (DyadicR.card : ℝ) ≤ (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) + 1 := by exact_mod_cast hcard1
    linarith only [hcard_r, hlog_bd, hDy_card_r]
  have h2R_gt : L ^ (1 / 2 - ε / 16) < 2 * (R : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : (1 / 2 - ε / 16) * Real.log L / Real.log 2 < (m_exp : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hmul : (1 / 2 - ε / 16) * Real.log L < ((m_exp : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hlt
    have hexp1 : L ^ (1 / 2 - ε / 16) = Real.exp ((1 / 2 - ε / 16) * Real.log L) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hexp2 : 2 * (R : ℝ) = Real.exp (((m_exp : ℝ) + 1) * Real.log 2) := by
      dsimp only [R]
      rw [show 2 * ((2 ^ m_exp : ℕ) : ℝ) = (2 : ℝ) ^ (m_exp + 1) by push_cast; rw [pow_succ'],
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_add,
        Nat.cast_one, mul_comm]
    rw [hexp1, hexp2]
    exact Real.exp_lt_exp.mpr hmul
  -- Piece 1: Excision & absolute bound
  obtain ⟨hPiece1_raw, hAbs_raw⟩ := excision_and_abs_bound
    hH4 hε0 hε1 hA₀ hk hCβ hη01 hψ1 hψ0 hψ01 hJp hM_ge1 hN₀_ge1 hM1 hM12 hM2 hN01 hN12 hN2
    hMN hY2 hY_lo h2z h5Yz h4Y_sq hβ
  have hMN_Y_nn : 0 ≤ ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) := by positivity
  have hLAQ_pos : 0 < L ^ A_Q := Real.rpow_pos_of_pos hLpos A_Q
  have hPiece1 : ‖(S_Y : ℂ) - S_Y_maj - S_Y_min_prim‖ ≤ 1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hpow : L ^ (2 * C_β + 3 * A₀) = L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q := by
      rw [eq_div_iff hLAQ_pos.ne', ← Real.rpow_add hLpos]
    refine hPiece1_raw.trans ?_
    rw [hpow]
    have hrw : 10000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
          (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-L ^ (ε / 8) / 2) =
        (10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-L ^ (ε / 8) / 2)) * (((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw, one_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr1_le1 (div_nonneg hMN_Y_nn hLAQ_pos.le)
  -- Piece 2: Lemma 9.3 dyadic sum bound
  have hPiece2_raw := lemma93_dyadic_sum_bound (η := η) (ψ := ψ) (A₀ := A₀) hH4 hε0 hε1 hk hJ_ge1 hJp
    hM1 hM2 hN01 hN2 hN2_le_H hY1 h4Y_le_H h2z (fun j hj => (hVj_bds j hj).1) β hAY_ne
  have hPiece2 :
      ‖S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)‖ ≤
        1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hJsq : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6) := by
      have h1 : (J : ℝ) ^ 2 ≤ L ^ (ε / 8) := by
        calc (J : ℝ) ^ 2 ≤ (L ^ (ε / 16)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ_le_r 2
          _ = L ^ (ε / 8) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      have h2 : (J : ℝ) * (8 * L + 6) ≤ L ^ (ε / 16) * (8 * L + 6) :=
        mul_le_mul_of_nonneg_right hJ_le_r (by linarith only [hLpos])
      linarith only [h1, h2]
    have hcoeff_le :
        30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) ≤
        30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJsq (by positivity)) (Real.exp_pos _).le
    have hAbs_nn : 0 ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
            β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs; exact norm_nonneg _; exact le_rfl
    have hstep := hPiece2_raw.trans (mul_le_mul hcoeff_le hAbs_raw hAbs_nn (by positivity))
    have hpow : L ^ (2 * C_β + 3 * A₀) = L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q := by
      rw [eq_div_iff hLAQ_pos.ne', ← Real.rpow_add hLpos]
    refine hstep.trans ?_
    rw [hpow]
    have hrw : (30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * Real.exp (-L ^ (ε / 8))) *
          (1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4) =
        (30 * (k : ℝ) * (L ^ (ε / 8) + L ^ (ε / 16) * (8 * L + 6)) * 1536 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-L ^ (ε / 8))) * (((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw, one_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr2_le1 (div_nonneg hMN_Y_nn hLAQ_pos.le)
  -- Per-scale helper for D = 2^r with r ∈ DyadicR
  have hDy_props : ∀ r ∈ DyadicR,
      1 ≤ 2 ^ r ∧ Real.exp ((J : ℝ) * L ^ (ε / 8)) / 2 ≤ ((2 ^ r : ℕ) : ℝ) ∧
        2 ^ r ≤ (4 * Y) ^ (2 * J) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_rng, hr_lo⟩
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨Nat.one_le_pow r 2 (by norm_num), hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- Piece 3: Bad-state removal summed over DyadicR
  have hPiece3 :
      ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ ≤
        C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hper : ∀ r ∈ DyadicR,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ ≤
          V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad := by
      intro r hr
      obtain ⟨hD1, hD_lo, hD_hi⟩ := hDy_props r hr
      have hbad_D := hBad_app H hH_1 hHeven Jp hJp hJp_sp M N₀ M₁ M₂ N₁ N₂ Y (2 ^ r)
        hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hY_lo hY_hi hHYMN hAY_ne
        hD1 hD_lo hD_hi β hβ
      have hD_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal_nn : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hD_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) * ‖pairT_of (2 ^ r) - pairA_of (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (C₁ * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E_bad) :=
            mul_le_mul_of_nonneg_left hbad_D hscal_nn
        _ = V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad := by
            field_simp [hD_pos.ne']
    have hLE_eq : L ^ E_bad = L ^ A_Q * (L * L) := by
      dsimp only [E_bad]
      rw [Real.rpow_add hLpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    calc ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖
        ≤ ∑ r ∈ DyadicR, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ DyadicR, V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad :=
          Finset.sum_le_sum hper
      _ = ((DyadicR.card : ℝ) * V ^ 2) * (C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L * L) * (C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDyadic_card hVsq_le_L (sq_nonneg V) hLpos.le)
            (div_nonneg (mul_nonneg (mul_nonneg hC₁.le (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
              (Nat.cast_nonneg Y)) (Real.rpow_nonneg hLpos.le _))
      _ = C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
          rw [hLE_eq]; field_simp [hLpos.ne', hLAQ_pos.ne']
  -- Piece 4: Spectral reduction + Moment transfer + Relative moment contraction summed over DyadicR
  have hPiece4 :
      ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ ≤
        (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hper : ∀ r ∈ DyadicR,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ ≤
          V ^ 2 * (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) /
            (L ^ A_Q * (L * L)) := by
      intro r hr
      obtain ⟨hD1, hD_lo, hD_hi⟩ := hDy_props r hr
      set D : ℕ := 2 ^ r
      have hpairA := pairA_D_le_of_TR (J := J) (η := η) (H_min := H_min) (m_exp := m_exp)
        (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂)
        hH4 hε0 hε1 hk hCβ hJp hM_ge1 hN₀_ge1 hM1 hM2 hN01 hN2 hMN_lt hY1 hD1 h2z hV_pos hβ
        (fun t a b => H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b)
        (goodState_of D) r_fib
      have htrans := hTrans_app H hH_2 hHeven Jp hJp hJp_sp M N₀ Y D
        hM_lo hN₀_lo hMN_lt hY1 hY_lo hY_hi hHYMN hAY_ne hD1 hD_lo hD_hi
      have hcontr_all : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
          _ := fun s hs t₀ ht₀ r_tilde hr_t =>
        hContr_app H hH_4 hHeven Jp hJp hJp_sp M N₀ Y D
          hM_lo hN₀_lo hMN_lt hY1 hY_lo hY_hi hHYMN hAY_ne hD1 hD_lo hD_hi s hs t₀ ht₀ r_tilde hr_t
      have havg_bd := norm_avgM_le (B := C₄ * L ^ (-(2 * (R : ℝ)) * E₀))
        (mul_nonneg hC₄.le (Real.rpow_nonneg hLpos.le _)) _ hcontr_all
      exact piece4_single_scale_bound (V := V) hL hC₂ hC₄ rfl
        hD1 hY1 hM_ge1 hN₀_ge1 hJ_ge1 hR_ge1 hD_hi hJ_le_r hlog4Y h2R_gt
        hpairA htrans havg_bd
    calc ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖
        ≤ ∑ r ∈ DyadicR, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ DyadicR, V ^ 2 * (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) /
            (L ^ A_Q * (L * L)) := Finset.sum_le_sum hper
      _ = ((DyadicR.card : ℝ) * V ^ 2) *
            ((1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) /
              (L ^ A_Q * (L * L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L * L) *
            ((1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) /
              (L ^ A_Q * (L * L))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDyadic_card hVsq_le_L (sq_nonneg V) hLpos.le)
            (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
              (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀))) (Nat.cast_nonneg Y))
              (by positivity))
      _ = (1040 * Real.exp 9 * (C₂ + 15 * C₄ + 1)) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
          field_simp [hLpos.ne', hLAQ_pos.ne']
  -- Final 4-way triangle inequality closing MinorArcDeterminant!
  have hdecomp :
      (S_Y : ℂ) - S_Y_maj =
        ((S_Y : ℂ) - S_Y_maj - S_Y_min_prim) +
        (S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)) := by
    have hsplit_sum :
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)) =
        ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linear_combination -hsplit_sum
  rw [hdecomp]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hPiece1 hPiece2)) hPiece3)) hPiece4)).trans_eq
    (by dsimp only [C_tot]; ring)

end GoldbachChowlaMinorSplit


