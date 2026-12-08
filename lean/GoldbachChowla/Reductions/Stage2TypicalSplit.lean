import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
Conditional implications for the Stage-2 decomposition of the reflected typical
Möbius and Liouville targets in `research/change-sets/goldbach-chowla-typical-split.json`:

1. `typeII_bilinear_of_major_minor`:
   `MajorArcBilinear → MinorArcDeterminant → ReflectedTypeIIBilinear`
2. `typical_moebius_of_split`:
   `ReflectedTypeICancellation → ReflectedTypeIIBilinear → TypicalMoebiusCancellation`
3. `typical_liouville_of_split`:
   `ReflectedTypeICancellation → ReflectedTypeIIBilinear → TypicalLiouvilleCancellation`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachChowlaTypicalSplit

open scoped BigOperators

/-! ## 1. Frozen Target & Sub-Task Propositions (Verbatim Catalogue Statements) -/

abbrev TypicalMoebiusCancellation : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        ∀ b : Bool,
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)),
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (H - n) : ℝ)| ≤
            C * (H : ℝ) / L ^ A

abbrev TypicalLiouvilleCancellation : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        ∀ b : Bool,
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)),
            (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
            C * (H : ℝ) / L ^ A

abbrev ReflectedTypeICancellation : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A → ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ a : ℕ → ℝ, (∀ q, |a q| ≤ (q.divisors.card : ℝ)) →
        ∀ isLiouville : Bool,
          |∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
              q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ pat J (H - q * h)),
              (if isLiouville then (ArithmeticFunction.liouville (H - q * h) : ℝ)
               else (ArithmeticFunction.moebius (H - q * h) : ℝ))| ≤
            C * (H : ℝ) / L ^ A

abbrev ReflectedTypeIIBilinear : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A : ℝ, 0 < C_β → 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ L ^ C_β) →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
            C * (H : ℝ) / L ^ A

abbrev MajorArcBilinear : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
        (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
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
          ‖S_Y_maj‖ ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q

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

/-! ## 2. Elementary Real, Harmonic, Divisor & Smooth–Rough Helpers -/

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

private lemma sum_inv_sq_tail_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / (K : ℝ) := by
  have hle : ∑ n ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : K + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpos0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hpos1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hdiff : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) =
        (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      have h0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := hpos0.ne'
      have h1 : (n : ℝ) ≠ 0 := hpos1.ne'
      field_simp [h0, h1]
      linarith
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hpos0 hpos1) ?_
    rw [sq, hsub]
    nlinarith
  have hclosed : ∀ t, K ≤ t →
      ∑ n ∈ Finset.Icc (K + 1) t, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (t : ℝ) := by
    intro t ht
    induction t with
    | zero => omega
    | succ u ihu =>
      by_cases hu : u < K
      · have heq : u + 1 = K := by omega
        rw [heq]
        have hemp : Finset.Icc (K + 1) K = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty, sub_self]
      · have hKu : K ≤ u := by omega
        have hIcc' : Finset.Icc (K + 1) (u + 1) = insert (u + 1) (Finset.Icc (K + 1) u) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc', Finset.sum_insert (by simp), ihu hKu]
        simp only [Nat.add_sub_cancel]; ring
  by_cases hM : K ≤ M
  · refine hle.trans ?_
    rw [hclosed M hM]
    have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (K + 1) M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity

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

private lemma log_pow_le_const_mul_rpow {H : ℕ} {P δ : ℝ}
    (hH : 4 ≤ H) (hP : 0 ≤ P) (hδ : 0 < δ) :
    (Real.log (H : ℝ)) ^ P ≤
      (((Nat.ceil P).factorial : ℝ) / δ ^ P + 1 / δ ^ P) * (H : ℝ) ^ δ := by
  have hL : (1 : ℝ) < Real.log (H : ℝ) := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < Real.log (H : ℝ) := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hx : 0 ≤ δ * Real.log (H : ℝ) := by positivity
  have hraw := rpow_le_const_mul_exp hx hP
  have hmul : (δ * Real.log (H : ℝ)) ^ P = δ ^ P * (Real.log (H : ℝ)) ^ P :=
    Real.mul_rpow hδ.le hLpos.le
  rw [hmul] at hraw
  have hexp : Real.exp (δ * Real.log (H : ℝ)) = (H : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos hHpos, mul_comm]
  rw [hexp] at hraw
  have hHpow : (1 : ℝ) ≤ (H : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have hδP : (0 : ℝ) < δ ^ P := Real.rpow_pos_of_pos hδ P
  have hdiv : (Real.log (H : ℝ)) ^ P ≤ (((Nat.ceil P).factorial : ℝ) * (H : ℝ) ^ δ + 1) / δ ^ P := by
    rw [le_div_iff₀' hδP]
    exact hraw
  calc
    (Real.log (H : ℝ)) ^ P
        ≤ (((Nat.ceil P).factorial : ℝ) * (H : ℝ) ^ δ + 1) / δ ^ P := hdiv
    _ ≤ (((Nat.ceil P).factorial : ℝ) * (H : ℝ) ^ δ + (H : ℝ) ^ δ) / δ ^ P := by
          gcongr
    _ = (((Nat.ceil P).factorial : ℝ) / δ ^ P + 1 / δ ^ P) * (H : ℝ) ^ δ := by ring

private lemma sum_divisors_sq_div_le (H : ℕ) :
    ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤
      (Real.log (max H 1 : ℝ) + 1) ^ 4 := by
  -- Use τ(r)^2 ≤ ∑_{a*b*c*d = r} 1 (in fact ∑_{d1 ∣ r} ∑_{d2 ∣ r} 1 ≤ ∑_{a ∣ r} ∑_{b ∣ r} ∑_{c ∣ r} 1
  -- No, even simpler: τ(r) = ∑_{d ∣ r} 1, so τ(r)^2 / r = ∑_{a ∣ r} ∑_{b ∣ r} 1/r.
  -- Since lcm(a, b) ∣ r, write a = g * a', b = g * b' with g = gcd(a,b), r = g * a' * b' * m!
  -- Thus ∑_{r ≤ H} τ(r)^2 / r ≤ (∑_{g ≤ H} 1/g) * (∑_{a' ≤ H} 1/a') * (∑_{b' ≤ H} 1/b') * (∑_{m ≤ H} 1/m)!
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

/-! ### Smooth–Rough Factorization & Rankin Smooth-Tail Bound -/

private noncomputable def smoothPart (z : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (n.factorization p)

private noncomputable def roughPart (z : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), p ^ (n.factorization p)

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp at hdvd; exact absurd hdvd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma smoothPart_mul_roughPart (z : ℝ) (n : ℕ) :
    smoothPart z n * roughPart z n = n := by
  by_cases hn : n = 0
  · simp [smoothPart, roughPart, hn]
  · simp only [smoothPart, roughPart, hn, ↓reduceIte]
    have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) ≤ z)
      (fun p => p ^ (n.factorization p))
    have hnot : n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z) =
        n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [← hnot, hsplit, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn

private lemma smoothPart_pos {z : ℝ} {n : ℕ} (hn : n ≠ 0) : 0 < smoothPart z n := by
  simp only [smoothPart, hn, ↓reduceIte]
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma roughPart_pos {z : ℝ} {n : ℕ} (hn : n ≠ 0) : 0 < roughPart z n := by
  simp only [roughPart, hn, ↓reduceIte]
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma smoothPart_prime_le {z : ℝ} {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ smoothPart z n)
    (hn : n ≠ 0) : (p : ℝ) ≤ z := by
  simp only [smoothPart, hn, ↓reduceIte] at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
  rw [hqp]
  exact (Finset.mem_filter.mp hq).2

private lemma roughPart_prime_gt {z : ℝ} {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ roughPart z n)
    (hn : n ≠ 0) : z < (p : ℝ) := by
  simp only [roughPart, hn, ↓reduceIte] at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
  rw [hqp]
  exact (Finset.mem_filter.mp hq).2

private lemma isRough_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    roughPart z n = 1 ∨ z < ((roughPart z n).minFac : ℝ) := by
  by_cases h1 : roughPart z n = 1
  · exact Or.inl h1
  · right
    have hp : (roughPart z n).minFac.Prime := Nat.minFac_prime h1
    exact roughPart_prime_gt hp (Nat.minFac_dvd _) hn

private lemma coprime_smoothPart_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (smoothPart z n) (roughPart z n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd (smoothPart z n) (roughPart z n)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hd1 : p ∣ smoothPart z n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hd2 : p ∣ roughPart z n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hle := smoothPart_prime_le hp hd1 hn
  have hgt := roughPart_prime_gt hp hd2 hn
  linarith

private lemma isSmooth_of_mul_rough_unique {z : ℝ} {s r : ℕ}
    (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) ≤ z)
    (hr : r = 1 ∨ z < (r.minFac : ℝ)) :
    smoothPart z (s * r) = s ∧ roughPart z (s * r) = r := by
  have hcop : Nat.Coprime s r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd s r).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hps : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hle := hs p hp hps
    rcases hr with rfl | hgt
    · exact hp.not_dvd_one hpr
    · have hmin : r.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpr
      have : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmin)
      linarith
  have hmul0 : s * r ≠ 0 := mul_ne_zero hs0 hr0
  have hpf : (s * r).primeFactors = s.primeFactors ∪ r.primeFactors :=
    Nat.primeFactors_mul hs0 hr0
  have hdisj : Disjoint s.primeFactors r.primeFactors := hcop.disjoint_primeFactors
  have hfilt_s : (s * r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = s.primeFactors := by
    rw [hpf, Finset.filter_union]
    have h1 : s.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = s.primeFactors :=
      Finset.filter_true_of_mem fun p hp =>
        hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have h2 : r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rcases hr with rfl | hgt
      · simp at hp
      · have hprime := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hmin : r.minFac ≤ p := Nat.minFac_le_of_dvd hprime.two_le hdvd
        have : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmin)
        linarith
    rw [h1, h2, Finset.union_empty]
  have hs_eq : smoothPart z (s * r) = s := by
    simp only [smoothPart, hmul0, ↓reduceIte, hfilt_s]
    have hcongr : ∀ p ∈ s.primeFactors, p ^ ((s * r).factorization p) = p ^ (s.factorization p) := by
      intro p hp
      rw [Nat.factorization_mul hs0 hr0, Finsupp.add_apply]
      have hnotr : p ∉ r.primeFactors := Finset.disjoint_left.mp hdisj hp
      have hrzero : r.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hrzero, add_zero]
    rw [Finset.prod_congr rfl hcongr, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hs0
  refine ⟨hs_eq, ?_⟩
  have hprod := smoothPart_mul_roughPart z (s * r)
  rw [hs_eq] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs0) hprod

private lemma isRough_mul {z : ℝ} {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a = 1 ∨ z < (a.minFac : ℝ)) (hb : b = 1 ∨ z < (b.minFac : ℝ)) :
    a * b = 1 ∨ z < ((a * b).minFac : ℝ) := by
  by_cases h1 : a * b = 1
  · exact Or.inl h1
  · right
    have hp : (a * b).minFac.Prime := Nat.minFac_prime h1
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hda | hdb
    · rcases ha with rfl | hgt
      · exact absurd hda hp.not_dvd_one
      · have hle : a.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hda
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)
    · rcases hb with rfl | hgt
      · exact absurd hdb hp.not_dvd_one
      · have hle : b.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hdb
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)

private lemma isRough_of_dvd {z : ℝ} {d u : ℕ} (hdu : d ∣ u)
    (hu : u = 1 ∨ z < (u.minFac : ℝ)) : d = 1 ∨ z < (d.minFac : ℝ) := by
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpu : d.minFac ∣ u := dvd_trans (Nat.minFac_dvd d) hdu
    rcases hu with rfl | hgt
    · exact absurd hpu hp.not_dvd_one
    · have hle : u.minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp.two_le hpu
      exact lt_of_lt_of_le hgt (by exact_mod_cast hle)

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have hfa := h a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfa (ih h0s hfs) (Finset.prod_nonneg h0s) (le_trans h0a hfa)

/-! ## 3. Rankin Smooth-Tail Bound, Pattern Partition & Vaughan Reduction -/

private lemma sum_inv_primes_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 * (Real.log ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) + 1) := by
  set M := ⌊z⌋₊
  set K := Nat.log 2 M + 1
  have hM2 : 2 ≤ M := Nat.le_floor hz
  have hK1 : 1 ≤ K := by omega
  have hcover : (Finset.Icc 2 M).filter Nat.Prime ⊆
      (Finset.Icc 1 K).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨Nat.log 2 p, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hp.2⟩
    · have : 1 = Nat.log 2 2 := by decide
      rw [this]; exact Nat.log_mono_right hp.1.1
    · exact le_trans (Nat.log_mono_right hp.1.2) (by omega)
    · exact Nat.pow_log_le_self 2 (by omega)
    · exact Nat.lt_pow_succ_log_self (by decide) p
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p ha hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hstep1 :
      ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 K,
          ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity) ?_
    exact le_of_eq (Finset.sum_biUnion hdisj)
  have hdyadic : ∀ j ∈ Finset.Icc 1 K,
      ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (4 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hpowpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hdenpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2) := by positivity
    have hterm :
        ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_ge : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      have hlogp : (j : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
        have h1 : Real.log ((2 ^ j : ℕ) : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hpowpos hp_ge
        simpa [Nat.cast_pow, Real.log_pow] using h1
      rw [div_le_div_iff₀ hp_pos hdenpos, one_mul]
      have hmul := mul_le_mul hp_ge hlogp (by positivity) hp_pos.le
      linarith
    have hsub : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
        Nat.primesBelow (2 ^ (j + 1) + 1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp
      rw [Nat.mem_primesBelow]
      exact ⟨by omega, hp.2⟩
    have htheta_eq :
        ∑ p ∈ Nat.primesBelow (2 ^ (j + 1) + 1), Real.log (p : ℝ) =
          Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      have hfl : ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊ = 2 ^ (j + 1) := Nat.floor_natCast _
      rw [hfl]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        rw [Nat.mem_primesBelow]
        exact ⟨by omega, hp.2⟩
      · intro p hp hnot
        rw [Nat.mem_primesBelow] at hp
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
        exfalso
        exact hnot ⟨Nat.zero_le p, by omega⟩ hp.2
    have htheta_le : Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; ring
    calc
      ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
              Real.log (p : ℝ) / (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2)) := hterm
      _ = (∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
            (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2)) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ Nat.primesBelow (2 ^ (j + 1) + 1), Real.log (p : ℝ)) /
            (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2)) := by
            exact div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le))
              hdenpos.le
      _ = Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) /
            (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2)) := by rw [htheta_eq]
      _ ≤ (Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) /
            (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) * Real.log 2)) := by gcongr
      _ = (4 : ℝ) / (j : ℝ) := by
            rw [hlog4, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
            have h1 : ((2 ^ j : ℕ) : ℝ) ≠ 0 := hpowpos.ne'
            have h2 : (j : ℝ) ≠ 0 := hjpos.ne'
            have h3 : Real.log 2 ≠ 0 := hlog2.ne'
            field_simp [h1, h2, h3]
            norm_num
  calc
    ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 K, (4 : ℝ) / (j : ℝ) := le_trans hstep1 (Finset.sum_le_sum hdyadic)
    _ = 4 * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 4 * (Real.log (max (K : ℝ) 1) + 1) := by
          gcongr; exact harmonic_le_log_add_one K
    _ = 4 * (Real.log (K : ℝ) + 1) := by
          rw [max_eq_left (by exact_mod_cast hK1 : (1 : ℝ) ≤ (K : ℝ))]

private lemma sum_smooth_rpow_le_euler (H : ℕ) (hH : 1 ≤ H) (σ : ℝ) (hσ : 0 < σ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ σ)⁻¹ ≤
      ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ σ)⁻¹) := by
  classical
  induction P using Finset.induction with
  | empty =>
    have hsub : (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ ∅) = {1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hs1, _⟩, hemp⟩
        by_contra hne
        have hp := Nat.minFac_prime hne
        have hmem : s.minFac ∈ s.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, by omega⟩
        rw [hemp] at hmem
        simp at hmem
      · rintro rfl; exact ⟨⟨le_rfl, hH⟩, by simp⟩
    rw [hsub, Finset.sum_singleton, Finset.prod_empty, Nat.cast_one, Real.one_rpow, inv_one]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set S_new := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ insert p P)
    set S_old := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P)
    have hterm_le :
        ∑ s ∈ S_new, ((s : ℝ) ^ σ)⁻¹ ≤
          (∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k) *
            ∑ t ∈ S_old, ((t : ℝ) ^ σ)⁻¹ := by
      set f : ℕ → ℕ × ℕ := fun s => (s.factorization p, s / p ^ (s.factorization p))
      have hinj : Set.InjOn f (S_new : Set ℕ) := by
        intro a ha b hb hab
        have hk : a.factorization p = b.factorization p := congrArg Prod.fst hab
        have ht : a / p ^ (a.factorization p) = b / p ^ (b.factorization p) := congrArg Prod.snd hab
        calc
          a = p ^ (a.factorization p) * (a / p ^ (a.factorization p)) :=
                (Nat.mul_div_cancel' (Nat.ordProj_dvd a p)).symm
          _ = p ^ (b.factorization p) * (b / p ^ (b.factorization p)) := by rw [ht, hk]
          _ = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
      have hmaps : S_new.image f ⊆ Finset.range (H + 1) ×ˢ S_old := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsIcc, hspf⟩
        rcases Finset.mem_Icc.mp hsIcc with ⟨hs1, hsH⟩
        have hs0 : s ≠ 0 := by omega
        set k := s.factorization p
        set t := s / p ^ k
        have hpk_dvd : p ^ k ∣ s := Nat.ordProj_dvd s p
        have hpk_le : p ^ k ≤ s := Nat.le_of_dvd (by omega) hpk_dvd
        have hk_lt : k < H + 1 := by
          have h2k : k < 2 ^ k := Nat.lt_two_pow_self
          have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          omega
        have ht1 : 1 ≤ t := Nat.div_pos hpk_le (pow_pos hp.pos k)
        have htH : t ≤ H := le_trans (Nat.div_le_self s _) hsH
        have ht_dvd : t ∣ s := Nat.div_dvd_of_dvd hpk_dvd
        have hnotp : ¬ p ∣ t := by
          intro hpt
          have hpk1 : p ^ (k + 1) ∣ s := by
            rw [pow_succ]
            have hmul : p ^ k * p ∣ p ^ k * t := mul_dvd_mul_left (p ^ k) hpt
            rwa [Nat.mul_div_cancel' hpk_dvd] at hmul
          have hle := (hp.pow_dvd_iff_le_factorization hs0).mp hpk1
          omega
        have htpf : t.primeFactors ⊆ P := by
          intro q hq
          have hq_in : q ∈ insert p P := hspf (Nat.primeFactors_mono ht_dvd hs0 hq)
          rcases Finset.mem_insert.mp hq_in with rfl | hqP
          · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnotp
          · exact hqP
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htH⟩, htpf⟩⟩
      have hval : ∀ s ∈ S_new,
          (((p : ℝ) ^ σ)⁻¹) ^ (f s).1 * (((f s).2 : ℝ) ^ σ)⁻¹ = ((s : ℝ) ^ σ)⁻¹ := by
        intro s hs
        set k := s.factorization p
        set t := s / p ^ k
        have hs_eq : p ^ k * t = s := Nat.mul_div_cancel' (Nat.ordProj_dvd s p)
        have hs_real : ((p : ℝ) ^ k) * (t : ℝ) = (s : ℝ) := by exact_mod_cast hs_eq
        rw [← hs_real, Real.mul_rpow (by positivity) (by positivity), mul_inv,
          ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) σ,
          Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
      calc
        ∑ s ∈ S_new, ((s : ℝ) ^ σ)⁻¹
            = ∑ s ∈ S_new, ((((p : ℝ) ^ σ)⁻¹) ^ (f s).1 * (((f s).2 : ℝ) ^ σ)⁻¹) :=
                Finset.sum_congr rfl fun s hs => (hval s hs).symm
        _ = ∑ x ∈ S_new.image f, ((((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹) :=
                (Finset.sum_image (f := fun x : ℕ × ℕ => (((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹)
                  (g := f) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ S_old, ((((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
        _ = (∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k) *
              ∑ t ∈ S_old, ((t : ℝ) ^ σ)⁻¹ := by
                simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hgeom : ∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k ≤
        (1 : ℝ) / (1 - ((p : ℝ) ^ σ)⁻¹) := by
      set r := ((p : ℝ) ^ σ)⁻¹
      have hr0 : 0 ≤ r := by positivity
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hpσ
      rw [geom_sum_eq hr1.ne]
      have h1r : 0 < 1 - r := by linarith
      have hne : r - 1 = -(1 - r) := by ring
      rw [hne, div_neg, ← neg_div, neg_sub]
      refine div_le_div_of_nonneg_right ?_ h1r.le
      have : 0 ≤ r ^ (H + 1) := pow_nonneg hr0 _
      linarith
    rw [Finset.prod_insert hpP]
    refine le_trans hterm_le ?_
    exact mul_le_mul hgeom (ih hP')
      (Finset.sum_nonneg fun _ _ => by positivity)
      (by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
        have hr1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
        have hpos : 0 < 1 - ((p : ℝ) ^ σ)⁻¹ := by linarith
        positivity)

private lemma rankin_euler_bound {H : ℕ} (hH : 1 ≤ H) {L : ℝ} (hL16 : 16 ≤ L) :
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let η := L ^ (-(3 : ℝ) / 4)
    let P := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 - η))⁻¹ ≤
      64 * Real.exp (2 * Real.exp 1 * 17) * L ^ (24 : ℝ) := by
  classical
  intro z η P
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
    rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
  have hηhalf : η ≤ 1 / 2 := by
    have hinv : η = (L ^ ((3 : ℝ) / 4))⁻¹ := by
      have : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      rw [show η = L ^ (-(3 : ℝ) / 4) from rfl, this, Real.rpow_neg hLpos.le]
    rw [hinv]
    have : (L ^ ((3 : ℝ) / 4))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL34
    linarith
  have hσpos : 0 < 1 - η := by linarith
  have hz2 : (2 : ℝ) ≤ z := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans h2e (Real.exp_le_exp.mpr (by linarith))
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hE := sum_smooth_rpow_le_euler H hH (1 - η) hσpos P hPprime
  set P_small := P.filter (· ≤ 6)
  set P_large := P.filter (fun p => ¬ p ≤ 6)
  have hpos_term : ∀ p ∈ P, 0 ≤ (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) := by
    intro p hp
    have hpr := hPprime p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hpσ : (1 : ℝ) < (p : ℝ) ^ (1 - η) := Real.one_lt_rpow hp1 hσpos
    have : ((p : ℝ) ^ (1 - η))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
    have : 0 < 1 - ((p : ℝ) ^ (1 - η))⁻¹ := by linarith
    positivity
  have hsplit : ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) =
      (∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) *
        (∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) :=
    (Finset.prod_filter_mul_prod_filter_not P (· ≤ 6) _).symm
  have hsmall : ∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ 64 := by
    have hsub : P_small ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp6⟩
      have hpr := hPprime p hpP
      have hp2 := hpr.two_le
      have : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p
        · left; rfl
        · right; left; rfl
        · exfalso; exact absurd hpr (by decide)
        · right; right; rfl
        · exfalso; exact absurd hpr (by decide)
      simpa using this
    have hfactor : ∀ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ 4 := by
      intro p hp
      have hpr := hPprime p (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 - η) := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - η) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ (p : ℝ) ^ (1 - η) := Real.rpow_le_rpow (by norm_num) hp2 hσpos.le
      have hsqrt2 : (4 : ℝ) / 3 < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : ((4 : ℝ) / 3) ^ (2 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
      have hinv : ((p : ℝ) ^ (1 - η))⁻¹ ≤ 3 / 4 := by
        have : ((p : ℝ) ^ (1 - η))⁻¹ ≤ ((4 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith
      have hpos : 0 < 1 - ((p : ℝ) ^ (1 - η))⁻¹ := by linarith
      rw [div_le_iff₀ hpos]; linarith
    have hcard : P_small.card ≤ 3 := le_trans (Finset.card_le_card hsub) (by decide)
    calc
      ∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
          ≤ ∏ _p ∈ P_small, (4 : ℝ) :=
            prod_le_prod_nonneg (fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) hfactor
      _ = (4 : ℝ) ^ P_small.card := by simp
      _ ≤ (4 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard
      _ = 64 := by norm_num
  have hlarge : ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤
      Real.exp (2 * Real.exp 1 * 17) * L ^ (24 : ℝ) := by
    have hfactor : ∀ p ∈ P_large,
        (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ Real.exp (2 * Real.exp 1 / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp7⟩
      have hp_le_z : (p : ℝ) ≤ z :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2)
          (Nat.floor_le (by positivity))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_ge7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 7 ≤ p)
      have hpη : (p : ℝ) ^ η ≤ Real.exp 1 := by
        have h1 : (p : ℝ) ^ η ≤ z ^ η := Real.rpow_le_rpow hp_pos.le hp_le_z hηpos.le
        have hzη : z ^ η = Real.exp 1 := by
          show (Real.exp (L ^ ((3 : ℝ) / 4))) ^ (L ^ (-(3 : ℝ) / 4)) = Real.exp 1
          rw [← Real.exp_mul, ← Real.rpow_add hLpos]
          norm_num
        linarith
      set x := ((p : ℝ) ^ (1 - η))⁻¹
      have hx_eq : x = (p : ℝ) ^ η / (p : ℝ) := by
        rw [show x = ((p : ℝ) ^ (1 - η))⁻¹ from rfl, Real.rpow_sub hp_pos, Real.rpow_one, inv_div]
      have hx_le : x ≤ Real.exp 1 / (p : ℝ) := by
        rw [hx_eq]; exact div_le_div_of_nonneg_right hpη hp_pos.le
      have hx_half : x ≤ 1 / 2 := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 1 / (p : ℝ) ≤ 3 / 7 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]; nlinarith
        linarith
      have hx0 : 0 ≤ x := by positivity
      have h1x : 0 < 1 - x := by linarith
      have hexp_le : (1 : ℝ) / (1 - x) ≤ Real.exp (2 * x) := by
        rw [div_le_iff₀ h1x]
        have hadd := Real.add_one_le_exp (2 * x)
        nlinarith
      have h2x : 2 * x ≤ 2 * Real.exp 1 / (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 2)
        rwa [mul_div_assoc'] at this
      exact le_trans hexp_le (Real.exp_le_exp.mpr h2x)
    have hprod_le : ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤
        Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      calc
        ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
            ≤ ∏ p ∈ P_large, Real.exp (2 * Real.exp 1 / (p : ℝ)) :=
              prod_le_prod_nonneg (fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) hfactor
        _ = Real.exp (∑ p ∈ P_large, 2 * Real.exp 1 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * Real.exp 1 * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ)) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
                (by positivity)
    have hsum_p : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log L + 17 := by
      have h1 := sum_inv_primes_le hz2
      have hK_le : ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * L := by
        have hpow : ((2 : ℝ) ^ (Nat.log 2 ⌊z⌋₊)) ≤ z := by
          have hfl : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by positivity)
          have hle : (2 ^ Nat.log 2 ⌊z⌋₊ : ℕ) ≤ ⌊z⌋₊ :=
            Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne'
          exact le_trans (by exact_mod_cast hle) hfl
        have hlog : (Nat.log 2 ⌊z⌋₊ : ℝ) * Real.log 2 ≤ Real.log z := by
          have := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at this
        have hlogz : Real.log z = L ^ ((3 : ℝ) / 4) := Real.log_exp _
        have hL34_le : L ^ ((3 : ℝ) / 4) ≤ L := by
          simpa using Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num : (3 : ℝ) / 4 ≤ 1)
        have hlog2_ge : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hnat_le : (Nat.log 2 ⌊z⌋₊ : ℝ) ≤ 2 * L := by
          have h0 : (0 : ℝ) ≤ (Nat.log 2 ⌊z⌋₊ : ℝ) := by positivity
          nlinarith [hlog, hlogz, hL34_le, hlog2_ge, h0]
        push_cast; linarith [hnat_le, hL16]
      have hlogK : Real.log ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log 3 + Real.log L := by
        have := Real.log_le_log (by positivity) hK_le
        rwa [Real.log_mul (by norm_num) hLpos.ne'] at this
      have hlog3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [h2e, hsq]
      linarith [h1, hlogK, hlog3]
    have h8e : 2 * Real.exp 1 * 4 ≤ 24 := by linarith [Real.exp_one_lt_d9]
    calc
      ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
          ≤ Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := hprod_le
      _ ≤ Real.exp (2 * Real.exp 1 * (4 * Real.log L + 17)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_p (by positivity))
      _ = Real.exp (2 * Real.exp 1 * 17) * Real.exp ((2 * Real.exp 1 * 4) * Real.log L) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (2 * Real.exp 1 * 17) * L ^ (2 * Real.exp 1 * 4) := by
            rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
      _ ≤ Real.exp (2 * Real.exp 1 * 17) * L ^ (24 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le h8e) (by positivity)
  calc
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 - η))⁻¹
        ≤ ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) := hE
    _ = (∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) *
          (∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) := hsplit
    _ ≤ 64 * (Real.exp (2 * Real.exp 1 * 17) * L ^ (24 : ℝ)) :=
          mul_le_mul hsmall hlarge
            (Finset.prod_nonneg fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) (by norm_num)
    _ = 64 * Real.exp (2 * Real.exp 1 * 17) * L ^ (24 : ℝ) := by ring

private lemma rankin_smooth_tail_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
        C * (H : ℝ) / L ^ A := by
  classical
  set Pexp : ℝ := 4 * (A + 25)
  have hPpos : 0 < Pexp := by positivity
  set K₀ : ℝ := (((Nat.ceil Pexp).factorial : ℝ) + 1) * ((100 : ℝ) ^ Pexp)
  have hK₀pos : 0 < K₀ := by positivity
  set C₀ : ℝ := 2 * 64 * Real.exp (2 * Real.exp 1 * 17) * K₀
  have hC₀pos : 0 < C₀ := by positivity
  set H₀ : ℕ := max (2 ^ 200) (Nat.ceil (Real.exp 16))
  have hH₀4 : 4 ≤ H₀ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C₀, hC₀pos, H₀, hH₀4, fun H hH => ?_⟩
  intro L z W
  have hH200 : 2 ^ 200 ≤ H := le_trans (le_max_left _ _) hH
  have hHexp16 : Real.exp 16 ≤ (H : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hH)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL16 : (16 : ℝ) ≤ L := by
    have := Real.log_le_log (Real.exp_pos 16) hHexp16
    rwa [Real.log_exp] at this
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  set η : ℝ := L ^ (-(3 : ℝ) / 4)
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have hηhalf : η ≤ 1 / 2 := by
    have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
      rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
    have hinv : η = (L ^ ((3 : ℝ) / 4))⁻¹ := by
      have : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      rw [show η = L ^ (-(3 : ℝ) / 4) from rfl, this, Real.rpow_neg hLpos.le]
    rw [hinv]
    have : (L ^ ((3 : ℝ) / 4))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL34
    linarith
  have hH100_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have h4 : (4 : ℝ) = ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hH200) (by norm_num)
  have hWge : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (W : ℝ) := by
    have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hWpos : (0 : ℝ) < (W : ℝ) := by linarith
  set P := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  set S_sm := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P)
  have hmarkov :
      (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
        (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := by
    have h1 :
        (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
          ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η := by
      have hcard :
          (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) =
            ∑ _n ∈ (Finset.Ioo 0 H).filter (fun n => W < smoothPart z n), (1 : ℝ) := by simp
      rw [hcard]
      refine le_trans (Finset.sum_le_sum fun n hn => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      have hgt : (W : ℝ) < (smoothPart z n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2
      have hge1 : (1 : ℝ) ≤ (smoothPart z n : ℝ) / (W : ℝ) := by
        rw [one_le_div hWpos]; exact hgt.le
      exact Real.one_le_rpow hge1 hηpos.le
    have h2 :
        ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η ≤
          ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, (s : ℝ) ^ η * ((H : ℝ) / (s : ℝ)) := by
      have hrewrite :
          ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η =
            ((W : ℝ) ^ η)⁻¹ * ∑ n ∈ Finset.Ioo 0 H, (smoothPart z n : ℝ) ^ η := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.div_rpow (by positivity) hWpos.le, div_eq_inv_mul]
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmaps : ∀ n ∈ Finset.Ioo 0 H, smoothPart z n ∈ S_sm := by
        intro n hn
        rcases Finset.mem_Ioo.mp hn with ⟨hn0, hnH⟩
        have hs_pos : 0 < smoothPart z n := smoothPart_pos (by omega)
        have hs_dvd : smoothPart z n ∣ n := ⟨roughPart z n, (smoothPart_mul_roughPart z n).symm⟩
        have hs_le : smoothPart z n ≤ H := le_trans (Nat.le_of_dvd hn0 hs_dvd) hnH.le
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, fun p hp => ?_⟩
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hple := smoothPart_prime_le hprime hpdvd (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_floor hple⟩, hprime⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun s hs => ?_
      have hfib_eq :
          ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n = s), (smoothPart z n : ℝ) ^ η =
            (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card : ℝ) * (s : ℝ) ^ η := by
        rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]]
        simp
      rw [hfib_eq, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hcard_le : ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card ≤ H / s := by
        have hsub : ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).image (· / s) ⊆
            Finset.Icc 1 (H / s) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
          rcases Finset.mem_filter.mp hn with ⟨hnI, hseq⟩
          rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
          have hdvd : s ∣ n := ⟨roughPart z n, by rw [← hseq, smoothPart_mul_roughPart]⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdvd) (by omega),
            Nat.div_le_div_right hnH.le⟩
        have hinj : Set.InjOn (· / s) (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)) : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have hda : s ∣ a := ⟨roughPart z a, by rw [← (Finset.mem_filter.mp ha).2, smoothPart_mul_roughPart]⟩
          have hdb : s ∣ b := ⟨roughPart z b, by rw [← (Finset.mem_filter.mp hb).2, smoothPart_mul_roughPart]⟩
          calc a = s * (a / s) := (Nat.mul_div_cancel' hda).symm
            _ = s * (b / s) := by rw [hab]
            _ = b := Nat.mul_div_cancel' hdb
        calc
          ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card
              = (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).image (· / s)).card :=
                  (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (H / s)).card := Finset.card_le_card hsub
          _ = H / s := by simp
      exact le_trans (by exact_mod_cast hcard_le) (Nat.cast_div_le)
    have h3 :
        ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, (s : ℝ) ^ η * ((H : ℝ) / (s : ℝ)) =
          (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hspos : (0 : ℝ) < (s : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega : 0 < s)
      rw [Real.rpow_sub hspos, Real.rpow_one, inv_div]
      ring
    linarith [h1, h2, h3]
  have heuler := rankin_euler_bound (by omega : 1 ≤ H) hL16
  have hW_inv : ((W : ℝ) ^ η)⁻¹ ≤ 2 * K₀ / L ^ (A + 25) := by
    have hWlow : (1 : ℝ) / 2 * Real.exp (L ^ ((1 : ℝ) / 4) / 100) ≤ (W : ℝ) ^ η := by
      have h1 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ η ≤ (W : ℝ) ^ η :=
        Real.rpow_le_rpow (by positivity) hWge hηpos.le
      have h2 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ η =
          ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ η / (2 : ℝ) ^ η :=
        Real.div_rpow (by positivity) (by norm_num) _
      have h2η : (2 : ℝ) ^ η ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : η ≤ 1)
      have hHη : ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ η = Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by
        rw [← Real.rpow_mul hHpos.le, Real.rpow_def_of_pos hHpos]
        congr 1
        have hmul : L * (1 / 100 * L ^ (-(3 : ℝ) / 4)) = (L ^ (1 : ℝ) * L ^ (-(3 : ℝ) / 4)) / 100 := by
          rw [Real.rpow_one]; ring
        rw [hmul, ← Real.rpow_add hLpos]
        norm_num
      have h3 : Real.exp (L ^ ((1 : ℝ) / 4) / 100) / 2 ≤
          Real.exp (L ^ ((1 : ℝ) / 4) / 100) / (2 : ℝ) ^ η :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos (by norm_num) _) h2η
      rw [h2, hHη] at h1
      linarith [h1, h3]
    have hcrush : L ^ (A + 25) ≤ K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by
      have hx : 0 ≤ L ^ ((1 : ℝ) / 4) / 100 := by positivity
      have hraw := rpow_le_const_mul_exp hx hPpos.le
      have hmul : (L ^ ((1 : ℝ) / 4) / 100) ^ Pexp = L ^ (A + 25) / (100 : ℝ) ^ Pexp := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hLpos.le]
        congr 1; simp only [Pexp]; ring
      rw [hmul, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hraw
      have hexp1 : (1 : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 4) / 100) := Real.one_le_exp hx
      calc
        L ^ (A + 25)
            ≤ (((Nat.ceil Pexp).factorial : ℝ) * Real.exp (L ^ ((1 : ℝ) / 4) / 100) + 1) *
                (100 : ℝ) ^ Pexp := hraw
        _ ≤ (((Nat.ceil Pexp).factorial : ℝ) * Real.exp (L ^ ((1 : ℝ) / 4) / 100) +
              Real.exp (L ^ ((1 : ℝ) / 4) / 100)) * (100 : ℝ) ^ Pexp := by gcongr
        _ = K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by simp only [K₀]; ring
    have hWeta_pos : 0 < (W : ℝ) ^ η := Real.rpow_pos_of_pos hWpos _
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _), inv_mul_le_iff₀ hWeta_pos]
    calc
      L ^ (A + 25) ≤ K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := hcrush
      _ = 2 * K₀ * ((1 : ℝ) / 2 * Real.exp (L ^ ((1 : ℝ) / 4) / 100)) := by ring
      _ ≤ 2 * K₀ * (W : ℝ) ^ η := by gcongr
      _ = (W : ℝ) ^ η * (2 * K₀) := by ring
  have hL_ratio : L ^ (24 : ℝ) / L ^ (A + 25) ≤ (1 : ℝ) / L ^ A := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
      ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  calc
    (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ)
        ≤ (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := hmarkov
    _ ≤ (H : ℝ) * (2 * K₀ / L ^ (A + 25)) * (64 * Real.exp (2 * Real.exp 1 * 17) * L ^ (24 : ℝ)) := by
          gcongr
    _ = C₀ * (H : ℝ) * (L ^ (24 : ℝ) / L ^ (A + 25)) := by simp only [C₀]; ring
    _ ≤ C₀ * (H : ℝ) * ((1 : ℝ) / L ^ A) := by gcongr
    _ = C₀ * (H : ℝ) / L ^ A := by ring

/-! ### Disjoint Pattern Partition & Smooth Invariance of `hit` / `typ` -/

private lemma card_filter_rank_lt (S : Finset ℕ) (m : ℕ) (hm : m ≤ S.card) :
    (S.filter (fun j => (S.filter (· < j)).card < m)).card = m := by
  classical
  have hcard : ∀ (T : Finset ℕ) (r : ℕ), r ≤ T.card →
      (T.filter (fun j => (T.filter (· < j)).card < r)).card = r := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro r hr
      by_cases hT : T = ∅
      · subst hT; simp at hr; subst hr; simp
      · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        set M := T.max' hne
        have hMT : M ∈ T := Finset.max'_mem T hne
        set T' := T.erase M
        have hT'sub : T' ⊂ T := Finset.erase_ssubset hMT
        have hT'card : T'.card + 1 = T.card := by
          have := Finset.card_erase_add_one hMT; omega
        have hlt_M : ∀ j ∈ T', j < M := fun j hj =>
          lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
        have hrank_eq : ∀ j ∈ T', (T.filter (· < j)).card = (T'.filter (· < j)).card := by
          intro j hj
          congr 1
          ext x
          simp only [Finset.mem_filter, T', Finset.mem_erase]
          constructor
          · intro ⟨hxT, hxj⟩
            refine ⟨⟨?_, hxT⟩, hxj⟩
            rintro rfl
            have := hlt_M j hj; omega
          · intro ⟨⟨_, hxT⟩, hxj⟩; exact ⟨hxT, hxj⟩
        have hrank_M : (T.filter (· < M)).card = T'.card := by
          have : T.filter (· < M) = T' := by
            ext x
            simp only [Finset.mem_filter, T', Finset.mem_erase]
            constructor
            · intro ⟨hxT, hxM⟩; exact ⟨ne_of_lt hxM, hxT⟩
            · intro ⟨hxne, hxT⟩; exact ⟨hxT, lt_of_le_of_ne (Finset.le_max' T x hxT) hxne⟩
          rw [this]
        by_cases hreq : r = T.card
        · subst hreq
          have hall : T.filter (fun j => (T.filter (· < j)).card < T.card) = T := by
            refine Finset.filter_true_of_mem fun j hj => ?_
            have hss : T.filter (· < j) ⊂ T := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
              have hmem : j ∈ T.filter (· < j) := heq.symm ▸ hj
              exact lt_irrefl j (Finset.mem_filter.mp hmem).2
            exact Finset.card_lt_card hss
          rw [hall]
        · have hr' : r ≤ T'.card := by omega
          have hfilt_eq : T.filter (fun j => (T.filter (· < j)).card < r) =
              T'.filter (fun j => (T'.filter (· < j)).card < r) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hjT, hjr⟩
              by_cases hjM : j = M
              · subst hjM; rw [hrank_M] at hjr; omega
              · have hjT' : j ∈ T' := Finset.mem_erase.mpr ⟨hjM, hjT⟩
                rw [hrank_eq j hjT'] at hjr
                exact ⟨hjT', hjr⟩
            · intro ⟨hjT', hjr⟩
              exact ⟨Finset.mem_of_mem_erase hjT', by rwa [hrank_eq j hjT']⟩
          rw [hfilt_eq]
          exact ih T' hT'sub r hr'
  exact hcard S m hm

private lemma card_powersetCard_B_le {H : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (m : ℕ) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    (((Finset.range B).powersetCard m).card : ℝ) ≤ ((m.factorial : ℝ) + 1) * L := by
  intro L B
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB_le : (B : ℝ) ≤ Real.log L := by
    have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
    have h1 : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (by positivity)
    have h2 : (1 / 2 - ε / 4) / Real.log 2 ≤ 1 := by
      rw [div_le_one hlog2]; linarith
    have h3 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 =
        ((1 / 2 - ε / 4) / Real.log 2) * Real.log L := by ring
    rw [h3] at h1
    nlinarith
  have hchoose : B.choose m ≤ B ^ m := Nat.choose_le_pow B m
  have hcard : ((Finset.range B).powersetCard m).card = B.choose m := by simp
  rw [hcard]
  have hpow : (B.choose m : ℝ) ≤ (Real.log L) ^ (m : ℝ) := by
    calc
      (B.choose m : ℝ) ≤ ((B ^ m : ℕ) : ℝ) := by exact_mod_cast hchoose
      _ = (B : ℝ) ^ m := by push_cast; rfl
      _ = (B : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.log L) ^ (m : ℝ) := Real.rpow_le_rpow (by positivity) hB_le (by positivity)
  have hraw := rpow_le_const_mul_exp hlogL0 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  rw [Nat.ceil_natCast, Real.exp_log hLpos] at hraw
  linarith

private lemma hit_smoothPart_iff {H : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    {j n : ℕ} (hn : n ≠ 0) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let hit := fun j m : ℕ =>
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
        p ∣ m
    j < B → (hit j n ↔ hit j (smoothPart z n)) := by
  intro L B z hit hjB
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ≤ z := by
    apply Real.exp_le_exp.mpr
    have hpow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := by
      have : j + 1 ≤ B := hjB
      calc
        (2 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) this
    have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
      have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
      have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
        Nat.floor_le (by positivity)
      have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := by
        rwa [le_div_iff₀ hlog2] at hB
      calc
        (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
        _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    calc
      2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) = (2 * (2 : ℝ) ^ j) * L ^ (ε / 8) := by ring
      _ ≤ (2 : ℝ) ^ B * L ^ (ε / 8) := by gcongr
      _ ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) := by gcongr
      _ = L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
      _ ≤ L ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  constructor
  · rintro ⟨p, hp, hpH, hlo, hhi, hpn⟩
    refine ⟨p, hp, hpH, hlo, hhi, ?_⟩
    rw [← smoothPart_mul_roughPart z n] at hpn
    rcases hp.dvd_mul.mp hpn with hps | hpr
    · exact hps
    · exfalso
      have hgt := roughPart_prime_gt hp hpr hn
      linarith
  · rintro ⟨p, hp, hpH, hlo, hhi, hps⟩
    exact ⟨p, hp, hpH, hlo, hhi, dvd_trans hps ⟨roughPart z n, (smoothPart_mul_roughPart z n).symm⟩⟩

/-! ### Exact Vaughan Identity for `moebius` & Rough Prime-Square Removal -/

private lemma sum_moebius_divisors_real (v : ℕ) :
    ∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ) = if v = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f v)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius x : ℝ) *
    ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hv0 : v ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hdvd : d ∣ v := (Nat.mem_divisors.mp hd).1
  have hq0 : v / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdvd)
    (Nat.pos_of_mem_divisors hd)).ne'
  simp [hq0]

private lemma vaughan_moebius_identity (U u : ℕ) (hu : 1 ≤ u) :
    (ArithmeticFunction.moebius u : ℝ) =
      (if u ≤ U then 2 * (ArithmeticFunction.moebius u : ℝ) else 0)
      - ∑ d ∈ u.divisors.filter (· ≤ U ^ 2),
          (∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ U ∧ d / d₁ ≤ U),
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ))
      + ∑ m ∈ u.divisors.filter (U < ·),
          (ArithmeticFunction.moebius m : ℝ) *
            (∑ d ∈ (u / m).divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ)) := by
  classical
  let M : ℕ → ℝ := fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0
  let M' : ℕ → ℝ := fun n => if U < n then (ArithmeticFunction.moebius n : ℝ) else 0
  have hMM' : ∀ n, M n + M' n = (ArithmeticFunction.moebius n : ℝ) := by
    intro n; simp only [M, M']; split_ifs <;> first | omega | ring
  have hM'_eq : ∀ n, M' n = (ArithmeticFunction.moebius n : ℝ) - M n := fun n => by linarith [hMM' n]
  -- Expand S_II := ∑ m ∈ u.divisors, M' m * ∑ d ∈ (u / m).divisors, M' d
  have hII_eq :
      ∑ m ∈ u.divisors.filter (U < ·),
        (ArithmeticFunction.moebius m : ℝ) *
          (∑ d ∈ (u / m).divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ)) =
      ∑ m ∈ u.divisors, M' m * ∑ d ∈ (u / m).divisors, M' d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [M']
    split_ifs with hm
    · rw [Finset.sum_filter]
    · simp
  have hinner : ∀ m ∈ u.divisors,
      ∑ d ∈ (u / m).divisors, M' d =
        (if m = u then (1 : ℝ) else 0) - ∑ d ∈ (u / m).divisors, M d := by
    intro m hm
    have hsum : ∑ d ∈ (u / m).divisors, (M d + M' d) = if u / m = 1 then (1 : ℝ) else 0 := by
      simp_rw [hMM']
      exact sum_moebius_divisors_real (u / m)
    rw [Finset.sum_add_distrib] at hsum
    have hiff : u / m = 1 ↔ m = u := by
      have hdvd := Nat.dvd_of_mem_divisors hm
      have hmpos := Nat.pos_of_mem_divisors hm
      constructor
      · intro hq; calc m = m * (u / m) := by rw [hq, mul_one]
          _ = u := Nat.mul_div_cancel' hdvd
      · rintro rfl; exact Nat.div_self (by omega)
    rw [if_congr hiff rfl rfl] at hsum
    linarith
  have hpart1 : ∑ m ∈ u.divisors, M' m * (if m = u then (1 : ℝ) else 0) = M' u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro m _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  -- Swap sum: ∑_{m ∣ u} μ(m) ∑_{d ∣ u/m} M(d) = ∑_{d ∣ u} M(d) ∑_{m ∣ u/d} μ(m) = M(u)
  have hswap : ∀ f g : ℕ → ℝ,
      ∑ m ∈ u.divisors, f m * ∑ d ∈ (u / m).divisors, g d =
        ∑ d ∈ u.divisors, g d * ∑ m ∈ (u / d).divisors, f m := by
    intro f g
    simp_rw [Finset.mul_sum]
    have h1 : ∑ m ∈ u.divisors, ∑ d ∈ (u / m).divisors, f m * g d =
        ∑ p ∈ (u.divisors ×ˢ u.divisors).filter (fun p => p.1 * p.2 ∣ u), f p.1 * g p.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := u.divisors) (g := Prod.fst)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      refine Finset.sum_congr rfl fun m hm => ?_
      refine Finset.sum_bij (fun d _ => (m, d)) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_product]
        have hdm : d ∣ u / m := Nat.dvd_of_mem_divisors hd
        have hmd : m * d ∣ u := by
          have := mul_dvd_mul_left m hdm
          rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)] at this
        have hdu : d ∣ u := dvd_trans (dvd_mul_left d m) hmd
        exact ⟨⟨⟨hm, Nat.mem_divisors.mpr ⟨hdu, by omega⟩⟩, hmd⟩, trivial⟩
      · intro a _ b _ hab; exact congrArg Prod.snd hab
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpP, hmd⟩
        have hm_pos := Nat.pos_of_mem_divisors hm
        have hdm : p.2 ∣ u / p.1 := by
          rcases hmd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have : p.1 * (u / p.1) = p.1 * (p.2 * c) := by
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), ← mul_assoc, hc]
          exact Nat.eq_of_mul_eq_mul_left hm_pos this
        exact ⟨p.2, Nat.mem_divisors.mpr ⟨hdm, (Nat.div_pos (Nat.le_of_dvd (by omega)
          (Nat.dvd_of_mem_divisors hm)) hm_pos).ne'⟩, rfl⟩
      · intro d _; rfl
    have h2 : ∑ d ∈ u.divisors, ∑ m ∈ (u / d).divisors, g d * f m =
        ∑ p ∈ (u.divisors ×ˢ u.divisors).filter (fun p => p.1 * p.2 ∣ u), f p.1 * g p.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := u.divisors) (g := Prod.snd)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
      refine Finset.sum_congr rfl fun d hd => ?_
      refine Finset.sum_bij (fun m _ => (m, d)) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_product]
        have hmd' : m ∣ u / d := Nat.dvd_of_mem_divisors hm
        have hmd : m * d ∣ u := by
          have := mul_dvd_mul_right hmd' d
          rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at this
        have hmu : m ∣ u := dvd_trans (dvd_mul_right m d) hmd
        exact ⟨⟨⟨Nat.mem_divisors.mpr ⟨hmu, by omega⟩, hd⟩, hmd⟩, trivial⟩
      · intro a _ b _ hab; exact congrArg Prod.fst hab
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpP, hmd⟩
        have hd_pos := Nat.pos_of_mem_divisors hd
        have hmd' : p.1 ∣ u / p.2 := by
          rcases hmd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have : p.2 * (u / p.2) = p.2 * (p.1 * c) := by
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]; linarith
          exact Nat.eq_of_mul_eq_mul_left hd_pos this
        exact ⟨p.1, Nat.mem_divisors.mpr ⟨hmd', (Nat.div_pos (Nat.le_of_dvd (by omega)
          (Nat.dvd_of_mem_divisors hd)) hd_pos).ne'⟩, rfl⟩
      · intro m _; ring
    rw [h1, ← h2]
  have hpart2 : ∑ m ∈ u.divisors, (ArithmeticFunction.moebius m : ℝ) * ∑ d ∈ (u / m).divisors, M d = M u := by
    rw [hswap]
    have hcongr : ∀ d ∈ u.divisors,
        M d * ∑ m ∈ (u / d).divisors, (ArithmeticFunction.moebius m : ℝ) =
          M d * (if d = u then 1 else 0) := by
      intro d hd
      rw [sum_moebius_divisors_real]
      have hiff : u / d = 1 ↔ d = u := by
        have hdvd := Nat.dvd_of_mem_divisors hd
        have hdpos := Nat.pos_of_mem_divisors hd
        constructor
        · intro hq; calc d = d * (u / d) := by rw [hq, mul_one]
            _ = u := Nat.mul_div_cancel' hdvd
        · rintro rfl; exact Nat.div_self (by omega)
      rw [if_congr hiff rfl rfl]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_eq_single u]
    · simp
    · intro d _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  -- Group ∑_{m ∣ u} M m * ∑_{d ∣ u/m} M d by k = m * d ∣ u
  have hpart3 :
      ∑ m ∈ u.divisors, M m * ∑ d ∈ (u / m).divisors, M d =
        ∑ k ∈ u.divisors.filter (· ≤ U ^ 2),
          ∑ d₁ ∈ k.divisors.filter (fun d₁ => d₁ ≤ U ∧ k / d₁ ≤ U),
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (k / d₁) : ℝ) := by
    -- Express both as sum over pairs (m, d) with m * d ∣ u, m ≤ U, d ≤ U
    set P := (u.divisors ×ˢ u.divisors).filter (fun p => p.1 * p.2 ∣ u ∧ p.1 ≤ U ∧ p.2 ≤ U)
    have hL : ∑ m ∈ u.divisors, M m * ∑ d ∈ (u / m).divisors, M d =
        ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := u.divisors) (g := Prod.fst)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      by_cases hmU : m ≤ U
      · simp only [M, hmU, ↓reduceIte]
        trans ∑ d ∈ (u / m).divisors.filter (· ≤ U),
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius d : ℝ)
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
        · refine Finset.sum_bij (fun d _ => (m, d)) ?_ ?_ ?_ ?_
          · intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hd', hdU⟩
            have hdm := Nat.dvd_of_mem_divisors hd'
            have hmd : m * d ∣ u := by
              have := mul_dvd_mul_left m hdm
              rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)] at this
            have hdu : d ∣ u := dvd_trans (dvd_mul_left d m) hmd
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hm, Nat.mem_divisors.mpr ⟨hdu, by omega⟩⟩, hmd, hmU, hdU⟩, rfl⟩
          · intro a _ b _ hab; exact congrArg Prod.snd hab
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, rfl⟩
            rcases Finset.mem_filter.mp hpP with ⟨_, hmd, _, hdU⟩
            have hm_pos := Nat.pos_of_mem_divisors hm
            have hdm : p.2 ∣ u / p.1 := by
              rcases hmd with ⟨c, hc⟩
              refine ⟨c, ?_⟩
              have : p.1 * (u / p.1) = p.1 * (p.2 * c) := by
                rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), ← mul_assoc, hc]
              exact Nat.eq_of_mul_eq_mul_left hm_pos this
            exact ⟨p.2, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm, (Nat.div_pos
              (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)) hm_pos).ne'⟩, hdU⟩, rfl⟩
          · intro d _; rfl
      · simp only [M, hmU, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpP, hfst⟩
        rcases Finset.mem_filter.mp hpP with ⟨_, _, hp1U, _⟩
        rw [hfst] at hp1U; exact absurd hp1U hmU
    have hR : ∑ k ∈ u.divisors.filter (· ≤ U ^ 2),
          ∑ d₁ ∈ k.divisors.filter (fun d₁ => d₁ ≤ U ∧ k / d₁ ≤ U),
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (k / d₁) : ℝ) =
        ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := u.divisors.filter (· ≤ U ^ 2))
        (g := fun p : ℕ × ℕ => p.1 * p.2)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hku := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
        have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1).ne'
        refine Finset.sum_bij (fun d₁ _ => (d₁, k / d₁)) ?_ ?_ ?_ ?_
        · intro d₁ hd₁
          rcases Finset.mem_filter.mp hd₁ with ⟨hd1k, h1U, h2U⟩
          have hd1dvd := Nat.dvd_of_mem_divisors hd1k
          have hmul : d₁ * (k / d₁) = k := Nat.mul_div_cancel' hd1dvd
          have hd1u : d₁ ∣ u := dvd_trans hd1dvd hku
          have hd2u : k / d₁ ∣ u := dvd_trans (Nat.div_dvd_of_dvd hd1dvd) hku
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1u, by omega⟩,
              Nat.mem_divisors.mpr ⟨hd2u, by omega⟩⟩, (by simpa [hmul] using hku), h1U, h2U⟩, hmul⟩
        · intro a _ b _ hab; exact congrArg Prod.fst hab
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hprod⟩
          rcases Finset.mem_filter.mp hpP with ⟨hpProd, _, hp1U, hp2U⟩
          have hp1pos := Nat.pos_of_mem_divisors (Finset.mem_product.mp hpProd).1
          have hdiv : k / p.1 = p.2 := by rw [← hprod, Nat.mul_div_cancel_left p.2 hp1pos]
          refine ⟨p.1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, hk0⟩,
            hp1U, hdiv.symm ▸ hp2U⟩, ?_⟩
          ext <;> simp [hdiv]
        · intro d₁ _; rfl
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hmd, h1U, h2U⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmd, by omega⟩, ?_⟩
        calc p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1U h2U
          _ = U ^ 2 := (sq U).symm
    rw [hL, hR]
  -- Combine: S_II = M' u - M u + part3 = μ u - 2 M u + part3
  have hcombine :
      ∑ m ∈ u.divisors, M' m * ∑ d ∈ (u / m).divisors, M' d =
        (ArithmeticFunction.moebius u : ℝ) - 2 * M u +
          ∑ m ∈ u.divisors, M m * ∑ d ∈ (u / m).divisors, M d := by
    calc
      ∑ m ∈ u.divisors, M' m * ∑ d ∈ (u / m).divisors, M' d
          = ∑ m ∈ u.divisors, (M' m * (if m = u then (1 : ℝ) else 0) -
              ((ArithmeticFunction.moebius m : ℝ) * ∑ d ∈ (u / m).divisors, M d) +
              (M m * ∑ d ∈ (u / m).divisors, M d)) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hinner m hm, hM'_eq m]; ring
      _ = (∑ m ∈ u.divisors, M' m * (if m = u then (1 : ℝ) else 0)) -
          (∑ m ∈ u.divisors, (ArithmeticFunction.moebius m : ℝ) * ∑ d ∈ (u / m).divisors, M d) +
          (∑ m ∈ u.divisors, M m * ∑ d ∈ (u / m).divisors, M d) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = M' u - M u + ∑ m ∈ u.divisors, M m * ∑ d ∈ (u / m).divisors, M d := by
            rw [hpart1, hpart2]
      _ = (ArithmeticFunction.moebius u : ℝ) - 2 * M u +
          ∑ m ∈ u.divisors, M m * ∑ d ∈ (u / m).divisors, M d := by
            rw [hM'_eq u]; ring
  rw [hII_eq, hcombine, hpart3]
  simp only [M]
  split_ifs <;> ring

private lemma rough_non_squarefree_tail {H : ℕ} {z : ℝ} (hz : 2 ≤ z) :
    (((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card : ℝ) ≤
      (H : ℝ) / (⌊z⌋₊ : ℝ) := by
  classical
  set K := ⌊z⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by norm_num; linarith)
  have hcover : (Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n)) ⊆
      (Finset.Icc (K + 1) H).biUnion (fun p => (Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnsq⟩
    rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨p, hp, hp2⟩
    have hpr : p ∣ roughPart z n := dvd_trans (dvd_mul_right p p) hp2
    have hpgt : z < (p : ℝ) := roughPart_prime_gt hp hpr (by omega)
    have hpK : K + 1 ≤ p := by
      have : K < p := (Nat.floor_lt (by linarith)).mpr hpgt
      omega
    have hp2n : p ^ 2 ∣ n := by
      rw [sq]
      exact dvd_trans hp2 ⟨smoothPart z n, by rw [mul_comm, smoothPart_mul_roughPart]⟩
    have hpH : p ≤ H := le_trans (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p)
      (Nat.le_of_dvd hn0 hp2n)) hnH.le
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hpK, hpH⟩,
      Finset.mem_filter.mpr ⟨hnI, hp2n⟩⟩
  have hcard :
      (((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card : ℝ) ≤
        ∑ p ∈ Finset.Icc (K + 1) H, (H : ℝ) / ((p : ℝ) ^ 2) := by
    have h1 : ((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card ≤
        ∑ p ∈ Finset.Icc (K + 1) H, ((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    calc
      (((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card : ℝ)
          ≤ ∑ p ∈ Finset.Icc (K + 1) H, (((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
            exact_mod_cast h1
      _ ≤ ∑ p ∈ Finset.Icc (K + 1) H, (H : ℝ) / ((p : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp0 : 0 < p ^ 2 := by
              have : 0 < p := by have := (Finset.mem_Icc.mp hp).1; omega
              positivity
            have hle : ((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).card ≤ H / p ^ 2 := by
              have hsub : ((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).image (· / p ^ 2) ⊆
                  Finset.Icc 1 (H / p ^ 2) := by
                intro q hq
                rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
                rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
                rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
                exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hp0,
                  Nat.div_le_div_right hnH.le⟩
              have hinj : Set.InjOn (· / p ^ 2) (((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)) : Set ℕ) := by
                intro a ha b hb hab
                dsimp only at hab
                have hda := (Finset.mem_filter.mp ha).2
                have hdb := (Finset.mem_filter.mp hb).2
                calc a = p ^ 2 * (a / p ^ 2) := (Nat.mul_div_cancel' hda).symm
                  _ = p ^ 2 * (b / p ^ 2) := by rw [hab]
                  _ = b := Nat.mul_div_cancel' hdb
              calc
                ((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).card
                    = (((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).image (· / p ^ 2)).card :=
                        (Finset.card_image_of_injOn hinj).symm
                _ ≤ (Finset.Icc 1 (H / p ^ 2)).card := Finset.card_le_card hsub
                _ = H / p ^ 2 := by simp
            calc
              (((Finset.Ioo 0 H).filter (fun n => p ^ 2 ∣ n)).card : ℝ)
                  ≤ ((H / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
              _ ≤ (H : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
              _ = (H : ℝ) / ((p : ℝ) ^ 2) := by push_cast; rfl
  calc
    (((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card : ℝ)
        ≤ ∑ p ∈ Finset.Icc (K + 1) H, (H : ℝ) / ((p : ℝ) ^ 2) := hcard
    _ = (H : ℝ) * ∑ p ∈ Finset.Icc (K + 1) H, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (H : ℝ) * ((1 : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K H hK1) (by positivity)
    _ = (H : ℝ) / (K : ℝ) := by ring

private lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private lemma abs_liouville_real_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]; simp

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

private lemma vaughan_typeI_bijection (H W : ℕ) (z : ℝ)
    (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℝ) (G : ℕ → ℝ) :
    let U := W ^ 2
    let c : ℕ → ℝ := fun d =>
      ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ U ∧ d / d₁ ≤ U),
        (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)
    let a : ℕ → ℝ := fun q =>
      if q = 0 then 0 else
        let s := smoothPart z q
        let d := roughPart z q
        if s ≤ W ∧ d ≤ U ^ 2 then F s * c d else 0
    ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ P (H - n)),
        F (smoothPart z n) * (∑ d ∈ (roughPart z n).divisors.filter (· ≤ U ^ 2), c d) * G (H - n) =
      ∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
          q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)), G (H - q * h) := by
  classical
  intro U c a
  -- Rewrite LHS as sum over pairs (n, d)
  set S_L := (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ P (H - n))
  set Pairs_L := S_L.sigma (fun n => (roughPart z n).divisors.filter (· ≤ U ^ 2))
  set Pairs_R := (Finset.Icc 1 (W ^ 5)).sigma (fun q =>
    (Finset.Ioo 0 H).filter (fun h =>
      q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)))
  set Pairs_R' := Pairs_R.filter (fun p => smoothPart z p.1 ≤ W ∧ roughPart z p.1 ≤ U ^ 2)
  have hLHS :
      ∑ n ∈ S_L, F (smoothPart z n) *
          (∑ d ∈ (roughPart z n).divisors.filter (· ≤ U ^ 2), c d) * G (H - n) =
        ∑ p ∈ Pairs_L, F (smoothPart z p.1) * c p.2 * G (H - p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hRHS :
      ∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
            q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)), G (H - q * h) =
        ∑ p ∈ Pairs_R', F (smoothPart z p.1) * c (roughPart z p.1) * G (H - p.1 * p.2) := by
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [a, hq0, ↓reduceIte]
    split_ifs <;> ring
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨smoothPart z p.1 * p.2, roughPart z p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hnd
    rcases Finset.mem_sigma.mp hnd with ⟨hn, hd⟩
    dsimp only at hn hd
    rcases Finset.mem_filter.mp hn with ⟨hnI, hsW, hP⟩
    rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
    rcases Finset.mem_filter.mp hd with ⟨hddiv, hdU2⟩
    have hn0' : n ≠ 0 := by omega
    have hs0 : smoothPart z n ≠ 0 := (smoothPart_pos hn0').ne'
    have hdvd : d ∣ roughPart z n := Nat.dvd_of_mem_divisors hddiv
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hddiv).ne'
    have hu0 : roughPart z n ≠ 0 := (roughPart_pos hn0').ne'
    have hq_pos : 1 ≤ smoothPart z n * d := Nat.mul_pos (Nat.pos_of_ne_zero hs0) (Nat.pos_of_ne_zero hd0)
    have hq_le : smoothPart z n * d ≤ W ^ 5 := by
      calc smoothPart z n * d ≤ W * U ^ 2 := Nat.mul_le_mul hsW hdU2
        _ = W ^ 5 := by simp only [U]; ring
    have hh_pos : 0 < roughPart z n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd) (Nat.pos_of_ne_zero hd0)
    have hprod : (smoothPart z n * d) * (roughPart z n / d) = n := by
      rw [mul_assoc, Nat.mul_div_cancel' hdvd, smoothPart_mul_roughPart]
    have hh_lt : roughPart z n / d < H := by
      have : roughPart z n / d ≤ (smoothPart z n * d) * (roughPart z n / d) :=
        Nat.le_mul_of_pos_left _ hq_pos
      omega
    have hd_rough : d = 1 ∨ z < (d.minFac : ℝ) := isRough_of_dvd hdvd (isRough_roughPart z hn0')
    have hh_rough : roughPart z n / d = 1 ∨ z < ((roughPart z n / d).minFac : ℝ) :=
      isRough_of_dvd (Nat.div_dvd_of_dvd hdvd) (isRough_roughPart z hn0')
    have hsr := isSmooth_of_mul_rough_unique hs0 hd0
      (fun p hp hps => smoothPart_prime_le hp hps hn0') hd_rough
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hh_pos, hh_lt⟩,
        by rw [hprod]; exact hnH, hh_rough, by rw [hprod]; exact hP⟩⟩, ?_⟩
    exact ⟨by rw [hsr.1]; exact hsW, by rw [hsr.2]; exact hdU2⟩
  · intro ⟨n₁, d₁⟩ h1 ⟨n₂, d₂⟩ h2 heq
    rcases Finset.mem_sigma.mp h1 with ⟨hn1, hd1⟩
    rcases Finset.mem_sigma.mp h2 with ⟨hn2, hd2⟩
    dsimp only at hn1 hd1 hn2 hd2
    have hn10 : n₁ ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn1).1).1; omega
    have hn20 : n₂ ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn2).1).1; omega
    have hd1v := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
    have hd2v := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
    have hqeq : smoothPart z n₁ * d₁ = smoothPart z n₂ * d₂ := congrArg Sigma.fst heq
    have hheq : roughPart z n₁ / d₁ = roughPart z n₂ / d₂ := by
      have := congrArg Sigma.snd heq; simpa using this
    have hn_eq : n₁ = n₂ := by
      calc n₁ = (smoothPart z n₁ * d₁) * (roughPart z n₁ / d₁) := by
            rw [mul_assoc, Nat.mul_div_cancel' hd1v, smoothPart_mul_roughPart]
        _ = (smoothPart z n₂ * d₂) * (roughPart z n₂ / d₂) := by rw [hqeq, hheq]
        _ = n₂ := by rw [mul_assoc, Nat.mul_div_cancel' hd2v, smoothPart_mul_roughPart]
    subst hn_eq
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (smoothPart_pos hn10) hqeq
    subst hd_eq; rfl
  · intro ⟨q, h⟩ hqh
    rcases Finset.mem_filter.mp hqh with ⟨hqhR, hsW, hdU2⟩
    rcases Finset.mem_sigma.mp hqhR with ⟨hqI, hhF⟩
    dsimp only at hsW hdU2 hqI hhF
    rcases Finset.mem_filter.mp hhF with ⟨hhI, hqhH, hh_rough, hP⟩
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hqI).1; omega
    have hh0 : h ≠ 0 := by have := (Finset.mem_Ioo.mp hhI).1; omega
    set s := smoothPart z q
    set d := roughPart z q
    have hs0 : s ≠ 0 := (smoothPart_pos hq0).ne'
    have hd0 : d ≠ 0 := (roughPart_pos hq0).ne'
    have hdh_rough : d * h = 1 ∨ z < ((d * h).minFac : ℝ) :=
      isRough_mul hd0 hh0 (isRough_roughPart z hq0) hh_rough
    have hqh_eq : q * h = s * (d * h) := by rw [← mul_assoc, smoothPart_mul_roughPart]
    have hsr := isSmooth_of_mul_rough_unique hs0 (mul_ne_zero hd0 hh0)
      (fun p hp hps => smoothPart_prime_le hp hps hq0) hdh_rough
    rw [← hqh_eq] at hsr
    refine ⟨⟨q * h, d⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
        ⟨Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.pos_of_ne_zero hh0), hqhH⟩,
        hsr.1.symm ▸ hsW, hP⟩, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨⟨h, hsr.2⟩, (hsr.2 ▸ mul_ne_zero hd0 hh0)⟩, hdU2⟩⟩
    · simp only [hsr.1, hsr.2, Nat.mul_div_cancel_left h (Nat.pos_of_ne_zero hd0)]
      exact Sigma.ext (smoothPart_mul_roughPart z q) (heq_of_eq rfl)
  · intro ⟨n, d⟩ hnd
    rcases Finset.mem_sigma.mp hnd with ⟨hn, hd⟩
    dsimp only at hn hd
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1; omega
    have hddiv := (Finset.mem_filter.mp hd).1
    have hdvd := Nat.dvd_of_mem_divisors hddiv
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hddiv).ne'
    have hsr := isSmooth_of_mul_rough_unique (smoothPart_pos hn0).ne' hd0
      (fun p hp hps => smoothPart_prime_le hp hps hn0) (isRough_of_dvd hdvd (isRough_roughPart z hn0))
    have hprod : (smoothPart z n * d) * (roughPart z n / d) = n := by
      rw [mul_assoc, Nat.mul_div_cancel' hdvd, smoothPart_mul_roughPart]
    simp only [hsr.1, hsr.2, hprod]

private lemma vaughan_typeII_bijection (H W : ℕ) (z : ℝ)
    (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℝ) (G : ℕ → ℝ) :
    let U := W ^ 2
    let b_raw : ℕ → ℝ := fun r =>
      if r = 0 then 0 else
        let s := smoothPart z r
        let v := roughPart z r
        if s ≤ W then F s * ∑ d ∈ v.divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ) else 0
    ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ P (H - n)),
        F (smoothPart z n) *
          (∑ m ∈ (roughPart z n).divisors.filter (U < ·),
            (ArithmeticFunction.moebius m : ℝ) *
              ∑ d ∈ ((roughPart z n) / m).divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ)) *
          G (H - n) =
      ∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b_raw r * G (H - m * r) := by
  classical
  intro U b_raw
  set S_L := (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ P (H - n))
  set Pairs_L := (S_L.sigma (fun n => (roughPart z n).divisors.filter (U < ·))).filter
    (fun p => U < roughPart z p.1 / p.2)
  set Pairs_R := ((Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).sigma
    (fun m => (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)))
  set Pairs_R' := Pairs_R.filter (fun p => smoothPart z p.2 ≤ W ∧ U < roughPart z p.2)
  have hLHS :
      ∑ n ∈ S_L, F (smoothPart z n) *
          (∑ m ∈ (roughPart z n).divisors.filter (U < ·),
            (ArithmeticFunction.moebius m : ℝ) *
              ∑ d ∈ ((roughPart z n) / m).divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ)) *
          G (H - n) =
        ∑ p ∈ Pairs_L, (ArithmeticFunction.moebius p.2 : ℝ) *
          (F (smoothPart z p.1) *
            ∑ d ∈ ((roughPart z p.1) / p.2).divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ)) *
          G (H - p.1) := by
    conv_rhs => rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hv
    · ring
    · dsimp only at hv
      have hemp : ((roughPart z n) / m).divisors.filter (U < ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd
        have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
          (Nat.dvd_of_mem_divisors hd)
        omega
      rw [hemp, Finset.sum_empty]; ring
  have hRHS :
      ∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
          ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b_raw r * G (H - m * r) =
        ∑ p ∈ Pairs_R', (ArithmeticFunction.moebius p.1 : ℝ) *
          (F (smoothPart z p.2) *
            ∑ d ∈ (roughPart z p.2).divisors.filter (U < ·), (ArithmeticFunction.moebius d : ℝ)) *
          G (H - p.1 * p.2) := by
    conv_rhs => rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r hr => ?_
    have hr0 : r ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1).1; omega
    simp only [b_raw, hr0, ↓reduceIte]
    by_cases hsW : smoothPart z r ≤ W
    · by_cases hvU : U < roughPart z r
      · simp [hsW, hvU]
      · simp only [hsW, hvU, and_false, ↓reduceIte]
        have hemp : (roughPart z r).divisors.filter (U < ·) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d hd
          have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
            (Nat.dvd_of_mem_divisors hd)
          omega
        rw [hemp, Finset.sum_empty]; ring
    · simp [hsW]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, smoothPart z p.1 * (roughPart z p.1 / p.2)⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, m⟩ hnm
    rcases Finset.mem_filter.mp hnm with ⟨hnmS, hvU⟩
    rcases Finset.mem_sigma.mp hnmS with ⟨hn, hm⟩
    dsimp only at hvU hn hm
    rcases Finset.mem_filter.mp hn with ⟨hnI, hsW, hP⟩
    rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
    rcases Finset.mem_filter.mp hm with ⟨hmdiv, hmU⟩
    have hn0' : n ≠ 0 := by omega
    have hs_pos : 0 < smoothPart z n := smoothPart_pos hn0'
    have hm_dvd : m ∣ roughPart z n := Nat.dvd_of_mem_divisors hmdiv
    have hv_pos : 0 < roughPart z n / m := by omega
    have hprod : m * (smoothPart z n * (roughPart z n / m)) = n := by
      calc m * (smoothPart z n * (roughPart z n / m))
          = smoothPart z n * (m * (roughPart z n / m)) := by ring
        _ = smoothPart z n * roughPart z n := by rw [Nat.mul_div_cancel' hm_dvd]
        _ = n := smoothPart_mul_roughPart z n
    have hr_gt : U < smoothPart z n * (roughPart z n / m) := by
      have : roughPart z n / m ≤ smoothPart z n * (roughPart z n / m) :=
        Nat.le_mul_of_pos_left _ hs_pos
      omega
    have hm_lt : m < H := by
      have : m ≤ m * (smoothPart z n * (roughPart z n / m)) :=
        Nat.le_mul_of_pos_right m (Nat.mul_pos hs_pos hv_pos)
      omega
    have hr_lt : smoothPart z n * (roughPart z n / m) < H := by
      have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hmdiv
      have : smoothPart z n * (roughPart z n / m) ≤ m * (smoothPart z n * (roughPart z n / m)) :=
        Nat.le_mul_of_pos_left _ hm1
      omega
    have hm_rough : m = 1 ∨ z < (m.minFac : ℝ) := isRough_of_dvd hm_dvd (isRough_roughPart z hn0')
    have hv_rough : roughPart z n / m = 1 ∨ z < ((roughPart z n / m).minFac : ℝ) :=
      isRough_of_dvd (Nat.div_dvd_of_dvd hm_dvd) (isRough_roughPart z hn0')
    have hsr := isSmooth_of_mul_rough_unique hs_pos.ne' hv_pos.ne'
      (fun p hp hps => smoothPart_prime_le hp hps hn0') hv_rough
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hmU, hm_lt⟩, hm_rough⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr_gt, hr_lt⟩,
        by rw [hprod]; exact hnH, by rw [hprod]; exact hP⟩⟩, ?_⟩
    exact ⟨by rw [hsr.1]; exact hsW, by rw [hsr.2]; exact hvU⟩
  · intro ⟨n₁, m₁⟩ h1 ⟨n₂, m₂⟩ h2 heq
    have hm_eq : m₁ = m₂ := congrArg Sigma.fst heq
    subst hm_eq
    have hr_eq : smoothPart z n₁ * (roughPart z n₁ / m₁) = smoothPart z n₂ * (roughPart z n₂ / m₁) := by
      have := congrArg Sigma.snd heq; simpa using this
    have hm1v := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).1
    have hm2v := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).1
    have hn_eq : n₁ = n₂ := by
      calc n₁ = m₁ * (smoothPart z n₁ * (roughPart z n₁ / m₁)) := by
            rw [← mul_assoc, mul_comm m₁, mul_assoc, Nat.mul_div_cancel' hm1v, smoothPart_mul_roughPart]
        _ = m₁ * (smoothPart z n₂ * (roughPart z n₂ / m₁)) := by rw [hr_eq]
        _ = n₂ := by
            rw [← mul_assoc, mul_comm m₁, mul_assoc, Nat.mul_div_cancel' hm2v, smoothPart_mul_roughPart]
    subst hn_eq; rfl
  · intro ⟨m, r⟩ hmr
    rcases Finset.mem_filter.mp hmr with ⟨hmrS, hsW, hvU⟩
    rcases Finset.mem_sigma.mp hmrS with ⟨hmF, hrF⟩
    dsimp only at hsW hvU hmF hrF
    rcases Finset.mem_filter.mp hmF with ⟨hmI, hm_rough⟩
    rcases Finset.mem_filter.mp hrF with ⟨hrI, hmrH, hP⟩
    have hmU : U < m := (Finset.mem_Ioo.mp hmI).1
    have hm0 : m ≠ 0 := by omega
    have hr0 : r ≠ 0 := by have := (Finset.mem_Ioo.mp hrI).1; omega
    set s := smoothPart z r
    set v := roughPart z r
    have hs0 : s ≠ 0 := (smoothPart_pos hr0).ne'
    have hv0 : v ≠ 0 := (roughPart_pos hr0).ne'
    have hmv_rough : m * v = 1 ∨ z < ((m * v).minFac : ℝ) :=
      isRough_mul hm0 hv0 hm_rough (isRough_roughPart z hr0)
    have hmr_eq : m * r = s * (m * v) := by
      calc m * r = m * (s * v) := by rw [smoothPart_mul_roughPart]
        _ = s * (m * v) := by ring
    have hsr := isSmooth_of_mul_rough_unique hs0 (mul_ne_zero hm0 hv0)
      (fun p hp hps => smoothPart_prime_le hp hps hr0) hmv_rough
    rw [← hmr_eq] at hsr
    refine ⟨⟨m * r, m⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hr0), hmrH⟩,
          hsr.1.symm ▸ hsW, hP⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨v, hsr.2⟩, hsr.2 ▸ mul_ne_zero hm0 hv0⟩, hmU⟩⟩, ?_⟩
      simpa [hsr.2, Nat.mul_div_cancel_left v (Nat.pos_of_ne_zero hm0)] using hvU
    · simp only [hsr.1, hsr.2, Nat.mul_div_cancel_left v (Nat.pos_of_ne_zero hm0)]
      exact Sigma.ext rfl (heq_of_eq (smoothPart_mul_roughPart z r))
  · intro ⟨n, m⟩ hnm
    rcases Finset.mem_filter.mp hnm with ⟨hnmS, hvU⟩
    rcases Finset.mem_sigma.mp hnmS with ⟨hn, hm⟩
    dsimp only at hvU hn hm
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1; omega
    have hm_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
    have hv0 : roughPart z n / m ≠ 0 := by omega
    have hsr := isSmooth_of_mul_rough_unique (smoothPart_pos hn0).ne' hv0
      (fun p hp hps => smoothPart_prime_le hp hps hn0)
      (isRough_of_dvd (Nat.div_dvd_of_dvd hm_dvd) (isRough_roughPart z hn0))
    have hprod : m * (smoothPart z n * (roughPart z n / m)) = n := by
      calc m * (smoothPart z n * (roughPart z n / m))
          = smoothPart z n * (m * (roughPart z n / m)) := by ring
        _ = smoothPart z n * roughPart z n := by rw [Nat.mul_div_cancel' hm_dvd]
        _ = n := smoothPart_mul_roughPart z n
    simp only [hsr.1, hsr.2, hprod]

private lemma divisor_truncation_tail {H U : ℕ} (hH : 4 ≤ H) {C_β : ℝ}
    (b_raw : ℕ → ℝ) (hb : ∀ r, |b_raw r| ≤ (r.divisors.card : ℝ))
    (P : ℕ → Prop) [DecidablePred P] (G : ℕ → ℝ) (hG : ∀ n, |G n| ≤ 1) (z : ℝ) :
    let L := Real.log (H : ℝ)
    let b_trunc : ℕ → ℝ := fun r => if |b_raw r| ≤ L ^ C_β then b_raw r else 0
    |∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * (b_raw r - b_trunc r) * G (H - m * r)| ≤
      16 * (H : ℝ) * L ^ (4 : ℝ) / L ^ C_β := by
  classical
  intro L b_trunc
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLCpos : (0 : ℝ) < L ^ C_β := Real.rpow_pos_of_pos hLpos _
  -- Bound by ∑_{r ∈ Icc 1 H} 1_{|b_raw r| > L^C_β} * τ(r) * (H / r)
  have hstep1 :
      |∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * (b_raw r - b_trunc r) * G (H - m * r)| ≤
        ∑ r ∈ Finset.Icc 1 H,
          (if L ^ C_β < |b_raw r| then (r.divisors.card : ℝ) * ((H : ℝ) / (r : ℝ)) else 0) := by
    calc
      |∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * (b_raw r - b_trunc r) * G (H - m * r)|
          ≤ ∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
              ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
                |(ArithmeticFunction.moebius m : ℝ) * (b_raw r - b_trunc r) * G (H - m * r)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ Finset.Icc 1 H, ∑ r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H),
            (if L ^ C_β < |b_raw r| then (r.divisors.card : ℝ) else 0) := by
            have hsubM : (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)) ⊆ Finset.Icc 1 H := by
              intro m hm; rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1 with ⟨h1, h2⟩
              exact Finset.mem_Icc.mpr ⟨by omega, h2.le⟩
            refine le_trans (Finset.sum_le_sum fun m _ => ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            have hsubR : (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)) ⊆
                (Finset.Icc 1 H).filter (fun r => m * r ≤ H) := by
              intro r hr
              rcases Finset.mem_filter.mp hr with ⟨hrI, hmr, _⟩
              rcases Finset.mem_Ioo.mp hrI with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2.le⟩, hmr.le⟩
            refine le_trans (Finset.sum_le_sum fun r _ => ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg hsubR fun _ _ _ => by split_ifs <;> positivity)
            rw [abs_mul, abs_mul]
            have h1 := abs_moebius_real_le_one m
            have h2 := hG (H - m * r)
            have hdiff : |b_raw r - b_trunc r| ≤ if L ^ C_β < |b_raw r| then (r.divisors.card : ℝ) else 0 := by
              simp only [b_trunc]
              by_cases hle : |b_raw r| ≤ L ^ C_β
              · have hnot : ¬ L ^ C_β < |b_raw r| := not_lt.mpr hle
                simp [hle, hnot]
              · have hlt : L ^ C_β < |b_raw r| := lt_of_not_ge hle
                simp only [hle, ↓reduceIte, sub_zero, hlt]
                exact hb r
            have hprod1 : |(ArithmeticFunction.moebius m : ℝ)| * |b_raw r - b_trunc r| ≤
                |b_raw r - b_trunc r| := by nlinarith [abs_nonneg (b_raw r - b_trunc r)]
            have hprod2 : (|(ArithmeticFunction.moebius m : ℝ)| * |b_raw r - b_trunc r|) * |G (H - m * r)| ≤
                |b_raw r - b_trunc r| := by
              have hnn : 0 ≤ |(ArithmeticFunction.moebius m : ℝ)| * |b_raw r - b_trunc r| := by positivity
              nlinarith [abs_nonneg (G (H - m * r))]
            linarith
      _ = ∑ r ∈ Finset.Icc 1 H, ∑ m ∈ (Finset.Icc 1 H).filter (fun m => m * r ≤ H),
            (if L ^ C_β < |b_raw r| then (r.divisors.card : ℝ) else 0) := by
            simp_rw [Finset.sum_filter]
            exact Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.Icc 1 H,
            (if L ^ C_β < |b_raw r| then (r.divisors.card : ℝ) * ((H : ℝ) / (r : ℝ)) else 0) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            split_ifs with hlt
            · rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hsub : (Finset.Icc 1 H).filter (fun m => m * r ≤ H) ⊆ Finset.Icc 1 (H / r) := by
                intro m hm
                rcases Finset.mem_filter.mp hm with ⟨hmI, hmr⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, (Nat.le_div_iff_mul_le (by omega)).mpr hmr⟩
              have hcard : ((Finset.Icc 1 H).filter (fun m => m * r ≤ H)).card ≤ H / r := by
                calc ((Finset.Icc 1 H).filter (fun m => m * r ≤ H)).card
                    ≤ (Finset.Icc 1 (H / r)).card := Finset.card_le_card hsub
                  _ = H / r := by simp
              exact le_trans (by exact_mod_cast hcard) Nat.cast_div_le
            · simp
  have hstep2 :
      ∑ r ∈ Finset.Icc 1 H,
        (if L ^ C_β < |b_raw r| then (r.divisors.card : ℝ) * ((H : ℝ) / (r : ℝ)) else 0) ≤
        ((H : ℝ) / L ^ C_β) * ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega : 0 < r)
    split_ifs with hlt
    · have hτ : L ^ C_β ≤ (r.divisors.card : ℝ) := le_trans hlt.le (hb r)
      have h1 : (r.divisors.card : ℝ) ≤ ((r.divisors.card : ℝ) ^ 2) / L ^ C_β := by
        rw [le_div_iff₀ hLCpos, sq]
        exact mul_le_mul_of_nonneg_left hτ (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (H : ℝ) / (r : ℝ))
      have hring : ((r.divisors.card : ℝ) ^ 2) / L ^ C_β * ((H : ℝ) / (r : ℝ)) =
          (H : ℝ) / L ^ C_β * (((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) := by ring
      linarith
    · positivity
  have hdiv := sum_divisors_sq_div_le H
  have hmax : max (H : ℝ) 1 = (H : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ H))
  rw [hmax] at hdiv
  have hL4 : (L + 1) ^ (4 : ℕ) ≤ 16 * L ^ (4 : ℝ) := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have hpow : (L + 1) ^ (4 : ℕ) ≤ (2 * L) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by linarith) h2 4
    have hcast : (2 * L) ^ (4 : ℕ) = 16 * L ^ (4 : ℝ) := by
      have : L ^ (4 : ℝ) = L ^ (4 : ℕ) := Real.rpow_natCast L 4
      rw [this]; ring
    exact hpow.trans_eq hcast
  calc
    |∑ m ∈ (Finset.Ioo U H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * (b_raw r - b_trunc r) * G (H - m * r)|
        ≤ ((H : ℝ) / L ^ C_β) * ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) :=
          le_trans hstep1 hstep2
    _ ≤ ((H : ℝ) / L ^ C_β) * (16 * L ^ (4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hdiv hL4) (by positivity)
    _ = 16 * (H : ℝ) * L ^ (4 : ℝ) / L ^ C_β := by ring

private lemma abs_typeI_coeff_le_divisors (W : ℕ) (z : ℝ) (F : ℕ → ℝ) (hF : ∀ s, |F s| ≤ 1) (q : ℕ) :
    |if q = 0 then (0 : ℝ) else
      let s := smoothPart z q
      let d := roughPart z q
      if s ≤ W ∧ d ≤ (W ^ 2) ^ 2 then
        F s * ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
          (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)
      else 0| ≤ (q.divisors.card : ℝ) := by
  classical
  dsimp only
  split_ifs with hq0 hcond
  · simp
  · rw [abs_mul]
    have hsum :
        |∑ d₁ ∈ (roughPart z q).divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ roughPart z q / d₁ ≤ W ^ 2),
          (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (roughPart z q / d₁) : ℝ)| ≤
          (q.divisors.card : ℝ) := by
      calc
        |∑ d₁ ∈ (roughPart z q).divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ roughPart z q / d₁ ≤ W ^ 2),
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (roughPart z q / d₁) : ℝ)|
            ≤ ∑ d₁ ∈ (roughPart z q).divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ roughPart z q / d₁ ≤ W ^ 2),
                |(ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (roughPart z q / d₁) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d₁ ∈ (roughPart z q).divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ roughPart z q / d₁ ≤ W ^ 2), (1 : ℝ) := by
              refine Finset.sum_le_sum fun d₁ _ => ?_
              rw [abs_mul]
              exact mul_le_one_of_nonneg (abs_nonneg _)
                (abs_moebius_real_le_one d₁) (abs_moebius_real_le_one (roughPart z q / d₁))
        _ = (((roughPart z q).divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ roughPart z q / d₁ ≤ W ^ 2)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((roughPart z q).divisors.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (q.divisors.card : ℝ) := by
              have hdvd : roughPart z q ∣ q := ⟨smoothPart z q, by rw [mul_comm, smoothPart_mul_roughPart]⟩
              exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq0 hdvd)
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hF _)) hsum
  · rw [abs_zero]; exact Nat.cast_nonneg _

private lemma abs_typeII_coeff_le_divisors (W : ℕ) (z : ℝ) (F : ℕ → ℝ) (hF : ∀ s, |F s| ≤ 1) (r : ℕ) :
    |if r = 0 then (0 : ℝ) else
      let s := smoothPart z r
      let v := roughPart z r
      if s ≤ W then F s * ∑ d ∈ v.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.moebius d : ℝ)
      else 0| ≤ (r.divisors.card : ℝ) := by
  classical
  dsimp only
  split_ifs with hr0 hsW
  · simp
  · rw [abs_mul]
    have hsum :
        |∑ d ∈ (roughPart z r).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.moebius d : ℝ)| ≤
          (r.divisors.card : ℝ) := by
      calc
        |∑ d ∈ (roughPart z r).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.moebius d : ℝ)|
            ≤ ∑ d ∈ (roughPart z r).divisors.filter (W ^ 2 < ·), |(ArithmeticFunction.moebius d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (roughPart z r).divisors.filter (W ^ 2 < ·), (1 : ℝ) :=
              Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d
        _ = (((roughPart z r).divisors.filter (W ^ 2 < ·)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((roughPart z r).divisors.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (r.divisors.card : ℝ) := by
              have hdvd : roughPart z r ∣ r := ⟨smoothPart z r, by rw [mul_comm, smoothPart_mul_roughPart]⟩
              exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hr0 hdvd)
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hF _)) hsum
  · rw [abs_zero]; exact Nat.cast_nonneg _

open Classical in
private lemma typical_unified_of_split (isLiouville : Bool) :
    ReflectedTypeICancellation → ReflectedTypeIIBilinear →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
          let hit := fun j n : ℕ =>
            ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
              p ∣ n
          let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
          ∀ b : Bool,
            |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)),
              (if isLiouville then (ArithmeticFunction.liouville n : ℝ)
               else (ArithmeticFunction.moebius n : ℝ)) *
              (if isLiouville then (ArithmeticFunction.liouville (H - n) : ℝ)
               else (ArithmeticFunction.moebius (H - n) : ℝ))| ≤
              C * (H : ℝ) / L ^ A := by
  classical
  intro hI hII ε hε0 hε1 A hA
  obtain ⟨k, hk, C_II, hC_II, H_II, hH_II, hbound_II⟩ :=
    hII ε hε0 hε1 (A + 5) (A + 1) (by linarith) (by linarith)
  obtain ⟨C_I, hC_I, H_I, hH_I, hbound_I⟩ := hI ε hε0 hε1 (A + 1) (by linarith) k hk
  obtain ⟨C_rk, hC_rk, H_rk, hH_rk, hbound_rk⟩ := rankin_smooth_tail_bound A hA
  set C_L : ℝ := (((Nat.ceil A).factorial : ℝ) / ((1 : ℝ) / 2) ^ A + 1 / ((1 : ℝ) / 2) ^ A)
  have hCLpos : 0 < C_L := by positivity
  set C_sqf : ℝ := 4 * (((Nat.ceil (4 * A / 3)).factorial : ℝ) + 1)
  have hCsqf_pos : 0 < C_sqf := by positivity
  set C_tot : ℝ := C_rk + C_sqf + 2 * C_L + (((3 * k).factorial : ℝ) + 1) * (C_I + C_II + 16)
  have hCtot_pos : 0 < C_tot := by positivity
  set H₀ : ℕ := max (max H_II H_I) (max H_rk (Nat.ceil (Real.exp 200)))
  have hH₀4 : 4 ≤ H₀ := le_trans hH_II (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨k, hk, C_tot, hCtot_pos, H₀, hH₀4, fun H hH hEven => ?_⟩
  intro L B hit typ b
  have hH_II' : H_II ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH_I' : H_I ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH_rk' : H_rk ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH_e200 : Real.exp 200 ≤ (H : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH)
  have hH4 : 4 ≤ H := le_trans hH₀4 hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL200 : (200 : ℝ) ≤ L := by
    have := Real.log_le_log (Real.exp_pos 200) hH_e200
    rwa [Real.log_exp] at this
  have hL16 : (16 : ℝ) ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  set z : ℝ := Real.exp (L ^ ((3 : ℝ) / 4))
  set W : ℕ := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
  have hW1 : 1 ≤ W := by
    have h4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hHpow : Real.exp 2 ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [Real.rpow_def_of_pos hHpos]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    exact le_trans (by decide : 1 ≤ 4) (Nat.le_floor h4)
  have hz2 : (2 : ℝ) ≤ z := by
    have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
      rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans h2e (Real.exp_le_exp.mpr (by linarith))
  let g : ℕ → ℝ := fun n =>
    if isLiouville then (ArithmeticFunction.liouville n : ℝ)
    else (ArithmeticFunction.moebius n : ℝ)
  have hg_abs : ∀ n, |g n| ≤ 1 := fun n => by
    simp only [g]; split_ifs
    · exact abs_liouville_real_le_one n
    · exact abs_moebius_real_le_one n
  have hg_mul : ∀ {x y : ℕ}, Nat.Coprime x y → g (x * y) = g x * g y := by
    intro x y hcop
    simp only [g]
    split_ifs
    · have := ArithmeticFunction.liouville_apply_mul x y
      exact_mod_cast this
    · have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      exact_mod_cast this
  let w : ℕ → ℝ := fun s => if b = true then (if ¬ typ s then 1 else 0) else 1
  have hw_abs : ∀ s, |w s| ≤ 1 := fun s => by simp only [w]; split_ifs <;> norm_num
  let pat : Finset ℕ → ℕ → Prop := fun J m =>
    let S := (Finset.range B).filter (fun j => hit j m)
    S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
  -- Step 1: Factor n = smoothPart * roughPart and absorb (b = true → ¬ typ n) into w(smoothPart z n)
  have hrewrite1 :
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)), g n * g (H - n) =
        ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n)),
          w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) := by
    have hfilt : (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)) =
        ((Finset.Ioo 0 H).filter (fun n => typ (H - n))).filter (fun n => b = true → ¬ typ n) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1; omega
    have htyp_iff : typ n ↔ typ (smoothPart z n) := by
      simp only [typ]
      have hfeq : (Finset.range B).filter (fun j => hit j n) =
          (Finset.range B).filter (fun j => hit j (smoothPart z n)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hj, hh⟩ => ⟨hj, (hit_smoothPart_iff hH4 hε0 hε1 hn0 hj).mp hh⟩,
          fun ⟨hj, hh⟩ => ⟨hj, (hit_smoothPart_iff hH4 hε0 hε1 hn0 hj).mpr hh⟩⟩
      rw [hfeq]
    have hgn : g n = g (smoothPart z n) * g (roughPart z n) := by
      have hmul := smoothPart_mul_roughPart z n
      conv_lhs => rw [← hmul]
      exact hg_mul (coprime_smoothPart_roughPart z hn0)
    rw [hgn]
    simp only [w]
    by_cases hb : b = true
    · subst hb
      by_cases hts : typ (smoothPart z n)
      · have htn : typ n := htyp_iff.mpr hts
        simp [hts, htn]
      · have htn : ¬ typ n := fun h => hts (htyp_iff.mp h)
        simp [hts, htn]
    · simp [hb]
  -- Step 2: Truncate smoothPart z n > W (error ≤ C_rk * H / L^A)
  set S_all := (Finset.Ioo 0 H).filter (fun n => typ (H - n))
  set S_sm := (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ typ (H - n))
  have htrunc_err :
      |(∑ n ∈ S_all, w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)) -
        (∑ n ∈ S_sm, w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n))| ≤
        C_rk * (H : ℝ) / L ^ A := by
    have hsplit : ∑ n ∈ S_all, w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) =
        (∑ n ∈ S_all.filter (fun n => smoothPart z n ≤ W),
          w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)) +
        ∑ n ∈ S_all.filter (fun n => ¬ smoothPart z n ≤ W),
          w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) :=
      (Finset.sum_filter_add_sum_filter_not S_all (fun n => smoothPart z n ≤ W) _).symm
    have hSsm_eq : S_all.filter (fun n => smoothPart z n ≤ W) = S_sm := by
      ext n; simp only [S_all, S_sm, Finset.mem_filter]; tauto
    rw [hsplit, hSsm_eq, add_sub_cancel_left]
    have hsub : S_all.filter (fun n => ¬ smoothPart z n ≤ W) ⊆
        (Finset.Ioo 0 H).filter (fun n => W < smoothPart z n) := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hn1, hnot⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn1).1, lt_of_not_ge hnot⟩
    calc
      |∑ n ∈ S_all.filter (fun n => ¬ smoothPart z n ≤ W),
          w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)|
          ≤ ∑ n ∈ S_all.filter (fun n => ¬ smoothPart z n ≤ W),
              |w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S_all.filter (fun n => ¬ smoothPart z n ≤ W), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have h1 := hw_abs (smoothPart z n)
            have h2 := hg_abs (smoothPart z n)
            have h3 := hg_abs (roughPart z n)
            have h4 := hg_abs (H - n)
            have ha : |w (smoothPart z n)| * |g (smoothPart z n)| ≤ 1 :=
              mul_le_one_of_nonneg (abs_nonneg _) h1 h2
            have hb' : |g (roughPart z n)| * |g (H - n)| ≤ 1 :=
              mul_le_one_of_nonneg (abs_nonneg _) h3 h4
            have hassoc : |w (smoothPart z n)| * |g (smoothPart z n)| * |g (roughPart z n)| * |g (H - n)| =
                (|w (smoothPart z n)| * |g (smoothPart z n)|) * (|g (roughPart z n)| * |g (H - n)|) := by ring
            rw [hassoc]
            exact mul_le_one_of_nonneg (by positivity) ha hb'
      _ = ((S_all.filter (fun n => ¬ smoothPart z n ≤ W)).card : ℝ) := by simp
      _ ≤ (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ C_rk * (H : ℝ) / L ^ A := hbound_rk H hH_rk'
  -- Step 3: Replace g(roughPart z n) by moebius(roughPart z n) (error ≤ C_sqf * H / L^A)
  have hsqf_err :
      |(∑ n ∈ S_sm, w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)) -
        (∑ n ∈ S_sm, w (smoothPart z n) * g (smoothPart z n) *
          (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n))| ≤
        C_sqf * (H : ℝ) / L ^ A := by
    rw [← Finset.sum_sub_distrib]
    have hbound1 :
        |∑ n ∈ S_sm, (w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
            w (smoothPart z n) * g (smoothPart z n) *
              (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n))| ≤
          2 * (((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card : ℝ) := by
      have hterm :
          ∑ n ∈ S_sm, |w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
              w (smoothPart z n) * g (smoothPart z n) *
                (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n)| ≤
            ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n)), (2 : ℝ) := by
        have hSsub : S_sm.filter (fun n => ¬ Squarefree (roughPart z n)) ⊆
            (Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n)) := by
          intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hnsq⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnS).1, hnsq⟩
        have hzero :
            ∑ n ∈ S_sm, |w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
                w (smoothPart z n) * g (smoothPart z n) *
                  (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n)| =
              ∑ n ∈ S_sm.filter (fun n => ¬ Squarefree (roughPart z n)),
                |w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
                  w (smoothPart z n) * g (smoothPart z n) *
                    (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n)| := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hsq : Squarefree (roughPart z n)
          · simp only [hsq, not_true_eq_false, ↓reduceIte]
            have hgeq : g (roughPart z n) = (ArithmeticFunction.moebius (roughPart z n) : ℝ) := by
              simp only [g]
              split_ifs
              · rw [ArithmeticFunction.liouville_apply hsq.ne_zero,
                  ArithmeticFunction.moebius_apply_of_squarefree hsq]
              · rfl
            rw [hgeq, sub_self, abs_zero]
          · simp only [hsq, not_false_eq_true, ↓reduceIte]
        rw [hzero]
        refine le_trans (Finset.sum_le_sum fun n _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by norm_num)
        have hfact : w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
            w (smoothPart z n) * g (smoothPart z n) * (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n) =
            (w (smoothPart z n) * g (smoothPart z n) * g (H - n)) *
              (g (roughPart z n) - (ArithmeticFunction.moebius (roughPart z n) : ℝ)) := by ring
        rw [hfact, abs_mul, abs_mul, abs_mul]
        have h1 := hw_abs (smoothPart z n)
        have h2 := hg_abs (smoothPart z n)
        have h3 := hg_abs (H - n)
        have h4 : |g (roughPart z n) - (ArithmeticFunction.moebius (roughPart z n) : ℝ)| ≤ 2 := by
          calc |g (roughPart z n) - (ArithmeticFunction.moebius (roughPart z n) : ℝ)|
              ≤ |g (roughPart z n)| + |(ArithmeticFunction.moebius (roughPart z n) : ℝ)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hg_abs _) (abs_moebius_real_le_one _)
            _ = 2 := by norm_num
        have ha : |w (smoothPart z n)| * |g (smoothPart z n)| ≤ 1 :=
          mul_le_one_of_nonneg (abs_nonneg _) h1 h2
        have hb' : |w (smoothPart z n)| * |g (smoothPart z n)| * |g (H - n)| ≤ 1 :=
          mul_le_one_of_nonneg (by positivity) ha h3
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hb') h4
      calc
        |∑ n ∈ S_sm, (w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
            w (smoothPart z n) * g (smoothPart z n) *
              (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n))|
            ≤ ∑ n ∈ S_sm, |w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n) -
                w (smoothPart z n) * g (smoothPart z n) *
                  (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n)), (2 : ℝ) := hterm
        _ = 2 * (((Finset.Ioo 0 H).filter (fun n => ¬ Squarefree (roughPart z n))).card : ℝ) := by
              simp [mul_comm]
    have htail := rough_non_squarefree_tail (H := H) hz2
    have hfl_ge : z / 2 ≤ (⌊z⌋₊ : ℝ) := by
      have : z - 1 < (⌊z⌋₊ : ℝ) := Nat.sub_one_lt_floor z
      linarith
    have hfl_pos : (0 : ℝ) < (⌊z⌋₊ : ℝ) := by linarith
    have hz_crush : L ^ A ≤ (((Nat.ceil (4 * A / 3)).factorial : ℝ) + 1) * z := by
      have hx : 0 ≤ L ^ ((3 : ℝ) / 4) := by positivity
      have hp : 0 ≤ 4 * A / 3 := by positivity
      have hraw := rpow_le_const_mul_exp hx hp
      have hlpow : (L ^ ((3 : ℝ) / 4)) ^ (4 * A / 3) = L ^ A := by
        rw [← Real.rpow_mul hLpos.le]; congr 1; ring
      rw [hlpow] at hraw
      have hz1 : (1 : ℝ) ≤ z := by linarith
      linarith
    have hdiv_le : 2 * ((H : ℝ) / (⌊z⌋₊ : ℝ)) ≤ C_sqf * (H : ℝ) / L ^ A := by
      have h1 : 2 * ((H : ℝ) / (⌊z⌋₊ : ℝ)) ≤ 4 * (H : ℝ) / z := by
        calc
          2 * ((H : ℝ) / (⌊z⌋₊ : ℝ))
              ≤ 2 * ((H : ℝ) / (z / 2)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left hHpos.le (by linarith) hfl_ge) (by norm_num)
          _ = 4 * (H : ℝ) / z := by ring
      have h2 : 4 * (H : ℝ) / z ≤ C_sqf * (H : ℝ) / L ^ A := by
        rw [div_le_div_iff₀ (by linarith) (Real.rpow_pos_of_pos hLpos _)]
        have := mul_le_mul_of_nonneg_left hz_crush (by positivity : (0 : ℝ) ≤ 4 * (H : ℝ))
        simp only [C_sqf]; linarith
      linarith [h1, h2]
    linarith [hbound1, htail, hdiv_le]
  -- Step 4: Apply Vaughan identity on S_sm and split trivial term + sum over patterns J
  have hvaughan_split :
      ∑ n ∈ S_sm, w (smoothPart z n) * g (smoothPart z n) *
          (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n) =
        (∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
          w (smoothPart z n) * g (smoothPart z n) *
            (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n))
        - ∑ J ∈ (Finset.range B).powersetCard (3 * k),
            ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
              w (smoothPart z n) * g (smoothPart z n) *
                (∑ d ∈ (roughPart z n).divisors.filter (· ≤ (W ^ 2) ^ 2),
                  ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
                    (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)) *
                g (H - n)
        + ∑ J ∈ (Finset.range B).powersetCard (3 * k),
            ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
              w (smoothPart z n) * g (smoothPart z n) *
                (∑ m ∈ (roughPart z n).divisors.filter (W ^ 2 < ·),
                  (ArithmeticFunction.moebius m : ℝ) *
                    ∑ d ∈ ((roughPart z n) / m).divisors.filter (W ^ 2 < ·),
                      (ArithmeticFunction.moebius d : ℝ)) *
                g (H - n) := by
    have hpat_sum : ∀ f : ℕ → ℝ,
        ∑ n ∈ S_sm, f n =
          ∑ J ∈ (Finset.range B).powersetCard (3 * k),
            ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)), f n := by
      intro f
      let firstK : ℕ → Finset ℕ := fun n =>
        let S := (Finset.range B).filter (fun j => hit j (H - n))
        S.filter (fun j => (S.filter (· < j)).card < 3 * k)
      have hmaps : ∀ n ∈ S_sm, firstK n ∈ (Finset.range B).powersetCard (3 * k) := by
        intro n hn
        have htyp_n : typ (H - n) := (Finset.mem_filter.mp hn).2.2
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_⟩
        exact card_filter_rank_lt _ (3 * k) htyp_n
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun J hJ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n
      simp only [S_sm, firstK, pat, Finset.mem_filter]
      constructor
      · intro ⟨⟨hnI, hsW, _⟩, hJeq⟩; exact ⟨hnI, hsW, hJeq⟩
      · intro ⟨hnI, hsW, hJeq⟩
        refine ⟨⟨hnI, hsW, ?_⟩, hJeq⟩
        have hcardJ : J.card = 3 * k := (Finset.mem_powersetCard.mp hJ).2
        have hsub : ((Finset.range B).filter (fun j => hit j (H - n))).filter
            (fun j => (((Finset.range B).filter (fun j => hit j (H - n))).filter (· < j)).card < 3 * k) ⊆
            (Finset.range B).filter (fun j => hit j (H - n)) := Finset.filter_subset _ _
        have hle := Finset.card_le_card hsub
        rw [hJeq, hcardJ] at hle
        exact hle
    have hV : ∀ n ∈ S_sm,
        w (smoothPart z n) * g (smoothPart z n) * (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n) =
          (if roughPart z n ≤ W ^ 2 then
            w (smoothPart z n) * g (smoothPart z n) * (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)
           else 0)
          - w (smoothPart z n) * g (smoothPart z n) *
              (∑ d ∈ (roughPart z n).divisors.filter (· ≤ (W ^ 2) ^ 2),
                ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
                  (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)) * g (H - n)
          + w (smoothPart z n) * g (smoothPart z n) *
              (∑ m ∈ (roughPart z n).divisors.filter (W ^ 2 < ·),
                (ArithmeticFunction.moebius m : ℝ) *
                  ∑ d ∈ ((roughPart z n) / m).divisors.filter (W ^ 2 < ·),
                    (ArithmeticFunction.moebius d : ℝ)) * g (H - n) := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1; omega
      have hvid := vaughan_moebius_identity (W ^ 2) (roughPart z n) (roughPart_pos hn0)
      conv_lhs => rw [hvid]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hV, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_filter, hpat_sum, hpat_sum]
  -- Step 5: Bound trivial term ≤ 2 * C_L * H / L^A
  have htriv_bound :
      |∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
          w (smoothPart z n) * g (smoothPart z n) *
            (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)| ≤
        2 * C_L * (H : ℝ) / L ^ A := by
    have hsub : S_sm.filter (fun n => roughPart z n ≤ W ^ 2) ⊆ Finset.Icc 1 (W ^ 3) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hrW2⟩
      rcases Finset.mem_filter.mp hnS with ⟨hnI, hsW, _⟩
      have hn0 : 1 ≤ n := by have := (Finset.mem_Ioo.mp hnI).1; omega
      have hnle : n ≤ W ^ 3 := by
        calc n = smoothPart z n * roughPart z n := (smoothPart_mul_roughPart z n).symm
          _ ≤ W * W ^ 2 := Nat.mul_le_mul hsW hrW2
          _ = W ^ 3 := by ring
      exact Finset.mem_Icc.mpr ⟨hn0, hnle⟩
    have h1 :
        |∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
            w (smoothPart z n) * g (smoothPart z n) *
              (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)| ≤
          2 * ((W ^ 3 : ℕ) : ℝ) := by
      calc
        |∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
            w (smoothPart z n) * g (smoothPart z n) *
              (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)|
            ≤ ∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
                |w (smoothPart z n) * g (smoothPart z n) *
                  (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2), (2 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have h1' := hw_abs (smoothPart z n)
              have h2' := hg_abs (smoothPart z n)
              have h3' := abs_moebius_real_le_one (roughPart z n)
              have h4' := hg_abs (H - n)
              have ha : |w (smoothPart z n)| * |g (smoothPart z n)| ≤ 1 :=
                mul_le_one_of_nonneg (abs_nonneg _) h1' h2'
              have hb' : |(ArithmeticFunction.moebius (roughPart z n) : ℝ)| * |g (H - n)| ≤ 1 :=
                mul_le_one_of_nonneg (abs_nonneg _) h3' h4'
              have hprod : (|w (smoothPart z n)| * |g (smoothPart z n)|) *
                  (|(ArithmeticFunction.moebius (roughPart z n) : ℝ)| * |g (H - n)|) ≤ 1 :=
                mul_le_one_of_nonneg (by positivity) ha hb'
              have hring : |w (smoothPart z n)| * |g (smoothPart z n)| *
                  (2 * |(ArithmeticFunction.moebius (roughPart z n) : ℝ)|) * |g (H - n)| =
                  2 * ((|w (smoothPart z n)| * |g (smoothPart z n)|) *
                    (|(ArithmeticFunction.moebius (roughPart z n) : ℝ)| * |g (H - n)|)) := by ring
              rw [hring]
              linarith [hprod]
        _ = 2 * ((S_sm.filter (fun n => roughPart z n ≤ W ^ 2)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2 * ((Finset.Icc 1 (W ^ 3)).card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by norm_num)
        _ = 2 * ((W ^ 3 : ℕ) : ℝ) := by simp
    have hW3 : ((W ^ 3 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((3 : ℝ) / 100) := by
      have hWle : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
      calc ((W ^ 3 : ℕ) : ℝ) = (W : ℝ) ^ (3 : ℕ) := by push_cast; rfl
        _ ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hWle 3
        _ = (H : ℝ) ^ ((3 : ℝ) / 100) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
    have hLA := log_pow_le_const_mul_rpow hH4 hA.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hprod_le : (H : ℝ) ^ ((3 : ℝ) / 100) * L ^ A ≤ C_L * (H : ℝ) := by
      calc (H : ℝ) ^ ((3 : ℝ) / 100) * L ^ A
          ≤ (H : ℝ) ^ ((3 : ℝ) / 100) * (C_L * (H : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hLA (by positivity)
        _ = C_L * ((H : ℝ) ^ ((3 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = C_L * (H : ℝ) ^ ((53 : ℝ) / 100) := by rw [← Real.rpow_add hHpos]; congr 2; norm_num
        _ ≤ C_L * (H : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num))
              hCLpos.le
        _ = C_L * (H : ℝ) := by rw [Real.rpow_one]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    calc
      |∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
          w (smoothPart z n) * g (smoothPart z n) *
            (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)| * L ^ A
          ≤ (2 * ((W ^ 3 : ℕ) : ℝ)) * L ^ A := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (2 * (H : ℝ) ^ ((3 : ℝ) / 100)) * L ^ A := by gcongr
      _ = 2 * ((H : ℝ) ^ ((3 : ℝ) / 100) * L ^ A) := by ring
      _ ≤ 2 * (C_L * (H : ℝ)) := by gcongr
      _ = 2 * C_L * (H : ℝ) := by ring
  -- Step 6: Bound Type I sum per pattern J using hbound_I
  have hTypeI_J : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
      |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
          w (smoothPart z n) * g (smoothPart z n) *
            (∑ d ∈ (roughPart z n).divisors.filter (· ≤ (W ^ 2) ^ 2),
              ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
                (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)) *
            g (H - n)| ≤ C_I * (H : ℝ) / L ^ (A + 1) := by
    intro J hJ
    rw [vaughan_typeI_bijection H W z (pat J) (fun s => w s * g s) g]
    have hF_abs : ∀ s, |w s * g s| ≤ 1 := fun s => by
      rw [abs_mul]; exact mul_le_one_of_nonneg (abs_nonneg _) (hw_abs s) (hg_abs s)
    exact hbound_I H hH_I' hEven J hJ _ (abs_typeI_coeff_le_divisors W z (fun s => w s * g s) hF_abs) isLiouville
  -- Step 7: Bound Type II sum per pattern J using hbound_II + divisor_truncation_tail
  have hTypeII_J : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
      |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
          w (smoothPart z n) * g (smoothPart z n) *
            (∑ m ∈ (roughPart z n).divisors.filter (W ^ 2 < ·),
              (ArithmeticFunction.moebius m : ℝ) *
                ∑ d ∈ ((roughPart z n) / m).divisors.filter (W ^ 2 < ·),
                  (ArithmeticFunction.moebius d : ℝ)) *
            g (H - n)| ≤ (C_II + 16) * (H : ℝ) / L ^ (A + 1) := by
    intro J hJ
    rw [vaughan_typeII_bijection H W z (pat J) (fun s => w s * g s) g]
    let b_raw : ℕ → ℝ := fun r =>
      if r = 0 then 0 else
        let s := smoothPart z r
        let v := roughPart z r
        if s ≤ W then (w s * g s) * ∑ d ∈ v.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.moebius d : ℝ)
        else 0
    let b_trunc : ℕ → ℝ := fun r => if |b_raw r| ≤ L ^ (A + 5) then b_raw r else 0
    have hF_abs : ∀ s, |w s * g s| ≤ 1 := fun s => by
      rw [abs_mul]; exact mul_le_one_of_nonneg (abs_nonneg _) (hw_abs s) (hg_abs s)
    have hb_raw : ∀ r, |b_raw r| ≤ (r.divisors.card : ℝ) :=
      abs_typeII_coeff_le_divisors W z (fun s => w s * g s) hF_abs
    have hb_trunc : ∀ r, |b_trunc r| ≤ L ^ (A + 5) := by
      intro r; simp only [b_trunc]; split_ifs with hle
      · exact hle
      · rw [abs_zero]; positivity
    have hmain := hbound_II H hH_II' hEven J hJ b_trunc hb_trunc isLiouville
    have htail := divisor_truncation_tail (U := W ^ 2) (C_β := A + 5) hH4
      b_raw hb_raw (pat J) g hg_abs z
    have htail' : 16 * (H : ℝ) * L ^ (4 : ℝ) / L ^ (A + 5) = 16 * (H : ℝ) / L ^ (A + 1) := by
      have hLA5 : L ^ (A + 5) = L ^ (4 : ℝ) * L ^ (A + 1) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hLA5]
      have h4ne : L ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have h1ne : L ^ (A + 1) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      field_simp [h4ne, h1ne]
    dsimp only at htail
    rw [htail'] at htail
    have hsplit :
        (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b_raw r * g (H - m * r)) =
        (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b_trunc r * g (H - m * r)) +
        (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * (b_raw r - b_trunc r) * g (H - m * r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    calc
      |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ C_II * (H : ℝ) / L ^ (A + 1) + 16 * (H : ℝ) / L ^ (A + 1) := add_le_add hmain htail
      _ = (C_II + 16) * (H : ℝ) / L ^ (A + 1) := by ring
  -- Step 8: Sum Steps 6 & 7 over J ∈ (range B).powersetCard (3*k) and combine all bounds!
  have hcardJ := card_powersetCard_B_le hH4 hε0 hε1 (3 * k)
  have hL_cancel : ∀ M : ℝ, 0 ≤ M →
      (((3 * k).factorial : ℝ) + 1) * L * (M * (H : ℝ) / L ^ (A + 1)) =
        (((3 * k).factorial : ℝ) + 1) * M * (H : ℝ) / L ^ A := by
    intro M _
    have hLA1 : L ^ (A + 1) = L ^ A * L := by
      rw [Real.rpow_add hLpos, Real.rpow_one]
    rw [hLA1]
    have hLne : L ≠ 0 := hLpos.ne'
    have hAne : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    field_simp [hLne, hAne]
  have hSumI :
      |∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
          w (smoothPart z n) * g (smoothPart z n) *
            (∑ d ∈ (roughPart z n).divisors.filter (· ≤ (W ^ 2) ^ 2),
              ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
                (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)) *
            g (H - n)| ≤ (((3 * k).factorial : ℝ) + 1) * C_I * (H : ℝ) / L ^ A := by
    calc
      |∑ J ∈ (Finset.range B).powersetCard (3 * k), _|
          ≤ ∑ J ∈ (Finset.range B).powersetCard (3 * k), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * k), (C_I * (H : ℝ) / L ^ (A + 1)) :=
            Finset.sum_le_sum hTypeI_J
      _ = (((Finset.range B).powersetCard (3 * k)).card : ℝ) * (C_I * (H : ℝ) / L ^ (A + 1)) := by simp
      _ ≤ ((((3 * k).factorial : ℝ) + 1) * L) * (C_I * (H : ℝ) / L ^ (A + 1)) :=
            mul_le_mul_of_nonneg_right hcardJ (by positivity)
      _ = (((3 * k).factorial : ℝ) + 1) * C_I * (H : ℝ) / L ^ A := hL_cancel C_I hC_I.le
  have hSumII :
      |∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
          w (smoothPart z n) * g (smoothPart z n) *
            (∑ m ∈ (roughPart z n).divisors.filter (W ^ 2 < ·),
              (ArithmeticFunction.moebius m : ℝ) *
                ∑ d ∈ ((roughPart z n) / m).divisors.filter (W ^ 2 < ·),
                  (ArithmeticFunction.moebius d : ℝ)) *
            g (H - n)| ≤ (((3 * k).factorial : ℝ) + 1) * (C_II + 16) * (H : ℝ) / L ^ A := by
    calc
      |∑ J ∈ (Finset.range B).powersetCard (3 * k), _|
          ≤ ∑ J ∈ (Finset.range B).powersetCard (3 * k), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * k), ((C_II + 16) * (H : ℝ) / L ^ (A + 1)) :=
            Finset.sum_le_sum hTypeII_J
      _ = (((Finset.range B).powersetCard (3 * k)).card : ℝ) * ((C_II + 16) * (H : ℝ) / L ^ (A + 1)) := by simp
      _ ≤ ((((3 * k).factorial : ℝ) + 1) * L) * ((C_II + 16) * (H : ℝ) / L ^ (A + 1)) :=
            mul_le_mul_of_nonneg_right hcardJ (by positivity)
      _ = (((3 * k).factorial : ℝ) + 1) * (C_II + 16) * (H : ℝ) / L ^ A :=
            hL_cancel (C_II + 16) (by linarith)
  -- Final triangle inequality combining Steps 1–8
  show |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)), g n * g (H - n)| ≤
    C_tot * (H : ℝ) / L ^ A
  rw [hrewrite1]
  set X_all := ∑ n ∈ S_all, w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)
  set X_sm := ∑ n ∈ S_sm, w (smoothPart z n) * g (smoothPart z n) * g (roughPart z n) * g (H - n)
  set X_mu := ∑ n ∈ S_sm, w (smoothPart z n) * g (smoothPart z n) *
    (ArithmeticFunction.moebius (roughPart z n) : ℝ) * g (H - n)
  have hXmu : |X_mu| ≤ 2 * C_L * (H : ℝ) / L ^ A +
      (((3 * k).factorial : ℝ) + 1) * C_I * (H : ℝ) / L ^ A +
      (((3 * k).factorial : ℝ) + 1) * (C_II + 16) * (H : ℝ) / L ^ A := by
    rw [show X_mu = _ from hvaughan_split]
    have h1 := abs_add_le
      ((∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
          w (smoothPart z n) * g (smoothPart z n) *
            (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n)) -
        ∑ J ∈ (Finset.range B).powersetCard (3 * k),
          ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
            w (smoothPart z n) * g (smoothPart z n) *
              (∑ d ∈ (roughPart z n).divisors.filter (· ≤ (W ^ 2) ^ 2),
                ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
                  (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)) *
              g (H - n))
      (∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
          w (smoothPart z n) * g (smoothPart z n) *
            (∑ m ∈ (roughPart z n).divisors.filter (W ^ 2 < ·),
              (ArithmeticFunction.moebius m : ℝ) *
                ∑ d ∈ ((roughPart z n) / m).divisors.filter (W ^ 2 < ·),
                  (ArithmeticFunction.moebius d : ℝ)) *
            g (H - n))
    have h2 := abs_sub
      (∑ n ∈ S_sm.filter (fun n => roughPart z n ≤ W ^ 2),
        w (smoothPart z n) * g (smoothPart z n) *
          (2 * (ArithmeticFunction.moebius (roughPart z n) : ℝ)) * g (H - n))
      (∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n ≤ W ∧ pat J (H - n)),
          w (smoothPart z n) * g (smoothPart z n) *
            (∑ d ∈ (roughPart z n).divisors.filter (· ≤ (W ^ 2) ^ 2),
              ∑ d₁ ∈ d.divisors.filter (fun d₁ => d₁ ≤ W ^ 2 ∧ d / d₁ ≤ W ^ 2),
                (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius (d / d₁) : ℝ)) *
            g (H - n))
    linarith [h1, h2, htriv_bound, hSumI, hSumII]
  have htri : |X_all| ≤ |X_all - X_sm| + |X_sm - X_mu| + |X_mu| := by
    have h1 : X_all = (X_all - X_sm) + ((X_sm - X_mu) + X_mu) := by ring
    have ha := abs_add_le (X_all - X_sm) ((X_sm - X_mu) + X_mu)
    have hb := abs_add_le (X_sm - X_mu) X_mu
    rw [← h1] at ha
    linarith [ha, hb]
  have htot_eq :
      C_rk * (H : ℝ) / L ^ A + C_sqf * (H : ℝ) / L ^ A +
        (2 * C_L * (H : ℝ) / L ^ A +
          (((3 * k).factorial : ℝ) + 1) * C_I * (H : ℝ) / L ^ A +
          (((3 * k).factorial : ℝ) + 1) * (C_II + 16) * (H : ℝ) / L ^ A) =
      C_tot * (H : ℝ) / L ^ A := by
    simp only [C_tot]; ring
  linarith [htri, htrunc_err, hsqf_err, hXmu, htot_eq]

theorem typical_moebius_of_split :
    ReflectedTypeICancellation → ReflectedTypeIIBilinear → TypicalMoebiusCancellation := by
  classical
  intro hI hII ε hε0 hε1 A hA
  obtain ⟨k, hk, C, hC, H₀, hH₀, hbound⟩ := typical_unified_of_split false hI hII ε hε0 hε1 A hA
  refine ⟨k, hk, C, hC, H₀, hH₀, fun H hH hEven b => ?_⟩
  simpa only [Bool.false_eq_true, ↓reduceIte] using hbound H hH hEven b

theorem typical_liouville_of_split :
    ReflectedTypeICancellation → ReflectedTypeIIBilinear → TypicalLiouvilleCancellation := by
  classical
  intro hI hII ε hε0 hε1 A hA
  obtain ⟨k, hk, C, hC, H₀, hH₀, hbound⟩ := typical_unified_of_split true hI hII ε hε0 hε1 A hA
  refine ⟨k, hk, C, hC, H₀, hH₀, fun H hH hEven b => ?_⟩
  simpa only [↓reduceIte] using hbound H hH hEven b

/-! ## 4. Smooth Cutoffs `η`, `ψ`, Divisor Bounds & Minor/Major → Type II Reduction -/

private lemma exists_smooth_psi :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
      (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) := by
  let bψ : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
  refine ⟨bψ, bψ.contDiff, ?_, ?_, fun u => bψ.neg u, fun u => ⟨bψ.nonneg, bψ.le_one⟩⟩
  · intro u hu
    exact bψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hu)
  · intro u hu
    exact bψ.zero_of_le_dist (by simpa [Real.dist_eq] using hu)

private lemma exists_smooth_eta :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1) ∧
      (∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
        ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1) := by
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun x => if x ≤ 0 then 0 else b₀ (Real.log x / Real.log 2 - 1)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; split_ifs
    · exact le_rfl
    · exact b₀.nonneg
  have hg_zero : ∀ x, x ≤ 1 ∨ 4 ≤ x → g x = 0 := by
    intro x hx
    simp only [g]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have hxpos : 0 < x := lt_of_not_ge hx0
      apply b₀.zero_of_le_dist
      simp only [Real.dist_eq, sub_zero, b₀]
      rcases hx with hle1 | hge4
      · have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hle1
        have hdiv : Real.log x / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hlog2.le
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hlog : 2 * Real.log 2 ≤ Real.log x := by
          have h1 : Real.log (4 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hge4
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have hdiv : 2 ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
        rw [abs_of_nonneg (by linarith)]
        linarith
  have hg_one : ∀ x, 0 < x → 1 / 2 ≤ Real.log x / Real.log 2 → Real.log x / Real.log 2 ≤ 3 / 2 →
      g x = 1 := by
    intro x hx hlo hhi
    simp only [g, not_le.mpr hx, ↓reduceIte]
    apply b₀.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, b₀, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hg_contDiff : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hev : g =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hg_zero y (Or.inl hy.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < x := by linarith
      have hev : g =ᶠ[nhds x] fun y => b₀ (Real.log y / Real.log 2 - 1) := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [g, not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte]
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => b₀ (Real.log y / Real.log 2 - 1)) x := by
        have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Real.log y / Real.log 2 - 1) x :=
          ((Real.contDiffAt_log.mpr hxpos.ne').div_const (Real.log 2)).sub contDiffAt_const
        exact b₀.contDiff.contDiffAt.comp x hinner
      exact hcd.congr_of_eventuallyEq hev
  have hlog_zpow : ∀ {x : ℝ} (hx : 0 < x) (k : ℤ),
      Real.log (x / (2 : ℝ) ^ k) / Real.log 2 = Real.log x / Real.log 2 - (k : ℝ) := by
    intro x hx k
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    rw [Real.log_div hx.ne' h2k.ne', Real.log_zpow]
    have hne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hne]
  have hg_supp_k : ∀ {x : ℝ} (hx : 0 < x) (k : ℤ), g (x / (2 : ℝ) ^ k) ≠ 0 →
      ⌊Real.log x / Real.log 2⌋ - 1 ≤ k ∧ k ≤ ⌊Real.log x / Real.log 2⌋ := by
    intro x hx k hne
    have h1 : ¬ (x / (2 : ℝ) ^ k ≤ 1 ∨ 4 ≤ x / (2 : ℝ) ^ k) := fun h => hne (hg_zero _ h)
    push Not at h1
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hpos : 0 < x / (2 : ℝ) ^ k := div_pos hx h2k
    have hlo : 0 < Real.log (x / (2 : ℝ) ^ k) / Real.log 2 :=
      div_pos (Real.log_pos h1.1) hlog2
    have hhi : Real.log (x / (2 : ℝ) ^ k) / Real.log 2 < 2 := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; ring
      have hlt := Real.log_lt_log hpos h1.2
      rw [hlog4] at hlt
      exact (div_lt_iff₀ hlog2).mpr hlt
    rw [hlog_zpow hx k] at hlo hhi
    set t := Real.log x / Real.log 2
    have hm_le : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hm_gt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hk1 : (⌊t⌋ - 2 : ℤ) < k := by
      have : ((⌊t⌋ - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hk2 : k < ⌊t⌋ + 1 := by
      have : (k : ℝ) < ((⌊t⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let S : ℝ → ℝ := fun x =>
    if x ≤ 0 then 1 else
      ∑ k ∈ Finset.Icc (⌊Real.log x / Real.log 2⌋ - 2) (⌊Real.log x / Real.log 2⌋ + 2),
        g (x / (2 : ℝ) ^ k)
  have hS_ge_one : ∀ x, 1 ≤ S x := by
    intro x
    simp only [S]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have hx : 0 < x := lt_of_not_ge hx0
      set t := Real.log x / Real.log 2
      set m : ℤ := ⌊t⌋
      have hm_le : (m : ℝ) ≤ t := Int.floor_le t
      have hm_gt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
      by_cases hhalf : 1 / 2 ≤ t - (m : ℝ)
      · have hmem : m ∈ Finset.Icc (m - 2) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgm : g (x / (2 : ℝ) ^ m) = 1 := by
          apply hg_one _ (div_pos hx (zpow_pos (by norm_num) m))
          · rw [hlog_zpow hx m]; linarith
          · rw [hlog_zpow hx m]; linarith
        calc (1 : ℝ) = g (x / (2 : ℝ) ^ m) := hgm.symm
          _ ≤ ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) :=
              Finset.single_le_sum (fun k _ => hg_nonneg _) hmem
      · have hmem : m - 1 ∈ Finset.Icc (m - 2) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgm : g (x / (2 : ℝ) ^ (m - 1)) = 1 := by
          apply hg_one _ (div_pos hx (zpow_pos (by norm_num) (m - 1)))
          · rw [hlog_zpow hx (m - 1)]; push_cast; linarith
          · rw [hlog_zpow hx (m - 1)]; push_cast; linarith
        calc (1 : ℝ) = g (x / (2 : ℝ) ^ (m - 1)) := hgm.symm
          _ ≤ ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) :=
              Finset.single_le_sum (fun k _ => hg_nonneg _) hmem
  have hS_eq_of_superset : ∀ {x : ℝ} (hx : 0 < x) (T : Finset ℤ),
      Finset.Icc (⌊Real.log x / Real.log 2⌋ - 1) ⌊Real.log x / Real.log 2⌋ ⊆ T →
      S x = ∑ k ∈ T, g (x / (2 : ℝ) ^ k) := by
    intro x hx T hT
    simp only [S, not_le.mpr hx, ↓reduceIte]
    set m := ⌊Real.log x / Real.log 2⌋
    have h1 : ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) =
        ∑ k ∈ Finset.Icc (m - 1) m, g (x / (2 : ℝ) ^ k) := by
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩) ?_
      intro k _ hk
      by_contra hne
      have hsup := hg_supp_k hx k hne
      exact hk (Finset.mem_Icc.mpr hsup)
    have h2 : ∑ k ∈ T, g (x / (2 : ℝ) ^ k) = ∑ k ∈ Finset.Icc (m - 1) m, g (x / (2 : ℝ) ^ k) := by
      symm
      refine Finset.sum_subset hT ?_
      intro k _ hk
      by_contra hne
      have hsup := hg_supp_k hx k hne
      exact hk (Finset.mem_Icc.mpr hsup)
    rw [h1, h2]
  have hS_shift : ∀ {x : ℝ} (hx : 0 < x) (j : ℕ), S (x / (2 : ℝ) ^ j) = S x := by
    intro x hx j
    have hxj : 0 < x / (2 : ℝ) ^ j := div_pos hx (by positivity)
    set m := ⌊Real.log x / Real.log 2⌋
    have hlog_eq : Real.log (x / (2 : ℝ) ^ j) / Real.log 2 = Real.log x / Real.log 2 - (j : ℤ) := by
      have := hlog_zpow hx (j : ℤ)
      simpa using this
    have hfl : ⌊Real.log (x / (2 : ℝ) ^ j) / Real.log 2⌋ = m - (j : ℤ) := by
      rw [hlog_eq, Int.floor_sub_intCast]
    rw [hS_eq_of_superset hxj (Finset.Icc (m - (j : ℤ) - 1) (m - (j : ℤ))) (by rw [hfl]),
      hS_eq_of_superset hx (Finset.Icc (m - 1) m) Finset.Subset.rfl]
    refine Finset.sum_bij (fun k _ => k + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk; refine ⟨k - (j : ℤ), Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, by omega⟩
    · intro k _
      congr 1
      rw [div_div, ← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
  have hS_contDiffAt : ∀ {x₀ : ℝ}, 0 < x₀ → ContDiffAt ℝ (⊤ : ℕ∞) S x₀ := by
    intro x₀ hx₀
    set m₀ := ⌊Real.log x₀ / Real.log 2⌋
    have hmem : Set.Ioo (x₀ / 2) (2 * x₀) ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hev : S =ᶠ[nhds x₀] fun y => ∑ k ∈ Finset.Icc (m₀ - 2) (m₀ + 1), g (y / (2 : ℝ) ^ k) := by
      filter_upwards [hmem] with y hy
      have hypos : 0 < y := by linarith [hy.1]
      apply hS_eq_of_superset hypos
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hlog_lo : Real.log x₀ / Real.log 2 - 1 < Real.log y / Real.log 2 := by
        have h1 := Real.log_lt_log (by linarith) hy.1
        rw [Real.log_div hx₀.ne' (by norm_num)] at h1
        have hdiv : (Real.log x₀ - Real.log 2) / Real.log 2 < Real.log y / Real.log 2 :=
          div_lt_div_of_pos_right h1 hlog2
        have : (Real.log x₀ - Real.log 2) / Real.log 2 = Real.log x₀ / Real.log 2 - 1 := by
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]
        linarith
      have hlog_hi : Real.log y / Real.log 2 < Real.log x₀ / Real.log 2 + 1 := by
        have h1 := Real.log_lt_log hypos hy.2
        rw [Real.log_mul (by norm_num) hx₀.ne'] at h1
        have hdiv : Real.log y / Real.log 2 < (Real.log 2 + Real.log x₀) / Real.log 2 :=
          div_lt_div_of_pos_right h1 hlog2
        have : (Real.log 2 + Real.log x₀) / Real.log 2 = Real.log x₀ / Real.log 2 + 1 := by
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]; ring
        linarith
      have hmy_lo : m₀ - 1 ≤ ⌊Real.log y / Real.log 2⌋ := by
        have h1 : ((m₀ - 1 : ℤ) : ℝ) < Real.log y / Real.log 2 := by
          have := Int.floor_le (Real.log x₀ / Real.log 2)
          push_cast; linarith
        exact Int.le_floor.mpr h1.le
      have hmy_hi : ⌊Real.log y / Real.log 2⌋ ≤ m₀ + 1 := by
        have h1 : (⌊Real.log y / Real.log 2⌋ : ℝ) < ((m₀ + 2 : ℤ) : ℝ) := by
          have := Int.floor_le (Real.log y / Real.log 2)
          have := Int.lt_floor_add_one (Real.log x₀ / Real.log 2)
          push_cast; linarith
        have h2 : ⌊Real.log y / Real.log 2⌋ < m₀ + 2 := by exact_mod_cast h1
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => ∑ k ∈ Finset.Icc (m₀ - 2) (m₀ + 1), g (y / (2 : ℝ) ^ k)) x₀ := by
      refine ContDiffAt.sum fun k _ => ?_
      exact hg_contDiff.contDiffAt.comp x₀ (contDiffAt_id.div_const ((2 : ℝ) ^ k))
    exact hcd.congr_of_eventuallyEq hev
  let η : ℝ → ℝ := fun x => if x ≤ 0 then 0 else g x / S x
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hev : η =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp only [η]
        split_ifs
        · rfl
        · rw [hg_zero y (Or.inl hy.le), zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < x := by linarith
      have hev : η =ᶠ[nhds x] fun y => g y / S y := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [η, not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte]
      have hS_ne : S x ≠ 0 := by linarith [hS_ge_one x]
      exact (hg_contDiff.contDiffAt.div (hS_contDiffAt hxpos) hS_ne).congr_of_eventuallyEq hev
  · intro u hu
    simp only [η]
    split_ifs
    · rfl
    · rw [hg_zero u hu, zero_div]
  · intro u
    simp only [η]
    split_ifs with hu0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hupos : 0 < u := lt_of_not_ge hu0
      have hSpos : 0 < S u := by linarith [hS_ge_one u]
      refine ⟨div_nonneg (hg_nonneg u) hSpos.le, (div_le_one hSpos).mpr ?_⟩
      by_cases hgu : g u = 0
      · linarith [hS_ge_one u]
      · have hsup := hg_supp_k hupos 0 (by simpa using hgu)
        have h0mem : (0 : ℤ) ∈ Finset.Icc (⌊Real.log u / Real.log 2⌋ - 2) (⌊Real.log u / Real.log 2⌋ + 2) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hterm : g u = g (u / (2 : ℝ) ^ (0 : ℤ)) := by simp
        rw [hterm]
        simp only [S, hu0, ↓reduceIte]
        exact Finset.single_le_sum (fun k _ => hg_nonneg _) h0mem
  · intro x hx2 N hxlt
    have hxpos : 0 < x := by linarith
    have hSpos : 0 < S x := by linarith [hS_ge_one x]
    have hsum_eq : ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) =
        (∑ j ∈ Finset.range (N + 1), g (x / (2 : ℝ) ^ j)) / S x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hxj : 0 < x / (2 : ℝ) ^ j := div_pos hxpos (by positivity)
      simp only [η, not_le.mpr hxj, ↓reduceIte, hS_shift hxpos j]
    rw [hsum_eq, div_eq_one_iff_eq hSpos.ne']
    -- Show S x = ∑ j ∈ range (N + 1), g (x / 2^j)
    have hm0 : 0 ≤ ⌊Real.log x / Real.log 2⌋ - 1 := by
      have h1 : 1 ≤ Real.log x / Real.log 2 := by
        rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) hx2
      have hfl : (1 : ℤ) ≤ ⌊Real.log x / Real.log 2⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      omega
    have hmN : ⌊Real.log x / Real.log 2⌋ ≤ (N : ℤ) := by
      have h1 : Real.log x / Real.log 2 < (N + 1 : ℕ) := by
        rw [div_lt_iff₀ hlog2]
        have hlt := Real.log_lt_log hxpos hxlt
        rwa [Real.log_pow] at hlt
      have h2 : (⌊Real.log x / Real.log 2⌋ : ℝ) < ((N + 1 : ℤ) : ℝ) := by
        have := Int.floor_le (Real.log x / Real.log 2)
        push_cast at h1 ⊢; linarith
      have h3 : ⌊Real.log x / Real.log 2⌋ < (N : ℤ) + 1 := by exact_mod_cast h2
      omega
    have hTsub : Finset.Icc (⌊Real.log x / Real.log 2⌋ - 1) ⌊Real.log x / Real.log 2⌋ ⊆
        (Finset.range (N + 1)).image (fun j : ℕ => (j : ℤ)) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      refine Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    rw [hS_eq_of_superset hxpos _ hTsub, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    refine Finset.sum_congr rfl fun j _ => by simp

private lemma extract_3spaced_subset {B k : ℕ} {J : Finset ℕ}
    (hJ : J ∈ (Finset.range B).powersetCard (3 * k)) :
    ∃ Jp ∈ (Finset.range B).powersetCard k,
      Jp ⊆ J ∧ (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) := by
  classical
  rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
  let e : Fin (3 * k) ↪o ℕ := J.orderEmbOfFin hJcard
  let f : Fin k → ℕ := fun i => e ⟨3 * i.1, by omega⟩
  have hf_strict : StrictMono f := fun a b hab => by
    have hlt : (⟨3 * a.1, by omega⟩ : Fin (3 * k)) < ⟨3 * b.1, by omega⟩ := by
      change 3 * a.1 < 3 * b.1; exact Nat.mul_lt_mul_of_pos_left hab (by decide)
    exact e.strictMono hlt
  set Jp := Finset.univ.image f
  have hJp_sub_J : Jp ⊆ J := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact J.orderEmbOfFin_mem hJcard _
  have hJp_card : Jp.card = k := by
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]
  have hspaced : ∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂ := by
    intro j₁ hj₁ j₂ hj₂ hlt
    rcases Finset.mem_image.mp hj₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ < i₂ := hf_strict.lt_iff_lt.mp hlt
    have hstep : 3 * i₁.1 + 3 ≤ 3 * i₂.1 := by omega
    have hmono : ∀ a b : Fin (3 * k), a.1 ≤ b.1 → e a + (b.1 - a.1) ≤ e b := by
      intro a b hab
      have hdiff : ∀ d (u : ℕ) (hu : u + d < 3 * k),
          e ⟨u, by omega⟩ + d ≤ e ⟨u + d, hu⟩ := by
        intro d
        induction d with
        | zero => intro u _; simp
        | succ d ih =>
          intro u hu
          have h1 := ih u (by omega)
          have h2 : e ⟨u + d, by omega⟩ < e ⟨u + d + 1, by omega⟩ :=
            e.strictMono (show (⟨u + d, by omega⟩ : Fin (3 * k)) < ⟨u + d + 1, by omega⟩ by
              change u + d < u + d + 1; omega)
          have hfin : (⟨u + d + 1, by omega⟩ : Fin (3 * k)) = ⟨u + (d + 1), hu⟩ :=
            Fin.ext (show u + d + 1 = u + (d + 1) by omega)
          rw [hfin] at h2
          omega
      have heq : a.1 + (b.1 - a.1) = b.1 := by omega
      have hres := hdiff (b.1 - a.1) a.1 (by omega)
      have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (3 * k)) = b := Fin.ext heq
      rw [hb_eq] at hres
      exact hres
    have hres := hmono ⟨3 * i₁.1, by omega⟩ ⟨3 * i₂.1, by omega⟩ (show 3 * i₁.1 ≤ 3 * i₂.1 by omega)
    dsimp only [f] at hres ⊢
    omega
  exact ⟨Jp, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hJp_sub_J hJsub, hJp_card⟩,
    hJp_sub_J, hspaced⟩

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

private lemma coprime_H_rough_strip_tail {H U : ℕ} (hH : 4 ≤ H) {C_β : ℝ}
    (b : ℕ → ℝ) (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (P : ℕ → Prop) [DecidablePred P] (G : ℕ → ℝ) (hG : ∀ n, |G n| ≤ 1) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    |∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
      ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * G (H - m * r)| ≤
      2 * (H : ℝ) * L ^ (C_β + 2) / z := by
  classical
  intro L z
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hzpos : (0 : ℝ) < z := Real.exp_pos _
  set PH := H.primeFactors.filter (fun p : ℕ => z < (p : ℝ))
  -- Count of primes p > z dividing H is ≤ L^(1/4)
  have hPH_card : (PH.card : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    have hprod_dvd : ∏ p ∈ PH, p ∣ H :=
      Finset.prod_primes_dvd H (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    have hprod_le : (∏ p ∈ PH, (p : ℝ)) ≤ (H : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    have hz_pow : z ^ PH.card ≤ ∏ p ∈ PH, (p : ℝ) := by
      rw [← Finset.prod_const]
      exact prod_le_prod_nonneg (fun _ _ => hzpos.le) (fun p hp => (Finset.mem_filter.mp hp).2.le)
    have hlog : (PH.card : ℝ) * Real.log z ≤ L := by
      have := Real.log_le_log (pow_pos hzpos _) (le_trans hz_pow hprod_le)
      rwa [Real.log_pow] at this
    rw [show Real.log z = L ^ ((3 : ℝ) / 4) from Real.log_exp _] at hlog
    have hL34pos : 0 < L ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
    rw [← le_div_iff₀ hL34pos] at hlog
    have hdiv : L / L ^ ((3 : ℝ) / 4) = L ^ ((1 : ℝ) / 4) := by
      rw [div_eq_iff hL34pos.ne', ← Real.rpow_add hLpos]
      norm_num
    exact hlog.trans_eq hdiv
  -- Cover bad m by ⋃_{p ∈ PH} {m ∈ Icc 1 H : p ∣ m}
  have hcover : (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H) ⊆
      PH.biUnion (fun p => (Finset.Icc 1 H).filter (fun m => p ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hmR, hncop⟩
    rcases Finset.mem_Ioo.mp hmI with ⟨hmU, hmH⟩
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    set p := (Nat.gcd m H).minFac
    have hp : p.Prime := Nat.minFac_prime hncop
    have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpH : p ∣ H := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hpz : z < (p : ℝ) := by
      rcases hmR with rfl | hgt
      · exact absurd hpm hp.not_dvd_one
      · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpm)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpH, by omega⟩, hpz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmH.le⟩, hpm⟩⟩
  have hper_p : ∀ p ∈ PH,
      ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
        ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) ≤
        (H : ℝ) * (L + 1) / z := by
    intro p hp
    have hpz : z < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hbij :
        ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) ≤
        ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) := by
      have hsub : ((Finset.Icc 1 H).filter (fun m => p ∣ m)).image (· / p) ⊆ Finset.Icc 1 H := by
        intro m' hm'
        rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hmI, hpm⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hmI).1; omega) hpm) hprime.pos,
          le_trans (Nat.div_le_self m p) (Finset.mem_Icc.mp hmI).2⟩
      have hinj : Set.InjOn (· / p) (((Finset.Icc 1 H).filter (fun m => p ∣ m)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        calc a = p * (a / p) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
          _ = p * (b / p) := by rw [hab]
          _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      have hterm : ∀ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) ≤
            (H : ℝ) / ((p : ℝ) * ((m / p : ℕ) : ℝ)) := by
        intro m hm
        have hpm := (Finset.mem_filter.mp hm).2
        have hmpos : 0 < m := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hsubR : (Finset.Icc 1 H).filter (fun r => m * r ≤ H) ⊆ Finset.Icc 1 (H / m) := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrI, hmr⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrI).1, (Nat.le_div_iff_mul_le hmpos).mpr (by rwa [mul_comm])⟩
        have hcard : ((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card ≤ H / m := by
          calc ((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card
              ≤ (Finset.Icc 1 (H / m)).card := Finset.card_le_card hsubR
            _ = H / m := by simp
        have hmeq : (p : ℝ) * ((m / p : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hpm
        rw [hmeq]
        exact le_trans (by exact_mod_cast hcard) Nat.cast_div_le
      calc
        ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
            (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ)
            ≤ ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
                (H : ℝ) / ((p : ℝ) * ((m / p : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = ∑ m' ∈ ((Finset.Icc 1 H).filter (fun m => p ∣ m)).image (· / p),
              (H : ℝ) / ((p : ℝ) * (m' : ℝ)) :=
              (Finset.sum_image (f := fun m' : ℕ => (H : ℝ) / ((p : ℝ) * (m' : ℝ)))
                (g := (· / p)) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hharm := harmonic_le_log_add_one H
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at hharm
    have hsum_eq : ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) =
        ((H : ℝ) / (p : ℝ)) * ∑ m' ∈ Finset.Icc 1 H, (1 : ℝ) / (m' : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
    calc
      ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ)
          = ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
              (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) := by simp
      _ ≤ ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) := hbij
      _ = ((H : ℝ) / (p : ℝ)) * ∑ m' ∈ Finset.Icc 1 H, (1 : ℝ) / (m' : ℝ) := hsum_eq
      _ ≤ ((H : ℝ) / z) * (L + 1) :=
            mul_le_mul (div_le_div_of_nonneg_left hHpos.le hzpos hpz.le) hharm
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (H : ℝ) * (L + 1) / z := by ring
  have hmain :
      |∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
        ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * G (H - m * r)| ≤
        L ^ C_β * ((PH.card : ℝ) * ((H : ℝ) * (L + 1) / z)) := by
    calc
      |∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
        ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * G (H - m * r)|
          ≤ ∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
              ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
                |(ArithmeticFunction.moebius m : ℝ) * b r * G (H - m * r)| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
            ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), L ^ C_β := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hsubR : (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)) ⊆
                (Finset.Icc 1 H).filter (fun r => m * r ≤ H) := by
              intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrI, hmr, _⟩
              rcases Finset.mem_Ioo.mp hrI with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2.le⟩, hmr.le⟩
            refine le_trans (Finset.sum_le_sum fun r _ => ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg hsubR fun _ _ _ => by positivity)
            rw [abs_mul, abs_mul]
            have h1 := abs_moebius_real_le_one m
            have h2 := hb r
            have h3 := hG (H - m * r)
            have h13 : |(ArithmeticFunction.moebius m : ℝ)| * |G (H - m * r)| ≤ 1 :=
              mul_le_one_of_nonneg (abs_nonneg _) h1 h3
            have hring : |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |G (H - m * r)| =
                (|(ArithmeticFunction.moebius m : ℝ)| * |G (H - m * r)|) * |b r| := by ring
            rw [hring]
            exact le_trans (mul_le_of_le_one_left (abs_nonneg _) h13) h2
      _ = L ^ C_β * ∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
            ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ L ^ C_β * ∑ m ∈ PH.biUnion (fun p => (Finset.Icc 1 H).filter (fun m => p ∣ m)),
            ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Finset.sum_nonneg fun _ _ => zero_le_one)
              (by positivity)
      _ ≤ L ^ C_β * ∑ p ∈ PH, ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
            ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_biUnion_le_nonneg PH _ _ fun _ => Finset.sum_nonneg fun _ _ => zero_le_one) (by positivity)
      _ ≤ L ^ C_β * ∑ _p ∈ PH, ((H : ℝ) * (L + 1) / z) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_p) (by positivity)
      _ = L ^ C_β * ((PH.card : ℝ) * ((H : ℝ) * (L + 1) / z)) := by simp
  have hLpow : L ^ C_β * (L ^ ((1 : ℝ) / 4) * (L + 1)) ≤ 2 * L ^ (C_β + 2) := by
    have hL14 : L ^ ((1 : ℝ) / 4) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hLadd : L + 1 ≤ 2 * L := by linarith
    have h2 : L ^ ((1 : ℝ) / 4) * (L + 1) ≤ 2 * L ^ (2 : ℝ) := by
      have hsq : L * (2 * L) = 2 * L ^ (2 : ℝ) := by
        have : L ^ (2 : ℝ) = L ^ (2 : ℕ) := Real.rpow_natCast L 2
        rw [this]; ring
      exact (mul_le_mul hL14 hLadd (by linarith) hLpos.le).trans_eq hsq
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L ^ C_β)
    have hadd : L ^ C_β * (2 * L ^ (2 : ℝ)) = 2 * L ^ (C_β + 2) := by
      rw [Real.rpow_add hLpos]; ring
    exact hmul.trans_eq hadd
  calc
    |∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
      ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < H ∧ P (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * G (H - m * r)|
        ≤ L ^ C_β * ((PH.card : ℝ) * ((H : ℝ) * (L + 1) / z)) := hmain
    _ ≤ L ^ C_β * (L ^ ((1 : ℝ) / 4) * ((H : ℝ) * (L + 1) / z)) := by gcongr
    _ = (H : ℝ) * (L ^ C_β * (L ^ ((1 : ℝ) / 4) * (L + 1))) / z := by ring
    _ ≤ (H : ℝ) * (2 * L ^ (C_β + 2)) / z := by gcongr
    _ = 2 * (H : ℝ) * L ^ (C_β + 2) / z := by ring

open Classical in
private lemma active_prime_square_tail {H : ℕ} (hH : 4 ≤ H) {P₀ : ℝ} (hP₀ : 2 ≤ P₀) :
    let L := Real.log (H : ℝ)
    ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ P₀ < (p : ℝ) ∧ p ^ 2 ∣ u),
      (u.divisors.card : ℝ) * ((H - u).divisors.card : ℝ) ≤
      6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊P₀⌋₊ : ℝ) := by
  classical
  intro L
  set E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ P₀ < (p : ℝ) ∧ p ^ 2 ∣ u)
  set K := ⌊P₀⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by norm_num; linarith)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK1
  -- Cauchy-Schwarz: (∑_{u ∈ E} τ(u) τ(H-u))^2 ≤ (∑_{u ∈ E} τ(u)^2) * (∑_{u ∈ E} τ(H-u)^2)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq E
    (fun u => (u.divisors.card : ℝ)) (fun u => ((H - u).divisors.card : ℝ))
  -- Factor 1: ∑_{u ∈ E} τ(u)^2 ≤ 9 * H * (L + 1)^4 / K
  have hF1 : ∑ u ∈ E, (u.divisors.card : ℝ) ^ 2 ≤ 9 * (H : ℝ) * (L + 1) ^ 4 / (K : ℝ) := by
    have hcover : E ⊆ ((Finset.Icc (K + 1) H).filter Nat.Prime).biUnion
        (fun p => (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, p, hp, hpP₀, hp2⟩
      rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
      have hpK : K + 1 ≤ p := by
        have := (Nat.floor_lt (by linarith : 0 ≤ P₀)).mpr hpP₀; omega
      have hpH : p ≤ H := le_trans (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p)
        (Nat.le_of_dvd hu0 hp2)) huH.le
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpK, hpH⟩, hp⟩,
        Finset.mem_filter.mpr ⟨huI, hp2⟩⟩
    have hper_p : ∀ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (u.divisors.card : ℝ) ^ 2 ≤
          9 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ 4 := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2pos : 0 < p ^ 2 := pow_pos hpr.pos 2
      have hp2_div : (p ^ 2).divisors.card = 3 := by
        rw [Nat.divisors_prime_pow hpr]; simp
      have hsub : ((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)).image (· / p ^ 2) ⊆
          Finset.Icc 1 (H / p ^ 2) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huI, hdvd⟩
        rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu0 hdvd) hp2pos,
          Nat.div_le_div_right huH.le⟩
      have hinj : Set.InjOn (· / p ^ 2) (((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        calc a = p ^ 2 * (a / p ^ 2) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
          _ = p ^ 2 * (b / p ^ 2) := by rw [hab]
          _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      have hterm : ∀ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
          (u.divisors.card : ℝ) ^ 2 ≤ 9 * (((u / p ^ 2).divisors.card : ℝ) ^ 2) := by
        intro u hu
        have hdvd := (Finset.mem_filter.mp hu).2
        have hle_nat : u.divisors.card ≤ 3 * (u / p ^ 2).divisors.card := by
          calc u.divisors.card = (p ^ 2 * (u / p ^ 2)).divisors.card := by rw [Nat.mul_div_cancel' hdvd]
            _ ≤ (p ^ 2).divisors.card * (u / p ^ 2).divisors.card := card_divisors_mul_le _ _
            _ = 3 * (u / p ^ 2).divisors.card := by rw [hp2_div]
        have hle_r : (u.divisors.card : ℝ) ≤ 3 * ((u / p ^ 2).divisors.card : ℝ) := by exact_mod_cast hle_nat
        have hsq := pow_le_pow_left₀ (by positivity) hle_r 2
        linarith
      have htau := sum_tau_sq_le (H / p ^ 2)
      have hlog_le : Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) ≤ L := by
        apply Real.log_le_log (by positivity)
        apply max_le
        · exact_mod_cast Nat.div_le_self H (p ^ 2)
        · exact_mod_cast (by omega : 1 ≤ H)
      have hpow_le : (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ 4 ≤ (L + 1) ^ 4 :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right ((H / p ^ 2 : ℕ) : ℝ) 1); linarith)
          (by linarith) 4
      have hdiv_le : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / ((p : ℝ) ^ 2) := by
        have := (Nat.cast_div_le (m := H) (n := p ^ 2) (α := ℝ))
        simpa [Nat.cast_pow] using this
      calc
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (u.divisors.card : ℝ) ^ 2
            ≤ ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
                9 * (((u / p ^ 2).divisors.card : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = 9 * ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
              (((u / p ^ 2).divisors.card : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = 9 * ∑ v ∈ ((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)).image (· / p ^ 2),
              ((v.divisors.card : ℝ) ^ 2) := by
              congr 1
              exact (Finset.sum_image (f := fun v : ℕ => (v.divisors.card : ℝ) ^ 2)
                (g := (· / p ^ 2)) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ 9 * ∑ v ∈ Finset.Icc 1 (H / p ^ 2), ((v.divisors.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 9 * (((H / p ^ 2 : ℕ) : ℝ) * (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ 4) :=
              mul_le_mul_of_nonneg_left htau (by norm_num)
        _ ≤ 9 * (((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ 4) := by gcongr
        _ = 9 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ 4 := by ring
    calc
      ∑ u ∈ E, (u.divisors.card : ℝ) ^ 2
          ≤ ∑ u ∈ ((Finset.Icc (K + 1) H).filter Nat.Prime).biUnion
              (fun p => (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)), (u.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (u.divisors.card : ℝ) ^ 2 :=
            sum_biUnion_le_nonneg _ _ _ fun _ => by positivity
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
            9 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ 4 := Finset.sum_le_sum hper_p
      _ ≤ ∑ p ∈ Finset.Icc (K + 1) H, 9 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              have := one_lt_log_of_four_le hH; positivity
      _ = 9 * (H : ℝ) * (L + 1) ^ 4 * ∑ p ∈ Finset.Icc (K + 1) H, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 9 * (H : ℝ) * (L + 1) ^ 4 * ((1 : ℝ) / (K : ℝ)) := by
            have hL1 := one_lt_log_of_four_le hH
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K H hK1) (by positivity)
      _ = 9 * (H : ℝ) * (L + 1) ^ 4 / (K : ℝ) := by ring
  -- Factor 2: ∑_{u ∈ E} τ(H - u)^2 ≤ H * (L + 1)^4
  have hF2 : ∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 4 := by
    have hsub : E.image (fun u => H - u) ⊆ Finset.Icc 1 H := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1 with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun u => H - u) (E : Set ℕ) := by
      intro a ha b hb hab
      have haH := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
      have hbH := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1).2
      dsimp only at hab; omega
    have htau := sum_tau_sq_le H
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau
    calc
      ∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2
          = ∑ v ∈ E.image (fun u => H - u), (v.divisors.card : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun v : ℕ => (v.divisors.card : ℝ) ^ 2)
              (g := fun u => H - u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 H, (v.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (H : ℝ) * (L + 1) ^ 4 := htau
  -- Combine via square root
  have hsq : (∑ u ∈ E, (u.divisors.card : ℝ) * ((H - u).divisors.card : ℝ)) ^ 2 ≤
      (6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (K : ℝ)) ^ 2 := by
    have hL1 := one_lt_log_of_four_le hH
    have hprod : (∑ u ∈ E, (u.divisors.card : ℝ) ^ 2) * (∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2) ≤
        (9 * (H : ℝ) * (L + 1) ^ 4 / (K : ℝ)) * ((H : ℝ) * (L + 1) ^ 4) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hrhs : (6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (K : ℝ)) ^ 2 =
        36 * ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) := by
      rw [div_pow, Real.sq_sqrt hKpos.le]; ring
    have hlhs : (9 * (H : ℝ) * (L + 1) ^ 4 / (K : ℝ)) * ((H : ℝ) * (L + 1) ^ 4) =
        9 * ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) := by ring
    have h9le36 : 9 * ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) ≤
        36 * ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) := by
      have hnn : 0 ≤ ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) := by positivity
      have h9 : 9 * ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) =
          9 * (((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ)) := by ring
      have h36 : 36 * ((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ) =
          36 * (((H : ℝ) * (L + 1) ^ 4) ^ 2 / (K : ℝ)) := by ring
      rw [h9, h36]
      linarith [hnn]
    linarith [hCS, hprod, hrhs, hlhs, h9le36]
  have hL1 := one_lt_log_of_four_le hH
  have hnonneg : 0 ≤ 6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (K : ℝ) := by positivity
  exact le_of_sq_le_sq hsq hnonneg

/-! ### Active-Product Ramaré Extraction & Single-Box Cauchy–Schwarz Bound -/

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
      (∏ i ∈ s, f i).primeFactors = s.image f ∧
      ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [ArithmeticFunction.cardFactors_one]
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) := hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s, hcf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert, Finset.card_insert_of_notMem ha]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_, ?_⟩
    · rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
      ext x; simp
    · rw [ArithmeticFunction.cardFactors_mul hpa.ne_zero hprod_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime hpa, hcf_s, add_comm]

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
      ArithmeticFunction.cardFactors a = k ∧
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
  obtain ⟨hsq, hpf, hcf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hpf hcf
  have ha0 : a ≠ 0 := hsq.ne_zero
  refine ⟨hsq, by rw [hcf, hJp_card], ?_, ?_, ?_⟩
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    rw [hpf] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hf j hj⟩
  · -- Lower bound: a > exp(L^(ε/8))
    have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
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
  · -- Upper bound: a ≤ exp(2 * L^(1/2 - ε/8))
    set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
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

open Classical in
private lemma activeProd_div_card_eq_prod {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    (T : Finset ℕ) {u : ℕ} (hu : 1 ≤ u) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isAct : Finset ℕ → ℕ → Prop := fun S a =>
      ∃ f : ℕ → ℕ, (∀ j ∈ S, inInt j (f j)) ∧ a = ∏ j ∈ S, f j
    (u.divisors.filter (isAct T)).card =
      ∏ j ∈ T, (u.primeFactors.filter (fun p => inInt j p)).card := by
  classical
  intro L inInt isAct
  induction T using Finset.induction with
  | empty =>
    have heq : u.divisors.filter (isAct ∅) = {1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors, isAct]
      constructor
      · rintro ⟨_, f, _, rfl⟩; simp
      · rintro rfl; exact ⟨⟨one_dvd u, by omega⟩, fun _ => 1, by simp, by simp⟩
    rw [heq, Finset.card_singleton, Finset.prod_empty]
  | @insert j₀ T hj₀ ih =>
    rw [Finset.prod_insert hj₀, ← ih, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · intro ⟨p, a'⟩ hpa'
      rcases Finset.mem_product.mp hpa' with ⟨hp, ha'⟩
      rcases Finset.mem_filter.mp hp with ⟨hpu, hpin⟩
      rcases Finset.mem_filter.mp ha' with ⟨ha'u, f, hf, rfl⟩
      have hnotdvd : ¬ p ∣ ∏ j ∈ T, f j := by
        intro hdvd
        obtain ⟨j, hj, hpj⟩ := prime_dvd_finset_prod hpin.1 hdvd
        have heq : p = f j := (Nat.prime_dvd_prime_iff_eq hpin.1 (hf j hj).1).mp hpj
        have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
        exact inInt_disjoint hH hjne ⟨hpin.2.2.1, hpin.2.2.2⟩
          (heq ▸ ⟨(hf j hj).2.2.1, (hf j hj).2.2.2⟩)
      have hcop : Nat.Coprime p (∏ j ∈ T, f j) := hpin.1.coprime_iff_not_dvd.mpr hnotdvd
      have hmul_dvd : p * ∏ j ∈ T, f j ∣ u :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpu) (Nat.dvd_of_mem_divisors ha'u)
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul_dvd, by omega⟩,
        Function.update f j₀ p, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · simpa using hpin
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjT)
          simpa [Function.update_of_ne hne] using hf j hjT
      · rw [Finset.prod_insert hj₀, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        exact (Function.update_of_ne (fun h : j = j₀ => hj₀ (h ▸ hj)) p f).symm
    · intro ⟨p₁, a₁⟩ h1 ⟨p₂, a₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hp1, ha1⟩
      rcases Finset.mem_product.mp h2 with ⟨hp2, ha2⟩
      dsimp only at hp1 ha1 hp2 ha2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨_, hpin1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, hpin2⟩
      rcases Finset.mem_filter.mp ha2 with ⟨_, f₂, hf₂, ha2_eq⟩
      have hp1_dvd : p₁ ∣ p₂ * a₂ := ⟨a₁, heq.symm⟩
      rcases hpin1.1.dvd_mul.mp hp1_dvd with hp12 | hp1a2
      · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hpin1.1 hpin2.1).mp hp12
        subst hpeq
        have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left hpin1.1.pos heq
        subst haeq; rfl
      · exfalso
        rw [ha2_eq] at hp1a2
        obtain ⟨j, hj, hjd⟩ := prime_dvd_finset_prod hpin1.1 hp1a2
        have hpeq : p₁ = f₂ j := (Nat.prime_dvd_prime_iff_eq hpin1.1 (hf₂ j hj).1).mp hjd
        have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
        exact inInt_disjoint hH hjne ⟨hpin1.2.2.1, hpin1.2.2.2⟩
          (hpeq ▸ ⟨(hf₂ j hj).2.2.1, (hf₂ j hj).2.2.2⟩)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hau, f, hf, rfl⟩
      have hdvd_u := Nat.dvd_of_mem_divisors hau
      rw [Finset.prod_insert hj₀] at hdvd_u ⊢
      have hpf0 : f j₀ ∈ u.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(hf j₀ (Finset.mem_insert_self j₀ T)).1,
          dvd_trans (dvd_mul_right _ _) hdvd_u, by omega⟩
      have ha'u : ∏ j ∈ T, f j ∈ u.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hdvd_u, by omega⟩
      exact ⟨(f j₀, ∏ j ∈ T, f j),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpf0, hf j₀ (Finset.mem_insert_self j₀ T)⟩,
          Finset.mem_filter.mpr ⟨ha'u, f, fun j hj => hf j (Finset.mem_insert_of_mem hj), rfl⟩⟩, rfl⟩

open Classical in
private lemma ramare_factor_identity {H k : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : 1 ≤ k) {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (isLiouville : Bool) {a q : ℕ} (hq : 1 ≤ q) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let hit := fun j n : ℕ => ∃ p : ℕ, inInt j p ∧ p ∣ n
    let pat := fun n : ℕ =>
      let S := (Finset.range B).filter (fun j => hit j n)
      S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
    let pat_q := fun m : ℕ =>
      let S := (Finset.range B).filter (fun j => hit j m ∨ j ∈ Jp)
      S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
    let isActiveProd := fun x : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ x = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    let g := fun n : ℕ =>
      if isLiouville then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ)
    isActiveProd a → noActiveSq (a * q) →
      ((a * q).divisors.filter isActiveProd).card =
        ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1) ∧
      (pat (a * q) ↔ pat_q q) ∧
      g (a * q) = (-1 : ℝ) ^ k * g q := by
  classical
  intro L B inInt hit pat pat_q isActiveProd noActiveSq g ha hnosq
  obtain ⟨f, hf, ha_eq⟩ := ha
  obtain ⟨hsq_a, hcf_a, hpa, _, _⟩ := activeProd_props hH hε0 hε1 hk hJp ⟨f, hf, ha_eq⟩
  have ha0 : a ≠ 0 := hsq_a.ne_zero
  have haq_pos : 1 ≤ a * q := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
  have hLpos : 0 < L := by linarith [one_lt_log_of_four_le hH]
  have hLeps : 0 < L ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  -- 1. Coprimality of a and q from noActiveSq (a * q)
  have hcop : Nat.Coprime a q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd a q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpa' : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpq' : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    obtain ⟨j, hj, hpin⟩ := hpa p hp hpa'
    have hpgt : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hexp : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) :=
        Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right h2j hLeps.le; linarith)
      linarith [hpin.2.2.1]
    have hp2 : p ^ 2 ∣ a * q := by rw [sq]; exact mul_dvd_mul hpa' hpq'
    exact hnosq p hp hpgt hp2
  -- 2. Ramaré divisor count
  have hcard_eq : ((a * q).divisors.filter isActiveProd).card =
      ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1) := by
    rw [activeProd_div_card_eq_prod (ε := ε) hH Jp haq_pos]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hpf : (a * q).primeFactors = a.primeFactors ∪ q.primeFactors :=
      Nat.primeFactors_mul ha0 (by omega)
    have hdisj : Disjoint (a.primeFactors.filter (fun p => inInt j p))
        (q.primeFactors.filter (fun p => inInt j p)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcop.disjoint_primeFactors
    have haf_eq : a.primeFactors.filter (fun p => inInt j p) = {f j} := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hp, hpda, _⟩, hpin⟩
        obtain ⟨j', hj', hpin'⟩ := hpa p hp hpda
        have hjj' : j = j' := by
          by_contra hne
          exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
        subst hjj'
        rw [ha_eq] at hpda
        obtain ⟨j₂, hj₂, hpj₂⟩ := prime_dvd_finset_prod hp hpda
        have hpeq : p = f j₂ := (Nat.prime_dvd_prime_iff_eq hp (hf j₂ hj₂).1).mp hpj₂
        have hjj₂ : j = j₂ := by
          by_contra hne
          exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩
            (hpeq ▸ ⟨(hf j₂ hj₂).2.2.1, (hf j₂ hj₂).2.2.2⟩)
        subst hjj₂; exact hpeq
      · rintro rfl
        refine ⟨⟨(hf j hj).1, ?_, ha0⟩, hf j hj⟩
        rw [ha_eq]; exact Finset.dvd_prod_of_mem f hj
    rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint hdisj, haf_eq, Finset.card_singleton, add_comm]
  -- 3. Pattern invariance: hit j (a * q) ↔ hit j q ∨ j ∈ Jp
  have hpat_iff : pat (a * q) ↔ pat_q q := by
    have hSeq : (Finset.range B).filter (fun j => hit j (a * q)) =
        (Finset.range B).filter (fun j => hit j q ∨ j ∈ Jp) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨p, hpin, hpaq⟩
        rcases hpin.1.dvd_mul.mp hpaq with hpda | hpdq
        · right
          obtain ⟨j', hj', hpin'⟩ := hpa p hpin.1 hpda
          have hjj' : j = j' := by
            by_contra hne
            exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
          exact hjj' ▸ hj'
        · left; exact ⟨p, hpin, hpdq⟩
      · rintro (⟨p, hpin, hpdq⟩ | hjJp)
        · exact ⟨p, hpin, dvd_mul_of_dvd_right hpdq a⟩
        · exact ⟨f j, hf j hjJp, dvd_mul_of_dvd_left (ha_eq ▸ Finset.dvd_prod_of_mem f hjJp) q⟩
    simp only [pat, pat_q, hSeq]
  -- 4. Multiplicative sign g(a * q) = (-1)^k * g(q)
  have hg_eq : g (a * q) = (-1 : ℝ) ^ k * g q := by
    simp only [g]
    split_ifs
    · have h1 : ArithmeticFunction.liouville (a * q) =
          ArithmeticFunction.liouville a * ArithmeticFunction.liouville q :=
        ArithmeticFunction.liouville_apply_mul a q
      have h2 : ArithmeticFunction.liouville a = (-1 : ℤ) ^ k := by
        rw [ArithmeticFunction.liouville_apply ha0, hcf_a]
      rw [h1, h2]; push_cast; rfl
    · have h1 : ArithmeticFunction.moebius (a * q) =
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius q :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have h2 : ArithmeticFunction.moebius a = (-1 : ℤ) ^ k := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_a, hcf_a]
      rw [h1, h2]; push_cast; rfl
  exact ⟨hcard_eq, hpat_iff, hg_eq⟩

open Classical in
private lemma ramare_drop_noActiveSq_err {H M₁ M₂ N₁ N₂ Y : ℕ} {ε C_β : ℝ}
    (hH : 4 ≤ H) (hM2N2 : M₂ * N₂ < H)
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    {I_M I_N A_Y : Finset ℕ}
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    {η : ℝ → ℝ} (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    {b f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_q : ∀ q, |f_q q| ≤ 1) :
    let L := Real.log (H : ℝ)
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    |(∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) -
     (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0)| ≤
      6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
  classical
  intro L noActiveSq
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hsub_eq :
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) -
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) =
      ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ ¬ noActiveSq (H - m * n) then
          -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
        else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun a _ => by
        by_cases h1 : a ∣ H - m * n <;> by_cases h2 : noActiveSq (H - m * n) <;> simp [h1, h2]
  rw [hsub_eq]
  set E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ∣ u)
  have hstep1 :
      |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ ¬ noActiveSq (H - m * n) then
          -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
        else 0| ≤
      L ^ C_β * ∑ m ∈ I_M, ∑ n ∈ I_N,
        if ¬ noActiveSq (H - m * n) then ((H - m * n).divisors.card : ℝ) else 0 := by
    calc
      |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _|
          ≤ ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, |_| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
                Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ m ∈ I_M, ∑ n ∈ I_N,
            L ^ C_β * (if ¬ noActiveSq (H - m * n) then ((H - m * n).divisors.card : ℝ) else 0) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
            have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
              (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
            by_cases hnsq : noActiveSq (H - m * n)
            · simp [hnsq]
            · simp only [hnsq, not_false_eq_true, and_true, ↓reduceIte]
              have hsubD : A_Y.filter (fun a => a ∣ H - m * n) ⊆ (H - m * n).divisors := fun a ha =>
                Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, by omega⟩
              have heq_f :
                  ∑ a ∈ A_Y, |if a ∣ H - m * n then
                      -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
                      else 0| =
                    ∑ a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                      |f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)| := by
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
              rw [heq_f]
              calc
                ∑ a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                    |f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)|
                    ≤ ∑ _a ∈ A_Y.filter (fun a => a ∣ H - m * n), L ^ C_β := by
                      refine Finset.sum_le_sum fun a _ => ?_
                      rw [abs_mul, abs_mul, abs_mul]
                      have h1 := hf_q ((H - m * n) / a)
                      have h2 : |η ((a : ℝ) / (Y : ℝ))| ≤ 1 := by
                        rw [abs_of_nonneg (hη_range _).1]; exact (hη_range _).2
                      have h3 := abs_moebius_real_le_one m
                      have h12 := mul_le_one_of_nonneg (abs_nonneg _) h1 h2
                      have h123 := mul_le_one_of_nonneg (by positivity) h12 h3
                      have hassoc : |f_q ((H - m * n) / a)| * (|η ((a : ℝ) / (Y : ℝ))| *
                          |(ArithmeticFunction.moebius m : ℝ)| * |b n|) =
                          (|f_q ((H - m * n) / a)| * |η ((a : ℝ) / (Y : ℝ))| *
                            |(ArithmeticFunction.moebius m : ℝ)|) * |b n| := by ring
                      rw [hassoc]
                      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) h123) (hb n)
                _ = ((A_Y.filter (fun a => a ∣ H - m * n)).card : ℝ) * L ^ C_β := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((H - m * n).divisors.card : ℝ) * L ^ C_β :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubD) (by positivity)
                _ = L ^ C_β * ((H - m * n).divisors.card : ℝ) := by ring
      _ = L ^ C_β * ∑ m ∈ I_M, ∑ n ∈ I_N,
            if ¬ noActiveSq (H - m * n) then ((H - m * n).divisors.card : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  have hstep2 :
      ∑ m ∈ I_M, ∑ n ∈ I_N,
        (if ¬ noActiveSq (H - m * n) then ((H - m * n).divisors.card : ℝ) else 0) ≤
      ∑ u ∈ E, (u.divisors.card : ℝ) * ((H - u).divisors.card : ℝ) := by
    set P_bad := (I_M ×ˢ I_N).filter (fun p => ¬ noActiveSq (H - p.1 * p.2))
    have hPeq : ∑ m ∈ I_M, ∑ n ∈ I_N,
          (if ¬ noActiveSq (H - m * n) then ((H - m * n).divisors.card : ℝ) else 0) =
        ∑ p ∈ P_bad, ((H - p.1 * p.2).divisors.card : ℝ) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    rw [hPeq]
    have hmaps : ∀ p ∈ P_bad, H - p.1 * p.2 ∈ E := by
      intro ⟨m, n⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hnsq⟩
      dsimp only at hprod hnsq ⊢
      rcases Finset.mem_product.mp hprod with ⟨hm, hn⟩
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (hIM_sub hm)).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (hIN_sub hn)).1; omega
      have hmn_pos : 0 < m * n := Nat.mul_pos hm1 hn1
      have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
        (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
      simp only [noActiveSq] at hnsq
      push Not at hnsq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hnsq⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    have hfib : ∑ p ∈ P_bad.filter (fun p => H - p.1 * p.2 = u), ((H - p.1 * p.2).divisors.card : ℝ) =
        ((P_bad.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (u.divisors.card : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have huH : u < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
    have hcard : (P_bad.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      have hsub : (P_bad.filter (fun p => H - p.1 * p.2 = u)).image Prod.fst ⊆ (H - u).divisors := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨⟨m', n'⟩, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpP, hueq⟩
        dsimp only at hpP hueq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hpP).1 with ⟨hm', hn'⟩
        have hmn_lt : m' * n' < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm')).2 (Finset.mem_Ioc.mp (hIN_sub hn')).2) hM2N2
        have hmneq : m' * n' = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨n', hmneq.symm⟩, by omega⟩
      have hinj : Set.InjOn Prod.fst ((P_bad.filter (fun p => H - p.1 * p.2 = u)) : Set (ℕ × ℕ)) := by
        intro ⟨m₁, n₁⟩ h1 ⟨m₂, n₂⟩ h2 heq
        dsimp only at heq
        subst heq
        rcases Finset.mem_filter.mp h1 with ⟨hp1, hu1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hp2, hu2⟩
        dsimp only at hp1 hu1 hp2 hu2
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp1).1 with ⟨hm1, hn1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨hm2, hn2⟩
        have hm1_pos : 0 < m₁ := by have := (Finset.mem_Ioc.mp (hIM_sub hm1)).1; omega
        have hmn1_lt : m₁ * n₁ < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm1)).2 (Finset.mem_Ioc.mp (hIN_sub hn1)).2) hM2N2
        have hmn2_lt : m₁ * n₂ < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm2)).2 (Finset.mem_Ioc.mp (hIN_sub hn2)).2) hM2N2
        have hmul_eq : m₁ * n₁ = m₁ * n₂ := by omega
        have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hm1_pos hmul_eq
        subst hn_eq; rfl
      calc (P_bad.filter (fun p => H - p.1 * p.2 = u)).card
          = ((P_bad.filter (fun p => H - p.1 * p.2 = u)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H - u).divisors.card := Finset.card_le_card hsub
    exact_mod_cast hcard
  have htail := active_prime_square_tail hH hexp_ge2
  calc
    |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _|
        ≤ L ^ C_β * ∑ u ∈ E, (u.divisors.card : ℝ) * ((H - u).divisors.card : ℝ) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ L ^ C_β * (6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by ring

open Classical in
private lemma ramare_cauchy_schwarz_step {H M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {A_Q C_Y : ℝ}
    (hH : 4 ≤ H) (hY1 : 1 ≤ Y) (hCY : 0 ≤ C_Y)
    (hMN : M * N₀ ≤ M₂ * N₂) (hM2N2 : M₂ * N₂ < H)
    {I_M I_N A_Y : Finset ℕ}
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    (hAY_sub : A_Y ⊆ Finset.Icc Y (4 * Y))
    {η : ℝ → ℝ} {b f_q : ℕ → ℝ} (hf_q : ∀ q, |f_q q| ≤ 1)
    (hSY : ∑ q ∈ Finset.Icc 1 H,
      ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
        ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / (Real.log (H : ℝ)) ^ A_Q) :
    |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
      if a ∣ (H - m * n) then
        f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
      else 0| ≤ Real.sqrt C_Y * (H : ℝ) / (Real.log (H : ℝ)) ^ (A_Q / 2) := by
  classical
  set L := Real.log (H : ℝ)
  have hLpos : (0 : ℝ) < L := by linarith [one_lt_log_of_four_le hH]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let innerR : ℕ → ℝ := fun q =>
    ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
      η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n
  have hTclean_eq :
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) =
      ∑ q ∈ Finset.Icc 1 (H / Y), f_q q * innerR q := by
    set Tri := ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => p.1.1 ∣ H - p.1.2 * p.2)
    have hL :
        (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0) =
        ∑ p ∈ Tri, f_q ((H - p.1.2 * p.2) / p.1.1) *
          (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
      trans ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0
      · calc
          ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _
              = ∑ m ∈ I_M, ∑ a ∈ A_Y, ∑ n ∈ I_N, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N, _ := Finset.sum_comm
      · simp only [Tri, Finset.sum_filter, Finset.sum_product]
    have hR : ∑ q ∈ Finset.Icc 1 (H / Y), f_q q * innerR q =
        ∑ p ∈ Tri, f_q ((H - p.1.2 * p.2) / p.1.1) *
          (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
      have hmaps : ∀ p ∈ Tri, (H - p.1.2 * p.2) / p.1.1 ∈ Finset.Icc 1 (H / Y) := by
        intro ⟨⟨a, m⟩, n⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hadvd⟩
        dsimp only at hprod hadvd ⊢
        rcases Finset.mem_product.mp hprod with ⟨ham, hn⟩
        rcases Finset.mem_product.mp ham with ⟨ha, hm⟩
        have haY : Y ≤ a := (Finset.mem_Icc.mp (hAY_sub ha)).1
        have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
        have hq1 : 1 ≤ (H - m * n) / a := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) (by omega)
        have hqHY : (H - m * n) / a ≤ H / Y := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc ((H - m * n) / a) * Y ≤ ((H - m * n) / a) * a := Nat.mul_le_mul_left _ haY
            _ = H - m * n := Nat.div_mul_cancel hadvd
            _ ≤ H := Nat.sub_le H (m * n)
        exact Finset.mem_Icc.mpr ⟨hq1, hqHY⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [innerR, Finset.mul_sum]
      have hfib_eq : Tri.filter (fun p => (H - p.1.2 * p.2) / p.1.1 = q) =
          ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q) := by
        ext ⟨⟨a, m⟩, n⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨⟨ha, hm⟩, hn⟩, hadvd⟩, hqeq⟩
          refine ⟨⟨⟨ha, hm⟩, hn⟩, ?_⟩
          rw [← hqeq, Nat.mul_div_cancel' hadvd]
        · rintro ⟨⟨⟨ha, hm⟩, hn⟩, heq⟩
          have hapos : 0 < a := by have := (Finset.mem_Icc.mp (hAY_sub ha)).1; omega
          refine ⟨⟨⟨⟨ha, hm⟩, hn⟩, ⟨q, heq⟩⟩, ?_⟩
          rw [heq, Nat.mul_div_cancel_left q hapos]
      rw [hfib_eq]
      have hcongr : ∑ p ∈ ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q),
            f_q ((H - p.1.2 * p.2) / p.1.1) *
              (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) =
          ∑ p ∈ ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q),
            f_q q * (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
        refine Finset.sum_congr rfl fun ⟨⟨a, m⟩, n⟩ hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
        dsimp only at hprod heq ⊢
        have ha := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).1
        dsimp only at ha
        have hapos : 0 < a := by have := (Finset.mem_Icc.mp (hAY_sub ha)).1; omega
        rw [heq, Nat.mul_div_cancel_left q hapos]
      rw [hcongr, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
    rw [hL, hR]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (H / Y)) f_q innerR
  have hF1 : ∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2 ≤ (H : ℝ) / (Y : ℝ) := by
    calc
      ∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2
          ≤ ∑ _q ∈ Finset.Icc 1 (H / Y), (1 : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [← sq_abs]
            exact by nlinarith [hf_q q, abs_nonneg (f_q q)]
      _ = ((H / Y : ℕ) : ℝ) := by simp
      _ ≤ (H : ℝ) / (Y : ℝ) := Nat.cast_div_le
  have hF2 : ∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2 ≤
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hsub : Finset.Icc 1 (H / Y) ⊆ Finset.Icc 1 H := fun q hq =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 (Nat.div_le_self H Y)⟩
    have hnorm : ∀ q, (innerR q) ^ 2 =
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 := by
      intro q
      have hcast : ((innerR q : ℝ) : ℂ) =
          ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
            ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ) := by
        simp only [innerR, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      ∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2
          = ∑ q ∈ Finset.Icc 1 (H / Y),
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 :=
            Finset.sum_congr rfl fun q _ => hnorm q
      _ ≤ ∑ q ∈ Finset.Icc 1 H,
            ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
              ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := hSY
  have hMN_le_H : (M : ℝ) * (N₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans hMN hM2N2.le
  have hsq : |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
      if a ∣ (H - m * n) then
        f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
      else 0| ^ 2 ≤ (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2)) ^ 2 := by
    rw [sq_abs, hTclean_eq]
    have hprod : (∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2) *
          (∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2) ≤
        ((H : ℝ) / (Y : ℝ)) * (C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hY_cancel : ((H : ℝ) / (Y : ℝ)) * (C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) =
        C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) / L ^ A_Q := by
      have hYne : (Y : ℝ) ≠ 0 := hYpos.ne'
      field_simp [hYne]
    have hle_H2 : C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) / L ^ A_Q ≤ C_Y * (H : ℝ) ^ 2 / L ^ A_Q := by
      have h1 : C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) ≤ C_Y * (H : ℝ) * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hMN_le_H (by positivity)
      have h2 : C_Y * (H : ℝ) * (H : ℝ) = C_Y * (H : ℝ) ^ 2 := by ring
      exact div_le_div_of_nonneg_right (h1.trans_eq h2) (Real.rpow_pos_of_pos hLpos _).le
    have hrhs : (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2)) ^ 2 = C_Y * (H : ℝ) ^ 2 / L ^ A_Q := by
      rw [div_pow, mul_pow, Real.sq_sqrt hCY, ← Real.rpow_natCast (L ^ (A_Q / 2)),
        ← Real.rpow_mul hLpos.le]
      congr 2; ring
    linarith [hCS, hprod, hY_cancel, hle_H2, hrhs]
  exact le_of_sq_le_sq hsq (by positivity)

open Classical in
private lemma ramare_box_bound {H k M N₀ M₁ M₂ N₁ N₂ : ℕ} {ε C_β A_Q C_Y : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hCY : 0 ≤ C_Y)
    (hMN : M * N₀ ≤ M₂ * N₂) (hM2N2 : M₂ * N₂ < H)
    {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hJp_sub_J : Jp ⊆ J)
    {η : ℝ → ℝ}
    (hη_supp : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hη_part : ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
      ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1)
    {b : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (isLiouville : Bool)
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hexp_lt : Real.exp (2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8)) <
      (2 : ℝ) ^ (Nat.ceil (4 * Real.log (H : ℝ)) + 1)) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let hit := fun j n : ℕ => ∃ p : ℕ, inInt j p ∧ p ∣ n
    let pat := fun n : ℕ =>
      let S := (Finset.range B).filter (fun j => hit j n)
      S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    let I_M := (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let Y_set := (Finset.range (Nat.ceil (4 * L) + 1)).filter (fun t =>
      Real.exp (L ^ (ε / 8)) / 4 ≤ ((2 ^ t : ℕ) : ℝ) ∧
        ((2 ^ t : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)))
    let g := fun n : ℕ =>
      if isLiouville then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ)
    (∀ t ∈ Y_set,
      let Y := 2 ^ t
      let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
        C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) →
    |∑ m ∈ I_M, ∑ n ∈ I_N,
      if pat (H - m * n) ∧ noActiveSq (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)
      else 0| ≤
      (Y_set.card : ℝ) * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
        6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
  classical
  intro L B z inInt hit pat isActiveProd noActiveSq I_M I_N Y_set g hSY
  let pat_q : ℕ → Prop := fun q =>
    let S := (Finset.range B).filter (fun j => hit j q ∨ j ∈ Jp)
    S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
  let D_ram : ℕ → ℕ := fun q => ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1)
  let f_q : ℕ → ℝ := fun q => if pat_q q then ((-1 : ℝ) ^ k * g q) / (D_ram q : ℝ) else 0
  have hf_q_abs : ∀ q, |f_q q| ≤ 1 := by
    intro q
    simp only [f_q]
    split_ifs
    · have hD1 : 1 ≤ D_ram q := Finset.prod_pos fun j _ => Nat.succ_pos _
      have hD1r : (1 : ℝ) ≤ (D_ram q : ℝ) := by exact_mod_cast hD1
      have hg1 : |g q| ≤ 1 := by
        simp only [g]; split_ifs
        · exact abs_liouville_real_le_one q
        · exact abs_moebius_real_le_one q
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (show (0 : ℝ) < (D_ram q : ℝ) by linarith)]
      exact (div_le_one (by linarith)).mpr (le_trans hg1 hD1r)
    · norm_num
  have hpointwise : ∀ m ∈ I_M, ∀ n ∈ I_N,
      (if pat (H - m * n) ∧ noActiveSq (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)
       else 0) =
      ∑ t ∈ Y_set, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0 := by
    intro m hm n hn
    have hmle : m ≤ M₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    have hnle : n ≤ N₂ := (Finset.mem_Ioc.mp hn).2
    have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul hmle hnle) hM2N2
    set u := H - m * n
    have hu1 : 1 ≤ u := by omega
    by_cases hnsq : noActiveSq u
    · by_cases hpat : pat u
      · conv_lhs => simp only [hpat, hnsq, and_self, ↓reduceIte]
        set D := u.divisors.filter isActiveProd
        have hD_pos : 0 < D.card := by
          rw [activeProd_div_card_eq_prod (ε := ε) hH Jp hu1]
          refine Finset.prod_pos fun j hj => ?_
          have hjJ : j ∈ J := hJp_sub_J hj
          have hhit : hit j u := by
            have hSsub : ((Finset.range B).filter (fun j' => hit j' u)).filter
                (fun j' => (((Finset.range B).filter (fun j' => hit j' u)).filter (· < j')).card < 3 * k) ⊆
                (Finset.range B).filter (fun j' => hit j' u) := Finset.filter_subset _ _
            exact (Finset.mem_filter.mp (hSsub (by rwa [hpat]))).2
          rcases hhit with ⟨p, hpin, hpu⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hpin.1, hpu, by omega⟩, hpin⟩⟩
        have hD_ne : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        have hsum_a : ∀ a ∈ D,
            ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
              η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) else 0) = 1 := by
          intro a ha
          have hact := (Finset.mem_filter.mp ha).2
          obtain ⟨_, _, _, ha_lo, ha_hi⟩ := activeProd_props hH hε0 hε1 hk hJp hact
          have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
          have ha_lt : (a : ℝ) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := lt_of_le_of_lt ha_hi hexp_lt
          have hpart := hη_part (a : ℝ) ha_ge2 (Nat.ceil (4 * L)) ha_lt
          rw [← hpart]
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hcast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by push_cast; rfl
          by_cases hη0 : η ((a : ℝ) / (2 : ℝ) ^ t) = 0
          · rw [hcast]; split_ifs <;> simp [hη0]
          · have h14 : ¬ ((a : ℝ) / (2 : ℝ) ^ t ≤ 1 ∨ 4 ≤ (a : ℝ) / (2 : ℝ) ^ t) :=
              fun h => hη0 (hη_supp _ h)
            push Not at h14
            rcases h14 with ⟨h14a, h14b⟩
            have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
            have h2t_lt : (2 : ℝ) ^ t < (a : ℝ) := (one_lt_div h2t_pos).mp h14a
            have ha_lt4 : (a : ℝ) < 4 * (2 : ℝ) ^ t := (div_lt_iff₀ h2t_pos).mp h14b
            have hY_in' : Real.exp (L ^ (ε / 8)) / 4 ≤ (2 : ℝ) ^ t ∧
                (2 : ℝ) ^ t ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := ⟨by linarith, by linarith⟩
            have ha_Icc : 2 ^ t ≤ a ∧ a ≤ 4 * 2 ^ t := by
              have h1 : ((2 ^ t : ℕ) : ℝ) ≤ (a : ℝ) := by rw [hcast]; exact h2t_lt.le
              have h2 : (a : ℝ) ≤ ((4 * 2 ^ t : ℕ) : ℝ) := by push_cast; exact ha_lt4.le
              exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            have ha_mem : a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ha_Icc, hact⟩
            simp only [hcast, hY_in', ha_mem, and_self, ↓reduceIte]
        have hswap :
            ∑ t ∈ Y_set, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
              (if a ∣ u ∧ noActiveSq u then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
            ∑ a ∈ D, ∑ t ∈ Y_set,
              (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hL : ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
                (if a ∣ u ∧ noActiveSq u then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ∑ a ∈ ((Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd) ∩ D,
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a
            simp only [Finset.mem_filter, Finset.mem_inter, D, Nat.mem_divisors]
            exact ⟨fun ⟨haA, hadvd, _⟩ => ⟨haA, ⟨hadvd, by omega⟩, haA.2⟩,
              fun ⟨haA, ⟨hadvd, _⟩, _⟩ => ⟨haA, hadvd, hnsq⟩⟩
          have hR : ∑ a ∈ D,
                (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ∑ a ∈ ((Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd) ∩ D,
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [hL, hR]
        rw [hswap]
        have hper_a : ∀ a ∈ D,
            ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ((ArithmeticFunction.moebius m : ℝ) * b n * g u) / (D.card : ℝ) := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨hau, hact⟩
          have hadvd := Nat.dvd_of_mem_divisors hau
          have hapos := Nat.pos_of_mem_divisors hau
          have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) hapos
          have haq_eq : a * (u / a) = u := Nat.mul_div_cancel' hadvd
          have hrf := ramare_factor_identity (J := J) hH hε0 hε1 hk hJp isLiouville hq1 hact (haq_eq.symm ▸ hnsq)
          rw [haq_eq] at hrf
          have hpat_q : pat_q (u / a) := hrf.2.1.mp hpat
          have hfq_eq : f_q (u / a) = g u / (D.card : ℝ) := by
            simp only [f_q, hpat_q, ↓reduceIte]
            have hD_eq : D.card = D_ram (u / a) := hrf.1
            have hg_eq : g u = (-1 : ℝ) ^ k * g (u / a) := hrf.2.2
            rw [← hg_eq, hD_eq]
          have hpull :
              ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
                (f_q (u / a) * ((ArithmeticFunction.moebius m : ℝ) * b n)) *
                  ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                    η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          rw [hpull, hsum_a a ha, mul_one, hfq_eq]
          ring
        rw [Finset.sum_congr rfl hper_a, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hD_ne]
      · simp only [hpat, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a ha => ?_
        split_ifs with hcond
        · have hadvd := hcond.1
          have hact := (Finset.mem_filter.mp ha).2
          have hapos : 0 < a := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
            have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
            omega
          have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) hapos
          have haq_eq : a * (u / a) = u := Nat.mul_div_cancel' hadvd
          have hrf := ramare_factor_identity (J := J) hH hε0 hε1 hk hJp isLiouville hq1 hact (haq_eq.symm ▸ hnsq)
          rw [haq_eq] at hrf
          have hnot_q : ¬ pat_q (u / a) := fun hq => hpat (hrf.2.1.mpr hq)
          simp [f_q, hnot_q]
        · rfl
    · simp only [hnsq, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hswap_outer :
      ∑ m ∈ I_M, ∑ n ∈ I_N,
        (if pat (H - m * n) ∧ noActiveSq (H - m * n) then
          (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) else 0) =
      ∑ t ∈ Y_set, ∑ m ∈ I_M, ∑ n ∈ I_N,
        ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * b n) else 0 := by
    have h1 : ∀ m ∈ I_M,
        ∑ n ∈ I_N, (if pat (H - m * n) ∧ noActiveSq (H - m * n) then
            (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) else 0) =
          ∑ t ∈ Y_set, ∑ n ∈ I_N,
            ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
              if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
                f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0 := fun m hm => by
      rw [Finset.sum_congr rfl fun n hn => hpointwise m hm n hn, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hswap_outer]
  have hper_t : ∀ t ∈ Y_set,
      |∑ m ∈ I_M, ∑ n ∈ I_N,
        ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * b n) else 0| ≤
      Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
        6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
    intro t ht
    have hdiff := ramare_drop_noActiveSq_err (N₁ := N₁) (ε := ε) (C_β := C_β) (Y := 2 ^ t)
      hH hM2N2 hexp_ge2
      (Finset.filter_subset (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) (Finset.Ioc M₁ M₂))
      (Finset.Subset.rfl : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc N₁ N₂) hη_range hb hf_q_abs
      (A_Y := (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd)
    have hclean := ramare_cauchy_schwarz_step (M := M) (N₀ := N₀) (A_Q := A_Q) (C_Y := C_Y)
      hH (Nat.one_le_pow t 2 (by decide)) hCY hMN hM2N2
      (Finset.filter_subset (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) (Finset.Ioc M₁ M₂))
      (Finset.Subset.rfl : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc N₁ N₂)
      (Finset.filter_subset isActiveProd (Finset.Icc (2 ^ t) (4 * 2 ^ t)))
      hf_q_abs (hSY t ht)
    dsimp only at hdiff hclean
    have htri := abs_add_le
      ((∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0) -
       (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0))
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0)
    rw [sub_add_cancel] at htri
    linarith [htri, hdiff, hclean]
  calc
    |∑ t ∈ Y_set, ∑ m ∈ I_M, ∑ n ∈ I_N,
      ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd, _|
        ≤ ∑ t ∈ Y_set, |∑ m ∈ I_M, ∑ n ∈ I_N,
            ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd, _| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Y_set, (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
          6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          Finset.sum_le_sum hper_t
    _ = (Y_set.card : ℝ) * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
          6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma dyadic_partition_Ioo {W H : ℕ} (hW : 1 ≤ W) (hWH : W ^ 2 < H) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (W ^ 2) H, f m =
      ∑ s ∈ Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H),
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)), f m := by
  have hdisj : Set.PairwiseDisjoint
      (Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H) : Set ℕ)
      (fun s => Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_Ioc.mp hm₁ with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp hm₂ with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ s₁ ≤ 2 ^ s₂ := by
        have : s₁ + 1 ≤ s₂ := hlt
        calc
          2 * 2 ^ s₁ = 2 ^ (s₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by decide) this
      have : m ≤ 2 * 2 ^ s₁ := le_trans h1hi (min_le_left _ _)
      have : 2 ^ s₂ < m := lt_of_le_of_lt (le_max_left _ _) h2lo
      omega
    · have hpow : 2 * 2 ^ s₂ ≤ 2 ^ s₁ := by
        have : s₂ + 1 ≤ s₁ := hgt
        calc
          2 * 2 ^ s₂ = 2 ^ (s₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ s₁ := Nat.pow_le_pow_right (by decide) this
      have : m ≤ 2 * 2 ^ s₂ := le_trans h2hi (min_le_left _ _)
      have : 2 ^ s₁ < m := lt_of_le_of_lt (le_max_left _ _) h1lo
      omega
  have hunion :
      (Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)).biUnion
        (fun s => Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))) =
      Finset.Ioo (W ^ 2) H := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ioo]
    constructor
    · rintro ⟨s, _, hlo, hhi⟩
      have h1 : W ^ 2 < m := lt_of_le_of_lt (le_max_right _ _) hlo
      have h2 : m ≤ H - 1 := le_trans hhi (min_le_right _ _)
      omega
    · rintro ⟨hW2m, hmH⟩
      have hW2_pos : 1 ≤ W ^ 2 := by nlinarith
      refine ⟨Nat.log 2 (m - 1), ?_, ?_, ?_⟩
      · exact ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩
      · have hle : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
        exact max_lt (by omega) hW2m
      · have hlt : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (m - 1)
        rw [pow_succ, mul_comm] at hlt
        exact le_min (by omega) (by omega)
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma subbox_partition_Ioc {M lo hi K : ℕ} (hK : 1 ≤ K)
    (hMlo : M ≤ lo) (hlohi : lo ≤ hi) (hhi2M : hi ≤ 2 * M) (f : ℕ → ℝ) :
    let step := M / K + 1
    ∑ m ∈ Finset.Ioc lo hi, f m =
      ∑ i ∈ Finset.range K,
        ∑ m ∈ Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step)), f m := by
  intro step
  have hstep_pos : 0 < step := Nat.succ_pos _
  have hM_lt : M < K * step := by
    have hdm := Nat.div_add_mod M K
    have hmod : M % K < K := Nat.mod_lt M (by omega)
    have hmul : K * step = K * (M / K) + K := by simp only [step]; ring
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun i => Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step))) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_Ioc.mp hm₁ with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp hm₂ with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : lo + (i₁ + 1) * step ≤ lo + i₂ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hlt) lo
      have : min hi (lo + (i₁ + 1) * step) ≤ min hi (lo + i₂ * step) :=
        min_le_min_left hi hle
      omega
    · have hle : lo + (i₂ + 1) * step ≤ lo + i₁ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hgt) lo
      have : min hi (lo + (i₂ + 1) * step) ≤ min hi (lo + i₁ * step) :=
        min_le_min_left hi hle
      omega
  have hunion :
      (Finset.range K).biUnion
        (fun i => Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step))) =
      Finset.Ioc lo hi := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨i, _, hlo_m, hhi_m⟩
      have h1 : lo ≤ min hi (lo + i * step) := le_min hlohi (Nat.le_add_right _ _)
      have h2 : m ≤ hi := le_trans hhi_m (min_le_left _ _)
      omega
    · rintro ⟨hlom, hmhi⟩
      let i := (m - lo - 1) / step
      have hi_lt : i < K := by
        apply Nat.div_lt_of_lt_mul
        have : m - lo - 1 < M := by omega
        linarith [hM_lt]
      refine ⟨i, hi_lt, ?_, ?_⟩
      · have h1 : i * step ≤ m - lo - 1 := Nat.div_mul_le_self (m - lo - 1) step
        have h2 : lo + i * step < m := by omega
        exact lt_of_le_of_lt (min_le_right _ _) h2
      · have h1 : m - lo - 1 < (i + 1) * step := by
          have hlt := Nat.lt_div_mul_add (a := m - lo - 1) hstep_pos
          change m - lo - 1 < i * step + step at hlt
          have hmul : i * step + step = (i + 1) * step := by ring
          omega
        exact le_min hmhi (by omega)
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma boundary_box_count_le {H M N₀ M₁ M₂ lo_N hi_N K : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M)
    (hMM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hMdiff : M₂ - M₁ ≤ M / K + 1)
    (hNhi : hi_N ≤ 2 * N₀) :
    let step_N := N₀ / K + 1
    let N₁ := fun j : ℕ => min hi_N (lo_N + j * step_N)
    let N₂ := fun j : ℕ => min hi_N (lo_N + (j + 1) * step_N)
    ((Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ * N₁ j < H ∧ H ≤ M₂ * N₂ j)).card ≤ 5 := by
  intro step_N N₁ N₂
  let S := (Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ * N₁ j < H ∧ H ≤ M₂ * N₂ j)
  by_cases hne : S.Nonempty
  · let j₀ := S.min' hne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc j₀ (j₀ + 4) := by
      intro j hj
      have hj₀_le : j₀ ≤ j := Finset.min'_le S j hj
      refine Finset.mem_Icc.mpr ⟨hj₀_le, ?_⟩
      by_contra hgt
      have hgap : 4 ≤ j - j₀ - 1 := by omega
      have h0_cond := (Finset.mem_filter.mp hj₀_mem).2
      have hj_cond := (Finset.mem_filter.mp hj).2
      have hN1_eq : N₁ j = lo_N + j * step_N := by
        have hlt_hi : N₁ j < hi_N := lt_of_lt_of_le hj_cond.1 (min_le_left _ _)
        exact min_eq_right (by
          by_contra h
          have : hi_N ≤ lo_N + j * step_N := le_of_not_ge h
          have : N₁ j = hi_N := min_eq_left this
          omega)
      have hN2_le : N₂ j₀ ≤ lo_N + (j₀ + 1) * step_N := min_le_right _ _
      have hN2_2N : N₂ j₀ ≤ 2 * N₀ := le_trans (min_le_left _ _) hNhi
      have hstep_gap : N₂ j₀ + (j - j₀ - 1) * step_N ≤ N₁ j := by
        rw [hN1_eq]
        have heq : (j₀ + 1) * step_N + (j - j₀ - 1) * step_N = j * step_N := by
          rw [← add_mul]
          congr 1; omega
        omega
      have hlt_prod : M₁ * N₁ j < M₂ * N₂ j₀ := lt_of_lt_of_le hj_cond.2.1 h0_cond.2.2
      have hM2_split : M₂ * N₂ j₀ = M₁ * N₂ j₀ + (M₂ - M₁) * N₂ j₀ := by
        rw [← add_mul, Nat.add_sub_cancel' hM12]
      have hM1_mul : M₁ * N₂ j₀ + M₁ * ((j - j₀ - 1) * step_N) ≤ M₁ * N₁ j := by
        rw [← mul_add]; exact Nat.mul_le_mul_left M₁ hstep_gap
      have hcore : M₁ * ((j - j₀ - 1) * step_N) < (M₂ - M₁) * N₂ j₀ := by omega
      have hLHS : 4 * M * step_N ≤ M₁ * ((j - j₀ - 1) * step_N) := by
        calc
          4 * M * step_N = M * (4 * step_N) := by ring
          _ ≤ M₁ * ((j - j₀ - 1) * step_N) :=
            Nat.mul_le_mul hMM1 (Nat.mul_le_mul_right step_N hgap)
      have hRHS : (M₂ - M₁) * N₂ j₀ ≤ (M / K + 1) * (2 * N₀) :=
        Nat.mul_le_mul hMdiff hN2_2N
      have hstrict : 4 * M * step_N < (M / K + 1) * (2 * N₀) := lt_of_le_of_lt hLHS (lt_of_lt_of_le hcore hRHS)
      have hmulK : 4 * M * (K * step_N) < ((M / K + 1) * K) * (2 * N₀) := by
        have := Nat.mul_lt_mul_of_pos_left hstrict (by omega : 0 < K)
        have h1 : K * (4 * M * step_N) = 4 * M * (K * step_N) := by ring
        have h2 : K * ((M / K + 1) * (2 * N₀)) = ((M / K + 1) * K) * (2 * N₀) := by ring
        omega
      have hMK : (M / K + 1) * K ≤ 2 * M := by
        have hdm : M / K * K ≤ M := Nat.div_mul_le_self M K
        have : (M / K + 1) * K = M / K * K + K := by ring
        omega
      have hNK : N₀ ≤ K * step_N := by
        have hdm := Nat.div_add_mod N₀ K
        have hmod : N₀ % K < K := Nat.mod_lt N₀ (by omega)
        have : K * step_N = K * (N₀ / K) + K := by simp only [step_N]; ring
        omega
      have hcontra : ((M / K + 1) * K) * (2 * N₀) ≤ 4 * M * (K * step_N) := by
        calc
          ((M / K + 1) * K) * (2 * N₀) ≤ (2 * M) * (2 * (K * step_N)) :=
            Nat.mul_le_mul hMK (Nat.mul_le_mul_left 2 hNK)
          _ = 4 * M * (K * step_N) := by ring
      omega
    calc
      S.card ≤ (Finset.Icc j₀ (j₀ + 4)).card := Finset.card_le_card hsub
      _ = 5 := by rw [Nat.card_Icc]; omega
  · change S.card ≤ 5
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

open Classical in
private lemma small_dyadic_boxes_bound {H W K : ℕ} {C_β : ℝ}
    (hH : 4 ≤ H) (hW : 1 ≤ W) (hWH : W ^ 2 < H) (hK : 1 ≤ K)
    {P_m : ℕ → Prop} {P_mn : ℕ → ℕ → Prop} {b g : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hg : ∀ u, |g u| ≤ 1) :
    let L := Real.log (H : ℝ)
    let S_dyad := Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)
    ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
      (if 4 * 2 ^ s * 2 ^ t * K ≤ H then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter (P_mn m),
            (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)|
      else 0) ≤
      L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / (K : ℝ) := by
  classical
  intro L S_dyad
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  have hterm : ∀ s ∈ S_dyad, ∀ t ∈ S_dyad,
      (if 4 * 2 ^ s * 2 ^ t * K ≤ H then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter (P_mn m),
            (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)|
      else 0) ≤
      ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
        ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
          if m * n ≤ H / K then L ^ C_β else 0 := by
    intro s _ t _
    split_ifs with hsmall
    · calc
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter (P_mn m),
            (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)|
            ≤ ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
                |∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter (P_mn m),
                  (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter (P_mn m),
                |(ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)| :=
              Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
              ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
                if m * n ≤ H / K then L ^ C_β else 0 := by
              refine le_trans (Finset.sum_le_sum fun m hm => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              have hm_le : m ≤ 2 * 2 ^ s := le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2 (min_le_left _ _)
              refine le_trans (Finset.sum_le_sum fun n hn => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by split_ifs <;> positivity)
              have hn_le : n ≤ 2 * 2 ^ t := le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2 (min_le_left _ _)
              have hmn_le : m * n ≤ H / K := by
                apply Nat.le_div_iff_mul_le (by omega : 0 < K) |>.mpr
                have h1 : m * n ≤ (2 * 2 ^ s) * (2 * 2 ^ t) := Nat.mul_le_mul hm_le hn_le
                have h2 : (2 * 2 ^ s) * (2 * 2 ^ t) * K = 4 * 2 ^ s * 2 ^ t * K := by ring
                calc
                  m * n * K ≤ (2 * 2 ^ s) * (2 * 2 ^ t) * K := Nat.mul_le_mul_right K h1
                  _ = 4 * 2 ^ s * 2 ^ t * K := h2
                  _ ≤ H := hsmall
              simp only [hmn_le, ↓reduceIte, abs_mul]
              have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := abs_moebius_real_le_one m
              calc
                |(ArithmeticFunction.moebius m : ℝ)| * |b n| * |g (H - m * n)|
                    ≤ 1 * L ^ C_β * 1 := by
                      have h1 : |(ArithmeticFunction.moebius m : ℝ)| * |b n| ≤ 1 * L ^ C_β :=
                        mul_le_mul hmu (hb n) (abs_nonneg _) zero_le_one
                      exact mul_le_mul h1 (hg _) (abs_nonneg _) (by positivity)
                _ = L ^ C_β := by ring
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcollapse :
      ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
          ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
            (if m * n ≤ H / K then L ^ C_β else 0) =
      ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
        (if m * n ≤ H / K then L ^ C_β else 0) := by
    have hinner : ∀ s ∈ S_dyad,
        ∑ t ∈ S_dyad,
          ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
            ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
              (if m * n ≤ H / K then L ^ C_β else 0) =
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
          ∑ n ∈ Finset.Ioo (W ^ 2) H, (if m * n ≤ H / K then L ^ C_β else 0) := fun s _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ =>
        (dyadic_partition_Ioo hW hWH (fun n => if m * n ≤ H / K then L ^ C_β else 0)).symm
    rw [Finset.sum_congr rfl hinner]
    exact (dyadic_partition_Ioo hW hWH
      (fun m => ∑ n ∈ Finset.Ioo (W ^ 2) H, if m * n ≤ H / K then L ^ C_β else 0)).symm
  have hgroup :
      ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
        (if m * n ≤ H / K then L ^ C_β else 0) ≤
      L ^ C_β * ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ) := by
    rw [← Finset.sum_product']
    let P := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter (fun p => p.1 * p.2 ≤ H / K)
    have hP : ∑ p ∈ (Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H),
        (if p.1 * p.2 ≤ H / K then L ^ C_β else 0) = (P.card : ℝ) * L ^ C_β := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hP, mul_comm (P.card : ℝ) (L ^ C_β)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hLpos _).le
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ Finset.Icc 1 (H / K) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hle⟩
      rcases Finset.mem_product.mp hp' with ⟨hm, hn⟩
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp hm).1; omega
      have hn1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hn).1; omega
      exact Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩
    have hfib : (P.card : ℝ) =
        ∑ u ∈ Finset.Icc 1 (H / K), ((P.filter (fun p => p.1 * p.2 = u)).card : ℝ) := by
      have h1 : P.card = ∑ u ∈ Finset.Icc 1 (H / K), (P.filter (fun p => p.1 * p.2 = u)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
          (f := fun _ => (1 : ℕ)) hmaps).symm
      exact_mod_cast h1
    rw [hfib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hcard : (P.filter (fun p => p.1 * p.2 = u)).card ≤ u.divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hmul := (Finset.mem_filter.mp hp).2
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
      · have hm1 := (Finset.mem_filter.mp hp₁).2
        have hm2 := (Finset.mem_filter.mp hp₂).2
        have hpos : 0 < p₁.1 := by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1 with ⟨h1, _⟩
          have := (Finset.mem_Ioo.mp h1).1; omega
        have heq2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hm1, ← hm2, heq])
        exact Prod.ext heq heq2
    exact_mod_cast hcard
  have hdiv_bound : ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ) ≤
      (H : ℝ) * (L + 1) ^ 4 / (K : ℝ) := by
    have hle_sq : ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ) ≤
        ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun u _ => ?_
      have h1 : u.divisors.card ≤ u.divisors.card ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      exact_mod_cast h1
    have h2 := sum_tau_sq_le (H / K)
    have h3 : ((H / K : ℕ) : ℝ) ≤ (H : ℝ) / (K : ℝ) := Nat.cast_div_le
    have h4 : Real.log (max ((H / K : ℕ) : ℝ) 1) ≤ L := by
      refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ?_
      exact max_le (by exact_mod_cast Nat.div_le_self H K) (by exact_mod_cast (by omega : 1 ≤ H))
    have h4nn : 0 ≤ Real.log (max ((H / K : ℕ) : ℝ) 1) + 1 := by
      have : 0 ≤ Real.log (max ((H / K : ℕ) : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
      linarith
    calc
      ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ)
          ≤ ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ) ^ 2 := hle_sq
      _ ≤ ((H / K : ℕ) : ℝ) * (Real.log (max ((H / K : ℕ) : ℝ) 1) + 1) ^ 4 := h2
      _ ≤ ((H : ℝ) / (K : ℝ)) * (L + 1) ^ 4 :=
          mul_le_mul h3 (pow_le_pow_left₀ h4nn (by linarith) 4) (by positivity) (by positivity)
      _ = (H : ℝ) * (L + 1) ^ 4 / (K : ℝ) := by ring
  calc
    ∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _
        ≤ ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
            ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
              ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
                (if m * n ≤ H / K then L ^ C_β else 0) :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hterm s hs t ht
    _ = ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
          (if m * n ≤ H / K then L ^ C_β else 0) := hcollapse
    _ ≤ L ^ C_β * ∑ u ∈ Finset.Icc 1 (H / K), (u.divisors.card : ℝ) := hgroup
    _ ≤ L ^ C_β * ((H : ℝ) * (L + 1) ^ 4 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_bound (Real.rpow_pos_of_pos hLpos _).le
    _ = L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / (K : ℝ) := by ring

open Classical in
private lemma large_dyadic_box_bound {H M N₀ lo_M hi_M lo_N hi_N K : ℕ} {C_β B_int : ℝ}
    (hH : 4 ≤ H) (hK : 1 ≤ K) (hKM : K ≤ M) (hKN : K ≤ N₀)
    (hMlo : M ≤ lo_M) (hMhi : hi_M ≤ 2 * M)
    (hNlo : N₀ ≤ lo_N) (hNhi : hi_N ≤ 2 * N₀)
    (hBint : 0 ≤ B_int)
    {P_m : ℕ → Prop} {P_u : ℕ → Prop} {b g : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hg : ∀ u, |g u| ≤ 1)
    (hint : ∀ M₁ M₂ N₁ N₂ : ℕ,
      M ≤ M₁ → M₁ < M₂ → M₂ ≤ 2 * M →
      N₀ ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N₀ →
      M₂ * N₂ < H →
      |∑ m ∈ (Finset.Ioc M₁ M₂).filter P_m,
        ∑ n ∈ Finset.Ioc N₁ N₂,
          if P_u (H - m * n) then (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) else 0| ≤
        B_int) :
    let L := Real.log (H : ℝ)
    |∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
      ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < H ∧ P_u (H - m * n)),
        (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)| ≤
      (K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) := by
  classical
  intro L
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  by_cases hnonempty : lo_M ≤ hi_M ∧ lo_N ≤ hi_N
  · rcases hnonempty with ⟨hlohi_M, hlohi_N⟩
    let step_M := M / K + 1
    let step_N := N₀ / K + 1
    let M₁ := fun i : ℕ => min hi_M (lo_M + i * step_M)
    let M₂ := fun i : ℕ => min hi_M (lo_M + (i + 1) * step_M)
    let N₁ := fun j : ℕ => min hi_N (lo_N + j * step_N)
    let N₂ := fun j : ℕ => min hi_N (lo_N + (j + 1) * step_N)
    let term := fun m n : ℕ =>
      if P_m m ∧ m * n < H ∧ P_u (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)
      else 0
    have hrewrite :
        ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
          ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < H ∧ P_u (H - m * n)),
            (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n := by
      have h1 :
          ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
            ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < H ∧ P_u (H - m * n)),
              (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) =
          ∑ m ∈ Finset.Ioc lo_M hi_M, ∑ n ∈ Finset.Ioc lo_N hi_N, term m n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hPm
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by simp [term, hPm]
        · symm
          exact Finset.sum_eq_zero fun n _ => by simp [term, hPm]
      rw [h1, subbox_partition_Ioc hK hMlo hlohi_M hMhi]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ m ∈ Finset.Ioc (M₁ i) (M₂ i),
          ∑ n ∈ Finset.Ioc lo_N hi_N, term m n =
          ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n := fun m _ =>
        subbox_partition_Ioc hK hNlo hlohi_N hNhi (term m)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [hrewrite]
    have hper_i : ∀ i ∈ Finset.range K,
        |∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n| ≤
          (K : ℝ) * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 := by
      intro i _
      by_cases hMne : M₁ i < M₂ i
      · have hMM1 : M ≤ M₁ i := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
        have hM2_le : M₂ i ≤ 2 * M := le_trans (min_le_left _ _) hMhi
        have hMdiff : M₂ i - M₁ i ≤ M / K + 1 := by
          have h1 : M₁ i = lo_M + i * step_M := by
            have hlt : M₁ i < hi_M := lt_of_lt_of_le hMne (min_le_left _ _)
            exact min_eq_right (by
              by_contra h
              have : M₁ i = hi_M := min_eq_left (le_of_not_ge h)
              omega)
          have h2 : M₂ i ≤ lo_M + (i + 1) * step_M := min_le_right _ _
          have : lo_M + (i + 1) * step_M - (lo_M + i * step_M) = step_M := by
            have : (i + 1) * step_M = i * step_M + step_M := by ring
            omega
          omega
        let S_bnd := (Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ i * N₁ j < H ∧ H ≤ M₂ i * N₂ j)
        have hSbnd_card : S_bnd.card ≤ 5 :=
          boundary_box_count_le hK hKM hMM1 hMne.le hMdiff hNhi
        have hper_j : ∀ j ∈ Finset.range K,
            |∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n| ≤
              B_int + if j ∈ S_bnd then 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 else 0 := by
          intro j hj
          by_cases hNne : N₁ j < N₂ j
          · have hNN1 : N₀ ≤ N₁ j := le_trans hNlo (le_min hlohi_N (Nat.le_add_right _ _))
            have hN2_le : N₂ j ≤ 2 * N₀ := le_trans (min_le_left _ _) hNhi
            by_cases hint_j : M₂ i * N₂ j < H
            · have heq :
                  ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n =
                  ∑ m ∈ (Finset.Ioc (M₁ i) (M₂ i)).filter P_m, ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j),
                    if P_u (H - m * n) then (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) else 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun m hm => ?_
                have hm_le : m ≤ M₂ i := (Finset.mem_Ioc.mp hm).2
                split_ifs with hPm
                · refine Finset.sum_congr rfl fun n hn => ?_
                  have hn_le : n ≤ N₂ j := (Finset.mem_Ioc.mp hn).2
                  have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul hm_le hn_le) hint_j
                  simp [term, hPm, hmn_lt]
                · exact Finset.sum_eq_zero fun n _ => by simp [term, hPm]
              rw [heq]
              have hbnd := hint (M₁ i) (M₂ i) (N₁ j) (N₂ j) hMM1 hMne hM2_le hNN1 hNne hN2_le hint_j
              have hnonneg : (0 : ℝ) ≤ if j ∈ S_bnd then 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 else 0 := by
                split_ifs <;> positivity
              linarith
            · by_cases hbnd_j : M₁ i * N₁ j < H
              · have hj_bnd : j ∈ S_bnd := Finset.mem_filter.mpr ⟨hj, hNne, hbnd_j, Nat.le_of_not_lt hint_j⟩
                simp only [hj_bnd, ↓reduceIte]
                have hNdiff : N₂ j - N₁ j ≤ N₀ / K + 1 := by
                  have h1 : N₁ j = lo_N + j * step_N := by
                    have hlt : N₁ j < hi_N := lt_of_lt_of_le hNne (min_le_left _ _)
                    exact min_eq_right (by
                      by_contra h
                      have : N₁ j = hi_N := min_eq_left (le_of_not_ge h)
                      omega)
                  have h2 : N₂ j ≤ lo_N + (j + 1) * step_N := min_le_right _ _
                  have : lo_N + (j + 1) * step_N - (lo_N + j * step_N) = step_N := by
                    have : (j + 1) * step_N = j * step_N + step_N := by ring
                    omega
                  omega
                have hcard_M : ((Finset.Ioc (M₁ i) (M₂ i)).card : ℝ) ≤ 2 * (M : ℝ) / (K : ℝ) := by
                  rw [Nat.card_Ioc]
                  have h1 : ((M₂ i - M₁ i : ℕ) : ℝ) ≤ ((M / K + 1 : ℕ) : ℝ) := by exact_mod_cast hMdiff
                  have h2 : ((M / K : ℕ) : ℝ) ≤ (M : ℝ) / (K : ℝ) := Nat.cast_div_le
                  have h3 : (1 : ℝ) ≤ (M : ℝ) / (K : ℝ) := by
                    rw [one_le_div hKpos]; exact_mod_cast hKM
                  have h4 : 2 * (M : ℝ) / (K : ℝ) = (M : ℝ) / (K : ℝ) + (M : ℝ) / (K : ℝ) := by ring
                  push_cast at h1
                  linarith
                have hcard_N : ((Finset.Ioc (N₁ j) (N₂ j)).card : ℝ) ≤ 2 * (N₀ : ℝ) / (K : ℝ) := by
                  rw [Nat.card_Ioc]
                  have h1 : ((N₂ j - N₁ j : ℕ) : ℝ) ≤ ((N₀ / K + 1 : ℕ) : ℝ) := by exact_mod_cast hNdiff
                  have h2 : ((N₀ / K : ℕ) : ℝ) ≤ (N₀ : ℝ) / (K : ℝ) := Nat.cast_div_le
                  have h3 : (1 : ℝ) ≤ (N₀ : ℝ) / (K : ℝ) := by
                    rw [one_le_div hKpos]; exact_mod_cast hKN
                  have h4 : 2 * (N₀ : ℝ) / (K : ℝ) = (N₀ : ℝ) / (K : ℝ) + (N₀ : ℝ) / (K : ℝ) := by ring
                  push_cast at h1
                  linarith
                have hMN_lt_H : (M : ℝ) * (N₀ : ℝ) ≤ (H : ℝ) := by
                  exact_mod_cast le_trans (Nat.mul_le_mul hMM1 hNN1) hbnd_j.le
                have htriv :
                    |∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n| ≤
                      ((Finset.Ioc (M₁ i) (M₂ i)).card : ℝ) *
                        ((Finset.Ioc (N₁ j) (N₂ j)).card : ℝ) * L ^ C_β := by
                  calc
                    |∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n|
                        ≤ ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i),
                            |∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i),
                          ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), |term m n| :=
                        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _m ∈ Finset.Ioc (M₁ i) (M₂ i),
                          ∑ _n ∈ Finset.Ioc (N₁ j) (N₂ j), L ^ C_β := by
                        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
                        simp only [term]
                        split_ifs
                        · rw [abs_mul, abs_mul]
                          have h1 : |(ArithmeticFunction.moebius m : ℝ)| * |b n| ≤ 1 * L ^ C_β :=
                            mul_le_mul (abs_moebius_real_le_one m) (hb n) (abs_nonneg _) zero_le_one
                          calc
                            |(ArithmeticFunction.moebius m : ℝ)| * |b n| * |g (H - m * n)|
                                ≤ 1 * L ^ C_β * 1 := mul_le_mul h1 (hg _) (abs_nonneg _) (by positivity)
                            _ = L ^ C_β := by ring
                        · simp; positivity
                    _ = ((Finset.Ioc (M₁ i) (M₂ i)).card : ℝ) *
                          ((Finset.Ioc (N₁ j) (N₂ j)).card : ℝ) * L ^ C_β := by
                        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
                have hprod_le :
                    ((Finset.Ioc (M₁ i) (M₂ i)).card : ℝ) *
                      ((Finset.Ioc (N₁ j) (N₂ j)).card : ℝ) * L ^ C_β ≤
                    4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 := by
                  have h1 : ((Finset.Ioc (M₁ i) (M₂ i)).card : ℝ) *
                        ((Finset.Ioc (N₁ j) (N₂ j)).card : ℝ) ≤
                      (2 * (M : ℝ) / (K : ℝ)) * (2 * (N₀ : ℝ) / (K : ℝ)) :=
                    mul_le_mul hcard_M hcard_N (by positivity) (by positivity)
                  have h2 : (2 * (M : ℝ) / (K : ℝ)) * (2 * (N₀ : ℝ) / (K : ℝ)) =
                      4 * ((M : ℝ) * (N₀ : ℝ)) / (K : ℝ) ^ 2 := by ring
                  have h3 : 4 * ((M : ℝ) * (N₀ : ℝ)) / (K : ℝ) ^ 2 ≤ 4 * (H : ℝ) / (K : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (by positivity)
                  calc
                    ((Finset.Ioc (M₁ i) (M₂ i)).card : ℝ) *
                      ((Finset.Ioc (N₁ j) (N₂ j)).card : ℝ) * L ^ C_β
                        ≤ (4 * (H : ℝ) / (K : ℝ) ^ 2) * L ^ C_β :=
                          mul_le_mul_of_nonneg_right (h1.trans (h2 ▸ h3)) (Real.rpow_pos_of_pos hLpos _).le
                    _ = 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 := by ring
                linarith [htriv, hprod_le, hBint]
              · have hzero :
                    ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n = 0 := by
                  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
                  have hmgt : M₁ i < m := (Finset.mem_Ioc.mp hm).1
                  have hngt : N₁ j < n := (Finset.mem_Ioc.mp hn).1
                  have hmn_ge : H ≤ m * n := le_trans (Nat.le_of_not_lt hbnd_j) (Nat.mul_le_mul hmgt.le hngt.le)
                  have : ¬ m * n < H := by omega
                  simp [term, this]
                rw [hzero, abs_zero]
                have : (0 : ℝ) ≤ if j ∈ S_bnd then 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 else 0 := by
                  split_ifs <;> positivity
                linarith
          · have hempty : Finset.Ioc (N₁ j) (N₂ j) = ∅ := Finset.Ioc_eq_empty (by omega)
            simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
            have : (0 : ℝ) ≤ if j ∈ S_bnd then 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 else 0 := by
              split_ifs <;> positivity
            linarith
        calc
          |∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n|
              ≤ ∑ j ∈ Finset.range K,
                  |∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range K, (B_int + if j ∈ S_bnd then 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 else 0) :=
                Finset.sum_le_sum hper_j
          _ = (K : ℝ) * B_int + (S_bnd.card : ℝ) * (4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← Finset.sum_filter]
                have hfilt : (Finset.range K).filter (· ∈ S_bnd) = S_bnd := by
                  ext j; simp only [Finset.mem_filter, S_bnd]; tauto
                rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * B_int + 5 * (4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2) := by
                have h5 : (S_bnd.card : ℝ) ≤ 5 := by exact_mod_cast hSbnd_card
                have hnn : 0 ≤ 4 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 := by positivity
                nlinarith
          _ = (K : ℝ) * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2 := by ring
      · have hempty : Finset.Ioc (M₁ i) (M₂ i) = ∅ := Finset.Ioc_eq_empty (by omega)
        simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
        positivity
    calc
      |∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n|
          ≤ ∑ i ∈ Finset.range K,
              |∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ioc (M₁ i) (M₂ i), ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range K, ((K : ℝ) * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2) :=
            Finset.sum_le_sum hper_i
      _ = (K : ℝ) * ((K : ℝ) * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) := by
            have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
            field_simp [hKne]
  · have hzero :
        ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
          ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < H ∧ P_u (H - m * n)),
            (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n) = 0 := by
      rcases not_and_or.mp hnonempty with hMempty | hNempty
      · have : Finset.Ioc lo_M hi_M = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [this]
      · have : Finset.Ioc lo_N hi_N = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [this]
    rw [hzero, abs_zero]
    positivity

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

open Classical in
private lemma typeII_step2_active_sq_err {H W : ℕ} {ε C_β : ℝ}
    (hH : 4 ≤ H) (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    {P_m : ℕ → Prop} {P_pat : ℕ → Prop} {b g : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hg : ∀ u, |g u| ≤ 1) :
    let L := Real.log (H : ℝ)
    let noActiveSq : ℕ → Prop := fun u =>
      ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    |(∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) -
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r))| ≤
      6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
  classical
  intro L noActiveSq
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  have hdiff_eq :
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) -
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) =
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsp := Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r)))
      (fun r => noActiveSq (H - m * r))
      (fun r => (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r))
    have h1 : ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r))).filter
          (fun r => noActiveSq (H - m * r)) =
        (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)) := by
      ext r; simp [and_assoc]
    have h2 : ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r))).filter
          (fun r => ¬ noActiveSq (H - m * r)) =
        (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)) := by
      ext r; simp [and_assoc]
    rw [h1, h2] at hsp
    linarith
  rw [hdiff_eq]
  let E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ∣ u)
  let Pairs := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
    (fun p => p.1 * p.2 < H ∧ ¬ noActiveSq (H - p.1 * p.2))
  have htri : |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
      (Pairs.card : ℝ) * L ^ C_β := by
    calc
      |∑ m ∈ _, ∑ r ∈ _, _|
          ≤ ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
              ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
                |(ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ Finset.Ioo (W ^ 2) H,
            ∑ r ∈ Finset.Ioo (W ^ 2) H,
              if m * r < H ∧ ¬ noActiveSq (H - m * r) then L ^ C_β else 0 := by
        refine le_trans (Finset.sum_le_sum fun m _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        refine le_trans (Finset.sum_le_sum fun r hr => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by split_ifs <;> positivity)
        rcases Finset.mem_filter.mp hr with ⟨_, hmr, _, hnsq⟩
        have hcond : m * r < H ∧ ¬ noActiveSq (H - m * r) := ⟨hmr, hnsq⟩
        simp only [hcond, abs_mul]
        have h1 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
          mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
        calc
          |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |g (H - m * r)|
              ≤ 1 * L ^ C_β * 1 := mul_le_mul h1 (hg _) (abs_nonneg _) (by positivity)
          _ = L ^ C_β := by ring
      _ = (Pairs.card : ℝ) * L ^ C_β := by
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hPairs_le : (Pairs.card : ℝ) ≤ ∑ u ∈ E, (u.divisors.card : ℝ) * ((H - u).divisors.card : ℝ) := by
    have hmaps : ∀ p ∈ Pairs, H - p.1 * p.2 ∈ E := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hmr, hnsq⟩
      rcases Finset.mem_product.mp hpI with ⟨hm, hr⟩
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp hm).1; omega
      have hr1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hr).1; omega
      have hmr1 : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      simp only [noActiveSq, not_forall, not_not] at hnsq
      rcases hnsq with ⟨q, hqprime, hqgt, hqdvd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ⟨q, hqprime, hqgt, hqdvd⟩⟩
    have hfib : (Pairs.card : ℝ) = ∑ u ∈ E, ((Pairs.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) := by
      have h1 : Pairs.card = ∑ u ∈ E, (Pairs.filter (fun p => H - p.1 * p.2 = u)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => H - p.1 * p.2)
          (f := fun _ => (1 : ℕ)) hmaps).symm
      exact_mod_cast h1
    rw [hfib]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1 with ⟨hu0, huH⟩
    have hcard : (Pairs.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hmr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hsub := (Finset.mem_filter.mp hp).2
        have hprod : p.1 * p.2 = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by omega⟩
      · have hmr1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        have hmr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hprod1 : p₁.1 * p₁.2 = H - u := by omega
        have hprod2 : p₂.1 * p₂.2 = H - u := by omega
        have hp1_pos : 0 < p₁.1 := by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1 with ⟨hm, _⟩
          have := (Finset.mem_Ioo.mp hm).1; omega
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [hprod1, ← hprod2, heq]))
    have hu_div1 : 1 ≤ u.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hmul_le : (Pairs.filter (fun p => H - p.1 * p.2 = u)).card ≤ u.divisors.card * (H - u).divisors.card :=
      le_trans hcard (Nat.le_mul_of_pos_left _ (by omega))
    exact_mod_cast hmul_le
  have hact := active_prime_square_tail hH hexp_ge2
  have h1 : (Pairs.card : ℝ) * L ^ C_β ≤
      (6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) * L ^ C_β :=
    mul_le_mul_of_nonneg_right (le_trans hPairs_le hact) (Real.rpow_pos_of_pos hLpos _).le
  have h2 : (6 * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) * L ^ C_β =
      6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by ring
  linarith [htri, h1, h2]

private lemma typeII_threshold_bounds {H : ℕ} {ε C_β A : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hCβ : 0 < C_β) (hA : 0 < A)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hLe1 : (Real.log (H : ℝ)) ^ (6 * A + 6 * C_β + 60) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hLe2 : (Real.log (H : ℝ)) ^ (A + C_β + 11) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hL100 : (Real.log (H : ℝ)) ^ (A + C_β + 11) ≤ Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))) :
    let L := Real.log (H : ℝ)
    let P_K := A + C_β + 10
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let K := Nat.ceil (L ^ P_K)
    (1 ≤ W) ∧ (W ^ 2 < H) ∧ (2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (W : ℝ) ^ 2) ∧
    (1 ≤ K) ∧ (L ^ P_K ≤ (K : ℝ)) ∧ ((K : ℝ) ≤ 2 * L ^ P_K) ∧
    ((K : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100)) ∧
    (16 * (K : ℝ) ≤ Real.exp (L ^ (ε / 8))) ∧
    ((2 : ℝ) ≤ Real.exp (L ^ (ε / 8))) ∧
    (L ^ (3 * A + 3 * C_β + 29) ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) ∧
    (Real.exp (2 * L ^ (1 / 2 - ε / 8)) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1)) := by
  intro L P_K W K
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_rpow100 : (H : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (L / 100) := by
    rw [Real.rpow_def_of_pos hHpos]; congr 1; simp only [L]; ring
  have hH100_ge20 : (20 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hH_rpow100]
    have h5 : (5 : ℝ) ≤ L / 100 := by linarith
    have hexp5 : (20 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact le_trans hexp5 (Real.exp_le_exp.mpr h5)
  have hW_ge1 : 1 ≤ W := by
    have h19 : 19 ≤ W := by
      by_contra h
      have hle : W ≤ 18 := by omega
      have hleR : (W : ℝ) ≤ 18 := by exact_mod_cast hle
      have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    omega
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hW_ge_half : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (W : ℝ) := by
    have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hW2_ge : 2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (W : ℝ) ^ 2 := by
    have h1 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 ≤ (W : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hW_ge_half 2
    have h2 : 2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 := by
      have hsub : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 - 2 * (H : ℝ) ^ ((1 : ℝ) / 100) =
          (H : ℝ) ^ ((1 : ℝ) / 100) * ((H : ℝ) ^ ((1 : ℝ) / 100) - 8) / 4 := by ring
      have hnn : 0 ≤ (H : ℝ) ^ ((1 : ℝ) / 100) * ((H : ℝ) ^ ((1 : ℝ) / 100) - 8) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    exact le_trans h2 h1
  have hW2_lt_H : W ^ 2 < H := by
    have h1 : ((W ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 50) := by
      push_cast
      calc
        (W : ℝ) ^ 2 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) hW_le 2
        _ = (H : ℝ) ^ ((1 : ℝ) / 50) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)), ← Real.rpow_mul hHpos.le]
          congr 1; norm_num
    have h2 : (H : ℝ) ^ ((1 : ℝ) / 50) < (H : ℝ) := by
      have h1H : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
      conv_rhs => rw [← Real.rpow_one (H : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt h1H (by norm_num)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hK_ge_rpow : L ^ P_K ≤ (K : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ L ^ P_K := Real.one_le_rpow hL1 (by simp only [P_K]; linarith)
    exact_mod_cast le_trans this hK_ge_rpow
  have hK_le_2rpow : (K : ℝ) ≤ 2 * L ^ P_K := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hLpos P_K).le
    have h1 : (1 : ℝ) ≤ L ^ P_K := Real.one_le_rpow hL1 (by simp only [P_K]; linarith)
    linarith
  have hPK1 : P_K + 1 = A + C_β + 11 := by simp only [P_K]; ring
  have hL_PK1 : L ^ (P_K + 1) = L ^ P_K * L := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have hK_le_H100 : (K : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hH_rpow100]
    have h1 : L ^ (P_K + 1) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := hPK1 ▸ hL100
    have h2 : L ^ ((1 : ℝ) / 2) ≤ L / 100 := by
      have hsq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
      have h100_le : (100 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
        have hsq2 : (100 : ℝ) ^ 2 ≤ (L ^ ((1 : ℝ) / 2)) ^ 2 := by rw [hsq]; norm_num; linarith
        exact le_of_sq_le_sq hsq2 (Real.rpow_pos_of_pos hLpos _).le
      have hmul : 100 * L ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h100_le (Real.rpow_pos_of_pos hLpos _).le
      have hsq' : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by rw [← sq, hsq]
      linarith
    have h3 : 2 * L ^ P_K ≤ L ^ (P_K + 1) := by
      rw [hL_PK1]
      have : 2 * L ^ P_K ≤ L * L ^ P_K :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos P_K).le
      linarith
    exact le_trans hK_le_2rpow (le_trans h3 (le_trans h1 (Real.exp_le_exp.mpr h2)))
  have h16K_le_exp : 16 * (K : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
    have h1 : L ^ (P_K + 1) ≤ Real.exp (L ^ (ε / 8)) := hPK1 ▸ hLe2
    have h2 : 32 * L ^ P_K ≤ L ^ (P_K + 1) := by
      rw [hL_PK1]
      have : 32 * L ^ P_K ≤ L * L ^ P_K :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos P_K).le
      linarith
    linarith [hK_le_2rpow]
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith [h16K_le_exp]
  have hsqrt_floor_ge : L ^ (3 * A + 3 * C_β + 29) ≤
      Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
    have hfl : Real.exp (L ^ (ε / 8)) / 2 ≤ (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      have hlt : Real.exp (L ^ (ε / 8)) < (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith [hexp_ge2]
    have hsq_le : (L ^ (3 * A + 3 * C_β + 29)) ^ 2 ≤ (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      have hpow2 : (L ^ (3 * A + 3 * C_β + 29)) ^ 2 = L ^ (6 * A + 6 * C_β + 58) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have hL2 : (2 : ℝ) ≤ L ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith [hL10000]
      have hstep : 2 * L ^ (6 * A + 6 * C_β + 58) ≤ L ^ (6 * A + 6 * C_β + 60) := by
        have hsplit : L ^ (6 * A + 6 * C_β + 60) = L ^ (6 * A + 6 * C_β + 58) * L ^ (2 : ℝ) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hLpos (6 * A + 6 * C_β + 58)).le
        linarith
      rw [hpow2]; linarith
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at this
  have hexp_lt : Real.exp (2 * L ^ (1 / 2 - ε / 8)) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := by
    have h1 : L ^ (1 / 2 - ε / 8) ≤ L := by
      calc
        L ^ (1 / 2 - ε / 8) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hceil : 4 * L ≤ ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (4 * L)]
    have h2 : 2 * L ^ (1 / 2 - ε / 8) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hmul : (4 * L) * (0.69 : ℝ) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_lt_mul' hceil hlog2 (by norm_num) (by linarith)
      linarith
    calc
      Real.exp (2 * L ^ (1 / 2 - ε / 8))
          < Real.exp (((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h2
      _ = (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
  exact ⟨hW_ge1, hW2_lt_H, hW2_ge, hK1, hK_ge_rpow, hK_le_2rpow, hK_le_H100,
    h16K_le_exp, hexp_ge2, hsqrt_floor_ge, hexp_lt⟩

private lemma typeII_large_algebra {H : ℕ} {ε C_β A C_Y S_card K_val Y_card : ℝ}
    (hH : 4 ≤ H)
    (hS0 : 0 ≤ S_card) (hK0 : 0 < K_val) (hY0 : 0 ≤ Y_card)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hS_le : S_card ≤ 3 * Real.log (H : ℝ))
    (hK_ge : (Real.log (H : ℝ)) ^ (A + C_β + 10) ≤ K_val)
    (hK_le : K_val ≤ 2 * (Real.log (H : ℝ)) ^ (A + C_β + 10))
    (hY_le : Y_card ≤ 5 * Real.log (H : ℝ))
    (hsqrt_ge : (Real.log (H : ℝ)) ^ (3 * A + 3 * C_β + 29) ≤
      Real.sqrt (⌊Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))⌋₊ : ℝ)) :
    let L := Real.log (H : ℝ)
    let A_Q := 6 * A + 4 * C_β + 50
    let B_int := Y_card * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
      6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
    S_card ^ 2 * (K_val ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / K_val) ≤
      (Real.sqrt C_Y + 181) * (H : ℝ) / L ^ A := by
  intro L A_Q B_int
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_ge
  let P_K : ℝ := A + C_β + 10
  have hS2 : S_card ^ 2 ≤ 9 * L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have := pow_le_pow_left₀ hS0 hS_le 2
    linarith
  have hK2 : K_val ^ 2 ≤ 4 * L ^ (2 * P_K) := by
    calc
      K_val ^ 2 ≤ (2 * L ^ P_K) ^ 2 := pow_le_pow_left₀ hK0.le hK_le 2
      _ = 4 * (L ^ P_K) ^ 2 := by ring
      _ = 4 * L ^ (2 * P_K) := by
        rw [← Real.rpow_natCast (L ^ P_K), ← Real.rpow_mul hLpos.le]; congr 2; ring
  have hpart_bnd : S_card ^ 2 * (20 * L ^ C_β * (H : ℝ) / K_val) ≤ 180 * (H : ℝ) / L ^ A := by
    have h1 : S_card ^ 2 * (20 * L ^ C_β * (H : ℝ) / K_val) ≤
        (9 * L ^ (2 : ℝ)) * (20 * L ^ C_β * (H : ℝ) / L ^ P_K) := by
      refine mul_le_mul hS2 ?_ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos P_K) hK_ge
    have h2 : (9 * L ^ (2 : ℝ)) * (20 * L ^ C_β * (H : ℝ) / L ^ P_K) =
        180 * (H : ℝ) * (L ^ (C_β + 2) / L ^ P_K) := by
      have : L ^ (2 : ℝ) * L ^ C_β = L ^ (C_β + 2) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [← this]; ring
    have h3 : L ^ (C_β + 2) / L ^ P_K ≤ 1 / L ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos P_K) (Real.rpow_pos_of_pos hLpos A),
        one_mul, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [P_K]; linarith)
    calc
      S_card ^ 2 * (20 * L ^ C_β * (H : ℝ) / K_val)
          ≤ 180 * (H : ℝ) * (L ^ (C_β + 2) / L ^ P_K) := h1.trans_eq h2
      _ ≤ 180 * (H : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 180 * (H : ℝ) / L ^ A := by ring
  have hpart_int : S_card ^ 2 * (K_val ^ 2 * B_int) ≤ (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A := by
    have hcoeff : S_card ^ 2 * K_val ^ 2 * Y_card ≤ 180 * L ^ (2 * A + 2 * C_β + 23) := by
      have h1 : S_card ^ 2 * K_val ^ 2 ≤ (9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K)) :=
        mul_le_mul hS2 hK2 (by positivity) (by positivity)
      have h2 : S_card ^ 2 * K_val ^ 2 * Y_card ≤ ((9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K))) * (5 * L) :=
        mul_le_mul h1 hY_le hY0 (by positivity)
      have h3 : ((9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K))) * (5 * L) = 180 * L ^ (2 * A + 2 * C_β + 23) := by
        have : L ^ (2 : ℝ) * L ^ (2 * P_K) * L ^ (1 : ℝ) = L ^ (2 * A + 2 * C_β + 23) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; simp only [P_K]; ring
        rw [← this, Real.rpow_one]; ring
      exact h2.trans_eq h3
    have hterm1 : 180 * L ^ (2 * A + 2 * C_β + 23) * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2)) ≤
        Real.sqrt C_Y * (H : ℝ) / L ^ A := by
      have hpow : 180 * L ^ (2 * A + 2 * C_β + 23) / L ^ (A_Q / 2) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos A), one_mul]
        have h1 : 180 * L ^ (2 * A + 2 * C_β + 23) * L ^ A = 180 * L ^ (3 * A + 2 * C_β + 23) := by
          rw [show 180 * L ^ (2 * A + 2 * C_β + 23) * L ^ A =
            180 * (L ^ (2 * A + 2 * C_β + 23) * L ^ A) by ring, ← Real.rpow_add hLpos]
          congr 2; ring
        rw [h1]
        have hsplit : L ^ (A_Q / 2) = L ^ (3 * A + 2 * C_β + 23) * L ^ (2 : ℝ) := by
          rw [← Real.rpow_add hLpos]; congr 1; simp only [A_Q]; ring
        rw [hsplit]
        have hL2 : (180 : ℝ) ≤ L ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          have : (180 : ℝ) ≤ 10000 * 10000 := by norm_num
          have hsq : (10000 : ℝ) * 10000 ≤ L * L := mul_le_mul hL10000 hL10000 (by norm_num) (by linarith)
          rw [sq]; linarith
        have := mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hLpos (3 * A + 2 * C_β + 23)).le
        linarith
      calc
        180 * L ^ (2 * A + 2 * C_β + 23) * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2))
            = (Real.sqrt C_Y * (H : ℝ)) * (180 * L ^ (2 * A + 2 * C_β + 23) / L ^ (A_Q / 2)) := by ring
        _ ≤ (Real.sqrt C_Y * (H : ℝ)) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = Real.sqrt C_Y * (H : ℝ) / L ^ A := by ring
    have hterm2 :
        180 * L ^ (2 * A + 2 * C_β + 23) *
          (6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) ≤
        (H : ℝ) / L ^ A := by
      rw [show 180 * L ^ (2 * A + 2 * C_β + 23) *
          (6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) =
          (1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * (L + 1) ^ 4 * (H : ℝ)) /
            Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) by ring]
      rw [div_le_div_iff₀ hsqrt_pos (Real.rpow_pos_of_pos hLpos A)]
      have hLp1 : (L + 1) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : L + 1 ≤ 2 * L := by linarith
        calc (L + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
          _ = 16 * L ^ 4 := by ring
      have hpoly : 1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * (L + 1) ^ 4 * L ^ A ≤
          L ^ (3 * A + 3 * C_β + 29) := by
        have h1 : 1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * (L + 1) ^ 4 * L ^ A ≤
            17280 * L ^ (3 * A + 3 * C_β + 27) := by
          have hmul : L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * L ^ (4 : ℝ) * L ^ A =
              L ^ (3 * A + 3 * C_β + 27) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          calc
            1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * (L + 1) ^ 4 * L ^ A
                = (1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * L ^ A) * (L + 1) ^ 4 := by ring
            _ ≤ (1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * L ^ A) * (16 * L ^ (4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hLp1 (by positivity)
            _ = 17280 * (L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * L ^ (4 : ℝ) * L ^ A) := by ring
            _ = 17280 * L ^ (3 * A + 3 * C_β + 27) := by rw [hmul]
        have h2 : 17280 * L ^ (3 * A + 3 * C_β + 27) ≤ L ^ (3 * A + 3 * C_β + 29) := by
          have hsplit : L ^ (3 * A + 3 * C_β + 29) = L ^ (3 * A + 3 * C_β + 27) * L ^ (2 : ℝ) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
          rw [hsplit]
          have hL2 : (17280 : ℝ) ≤ L ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            have : (17280 : ℝ) ≤ 10000 * 10000 := by norm_num
            have hsq : (10000 : ℝ) * 10000 ≤ L * L := mul_le_mul hL10000 hL10000 (by norm_num) (by linarith)
            rw [sq]; linarith
          have := mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hLpos (3 * A + 3 * C_β + 27)).le
          linarith
        exact le_trans h1 h2
      calc
        1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * (L + 1) ^ 4 * (H : ℝ) * L ^ A
            = (H : ℝ) * (1080 * L ^ (2 * A + 2 * C_β + 23) * L ^ C_β * (L + 1) ^ 4 * L ^ A) := by ring
        _ ≤ (H : ℝ) * L ^ (3 * A + 3 * C_β + 29) := mul_le_mul_of_nonneg_left hpoly hHpos.le
        _ ≤ (H : ℝ) * Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_ge hHpos.le
    calc
      S_card ^ 2 * (K_val ^ 2 * B_int)
          = (S_card ^ 2 * K_val ^ 2 * Y_card) *
              (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
                6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
            simp only [B_int]; ring
      _ ≤ (180 * L ^ (2 * A + 2 * C_β + 23)) *
            (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
              6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 180 * L ^ (2 * A + 2 * C_β + 23) * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2)) +
            180 * L ^ (2 * A + 2 * C_β + 23) *
              (6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by ring
      _ ≤ Real.sqrt C_Y * (H : ℝ) / L ^ A + (H : ℝ) / L ^ A := add_le_add hterm1 hterm2
      _ = (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A := by ring
  have hdistrib :
      S_card ^ 2 * (K_val ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / K_val) =
      S_card ^ 2 * (K_val ^ 2 * B_int) + S_card ^ 2 * (20 * L ^ C_β * (H : ℝ) / K_val) := by ring
  have hsum_tot : (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A + 180 * (H : ℝ) / L ^ A =
      (Real.sqrt C_Y + 181) * (H : ℝ) / L ^ A := by ring
  linarith [hdistrib, hpart_int, hpart_bnd, hsum_tot]

open Classical in
private lemma typeII_dyadic_combine {H k : ℕ} {ε C_β A C_Y : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k)
    (hCβ : 0 < C_β) (hA : 0 < A) (hCY : 0 ≤ C_Y)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hLz : (Real.log (H : ℝ)) ^ (A + C_β + 3) ≤ Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)))
    (hLe1 : (Real.log (H : ℝ)) ^ (6 * A + 6 * C_β + 60) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hLe2 : (Real.log (H : ℝ)) ^ (A + C_β + 11) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hL100 : (Real.log (H : ℝ)) ^ (A + C_β + 11) ≤ Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2)))
    {η : ℝ → ℝ}
    (hη_supp : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hη_part : ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
      ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1)
    {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard k)
    (hJp_sub_J : Jp ⊆ J)
    {b : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (isLiouville : Bool) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let A_Q := 6 * A + 4 * C_β + 50
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let hit := fun j n : ℕ =>
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
        p ∣ n
    let pat := fun n : ℕ =>
      let S := (Finset.range B).filter (fun j => hit j n)
      S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    (∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
      (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
      M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
      N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
      M₂ * N₂ < H →
      1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
      (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
      (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ (Finset.Icc Y (4 * Y)).filter isActiveProd,
          ∑ m ∈ (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
            ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => H - m * n = a * q),
              ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
        C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) →
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r *
          (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
           else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
      (Real.sqrt C_Y + 200) * (H : ℝ) / L ^ A := by
  intro L B z W A_Q inInt hit pat isActiveProd hSY_all
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let P_K : ℝ := A + C_β + 10
  let K : ℕ := Nat.ceil (L ^ P_K)
  obtain ⟨hW_ge1, hW2_lt_H, hW2_ge, hK1, hK_ge_rpow, hK_le_2rpow, hK_le_H100,
    h16K_le_exp, hexp_ge2, hsqrt_floor_ge, hexp_lt⟩ :=
    typeII_threshold_bounds hH hε0 hε1 hCβ hA hL10000 hLe1 hLe2 hL100
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK1
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_floor_ge
  let g : ℕ → ℝ := fun n =>
    if isLiouville then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ)
  have hg : ∀ u, |g u| ≤ 1 := fun u => by
    simp only [g]; split_ifs
    · exact abs_liouville_real_le_one u
    · exact abs_moebius_real_le_one u
  let noActiveSq : ℕ → Prop := fun u =>
    ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
  have hpat_eq : ∀ n, pat n ↔
      (let S := (Finset.range B).filter (fun j => ∃ p : ℕ, inInt j p ∧ p ∣ n)
       S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J) := by
    intro n
    have hhit_iff : ∀ j, hit j n ↔ ∃ p : ℕ, inInt j p ∧ p ∣ n := fun j => by
      simp only [hit, inInt, and_assoc]
    have hS : (Finset.range B).filter (fun j => hit j n) =
        (Finset.range B).filter (fun j => ∃ p : ℕ, inInt j p ∧ p ∣ n) := by
      ext j; simp only [Finset.mem_filter, hhit_iff]
    simp only [pat, hS]
  let P_m : ℕ → Prop := fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H
  let P_u : ℕ → Prop := fun u => pat u ∧ noActiveSq u
  let S_orig : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)
  let S_cop : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)
  let S_clean : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P_u (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)
  -- Step 1
  have hstep1 : |S_orig - S_cop| ≤ (H : ℝ) / L ^ A := by
    have hdiff_eq : S_orig - S_cop =
        ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r) := by
      have hsplit : S_orig = S_cop +
          ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r) := by
        simp only [S_orig, S_cop, P_m]
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))) (fun m => Nat.Coprime m H)]
        congr 1 <;> refine Finset.sum_congr ?_ fun _ _ => rfl <;> (ext m; simp [and_assoc])
      linarith
    rw [hdiff_eq]
    have htail := coprime_H_rough_strip_tail (U := W ^ 2) hH b hb pat g hg
    have hzpos : 0 < z := Real.exp_pos _
    have hdiv : 2 * (H : ℝ) * L ^ (C_β + 2) / z ≤ (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ hzpos (Real.rpow_pos_of_pos hLpos A)]
      have h1 : 2 * L ^ (C_β + 2) * L ^ A ≤ L ^ (A + C_β + 3) := by
        rw [show 2 * L ^ (C_β + 2) * L ^ A = 2 * (L ^ (C_β + 2) * L ^ A) by ring, ← Real.rpow_add hLpos]
        have hsplit : L ^ (A + C_β + 3) = L ^ (C_β + 2 + A) * L := by
          have hexp : A + C_β + 3 = (C_β + 2 + A) + 1 := by ring
          rw [hexp, Real.rpow_add hLpos, Real.rpow_one]
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ L) (Real.rpow_pos_of_pos hLpos (C_β + 2 + A)).le
        linarith
      calc
        2 * (H : ℝ) * L ^ (C_β + 2) * L ^ A = (H : ℝ) * (2 * L ^ (C_β + 2) * L ^ A) := by ring
        _ ≤ (H : ℝ) * L ^ (A + C_β + 3) := mul_le_mul_of_nonneg_left h1 hHpos.le
        _ ≤ (H : ℝ) * z := mul_le_mul_of_nonneg_left hLz hHpos.le
    exact le_trans htail hdiv
  -- Step 2
  have hstep2 : |S_cop - S_clean| ≤ (H : ℝ) / L ^ A := by
    have hcomb := typeII_step2_active_sq_err (W := W) hH hexp_ge2 (P_m := P_m) (P_pat := pat) hb hg
    have hkill : 6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) ≤
        (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ hsqrt_pos (Real.rpow_pos_of_pos hLpos A)]
      have hLp1 : (L + 1) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : L + 1 ≤ 2 * L := by linarith
        calc (L + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
          _ = 16 * L ^ 4 := by ring
      have hpoly : 6 * L ^ C_β * (L + 1) ^ 4 * L ^ A ≤ L ^ (3 * A + 3 * C_β + 29) := by
        have h1 : 6 * L ^ C_β * (L + 1) ^ 4 * L ^ A ≤ 96 * L ^ (A + C_β + 4) := by
          have hmul : L ^ C_β * L ^ (4 : ℝ) * L ^ A = L ^ (A + C_β + 4) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          calc
            6 * L ^ C_β * (L + 1) ^ 4 * L ^ A
                = (6 * L ^ C_β * L ^ A) * (L + 1) ^ 4 := by ring
            _ ≤ (6 * L ^ C_β * L ^ A) * (16 * L ^ (4 : ℝ)) := mul_le_mul_of_nonneg_left hLp1 (by positivity)
            _ = 96 * (L ^ C_β * L ^ (4 : ℝ) * L ^ A) := by ring
            _ = 96 * L ^ (A + C_β + 4) := by rw [hmul]
        have h2 : 96 * L ^ (A + C_β + 4) ≤ L ^ (3 * A + 3 * C_β + 29) := by
          have hpow : L ^ (A + C_β + 4) * L ≤ L ^ (3 * A + 3 * C_β + 29) := by
            have hmul : L ^ (A + C_β + 4) * L = L ^ (A + C_β + 5) := by
              have hexp : A + C_β + 5 = (A + C_β + 4) + 1 := by ring
              conv_rhs => rw [hexp, Real.rpow_add hLpos, Real.rpow_one]
            rw [hmul]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have h96 : 96 * L ^ (A + C_β + 4) ≤ L * L ^ (A + C_β + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos _).le
          linarith
        exact le_trans h1 h2
      calc
        6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 * L ^ A
            = (H : ℝ) * (6 * L ^ C_β * (L + 1) ^ 4 * L ^ A) := by ring
        _ ≤ (H : ℝ) * L ^ (3 * A + 3 * C_β + 29) := mul_le_mul_of_nonneg_left hpoly hHpos.le
        _ ≤ (H : ℝ) * Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_floor_ge hHpos.le
    have hcomb' : |S_cop - S_clean| ≤
        6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      refine le_trans (le_of_eq ?_) hcomb
      congr 1
      dsimp only [S_cop, S_clean, P_u, noActiveSq]
      congr 1
      · refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
        · ext m; simp only [Finset.mem_filter]
        · ext r; simp only [Finset.mem_filter]
      · refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
        · ext m; simp only [Finset.mem_filter]
        · ext r; simp only [Finset.mem_filter]; exact Iff.rfl
    exact le_trans hcomb' hkill
  -- Step 3: Dyadic partition + K-subbox decomposition
  let S_dyad := Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)
  have hSdyad_card : (S_dyad.card : ℝ) ≤ 3 * L := by
    have h1 : S_dyad.card ≤ Nat.log 2 H + 1 := by rw [Nat.card_Icc]; omega
    have h2 : (Nat.log 2 H : ℝ) * Real.log 2 ≤ L := by
      have hp : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      exact hlog
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : (Nat.log 2 H : ℝ) ≤ 2 * L := by
      have hmul : (Nat.log 2 H : ℝ) * (0.69 : ℝ) ≤ (Nat.log 2 H : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      linarith
    have h1R : (S_dyad.card : ℝ) ≤ (Nat.log 2 H : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hSclean_dyad :
      S_clean = ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun r => m * r < H ∧ P_u (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r) := by
    let F := fun m r : ℕ =>
      if P_m m ∧ m * r < H ∧ P_u (H - m * r) then
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)
      else 0
    have hL_eq : S_clean = ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ r ∈ Finset.Ioo (W ^ 2) H, F m r := by
      simp only [S_clean]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hPm
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hPm' : P_m m := hPm
        simp only [F, hPm', true_and]
      · symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have hPm' : ¬ P_m m := hPm
        simp only [F, hPm', false_and, ↓reduceIte]
    rw [hL_eq, dyadic_partition_Ioo hW_ge1 hW2_lt_H]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : ∀ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
        ∑ r ∈ Finset.Ioo (W ^ 2) H, F m r =
        ∑ t ∈ S_dyad, ∑ r ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)), F m r :=
      fun m _ => dyadic_partition_Ioo hW_ge1 hW2_lt_H (F m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hPm
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hPm' : P_m m := hPm
      simp only [F, hPm', true_and]
    · refine Finset.sum_eq_zero fun r _ => ?_
      have hPm' : ¬ P_m m := hPm
      simp only [F, hPm', false_and, ↓reduceIte]
  let Y_set := (Finset.range (Nat.ceil (4 * L) + 1)).filter (fun t =>
    Real.exp (L ^ (ε / 8)) / 4 ≤ ((2 ^ t : ℕ) : ℝ) ∧
      ((2 ^ t : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)))
  have hYset_card : (Y_set.card : ℝ) ≤ 5 * L := by
    have h1 : Y_set.card ≤ Nat.ceil (4 * L) + 1 :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    have h2 : (Y_set.card : ℝ) ≤ (Nat.ceil (4 * L) : ℝ) + 1 := by exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * L)
    linarith
  let B_int : ℝ :=
    (Y_set.card : ℝ) * (Real.sqrt C_Y * (H : ℝ) / L ^ (A_Q / 2) +
      6 * L ^ C_β * (H : ℝ) * (L + 1) ^ 4 / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
  have hBint_nonneg : 0 ≤ B_int := by
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)
    · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hHpos.le) (Real.rpow_pos_of_pos hLpos _).le
    · exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hLpos _).le) hHpos.le)
          (pow_nonneg (by linarith) 4))
        hsqrt_pos.le
  have hSclean_split :
      |S_clean| ≤
        (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          if 4 * 2 ^ s * 2 ^ t * K ≤ H then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < H ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)|
          else 0) +
        (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          if H < 4 * 2 ^ s * 2 ^ t * K then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < H ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)|
          else 0) := by
    rw [hSclean_dyad]
    calc
      |∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _|
          ≤ ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
              |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
                ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                    (fun r => m * r < H ∧ P_u (H - m * r)),
                  (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hle : 4 * 2 ^ s * 2 ^ t * K ≤ H
        · have hnot : ¬ H < 4 * 2 ^ s * 2 ^ t * K := by omega
          simp only [hle, hnot, ↓reduceIte, add_zero]
        · have hgt : H < 4 * 2 ^ s * 2 ^ t * K := by omega
          simp only [hle, hgt, ↓reduceIte, zero_add]
  have hsmall_bound :
      (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        if 4 * 2 ^ s * 2 ^ t * K ≤ H then
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun r => m * r < H ∧ P_u (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)|
        else 0) ≤ 2 * (H : ℝ) / L ^ A := by
    have hsb := small_dyadic_boxes_bound (W := W) (K := K) hH hW_ge1 hW2_lt_H hK1
      (P_m := P_m) (P_mn := fun m r => m * r < H ∧ P_u (H - m * r)) hb hg
    refine le_trans (le_of_eq ?_) (le_trans hsb ?_)
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 4 * 2 ^ s * 2 ^ t * K ≤ H
      · simp only [h, ↓reduceIte]
        congr 1
        refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
      · simp only [h, ↓reduceIte]
    rw [div_le_div_iff₀ hKpos (Real.rpow_pos_of_pos hLpos A)]
    have h1 : L ^ C_β * (L + 1) ^ 4 * L ^ A ≤ 2 * L ^ P_K := by
      have hLp : (L + 1) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : L + 1 ≤ 2 * L := by linarith
        calc (L + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
          _ = 16 * L ^ 4 := by ring
      have hmul : L ^ C_β * (16 * L ^ (4 : ℝ)) * L ^ A = 16 * L ^ (A + C_β + 4) := by
        rw [show L ^ C_β * (16 * L ^ (4 : ℝ)) * L ^ A = 16 * (L ^ A * L ^ C_β * L ^ (4 : ℝ)) by ring]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      have hle : 16 * L ^ (A + C_β + 4) ≤ 2 * L ^ P_K := by
        have hsplit : L ^ P_K = L ^ (A + C_β + 4) * L ^ (6 : ℝ) := by
          rw [← Real.rpow_add hLpos]; congr 1; simp only [P_K]; ring
        rw [hsplit]
        have hL6 : (8 : ℝ) ≤ L ^ (6 : ℝ) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have : (2 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
          norm_num at this; linarith
        have := mul_le_mul_of_nonneg_left hL6 (Real.rpow_pos_of_pos hLpos (A + C_β + 4)).le
        linarith
      calc
        L ^ C_β * (L + 1) ^ 4 * L ^ A
            = (L ^ C_β * L ^ A) * (L + 1) ^ 4 := by ring
        _ ≤ (L ^ C_β * L ^ A) * (16 * L ^ (4 : ℝ)) := mul_le_mul_of_nonneg_left hLp (by positivity)
        _ = 16 * L ^ (A + C_β + 4) := by rw [← hmul]; ring
        _ ≤ 2 * L ^ P_K := hle
    calc
      L ^ C_β * (H : ℝ) * (L + 1) ^ 4 * L ^ A = (H : ℝ) * (L ^ C_β * (L + 1) ^ 4 * L ^ A) := by ring
      _ ≤ (H : ℝ) * (2 * L ^ P_K) := mul_le_mul_of_nonneg_left h1 hHpos.le
      _ ≤ (H : ℝ) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hHpos.le
      _ = 2 * (H : ℝ) * (K : ℝ) := by ring
  have hpow_ge_H100 : ∀ s ∈ S_dyad, (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ s : ℕ) : ℝ) := by
    intro s hs
    have hs_ge : Nat.log 2 (W ^ 2) ≤ s := (Finset.mem_Icc.mp hs).1
    have hlt : W ^ 2 < 2 ^ (s + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W ^ 2)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hs_ge))
    have h2 : ((W ^ 2 : ℕ) : ℝ) ≤ ((2 * 2 ^ s : ℕ) : ℝ) := by
      rw [← pow_succ']; exact_mod_cast hlt.le
    push_cast at h2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith [hW2_ge]
  have hlarge_per : ∀ s ∈ S_dyad, ∀ t ∈ S_dyad,
      (if H < 4 * 2 ^ s * 2 ^ t * K then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun r => m * r < H ∧ P_u (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)|
      else 0) ≤ (K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) := by
    intro s hs t ht
    split_ifs with hlarge
    · have hM_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ s : ℕ) : ℝ) := hpow_ge_H100 s hs
      have hN_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ t : ℕ) : ℝ) := hpow_ge_H100 t ht
      have hKM : K ≤ 2 ^ s := by exact_mod_cast le_trans hK_le_H100 hM_H100
      have hKN : K ≤ 2 ^ t := by exact_mod_cast le_trans hK_le_H100 hN_H100
      have hbox :
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun n => m * n < H ∧ P_u (H - m * n)),
              (ArithmeticFunction.moebius m : ℝ) * b n * g (H - m * n)| ≤
          (K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ) := by
        have hinner_box := large_dyadic_box_bound (H := H) (M := 2 ^ s) (N₀ := 2 ^ t)
          (lo_M := max (2 ^ s) (W ^ 2)) (hi_M := min (2 * 2 ^ s) (H - 1))
          (lo_N := max (2 ^ t) (W ^ 2)) (hi_N := min (2 * 2 ^ t) (H - 1))
          (K := K) (C_β := C_β) (B_int := B_int) (P_m := P_m) (P_u := P_u)
          hH hK1 hKM hKN (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _)
          hBint_nonneg hb hg (fun M₁ M₂ N₁ N₂ hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 => by
            have hMN_le : 2 ^ s * 2 ^ t ≤ M₂ * N₂ :=
              Nat.mul_le_mul (le_trans hMM1 hM12.le) (le_trans hNN1 hN12.le)
            have hSY_box : ∀ tY ∈ Y_set,
                let Y := 2 ^ tY
                let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
                ∑ q ∈ Finset.Icc 1 H,
                  ‖∑ a ∈ A_Y,
                    ∑ m ∈ (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
                      ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => H - m * n = a * q),
                        ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
                  C_Y * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) * (Y : ℝ) / L ^ A_Q := by
              intro tY htY
              rcases (Finset.mem_filter.mp htY).2 with ⟨hY_lo, hY_hi⟩
              have hY1 : 1 ≤ 2 ^ tY := Nat.one_le_pow tY 2 (by decide)
              have hH_le_YMN : (H : ℝ) ≤ ((2 ^ tY : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by
                have h4K : 4 * (K : ℝ) ≤ ((2 ^ tY : ℕ) : ℝ) := by linarith [h16K_le_exp, hY_lo]
                have hhl : (H : ℝ) ≤ 4 * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) * (K : ℝ) := by
                  exact_mod_cast hlarge.le
                calc
                  (H : ℝ) ≤ 4 * (K : ℝ) * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) := by linarith
                  _ ≤ ((2 ^ tY : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) :=
                      mul_le_mul_of_nonneg_right h4K (by positivity)
                  _ = ((2 ^ tY : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by ring
              exact hSY_all (2 ^ s) (2 ^ t) M₁ M₂ N₁ N₂ (2 ^ tY)
                hM_H100 hN_H100 hMM1 hM12.le hM2 hNN1 hN12.le hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN
            have hram := ramare_box_bound (M := 2 ^ s) (N₀ := 2 ^ t) (M₁ := M₁) (M₂ := M₂)
              (N₁ := N₁) (N₂ := N₂) (A_Q := A_Q) (C_Y := C_Y)
              hH hε0 hε1 hk hCY hMN_le hM2N2 hJp hJp_sub_J
              hη_supp hη_range hη_part hb isLiouville hexp_ge2 hexp_lt hSY_box
            refine le_trans (le_of_eq ?_) hram
            congr 1
            refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter, P_m]; exact Iff.rfl) fun m _ =>
              Finset.sum_congr rfl fun n _ => ?_
            refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
            exact propext ⟨fun h => ⟨(hpat_eq (H - m * n)).mp h.1, h.2⟩,
              fun h => ⟨(hpat_eq (H - m * n)).mpr h.1, h.2⟩⟩)
        refine le_trans (le_of_eq ?_) hinner_box
        congr 1
        refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
      exact hbox
    · exact add_nonneg (mul_nonneg (sq_nonneg _) hBint_nonneg) (by positivity)
  have hlarge_bound :
      (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        if H < 4 * 2 ^ s * 2 ^ t * K then
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun r => m * r < H ∧ P_u (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)|
        else 0) ≤ (Real.sqrt C_Y + 181) * (H : ℝ) / L ^ A := by
    have hsum1 :
        ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          (if H < 4 * 2 ^ s * 2 ^ t * K then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < H ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)|
          else 0) ≤
        (S_dyad.card : ℝ) ^ 2 * ((K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ)) := by
      calc
        ∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _
            ≤ ∑ _s ∈ S_dyad, ∑ _t ∈ S_dyad, ((K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ)) :=
              Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hlarge_per s hs t ht
        _ = (S_dyad.card : ℝ) ^ 2 * ((K : ℝ) ^ 2 * B_int + 20 * L ^ C_β * (H : ℝ) / (K : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
    have halg := typeII_large_algebra (ε := ε) (C_β := C_β) (A := A) (C_Y := C_Y) hH
      (Nat.cast_nonneg S_dyad.card) hKpos (Nat.cast_nonneg Y_set.card)
      hL10000 hSdyad_card hK_ge_rpow hK_le_2rpow hYset_card hsqrt_floor_ge
    exact le_trans hsum1 halg
  have hSorig_le : |S_orig| ≤ |S_orig - S_cop| + |S_cop - S_clean| + |S_clean| := by
    have h1 := abs_add_le (S_orig - S_cop) S_cop
    rw [sub_add_cancel] at h1
    have h2 := abs_add_le (S_cop - S_clean) S_clean
    rw [sub_add_cancel] at h2
    linarith
  have htot :
      (H : ℝ) / L ^ A + (H : ℝ) / L ^ A + (2 * (H : ℝ) / L ^ A + (Real.sqrt C_Y + 181) * (H : ℝ) / L ^ A) ≤
      (Real.sqrt C_Y + 200) * (H : ℝ) / L ^ A := by
    have hHL : 0 ≤ (H : ℝ) / L ^ A := by positivity
    have h1 : (H : ℝ) / L ^ A + (H : ℝ) / L ^ A +
        (2 * (H : ℝ) / L ^ A + (Real.sqrt C_Y + 181) * (H : ℝ) / L ^ A) =
        (Real.sqrt C_Y + 185) * ((H : ℝ) / L ^ A) := by ring
    have h2 : (Real.sqrt C_Y + 200) * (H : ℝ) / L ^ A = (Real.sqrt C_Y + 200) * ((H : ℝ) / L ^ A) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hHL
  exact le_trans hSorig_le (le_trans (by linarith [hstep1, hstep2, hSclean_split, hsmall_bound, hlarge_bound]) htot)

open Classical in
theorem typeII_bilinear_of_major_minor
    (hmaj : MajorArcBilinear) (hmin : MinorArcDeterminant) :
    ReflectedTypeIIBilinear := by
  intro ε hε0 hε1 C_β A hCβ hA
  obtain ⟨η, hη_smooth, hη_supp, hη_range, hη_part⟩ := exists_smooth_eta
  obtain ⟨ψ, hψ_smooth, hψ_one, hψ_zero, hψ_even, hψ_range⟩ := exists_smooth_psi
  let A_Q : ℝ := 6 * A + 4 * C_β + 50
  have hAQ : 0 < A_Q := by simp only [A_Q]; linarith
  obtain ⟨A₀, hA0, k, hk, C_min, hCmin, H_min, _, hmin_prop⟩ :=
    hmin ε hε0 hε1 C_β A_Q hCβ hAQ η hη_smooth hη_supp hη_range
      ψ hψ_smooth hψ_one hψ_zero hψ_even hψ_range
  obtain ⟨C_maj, hCmaj, H_maj, _, hmaj_prop⟩ :=
    hmaj ε hε0 hε1 A₀ hA0 k hk C_β A_Q hCβ hAQ η hη_smooth hη_supp hη_range
      ψ hψ_smooth hψ_one hψ_zero hψ_even hψ_range
  let C_Y : ℝ := C_maj + C_min
  have hCY : 0 < C_Y := by simp only [C_Y]; linarith
  let C_out : ℝ := Real.sqrt C_Y + 200
  have hCout : 0 < C_out := by simp only [C_out]; positivity
  obtain ⟨L_z, _, hLz⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (3 : ℝ) / 4) (by linarith : (0 : ℝ) ≤ A + C_β + 3)
  obtain ⟨L_e1, _, hLe1⟩ := exists_rpow_le_exp_rpow (by positivity : (0 : ℝ) < ε / 8) (by linarith : (0 : ℝ) ≤ 6 * A + 6 * C_β + 60)
  obtain ⟨L_e2, _, hLe2⟩ := exists_rpow_le_exp_rpow (by positivity : (0 : ℝ) < ε / 8) (by linarith : (0 : ℝ) ≤ A + C_β + 11)
  obtain ⟨L_100, _, hL100⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) (by linarith : (0 : ℝ) ≤ A + C_β + 11)
  let L_thr : ℝ := max (max (max 10000 L_z) (max L_e1 L_e2)) L_100
  let H₀ : ℕ := max (max H_min H_maj) (max 4 (Nat.ceil (Real.exp L_thr)))
  refine ⟨k, hk, C_out, hCout, H₀, le_trans (le_max_left 4 _) (le_max_right _ _), ?_⟩
  intro H hH_ge hHeven L B z W hit pat J hJ b hb isLiouville
  have hH : 4 ≤ H := le_trans (le_trans (le_max_left 4 _) (le_max_right _ _)) hH_ge
  have hH_min : H_min ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge
  have hH_maj : H_maj ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (H : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH_ge)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL10000 : (10000 : ℝ) ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge
  have hLz_H := hLz L (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge)
  have hLe1_H := hLe1 L (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge)
  have hLe2_H := hLe2 L (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge)
  have hL100_H := hL100 L (le_trans (le_max_right _ _) hL_ge)
  obtain ⟨Jp, hJp, hJp_sub_J, hJp_spaced⟩ := extract_3spaced_subset hJ
  refine typeII_dyadic_combine hH hε0 hε1 hk hCβ hA hCY.le hL10000 hLz_H hLe1_H hLe2_H hL100_H
    hη_supp hη_range hη_part hJp hJp_sub_J hb isLiouville ?_
  intro M N₀ M₁ M₂ N₁ N₂ Y hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2
    hY1 hY_lo hY_hi hH_le_YMN
  have hβ_norm : ∀ n, ‖(b n : ℂ)‖ ≤ L ^ C_β := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb n
  have hmin_b := hmin_prop H hH_min hHeven Jp hJp hJp_spaced
    M N₀ M₁ M₂ N₁ N₂ Y hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2
    hY1 hY_lo hY_hi hH_le_YMN (fun n => (b n : ℂ)) hβ_norm
  have hmaj_b := hmaj_prop H hH_maj hHeven Jp hJp hJp_spaced
    M N₀ M₁ M₂ N₁ N₂ Y hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2
    hY1 hY_lo hY_hi hH_le_YMN (fun n => (b n : ℂ)) hβ_norm
  dsimp only at hmin_b hmaj_b ⊢
  set inInt := fun j p : ℕ =>
    p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
  set A_Y := (Finset.Icc Y (4 * Y)).filter
    (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j)
  set I_M := (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
  set I_N := Finset.Ioc N₁ N₂
  set S_Y_val : ℝ :=
    ∑ q ∈ Finset.Icc 1 H,
      ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
        ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2
  set M_val : ℂ :=
    ∑ a ∈ A_Y, ∑ b_a ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s_n ∈ I_N,
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b_a : ℝ) / (Y : ℝ)) *
        (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
        (b n : ℂ) * star (b s_n : ℂ) *
        (if (H : ℤ) ∣ ((b_a : ℤ) * m * n - (a : ℤ) * r * s_n) then
          ((ψ ((((b_a : ℤ) * m * n - (a : ℤ) * r * s_n : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
            MeasureTheory.integral (MeasureTheory.volume.restrict
              {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
                ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                  Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)})
              (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                (((((b_a : ℤ) * m * n - (a : ℤ) * r * s_n) / (H : ℤ) - (b_a : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
        else 0)
  have hSY_nn : 0 ≤ S_Y_val := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htri : S_Y_val ≤ ‖(S_Y_val : ℂ) - M_val‖ + ‖M_val‖ := by
    have h1 := norm_add_le ((S_Y_val : ℂ) - M_val) M_val
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSY_nn] at h1
    exact h1
  have hadd :
      C_min * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q +
      C_maj * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q =
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    simp only [C_Y]; ring
  exact le_trans htri (le_trans (add_le_add hmin_b hmaj_b) hadd.le)

end GoldbachChowlaTypicalSplit
