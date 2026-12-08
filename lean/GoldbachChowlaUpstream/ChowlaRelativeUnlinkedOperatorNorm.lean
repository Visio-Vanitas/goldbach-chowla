import Mathlib

/-!
# Relative unlinked operator norm (skeleton)

Route: LWW arXiv:2610.20242v2 (4.126)-(4.130), Lichtman arXiv:2611.28392v1 (11.9)-(11.11).

Chain of reductions:
* `coprime_filter_bound` removes the gcd filter with Moebius (cost `2 ^ k`);
* `theta_parseval_bound` pulls the minor-arc integral out (Parseval in `θ`);
* `PsiFourierProp` (from `psi_fourier_exists`) expands `ψ` by Fourier inversion;
* `Wgood_coords` + `lattice_operator` put `W_good` into a reduced lattice box;
* `tensor_box_bound` + `Gbound_minor` (Vinogradov) bound the determinant kernel;
* `minor_arc_dirichlet` supplies the rational approximation on minor arcs.
-/

namespace ChowlaRUON

noncomputable section

/-! ## 0. Definitions mirroring the frozen statement -/

/-- Additive character with integer frequency, in the exact shape used by the statement. -/
def eZ (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))

def LL (H : ℕ) : ℝ := Real.log (H : ℝ)

def BB (ε : ℝ) (H : ℕ) : ℕ := ⌊(1 / 2 - ε / 4) * Real.log (LL H) / Real.log 2⌋₊

def JJ (ε : ℝ) (H : ℕ) : ℕ := ⌊LL H ^ (ε / 16)⌋₊

abbrev inIntP (ε : ℝ) (H : ℕ) (j p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ H ∧
    Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * LL H ^ (ε / 8)))

def Pj (ε : ℝ) (H j : ℕ) : Finset ℕ := (Finset.Icc 1 H).filter (inIntP ε H j)

def Vj (ε : ℝ) (H j : ℕ) : ℝ := ∑ p ∈ Pj ε H j, (1 : ℝ) / (p : ℝ)

def VV (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) : ℝ := ∏ j ∈ Jp, Vj ε H j

def IsActiveProd (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inIntP ε H j (f j)) ∧ a = ∏ j ∈ Jp, f j

def IsProdCard (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (m c : ℕ) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (Pj ε H j).powersetCard m) ∧
    c = ∏ j ∈ Jp, ∏ p ∈ S j, p

open Classical in
def AY (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (IsActiveProd ε H Jp)

def Ad (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) : Finset ℕ :=
  (AY ε H Jp Y).filter (fun a => Nat.Coprime a d)

/-- Major arcs with level `P` (= `L ^ A₀`) and scale `Yr` (= `Y`). -/
def Marc (P Yr : ℝ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊P⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * P / Yr}

def marc (P Yr : ℝ) : Set ℝ := Set.Icc (0 : ℝ) 1 \ Marc P Yr

def Hrel (ψ : ℝ → ℝ) (P : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (marc P (Y : ℝ)))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))

def Wbd (D Y : ℕ) : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20

def distInt (u : ℝ) : ℝ := |u - (round u : ℝ)|

def rrel (r : ℝ) (w : ℤ × ℤ) : ℝ :=
  ((-(Int.gcdB w.1 w.2 : ℝ) + r * (Int.gcdA w.1 w.2 : ℝ)) /
    ((w.1 : ℝ) + r * (w.2 : ℝ)))

def Wgood (H M N₀ Y D d : ℕ) (s t₀ r : ℝ) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-Wbd D Y) (Wbd D Y)) ×ˢ (Finset.Icc (-Wbd D Y) (Wbd D Y))).filter
    (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧
      s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2 ∧
      (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
      (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w)))

def mwt (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) : ℝ :=
  (1 : ℝ) / (VV ε H Jp * ∏ p ∈ a.primeFactors, ((p : ℝ) + 1))

/-- The def-based form of the frozen statement. -/
def MainProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ Jp ∈ (Finset.range (BB ε H)).powersetCard k,
        (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
      ∀ M N₀ Y D : ℕ,
        (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
        M * N₀ < H →
        1 ≤ Y → Real.exp (LL H ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
        (Y : ℝ) ≤ Real.exp (2 * LL H ^ (1 / 2 - ε / 8)) →
        (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        (AY ε H Jp Y).Nonempty →
        1 ≤ D → Real.exp ((JJ ε H : ℝ) * LL H ^ (ε / 8)) / 2 ≤ (D : ℝ) →
        D ≤ (4 * Y) ^ (2 * JJ ε H) →
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
      ∀ d : ℕ, IsProdCard ε H Jp (JJ ε H) d → D ≤ d → d < 2 * D →
      ∀ v_d : ℤ × ℤ, Int.gcd v_d.1 v_d.2 = 1 →
        ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
          ‖∑ u ∈ Wgood H M N₀ Y D d s t₀ r_tilde v_d ×ˢ Ad ε H Jp Y d,
              ∑ u' ∈ (Wgood H M N₀ Y D d s t₀ r_tilde v_d ×ˢ Ad ε H Jp Y d).filter
                (fun u' => Nat.Coprime u.2 u'.2),
              star (g₁ u) * g₂ u' *
                ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
                  Real.sqrt (mwt ε H Jp u'.2 * mwt ε H Jp u.2)) : ℂ) *
                Hrel ψ (LL H ^ A₀) Y ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ)) u'.2 u.2‖ ≤
            C * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) *
              Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r_tilde v_d ×ˢ Ad ε H Jp Y d, ‖g₁ u‖ ^ 2) *
              Real.sqrt (∑ u' ∈ Wgood H M N₀ Y D d s t₀ r_tilde v_d ×ˢ Ad ε H Jp Y d,
                ‖g₂ u'‖ ^ 2)

/-! ## Copied verbatim from the lixiang90 AnalyticNumberTheory library (Apache-2.0),
file ExponentialSums/LinearAndWeyl, lines 38-966 (same Mathlib pin). -/

namespace LW

open Complex Finset Polynomial

section AdditiveCharacterAndDistance

/-- The standard additive character `e(α) = exp(2πi α)` on `ℝ`. -/
def e (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (α : ℂ) * Complex.I)

/-- `e 0 = 1`. -/
@[simp]
theorem e_zero : e 0 = 1 := by
  simp [e]

/-- Multiplicativity of the additive character: `e (α + β) = e α * e β`. -/
theorem e_add (α β : ℝ) : e (α + β) = e α * e β := by
  simp only [e, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Negation of the additive character: `e (-α) = (e α)⁻¹`. -/
theorem e_neg (α : ℝ) : e (-α) = (e α)⁻¹ := by
  simp only [e, Complex.ofReal_neg]
  rw [← Complex.exp_neg]
  congr 1
  ring

/-- Subtraction law for the additive character: `e (α - β) = e α * (e β)⁻¹`. -/
theorem e_sub (α β : ℝ) : e (α - β) = e α * (e β)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

/-- Conjugation / star law for the additive character: `star (e α) = e (-α)`. -/
theorem star_e (α : ℝ) : star (e α) = e (-α) := by
  simp only [e, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- `e` evaluates to `1` at every integer. -/
@[simp]
theorem e_intCast (n : ℤ) : e (n : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have h : 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- `e` evaluates to `1` at every natural number. -/
@[simp]
theorem e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  simpa only [Int.cast_natCast] using e_intCast (n : ℤ)

/-- `1`-periodicity of `e`: `e (α + 1) = e α`. -/
@[simp]
theorem e_add_one (α : ℝ) : e (α + 1) = e α := by
  rw [e_add, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, e_intCast, mul_one]

/-- Integer shift invariance of `e`: `e (α + n) = e α`. -/
@[simp]
theorem e_add_int (α : ℝ) (n : ℤ) : e (α + n) = e α := by
  rw [e_add, e_intCast, mul_one]

/-- `e` is `1`-periodic. -/
theorem e_periodic : Function.Periodic e 1 :=
  e_add_one

/-- `e α` always lies on the unit circle: `‖e α‖ = 1`. -/
@[simp]
theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

/-- Natural-number power identity `e (n * α) = e α ^ n`. -/
theorem e_nsmul (n : ℕ) (α : ℝ) : e ((n : ℝ) * α) = e α ^ n := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Integer power identity `e (n * α) = e α ^ n`. -/
theorem e_zsmul (n : ℤ) (α : ℝ) : e ((n : ℝ) * α) = e α ^ n := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Distance from `α : ℝ` to the nearest integer: `‖α‖ = |α - round α|`. -/
def distToInt (α : ℝ) : ℝ :=
  |α - round α|

/-- `distToInt α` is nonnegative. -/
theorem distToInt_nonneg (α : ℝ) : 0 ≤ distToInt α :=
  abs_nonneg _

/-- `distToInt α` is at most `1 / 2`. -/
theorem distToInt_le_half (α : ℝ) : distToInt α ≤ 1 / 2 :=
  abs_sub_round α

/-- Formula `distToInt α = min (Int.fract α) (1 - Int.fract α)`. -/
theorem distToInt_eq_min (α : ℝ) : distToInt α = min (Int.fract α) (1 - Int.fract α) :=
  abs_sub_round_eq_min α

/-- `distToInt α ≤ |α - n|` for every integer `n`. -/
theorem distToInt_le_abs_sub_int (α : ℝ) (n : ℤ) : distToInt α ≤ |α - n| :=
  round_le α n

/-- Integer shift invariance of `distToInt`. -/
@[simp]
theorem distToInt_add_int (α : ℝ) (n : ℤ) : distToInt (α + n) = distToInt α := by
  simp only [distToInt, round_add_intCast, Int.cast_add]
  ring_nf

/-- Unit shift invariance of `distToInt`. -/
@[simp]
theorem distToInt_add_one (α : ℝ) : distToInt (α + 1) = distToInt α := by
  simpa only [Int.cast_one] using distToInt_add_int α 1

/-- `distToInt` is `1`-periodic. -/
theorem distToInt_periodic : Function.Periodic distToInt 1 :=
  distToInt_add_one

/-- `distToInt` is even: `distToInt (-α) = distToInt α`. -/
@[simp]
theorem distToInt_neg (α : ℝ) : distToInt (-α) = distToInt α := by
  apply le_antisymm
  · calc distToInt (-α) ≤ |-α - (-round α : ℤ)| := distToInt_le_abs_sub_int (-α) (-round α)
      _ = |-(α - round α)| := by push_cast; ring_nf
      _ = distToInt α := abs_neg _
  · calc distToInt α ≤ |α - (-round (-α) : ℤ)| := distToInt_le_abs_sub_int α (-round (-α))
      _ = |-(-α - round (-α))| := by push_cast; ring_nf
      _ = distToInt (-α) := abs_neg _

/-- Triangle inequality for `distToInt`: `distToInt (α + β) ≤ distToInt α + distToInt β`. -/
theorem distToInt_add_le (α β : ℝ) : distToInt (α + β) ≤ distToInt α + distToInt β := by
  calc distToInt (α + β) ≤ |(α + β) - ((round α + round β : ℤ) : ℝ)| :=
        distToInt_le_abs_sub_int (α + β) (round α + round β)
    _ = |(α - round α) + (β - round β)| := by push_cast; ring_nf
    _ ≤ |α - round α| + |β - round β| := abs_add_le _ _

/-- Reverse triangle inequality for `distToInt`: `distToInt α - |β| ≤ distToInt (α + β)`. -/
theorem distToInt_sub_abs_le_add (α β : ℝ) : distToInt α - |β| ≤ distToInt (α + β) := by
  have h1 := distToInt_add_le (α + β) (-β)
  rw [show α + β + -β = α by ring] at h1
  have h2 : distToInt (-β) ≤ |β| := by
    rw [distToInt_neg]
    exact (distToInt_le_abs_sub_int β 0).trans_eq (by simp)
  linarith

/-- `distToInt α = 0` if and only if `α` is an integer. -/
theorem distToInt_eq_zero_iff (α : ℝ) : distToInt α = 0 ↔ ∃ n : ℤ, α = n := by
  constructor
  · intro h
    refine ⟨round α, ?_⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨n, rfl⟩
    simp [distToInt]

/-- `0 < distToInt α` if and only if `α` is not an integer. -/
theorem distToInt_pos_iff (α : ℝ) : 0 < distToInt α ↔ ∀ n : ℤ, α ≠ n := by
  rw [lt_iff_le_and_ne, and_iff_right (distToInt_nonneg α), ne_comm, ne_eq, distToInt_eq_zero_iff]
  push Not
  rfl

/-- Exact formula for `distToInt (m / q)` for `m, q : ℕ`. -/
theorem distToInt_div_natCast (m q : ℕ) :
    distToInt ((m : ℝ) / q) = ((min (m % q) (q - m % q) : ℕ) : ℝ) / q := by
  unfold distToInt
  exact abs_sub_round_div_natCast_eq (α := ℝ) (m := m) (n := q)

/-- Relation between `|sin(π α)|` and `sin(π distToInt α)`. -/
theorem abs_sin_pi_mul_eq_sin_pi_distToInt (α : ℝ) :
    |Real.sin (Real.pi * α)| = Real.sin (Real.pi * distToInt α) := by
  have hsplit : Real.pi * α = Real.pi * (α - round α) + (round α : ℤ) * Real.pi := by ring
  rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hbd : |Real.pi * (α - round α)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |α - round α| ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left (distToInt_le_half α) Real.pi_pos.le
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hbd, abs_mul, abs_of_pos Real.pi_pos]
  rfl

/-- Exact norm of `1 - e α`: equals `2 * sin (π * distToInt α)`. -/
theorem norm_one_sub_e (α : ℝ) : ‖1 - e α‖ = 2 * Real.sin (Real.pi * distToInt α) := by
  have hsq : ‖1 - e α‖ ^ 2 = (2 * |Real.sin (Real.pi * α)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : e α = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      simp only [e]; congr 1; push_cast; ring
    rw [hexp]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos (2 * Real.pi * α) = 1 - 2 * Real.sin (Real.pi * α) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * α)
      rw [show 2 * (Real.pi * α) = 2 * Real.pi * α by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
      linarith
    have hsc0 := Real.sin_sq_add_cos_sq (2 * Real.pi * α)
    calc (1 - Real.cos (2 * Real.pi * α)) * (1 - Real.cos (2 * Real.pi * α)) +
          -Real.sin (2 * Real.pi * α) * -Real.sin (2 * Real.pi * α)
        = 2 - 2 * Real.cos (2 * Real.pi * α) := by linarith [hsc0]
      _ = 4 * Real.sin (Real.pi * α) ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (Real.pi * α)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have h1 : 0 ≤ ‖1 - e α‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * α)| := by positivity
  have hnorm : ‖1 - e α‖ = 2 * |Real.sin (Real.pi * α)| := by nlinarith
  rw [hnorm, abs_sin_pi_mul_eq_sin_pi_distToInt]

/-- Jordan lower bound `4 * distToInt α ≤ ‖1 - e α‖`. -/
theorem four_mul_distToInt_le_norm_one_sub_e (α : ℝ) : 4 * distToInt α ≤ ‖1 - e α‖ := by
  rw [norm_one_sub_e]
  have h0 : 0 ≤ Real.pi * distToInt α := mul_nonneg Real.pi_pos.le (distToInt_nonneg α)
  have h1 : Real.pi * distToInt α ≤ Real.pi / 2 := by
    calc Real.pi * distToInt α ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left (distToInt_le_half α) Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin := Real.mul_le_sin h0 h1
  have h2 : 2 / Real.pi * (Real.pi * distToInt α) = 2 * distToInt α := by
    field_simp [Real.pi_ne_zero]
  rw [h2] at hsin
  linarith

/-- `e α ≠ 1` if and only if `α` is not an integer. -/
theorem e_ne_one_iff (α : ℝ) : e α ≠ 1 ↔ ∀ n : ℤ, α ≠ n := by
  rw [← distToInt_pos_iff]
  constructor
  · intro hne
    by_contra hle
    have h0 : distToInt α = 0 := le_antisymm (not_lt.mp hle) (distToInt_nonneg α)
    have hnorm : ‖1 - e α‖ = 0 := by rw [norm_one_sub_e, h0]; simp
    have h1 : 1 - e α = 0 := norm_eq_zero.mp hnorm
    exact hne (sub_eq_zero.mp h1).symm
  · intro hpos heq
    have hnorm : ‖1 - e α‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith [four_mul_distToInt_le_norm_one_sub_e α]

end AdditiveCharacterAndDistance

section LinearExponentialSums

/-- Exact geometric series evaluation of `∑ n ∈ Finset.Ioc M (M + N), e (α * n)` when `α ∉ ℤ`. -/
theorem sum_Ioc_e_eq (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) (M N : ℕ) :
    ∑ n ∈ Finset.Ioc M (M + N), e (α * n) =
      e (α * ((M + 1 : ℕ) : ℝ)) * (e (α * (N : ℝ)) - 1) / (e α - 1) := by
  have he_ne : e α ≠ 1 := (e_ne_one_iff α).mpr hα
  have hbij :
      ∑ n ∈ Finset.Ioc M (M + N), e (α * n) =
        ∑ k ∈ Finset.range N, e (α * ((M + 1 + k : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun n _ => n - (M + 1)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp only [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Ioc] at hn₁ hn₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨M + 1 + k, ?_, by omega⟩
      simp only [Finset.mem_Ioc]
      omega
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      congr 2
      have h1 : M + 1 + (n - (M + 1)) = n := by omega
      exact_mod_cast h1.symm
  rw [hbij]
  have hfac :
      ∑ k ∈ Finset.range N, e (α * ((M + 1 + k : ℕ) : ℝ)) =
        e (α * ((M + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range N, e α ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, mul_add, e_add, mul_comm α (k : ℝ), e_nsmul]
  rw [hfac, geom_sum_eq he_ne, ← e_nsmul N α, mul_comm (N : ℝ) α, mul_div_assoc]

/-- Exact geometric series evaluation of `∑ n ∈ Finset.Icc 1 N, e (α * n)` when `α ∉ ℤ`. -/
theorem sum_Icc_one_e_eq (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, e (α * n) = e α * (e (α * (N : ℝ)) - 1) / (e α - 1) := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  simpa [← hIoc] using sum_Ioc_e_eq α hα 0 N

/-- Sharp inverse-sine bound on a linear exponential sum when `α ∉ ℤ`. -/
theorem norm_sum_Ioc_e_le_inv_sin (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), e (α * n)‖ ≤ (Real.sin (Real.pi * distToInt α))⁻¹ := by
  rw [sum_Ioc_e_eq α hα M N, norm_div, norm_mul, norm_e, one_mul, norm_sub_rev (e α) 1,
    norm_one_sub_e]
  have hpos : 0 < distToInt α := (distToInt_pos_iff α).mpr hα
  have hpi_le : Real.pi * distToInt α < Real.pi := by
    calc Real.pi * distToInt α ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left (distToInt_le_half α) Real.pi_pos.le
      _ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * distToInt α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) hpi_le
  have hnum : ‖e (α * (N : ℝ)) - 1‖ ≤ 2 := by
    calc ‖e (α * (N : ℝ)) - 1‖ ≤ ‖e (α * (N : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e, norm_one]; norm_num
  calc ‖e (α * (N : ℝ)) - 1‖ / (2 * Real.sin (Real.pi * distToInt α))
      ≤ 2 / (2 * Real.sin (Real.pi * distToInt α)) := by gcongr
    _ = (Real.sin (Real.pi * distToInt α))⁻¹ := by
          rw [← div_div, div_self two_ne_zero, one_div]

/-- Inverse linear distance bound `1 / (2 * distToInt α)` on a linear exponential sum (`α ∉ ℤ`). -/
theorem norm_sum_Ioc_e_le_inv_two_dist (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), e (α * n)‖ ≤ 1 / (2 * distToInt α) := by
  rw [sum_Ioc_e_eq α hα M N, norm_div, norm_mul, norm_e, one_mul, norm_sub_rev (e α) 1]
  have hpos : 0 < distToInt α := (distToInt_pos_iff α).mpr hα
  have hden : 4 * distToInt α ≤ ‖1 - e α‖ := four_mul_distToInt_le_norm_one_sub_e α
  have hnum : ‖e (α * (N : ℝ)) - 1‖ ≤ 2 := by
    calc ‖e (α * (N : ℝ)) - 1‖ ≤ ‖e (α * (N : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e, norm_one]; norm_num
  calc ‖e (α * (N : ℝ)) - 1‖ / ‖1 - e α‖
      ≤ 2 / (4 * distToInt α) := div_le_div₀ zero_le_two hnum (by positivity) hden
    _ = 1 / (2 * distToInt α) := by ring

/-- Trivial triangle-inequality bound `N` on `∑_{n ∈ Ioc M (M + N)} e (α * n)`. -/
theorem norm_sum_Ioc_e_le_length (α : ℝ) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), e (α * n)‖ ≤ (N : ℝ) := by
  calc ‖∑ n ∈ Finset.Ioc M (M + N), e (α * n)‖
      ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖e (α * n)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Ioc M (M + N), (1 : ℝ) := by simp [norm_e]
    _ = (N : ℝ) := by simp [Nat.card_Ioc]

/-- Sharp combined linear exponential sum bound: `min N (1 / (2 * distToInt α))` for `α ∉ ℤ`. -/
theorem norm_sum_Ioc_e_le_min (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), e (α * n)‖ ≤ min (N : ℝ) (1 / (2 * distToInt α)) :=
  le_min (norm_sum_Ioc_e_le_length α M N) (norm_sum_Ioc_e_le_inv_two_dist α hα M N)

/-- Sharp combined linear exponential sum bound over `Finset.Icc 1 N` (`α ∉ ℤ`). -/
theorem norm_sum_Icc_one_e_le_min (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, e (α * n)‖ ≤ min (N : ℝ) (1 / (2 * distToInt α)) := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  simpa [← hIoc] using norm_sum_Ioc_e_le_min α hα 0 N

/-- Sharp bound on an arbitrary integer interval `Finset.Ioc A B` (`A ≤ B : ℤ`) when `α ∉ ℤ`. -/
theorem norm_sum_Ioc_int_e_le_min (α : ℝ) (hα : ∀ n : ℤ, α ≠ n) {A B : ℤ} (hAB : A ≤ B) :
    ‖∑ n ∈ Finset.Ioc A B, e (α * (n : ℝ))‖ ≤
      min ((B - A : ℤ) : ℝ) (1 / (2 * distToInt α)) := by
  let N : ℕ := (B - A).toNat
  have hBN : B = A + (N : ℤ) := by
    dsimp only [N]; omega
  have hbij :
      ∑ n ∈ Finset.Ioc A B, e (α * (n : ℝ)) =
        e (α * (A : ℝ)) * ∑ k ∈ Finset.Ioc 0 N, e (α * (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => (n - A).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ioc] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Ioc] at hn₁ hn₂
      omega
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      refine ⟨A + (k : ℤ), ?_, by omega⟩
      simp only [Finset.mem_Ioc]
      omega
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hcast : ((n - A).toNat : ℝ) = (n : ℝ) - (A : ℝ) := by
        have : ((n - A).toNat : ℤ) = n - A := by omega
        exact_mod_cast this
      rw [hcast, ← e_add]
      congr 1
      ring
  rw [hbij, norm_mul, norm_e, one_mul]
  have hN : (N : ℝ) = ((B - A : ℤ) : ℝ) := by exact_mod_cast (by omega : (N : ℤ) = B - A)
  rw [← hN]
  simpa only [zero_add] using norm_sum_Ioc_e_le_min α hα 0 N

/-- Unconditional upper bound function `linearExpBound Y θ` equal to `Y` when `θ ∈ ℤ` and
`min Y (1 / (2 * distToInt θ))` otherwise. -/
def linearExpBound (Y θ : ℝ) : ℝ :=
  if distToInt θ = 0 then Y else min Y (1 / (2 * distToInt θ))

/-- Nonnegativity of `linearExpBound Y θ` when `0 ≤ Y`. -/
theorem linearExpBound_nonneg {Y : ℝ} (hY : 0 ≤ Y) (θ : ℝ) : 0 ≤ linearExpBound Y θ := by
  unfold linearExpBound
  split_ifs
  · exact hY
  · exact le_min hY (by positivity [distToInt_nonneg θ])

/-- `linearExpBound Y θ ≤ Y`. -/
theorem linearExpBound_le_left (Y θ : ℝ) : linearExpBound Y θ ≤ Y := by
  unfold linearExpBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `linearExpBound Y θ = linearExpBound Y (-θ)`. -/
@[simp]
theorem linearExpBound_neg (Y θ : ℝ) : linearExpBound Y (-θ) = linearExpBound Y θ := by
  simp [linearExpBound, distToInt_neg]

/-- Unconditional bound on `‖∑ n ∈ Finset.Ioc A B, e (α * n)‖` by `linearExpBound N α`
whenever `B - A ≤ N`. -/
theorem norm_sum_Ioc_int_e_le_linearExpBound (α : ℝ) {A B : ℤ} (hAB : A ≤ B) {N : ℕ}
    (hN : B - A ≤ (N : ℤ)) :
    ‖∑ n ∈ Finset.Ioc A B, e (α * (n : ℝ))‖ ≤ linearExpBound (N : ℝ) α := by
  by_cases h0 : distToInt α = 0
  · simp only [linearExpBound, h0, ↓reduceIte]
    calc ‖∑ n ∈ Finset.Ioc A B, e (α * (n : ℝ))‖
        ≤ ∑ _n ∈ Finset.Ioc A B, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans_eq ?_
          simp [norm_e]
      _ = ((B - A : ℤ) : ℝ) := by
          simp only [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
          have : (((B - A).toNat : ℤ) : ℝ) = ((B - A : ℤ) : ℝ) := by
            congr 1; omega
          exact this
      _ ≤ (N : ℝ) := by exact_mod_cast hN
  · simp only [linearExpBound, h0, ↓reduceIte]
    have hα : ∀ n : ℤ, α ≠ n := (distToInt_pos_iff α).mp
      (lt_of_le_of_ne (distToInt_nonneg α) (Ne.symm h0))
    refine (norm_sum_Ioc_int_e_le_min α hα hAB).trans ?_
    exact min_le_min (by exact_mod_cast hN) le_rfl

end LinearExponentialSums

section DivisorBounds

private theorem sum_Icc_inv_le_one_add_log :
    ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ ≤ 1 + Real.log (m : ℝ)
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have ih := sum_Icc_inv_le_one_add_log (m + 1) hm1
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hlog_step : ((m + 2 : ℕ) : ℝ)⁻¹ ≤
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hratio_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div hm1_pos.ne' hm2_pos.ne'] at h1
      have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((m + 2 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp [hm2_pos.ne']
        ring
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
    linarith

private theorem one_add_log_half_le_log_two_mul {q : ℕ} (hq : 2 ≤ q) :
    1 + Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (2 * (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hm_pos : 1 ≤ q / 2 := by omega
  have hm_posR : (0 : ℝ) < ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hm_pos
  have hm_le : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
    have : 2 * (q / 2) ≤ q := by omega
    have : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hlog_le : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (q : ℝ) - Real.log 2 := by
    calc Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log ((q : ℝ) / 2) := Real.log_le_log hm_posR hm_le
      _ = Real.log (q : ℝ) - Real.log 2 := Real.log_div hq0.ne' two_ne_zero
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hexp : Real.exp 1 < 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog2q : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
    Real.log_mul two_ne_zero hq0.ne'
  linarith

private theorem sum_Ico_inv_min_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤
      2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  let m := q / 2
  have hm_pos : 1 ≤ m := by omega
  have hsplit : Finset.Ico 1 q = Finset.Icc 1 m ∪ Finset.Ioc m (q - 1) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m (q - 1)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hs1 hs2
    omega
  have h1 : ∑ s ∈ Finset.Icc 1 m, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
      (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_Icc] at hs
    have hmin : min s (q - s) = s := min_eq_left (by omega)
    rw [hmin, div_eq_mul_inv]
  have h2 : ∑ s ∈ Finset.Ioc m (q - 1), (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤
      (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ := by
    have hbij :
        ∑ s ∈ Finset.Ioc m (q - 1), (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
          ∑ b ∈ Finset.Ico 1 (q - m), (q : ℝ) / (b : ℝ) := by
      refine Finset.sum_bij (fun s _ => q - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ioc] at hs; simp only [Finset.mem_Ico]; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Ioc] at hs₁ hs₂; omega
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        refine ⟨q - b, ?_, by omega⟩
        simp only [Finset.mem_Ioc]; omega
      · intro s hs
        simp only [Finset.mem_Ioc] at hs
        have hmin : min s (q - s) = q - s := min_eq_right (by omega)
        rw [hmin]
    have hsub : Finset.Ico 1 (q - m) ⊆ Finset.Icc 1 m := by
      intro b hb; simp only [Finset.mem_Ico] at hb; simp only [Finset.mem_Icc]; omega
    rw [hbij]
    calc ∑ b ∈ Finset.Ico 1 (q - m), (q : ℝ) / (b : ℝ)
        ≤ ∑ b ∈ Finset.Icc 1 m, (q : ℝ) / (b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity
      _ = (q : ℝ) * ∑ b ∈ Finset.Icc 1 m, (b : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [div_eq_mul_inv]
  have hharm := (sum_Icc_inv_le_one_add_log m hm_pos).trans (one_add_log_half_le_log_two_mul hq)
  rw [hsplit, Finset.sum_union hdisj]
  calc ∑ s ∈ Finset.Icc 1 m, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) +
        ∑ s ∈ Finset.Ioc m (q - 1), (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)
      ≤ (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ +
          (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ := add_le_add h1.le h2
    _ = 2 * ((q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹) := by ring
    _ ≤ 2 * ((q : ℝ) * Real.log (2 * (q : ℝ))) := by gcongr
    _ = 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by ring

private lemma distToInt_intCast_div_natCast {z : ℤ} {q : ℕ} (hq : 0 < q) :
    distToInt ((z : ℝ) / (q : ℝ)) =
      ((min (Int.natMod z q) (q - Int.natMod z q) : ℕ) : ℝ) / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmod : z = (z / (q : ℤ)) * (q : ℤ) + ((Int.natMod z q : ℕ) : ℤ) := by
    have hz : (Int.natMod z q : ℤ) = z % (q : ℤ) := by
      have h0 : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z (by exact_mod_cast hq.ne')
      rw [Int.natMod, Int.toNat_of_nonneg h0]
    rw [hz, Int.emod_def]
    ring
  have hsplit : (z : ℝ) / (q : ℝ) = ((Int.natMod z q : ℕ) : ℝ) / (q : ℝ) + ((z / (q : ℤ)) : ℤ) := by
    have hz : (z : ℝ) = ((z / (q : ℤ)) : ℤ) * (q : ℝ) + ((Int.natMod z q : ℕ) : ℝ) := by
      exact_mod_cast hmod
    rw [hz]
    field_simp [hq0]
    ring
  rw [hsplit, distToInt_add_int, distToInt_div_natCast]
  have hlt : Int.natMod z q < q := by
    dsimp only [Int.natMod]
    have h0 : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z (by exact_mod_cast hq.ne')
    have hq_lt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z (by exact_mod_cast hq)
    omega
  rw [Nat.mod_eq_of_lt hlt]

private lemma natMod_linear_bij {q : ℕ} (hq : 0 < q) {a u : ℤ}
    (hcop : Nat.Coprime a.natAbs q) :
    Function.Bijective (fun r : Fin q =>
      (⟨Int.natMod (a * (r : ℤ) + u) q, by
        dsimp only [Int.natMod]
        have h0 : 0 ≤ (a * (r : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
        have hlt : (a * (r : ℤ) + u) % (q : ℤ) < (q : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast hq)
        omega⟩ : Fin q)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => ?_, rfl⟩
  have heq : Int.natMod (a * (r₁ : ℤ) + u) q = Int.natMod (a * (r₂ : ℤ) + u) q :=
    congrArg Fin.val h
  have hmod : (a * (r₁ : ℤ) + u) % (q : ℤ) = (a * (r₂ : ℤ) + u) % (q : ℤ) := by
    dsimp only [Int.natMod] at heq
    have h1 : 0 ≤ (a * (r₁ : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have h2 : 0 ≤ (a * (r₂ : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    omega
  have hdvd : (q : ℤ) ∣ a * ((r₁ : ℤ) - (r₂ : ℤ)) := by
    have hd1 : (q : ℤ) ∣ (a * (r₁ : ℤ) + u) - (a * (r₂ : ℤ) + u) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    simpa [mul_sub, sub_add_sub_cancel] using hd1
  have hdvdN : q ∣ a.natAbs * ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := by
    have := Int.natCast_dvd.mp hdvd
    simpa [Int.natAbs_mul] using this
  have hdvd_diff : q ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvdN
  have hdiff_lt : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs < q := by
    have hr1 : (r₁ : ℕ) < q := r₁.2
    have hr2 : (r₂ : ℕ) < q := r₂.2
    omega
  have hz0 : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs = 0 := by
    by_contra hne
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff) (not_le.mpr hdiff_lt)
  exact Fin.ext (by omega)

/-- Divisor-type reciprocal distance bound for linear exponential sums:
when `|α - a/q| ≤ 1/q²` with `gcd(a, q) = 1`, `q ≥ 1`, and `Y ≥ 0`,
`∑_{1 ≤ n ≤ X} linearExpBound Y (α * n) ≤ 9 * ((X + q) * log(2q) + X * Y / q)`. -/
theorem sum_Icc_linearExpBound_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n) ≤
      9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hlog_pos : 0 < Real.log (2 * (q : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hrhs_nonneg : 0 ≤ ((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q := by
    positivity
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp; positivity
  rcases eq_or_lt_of_le hq with rfl | hq2
  · calc ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n)
        ≤ ∑ _n ∈ Finset.Icc 1 X, Y :=
          Finset.sum_le_sum fun n _ => linearExpBound_le_left Y (α * n)
      _ = (X : ℝ) * Y := by simp
      _ ≤ 9 * (((X : ℝ) + (1 : ℕ)) * Real.log (2 * ((1 : ℕ) : ℝ)) + (X : ℝ) * Y / (1 : ℕ)) := by
          have h1 : (0 : ℝ) ≤ ((X : ℝ) + 1) * Real.log 2 := by positivity
          simp only [Nat.cast_one, mul_one, div_one]
          linarith
  have hq2' : 2 ≤ q := hq2
  let θ : ℝ := α - (a : ℝ) / q
  have hθ : |θ| ≤ 1 / (q : ℝ) ^ 2 := hα
  by_cases hsmall : 2 * X < q
  · have hbound_term : ∀ n ∈ Finset.Icc 1 X,
        linearExpBound Y (α * n) ≤
          (q : ℝ) / ((min (Int.natMod (a * (n : ℤ)) q) (q - Int.natMod (a * (n : ℤ)) q) : ℕ) : ℝ) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn_lt : n < q := by omega
      have hndiv : ¬ (q : ℤ) ∣ a * (n : ℤ) := by
        intro hdvd
        have hdvd' : q ∣ a.natAbs * n := by
          have h1 := Int.natCast_dvd.mp hdvd
          simpa [Int.natAbs_mul] using h1
        have hqn : q ∣ n := hcop.symm.dvd_of_dvd_mul_left hdvd'
        exact absurd (Nat.le_of_dvd hn.1 hqn) (not_le.mpr hn_lt)
      let s := Int.natMod (a * (n : ℤ)) q
      have hs_pos : 1 ≤ s := by
        by_contra hs0
        have h0 : Int.natMod (a * (n : ℤ)) q = 0 := by omega
        have heq0 : (a * (n : ℤ)) % (q : ℤ) = 0 := by
          dsimp only [Int.natMod] at h0
          have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
          omega
        exact hndiv (Int.dvd_of_emod_eq_zero heq0)
      have hs_lt : s < q := by
        dsimp only [s, Int.natMod]
        have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
        have hlt : (a * (n : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
        omega
      let m := min s (q - s)
      have hm_pos : 1 ≤ m := le_min hs_pos (by omega)
      have hsplit_an : α * (n : ℝ) = ((a * (n : ℤ) : ℤ) : ℝ) / q + θ * n := by
        simp only [θ]; push_cast; ring
      have hdist_base : distToInt (((a * (n : ℤ) : ℤ) : ℝ) / q) = (m : ℝ) / q := by
        exact distToInt_intCast_div_natCast (z := a * (n : ℤ)) (by omega : 0 < q)
      have herr_bd : |θ * (n : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
        have hn_half : (n : ℝ) ≤ (q : ℝ) / 2 := by
          have : (2 : ℝ) * n ≤ q := by exact_mod_cast (by omega : 2 * n ≤ q)
          linarith
        calc |θ| * (n : ℝ) ≤ (1 / (q : ℝ) ^ 2) * ((q : ℝ) / 2) :=
              mul_le_mul hθ hn_half (Nat.cast_nonneg n) (by positivity)
          _ = 1 / (2 * (q : ℝ)) := by field_simp [hq0.ne']
      have hdist_lb : (m : ℝ) / (2 * (q : ℝ)) ≤ distToInt (α * n) := by
        rw [hsplit_an]
        have h1 := distToInt_sub_abs_le_add (((a * (n : ℤ) : ℤ) : ℝ) / q) (θ * n)
        rw [hdist_base] at h1
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        calc (m : ℝ) / (2 * (q : ℝ))
            = (m : ℝ) / q - (m : ℝ) / (2 * q) := by ring
          _ ≤ (m : ℝ) / q - 1 / (2 * q) := by gcongr
          _ ≤ (m : ℝ) / q - |θ * n| := by gcongr
          _ ≤ distToInt (((a * (n : ℤ) : ℤ) : ℝ) / q + θ * n) := h1
      have hdist_pos : 0 < distToInt (α * n) :=
        lt_of_lt_of_le (by positivity) hdist_lb
      simp only [linearExpBound, hdist_pos.ne', ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hm_pos)]
      have h2 : 1 * (m : ℝ) ≤ (q : ℝ) * (2 * distToInt (α * n)) := by
        have hm_mul : (m : ℝ) ≤ 2 * (q : ℝ) * distToInt (α * n) := by
          have := mul_le_mul_of_nonneg_left hdist_lb (by positivity : (0 : ℝ) ≤ 2 * q)
          rw [mul_div_cancel₀ _ (by positivity)] at this
          exact this
        linarith
      linarith
    have hinj : ∀ n₁ ∈ Finset.Icc 1 X, ∀ n₂ ∈ Finset.Icc 1 X,
        Int.natMod (a * (n₁ : ℤ)) q = Int.natMod (a * (n₂ : ℤ)) q → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Icc] at hn₁ hn₂
      have h1 : n₁ < q := by omega
      have h2 : n₂ < q := by omega
      have hbij := (natMod_linear_bij (by omega : 0 < q) (a := a) (u := 0) hcop).1
      have hfin : (⟨n₁, h1⟩ : Fin q) = ⟨n₂, h2⟩ := hbij (Fin.ext (by simpa using h))
      exact congrArg Fin.val hfin
    have hmap_sum :
        ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n) ≤
          ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n)
          ≤ ∑ n ∈ Finset.Icc 1 X,
              (q : ℝ) / ((min (Int.natMod (a * (n : ℤ)) q) (q - Int.natMod (a * (n : ℤ)) q) : ℕ) : ℝ) :=
            Finset.sum_le_sum hbound_term
        _ = ∑ s ∈ (Finset.Icc 1 X).image (fun n : ℕ => Int.natMod (a * (n : ℤ)) q),
              (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
            symm
            refine Finset.sum_image (fun n₁ hn₁ n₂ hn₂ h => hinj n₁ hn₁ n₂ hn₂ h)
        _ ≤ ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨n, hn, rfl⟩
            simp only [Finset.mem_Icc] at hn
            have hn_lt : n < q := by omega
            have hndiv : ¬ (q : ℤ) ∣ a * (n : ℤ) := by
              intro hdvd
              have hdvd' : q ∣ a.natAbs * n := by
                have h1 := Int.natCast_dvd.mp hdvd
                simpa [Int.natAbs_mul] using h1
              exact absurd (Nat.le_of_dvd hn.1 (hcop.symm.dvd_of_dvd_mul_left hdvd')) (not_le.mpr hn_lt)
            have hs_pos : 1 ≤ Int.natMod (a * (n : ℤ)) q := by
              by_contra h0
              have : (a * (n : ℤ)) % (q : ℤ) = 0 := by
                dsimp only [Int.natMod] at h0
                have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
                omega
              exact hndiv (Int.dvd_of_emod_eq_zero this)
            have hs_lt : Int.natMod (a * (n : ℤ)) q < q := by
              dsimp only [Int.natMod]
              have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
              have hlt : (a * (n : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
              omega
            exact Finset.mem_Ico.mpr ⟨hs_pos, hs_lt⟩
    calc ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n)
        ≤ 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := hmap_sum.trans (sum_Ico_inv_min_le hq2')
      _ ≤ 9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
          have h1 : (q : ℝ) ≤ (X : ℝ) + q := by linarith [Nat.cast_nonneg (α := ℝ) X]
          have h2 : 0 ≤ (X : ℝ) * Y / q := by positivity
          nlinarith
  · have hq_le_2X : (q : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (not_lt.mp hsmall)
    let K : ℕ := X / q + 1
    have hsub : Finset.Icc 1 X ⊆ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      refine Finset.mem_image.mpr ⟨(n / q, n % q), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [Finset.mem_range, K]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.2)
      · exact Finset.mem_range.mpr (Nat.mod_lt n (by omega))
      · dsimp only
        linarith [Nat.div_add_mod n q]
    have hsum_sub :
        ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n) ≤
          ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, linearExpBound Y (α * ((k * q + r : ℕ) : ℝ)) := by
      calc ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n)
          ≤ ∑ n ∈ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2),
              linearExpBound Y (α * n) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => linearExpBound_nonneg hY _
        _ ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range q, linearExpBound Y (α * ((p.1 * q + p.2 : ℕ) : ℝ)) :=
            Finset.sum_image_le_of_nonneg fun _ _ => linearExpBound_nonneg hY _
        _ = ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q,
              linearExpBound Y (α * ((k * q + r : ℕ) : ℝ)) := by rw [Finset.sum_product]
    have hblock : ∀ k : ℕ,
        ∑ r ∈ Finset.range q, linearExpBound Y (α * ((k * q + r : ℕ) : ℝ)) ≤
          3 * Y + 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
      intro k
      let u : ℤ := round ((q : ℝ) * (θ * (k : ℝ) * (q : ℝ)))
      let sFun : Fin q → ℕ := fun r => Int.natMod (a * (r : ℤ) + u) q
      have hs_lt : ∀ r : Fin q, sFun r < q := fun r => by
        dsimp only [sFun, Int.natMod]
        have hnn : 0 ≤ (a * (r : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
        have hlt : (a * (r : ℤ) + u) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
        omega
      let sFin : Fin q → Fin q := fun r => ⟨sFun r, hs_lt r⟩
      have hsBij : Function.Bijective sFin := natMod_linear_bij (by omega : 0 < q) hcop
      have hterm_le : ∀ r : Fin q,
          linearExpBound Y (α * ((k * q + r : ℕ) : ℝ)) ≤
            if min (sFun r) (q - sFun r) ≤ 1 then Y
            else 2 * (q : ℝ) / ((min (sFun r) (q - sFun r) : ℕ) : ℝ) := by
        intro r
        split_ifs with hm1
        · exact linearExpBound_le_left Y _
        · have hm2 : 2 ≤ min (sFun r) (q - sFun r) := by omega
          let m := min (sFun r) (q - sFun r)
          let η : ℝ := θ * (k : ℝ) * (q : ℝ) - (u : ℝ) / (q : ℝ)
          let εr : ℝ := η + θ * (r : ℝ)
          have hsplit : α * ((k * q + r : ℕ) : ℝ) =
              (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ) + εr) + ((a * (k : ℤ) : ℤ) : ℝ) := by
            simp only [θ, εr, η]
            push_cast
            field_simp [hq0.ne']
            ring
          have hη_bd : |η| ≤ 1 / (2 * (q : ℝ)) := by
            have h1 : |η| = |(q : ℝ) * (θ * (k : ℝ) * (q : ℝ)) - u| / (q : ℝ) := by
              rw [show η = ((q : ℝ) * (θ * (k : ℝ) * (q : ℝ)) - u) / (q : ℝ) by
                dsimp only [η]; field_simp [hq0.ne'], abs_div, abs_of_pos hq0]
            rw [h1, div_le_div_iff₀ hq0 (by positivity)]
            have h2 := abs_sub_round ((q : ℝ) * (θ * (k : ℝ) * (q : ℝ)))
            change |(q : ℝ) * (θ * (k : ℝ) * (q : ℝ)) - u| ≤ 1 / 2 at h2
            nlinarith [hq0]
          have hθr_bd : |θ * (r : ℝ)| ≤ 1 / (q : ℝ) := by
            rw [abs_mul, abs_of_nonneg (a := ((r : ℕ) : ℝ)) (Nat.cast_nonneg (r : ℕ))]
            have hr_le : ((r : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast r.2.le
            calc |θ| * ((r : ℕ) : ℝ) ≤ (1 / (q : ℝ) ^ 2) * (q : ℝ) :=
                  mul_le_mul hθ hr_le (Nat.cast_nonneg _) (by positivity)
              _ = 1 / (q : ℝ) := by field_simp [hq0.ne']
          have hε_bd : |εr| ≤ 3 / (2 * (q : ℝ)) := by
            calc |εr| ≤ |η| + |θ * (r : ℝ)| := abs_add_le _ _
              _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hη_bd hθr_bd
              _ = 3 / (2 * (q : ℝ)) := by ring
          have hdist_base : distToInt (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ)) = (m : ℝ) / (q : ℝ) := by
            exact distToInt_intCast_div_natCast (z := a * (r : ℤ) + u) (by omega : 0 < q)
          have hdist_lb : (m : ℝ) / (4 * (q : ℝ)) ≤ distToInt (α * ((k * q + r : ℕ) : ℝ)) := by
            rw [hsplit, distToInt_add_int]
            have h1 := distToInt_sub_abs_le_add (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ)) εr
            rw [hdist_base] at h1
            have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            calc (m : ℝ) / (4 * (q : ℝ))
                ≤ (m : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
                  rw [le_sub_iff_add_le]
                  have hdiv : (m : ℝ) / (4 * q) + 3 / (2 * q) = ((m : ℝ) + 6) / (4 * q) := by
                    field_simp [hq0.ne']; ring
                  rw [hdiv, div_le_div_iff₀ (by positivity) hq0]
                  nlinarith [hq0, hm2R]
              _ ≤ (m : ℝ) / (q : ℝ) - |εr| := by gcongr
              _ ≤ distToInt (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ) + εr) := h1
          have hdist_pos : 0 < distToInt (α * ((k * q + r : ℕ) : ℝ)) :=
            lt_of_lt_of_le (by positivity) hdist_lb
          simp only [linearExpBound, hdist_pos.ne', ↓reduceIte]
          refine (min_le_right _ _).trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul : (m : ℝ) ≤ 4 * (q : ℝ) * distToInt (α * ((k * q + r : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hdist_lb (by positivity : (0 : ℝ) ≤ 4 * q)
            rw [mul_div_cancel₀ _ (by positivity)] at this
            exact this
          linarith
      calc ∑ r ∈ Finset.range q, linearExpBound Y (α * ((k * q + r : ℕ) : ℝ))
          = ∑ r : Fin q, linearExpBound Y (α * ((k * q + r : ℕ) : ℝ)) := (Fin.sum_univ_eq_sum_range _ q).symm
        _ ≤ ∑ r : Fin q,
              (if min (sFun r) (q - sFun r) ≤ 1 then Y
               else 2 * (q : ℝ) / ((min (sFun r) (q - sFun r) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun r _ => hterm_le r
        _ = ∑ s : Fin q,
              (if min (s : ℕ) (q - s) ≤ 1 then Y
               else 2 * (q : ℝ) / ((min (s : ℕ) (q - s) : ℕ) : ℝ)) :=
            Fintype.sum_bijective sFin hsBij _ _ fun _ => rfl
        _ = ∑ s ∈ Finset.range q,
              (if min s (q - s) ≤ 1 then Y
               else 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)) :=
            Fin.sum_univ_eq_sum_range
              (fun s => if min s (q - s) ≤ 1 then Y else 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)) q
        _ ≤ ∑ s ∈ Finset.range q, (if min s (q - s) ≤ 1 then Y else 0) +
              ∑ s ∈ Finset.Ico 1 q, 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
            have hsplit_ico : Finset.range q = insert 0 (Finset.Ico 1 q) := by
              ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            have h0_not : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
            rw [hsplit_ico, Finset.sum_insert h0_not, Finset.sum_insert h0_not]
            have h0_val : (if min (0 : ℕ) (q - 0) ≤ 1 then Y else 2 * (q : ℝ) / ((min 0 (q - 0) : ℕ) : ℝ)) = Y := by
              simp
            have h0_val' : (if min (0 : ℕ) (q - 0) ≤ 1 then Y else 0) = Y := by simp
            rw [h0_val, h0_val', add_assoc]
            refine add_le_add le_rfl ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun s _ => ?_
            split_ifs
            · exact le_add_of_nonneg_right (by positivity)
            · rw [zero_add]
        _ ≤ 3 * Y + 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
            have hcount :
                ∑ s ∈ Finset.range q, (if min s (q - s) ≤ 1 then Y else 0) ≤ 3 * Y := by
              have hsub_bad :
                  (Finset.range q).filter (fun s => min s (q - s) ≤ 1) ⊆ ({0, 1, q - 1} : Finset ℕ) := by
                intro s hs
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
                  Finset.mem_singleton] at hs ⊢
                omega
              calc ∑ s ∈ Finset.range q, (if min s (q - s) ≤ 1 then Y else 0)
                  = ∑ _s ∈ (Finset.range q).filter (fun s => min s (q - s) ≤ 1), Y := by
                    rw [Finset.sum_filter]
                _ = (((Finset.range q).filter (fun s => min s (q - s) ≤ 1)).card : ℝ) * Y := by
                    simp
                _ ≤ (({0, 1, q - 1} : Finset ℕ).card : ℝ) * Y := by
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) hY
                _ ≤ 3 * Y := by
                    gcongr
                    norm_cast
                    exact Finset.card_le_three
            have hrec :
                ∑ s ∈ Finset.Ico 1 q, 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤
                  4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
              have hrewrite :
                  ∑ s ∈ Finset.Ico 1 q, 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
                    2 * ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by ring
              rw [hrewrite]
              linarith [sum_Ico_inv_min_le hq2']
            exact add_le_add hcount hrec
    have hK_le : (K : ℝ) ≤ (X : ℝ) / q + 1 := by
      have hdiv : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := Nat.cast_div_le
      simp only [K, Nat.cast_add, Nat.cast_one]
      linarith
    have hK_le_three : (K : ℝ) ≤ 3 * ((X : ℝ) / q) := by
      have h1 : (1 : ℝ) ≤ 2 * ((X : ℝ) / q) := by
        rw [← mul_div_assoc, le_div_iff₀ hq0]
        linarith
      linarith
    calc ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n)
        ≤ ∑ _k ∈ Finset.range K, (3 * Y + 4 * (q : ℝ) * Real.log (2 * (q : ℝ))) :=
          hsum_sub.trans (Finset.sum_le_sum fun k _ => hblock k)
      _ = (K : ℝ) * (3 * Y) + (K : ℝ) * (4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (3 * ((X : ℝ) / q)) * (3 * Y) +
            ((X : ℝ) / q + 1) * (4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := by
          gcongr
      _ = 9 * ((X : ℝ) * Y / q) + 4 * ((X : ℝ) + q) * Real.log (2 * (q : ℝ)) := by
          field_simp [hq0.ne']
          ring
      _ ≤ 9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
          have : 0 ≤ ((X : ℝ) + q) * Real.log (2 * (q : ℝ)) := by positivity
          linarith

/-- Divisor-type bound on `∑_{1 ≤ n ≤ X} min Y (1 / (2 * distToInt (α * n)))`
when `|α - a/q| ≤ 1/q²`, `gcd(a, q) = 1`, `q ≥ 1`, and `Y ≥ 0`. -/
theorem sum_Icc_min_inv_two_distToInt_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 X, min Y (1 / (2 * distToInt (α * n))) ≤
      9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
  refine (Finset.sum_le_sum fun n _ => ?_).trans (sum_Icc_linearExpBound_le hq hcop hα X hY)
  unfold linearExpBound
  split_ifs with h0
  · rw [h0]; simp [hY]
  · exact le_rfl

end DivisorBounds

end LW

/-! ## 1. Generic operator-norm vocabulary -/

/-- `K` is a bilinear kernel on the finite set `S` with operator norm at most `N`. -/
def OpBound {ι : Type*} (S : Finset ι) (K : ι → ι → ℂ) (N : ℝ) : Prop :=
  ∀ x y : ι → ℂ, ‖∑ w ∈ S, ∑ w' ∈ S, star (x w) * y w' * K w w'‖ ≤
    N * Real.sqrt (∑ w ∈ S, ‖x w‖ ^ 2) * Real.sqrt (∑ w ∈ S, ‖y w‖ ^ 2)

theorem OpBound.mono {ι : Type*} {S : Finset ι} {K : ι → ι → ℂ} {N N' : ℝ}
    (h : OpBound S K N) (hNN' : N ≤ N') : OpBound S K N' := by
  intro x y
  refine (h x y).trans ?_
  have h1 := Real.sqrt_nonneg (∑ w ∈ S, ‖x w‖ ^ 2)
  have h2 := Real.sqrt_nonneg (∑ w ∈ S, ‖y w‖ ^ 2)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hNN' (mul_nonneg h1 h2)

theorem OpBound.of_empty {ι : Type*} {S : Finset ι} (hS : S = ∅) (K : ι → ι → ℂ) (N : ℝ) :
    OpBound S K N := by
  intro x y
  subst hS
  simp

/-! ## 2. Linear exponential sums (wrappers around the copied `LW` block) -/

/-- `linearExpBound Y θ` is `Y` when `θ ∈ ℤ` and `min Y (1 / (2 ‖θ‖))` otherwise. -/
abbrev linearExpBound (Y θ : ℝ) : ℝ := LW.linearExpBound Y θ

theorem eZ_eq_LW_e (α : ℝ) (n : ℤ) : eZ α n = LW.e (α * (n : ℝ)) := by
  simp only [eZ, LW.e]
  congr 1
  push_cast
  ring

theorem norm_sum_Ioc_eZ_le (α : ℝ) {A B : ℤ} (hAB : A ≤ B) {N : ℕ} (hN : B - A ≤ (N : ℤ)) :
    ‖∑ n ∈ Finset.Ioc A B, eZ α n‖ ≤ linearExpBound (N : ℝ) α := by
  simp only [eZ_eq_LW_e]
  exact LW.norm_sum_Ioc_int_e_le_linearExpBound α hAB hN

theorem sum_Icc_linearExpBound_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 X, linearExpBound Y (α * n) ≤
      9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) :=
  LW.sum_Icc_linearExpBound_le hq hcop hα X hY

/-! ## 3. Tensor / Schur bound on a box (group TENSOR) and Vinogradov bookkeeping (group GBOUND) -/

/-- Gram-row bound for the kernel `e(ξ det(m, m'))` on `[-A', A'] × [-B', B']`. -/
def Gbound (A' B' : ℕ) (ξ : ℝ) : ℝ :=
  (2 * (A' : ℝ) + 1) +
    2 * ∑ t ∈ Finset.Icc 1 (2 * B'), linearExpBound (2 * (A' : ℝ) + 1) (ξ * (t : ℝ))

theorem TENSOR_A_lEB_neg (Y θ : ℝ) : linearExpBound Y (-θ) = linearExpBound Y θ :=
  LW.linearExpBound_neg Y θ

theorem TENSOR_A_eZ_mul_star (ξ : ℝ) (s t t' : ℤ) :
    eZ ξ (s * t) * star (eZ ξ (s * t')) = eZ (ξ * ((t - t' : ℤ) : ℝ)) s := by
  unfold eZ
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

theorem TENSOR_A_Icc_eq_Ioc (A : ℕ) :
    Finset.Icc (-(A : ℤ)) A = Finset.Ioc (-(A : ℤ) - 1) A := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem TENSOR_A_geom_bound (A' : ℕ) (α : ℝ) :
    ‖∑ s ∈ Finset.Icc (-(A' : ℤ)) A', eZ α s‖ ≤ linearExpBound (2 * (A' : ℝ) + 1) α := by
  rw [TENSOR_A_Icc_eq_Ioc]
  have h := norm_sum_Ioc_eZ_le α (A := -(A' : ℤ) - 1) (B := (A' : ℤ)) (by omega)
    (N := 2 * A' + 1) (by push_cast; omega)
  have hc : ((2 * A' + 1 : ℕ) : ℝ) = 2 * (A' : ℝ) + 1 := by push_cast; ring
  rw [hc] at h
  exact h

theorem TENSOR_A_sum_Icc_symm (f : ℤ → ℝ) (M : ℕ) :
    ∑ u ∈ Finset.Icc (-(M : ℤ)) M, f u =
      f 0 + ∑ n ∈ Finset.Icc 1 M, (f (n : ℤ) + f (-(n : ℤ))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hm1 : -((M : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]
      omega
    have hm2 : (M : ℤ) + 1 ∉ insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hm2, Finset.sum_insert hm1, ih,
      Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

theorem TENSOR_A_row_bound (A' B' : ℕ) (ξ : ℝ) (t : ℤ) (ht : t ∈ Finset.Icc (-(B' : ℤ)) B') :
    ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
        linearExpBound (2 * (A' : ℝ) + 1) (ξ * ((t - t' : ℤ) : ℝ)) ≤ Gbound A' B' ξ := by
  set w : ℤ → ℝ := fun u => linearExpBound (2 * (A' : ℝ) + 1) (ξ * (u : ℝ)) with hw
  have hw0 : ∀ u, 0 ≤ w u := fun u => LW.linearExpBound_nonneg (by positivity) _
  have h1 : ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B', w (t - t') =
      ∑ u ∈ (Finset.Icc (-(B' : ℤ)) B').image (fun t' => t - t'), w u := by
    rw [Finset.sum_image]
    intro a _ b _ h
    simp only at h
    omega
  have h2 : (Finset.Icc (-(B' : ℤ)) B').image (fun t' => t - t') ⊆
      Finset.Icc (-((2 * B' : ℕ) : ℤ)) ((2 * B' : ℕ) : ℤ) := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_Icc] at hu ⊢
    obtain ⟨t', ht', rfl⟩ := hu
    simp only [Finset.mem_Icc] at ht
    push_cast
    omega
  have e1 : w 0 ≤ 2 * (A' : ℝ) + 1 := LW.linearExpBound_le_left _ _
  have e2 : ∀ n : ℕ, w (n : ℤ) + w (-(n : ℤ)) =
      2 * linearExpBound (2 * (A' : ℝ) + 1) (ξ * (n : ℝ)) := by
    intro n
    simp only [hw]
    push_cast
    rw [mul_neg, TENSOR_A_lEB_neg]
    ring
  calc ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
        linearExpBound (2 * (A' : ℝ) + 1) (ξ * ((t - t' : ℤ) : ℝ))
        = ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B', w (t - t') := rfl
    _ = ∑ u ∈ (Finset.Icc (-(B' : ℤ)) B').image (fun t' => t - t'), w u := h1
    _ ≤ ∑ u ∈ Finset.Icc (-((2 * B' : ℕ) : ℤ)) ((2 * B' : ℕ) : ℤ), w u :=
        Finset.sum_le_sum_of_subset_of_nonneg h2 (fun u _ _ => hw0 u)
    _ = w 0 + ∑ n ∈ Finset.Icc 1 (2 * B'), (w (n : ℤ) + w (-(n : ℤ))) :=
        TENSOR_A_sum_Icc_symm w (2 * B')
    _ = w 0 + 2 * ∑ n ∈ Finset.Icc 1 (2 * B'),
          linearExpBound (2 * (A' : ℝ) + 1) (ξ * (n : ℝ)) := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun n _ => e2 n
    _ ≤ Gbound A' B' ξ := by
        unfold Gbound
        linarith

theorem TENSOR_A_expand (A' B' : ℕ) (ξ : ℝ) (z : ℤ → ℂ) :
    ((∑ s ∈ Finset.Icc (-(A' : ℤ)) A',
        ‖∑ t ∈ Finset.Icc (-(B' : ℤ)) B', z t * eZ ξ (s * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ Finset.Icc (-(B' : ℤ)) B', ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
        z t * star (z t') * ∑ s ∈ Finset.Icc (-(A' : ℤ)) A', eZ (ξ * ((t - t' : ℤ) : ℝ)) s := by
  have hnorm : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := fun x => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_sum]
  calc ∑ s ∈ Finset.Icc (-(A' : ℤ)) A',
        ((‖∑ t ∈ Finset.Icc (-(B' : ℤ)) B', z t * eZ ξ (s * t)‖ ^ 2 : ℝ) : ℂ)
        = ∑ s ∈ Finset.Icc (-(A' : ℤ)) A',
            (∑ t ∈ Finset.Icc (-(B' : ℤ)) B', z t * eZ ξ (s * t)) *
              star (∑ t ∈ Finset.Icc (-(B' : ℤ)) B', z t * eZ ξ (s * t)) :=
          Finset.sum_congr rfl fun s _ => hnorm _
    _ = ∑ s ∈ Finset.Icc (-(A' : ℤ)) A', ∑ t ∈ Finset.Icc (-(B' : ℤ)) B',
          ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
            z t * star (z t') * (eZ ξ (s * t) * star (eZ ξ (s * t'))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [star_mul']
          ring
    _ = ∑ t ∈ Finset.Icc (-(B' : ℤ)) B', ∑ s ∈ Finset.Icc (-(A' : ℤ)) A',
          ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
            z t * star (z t') * (eZ ξ (s * t) * star (eZ ξ (s * t'))) := Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc (-(B' : ℤ)) B', ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
          ∑ s ∈ Finset.Icc (-(A' : ℤ)) A',
            z t * star (z t') * (eZ ξ (s * t) * star (eZ ξ (s * t'))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc (-(B' : ℤ)) B', ∑ t' ∈ Finset.Icc (-(B' : ℤ)) B',
          z t * star (z t') * ∑ s ∈ Finset.Icc (-(A' : ℤ)) A', eZ (ξ * ((t - t' : ℤ) : ℝ)) s := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [TENSOR_A_eZ_mul_star]

/-- Schur test for the matrix `R(s, t) = e(ξ s t)`, `s ∈ [-A', A']`, `t ∈ [-B', B']`:
`‖R z‖² ≤ (max Gram row sum) ‖z‖²`, the Gram entries being geometric sums over `s`. -/
theorem gram_row_bound (A' B' : ℕ) (ξ : ℝ) (z : ℤ → ℂ) :
    ∑ s ∈ Finset.Icc (-(A' : ℤ)) A', ‖∑ t ∈ Finset.Icc (-(B' : ℤ)) B', z t * eZ ξ (s * t)‖ ^ 2 ≤
      Gbound A' B' ξ * ∑ t ∈ Finset.Icc (-(B' : ℤ)) B', ‖z t‖ ^ 2 := by
  set T := Finset.Icc (-(B' : ℤ)) B' with hT
  set w : ℤ → ℝ := fun u => linearExpBound (2 * (A' : ℝ) + 1) (ξ * (u : ℝ)) with hw
  have hw0 : ∀ u, 0 ≤ w u := fun u => LW.linearExpBound_nonneg (by positivity) _
  have hwsymm : ∀ t t' : ℤ, w (t' - t) = w (t - t') := by
    intro t t'
    simp only [hw]
    rw [show ((t' - t : ℤ) : ℝ) = -((t - t' : ℤ) : ℝ) by push_cast; ring, mul_neg,
      TENSOR_A_lEB_neg]
  have hrow : ∀ t ∈ T, ∑ t' ∈ T, w (t - t') ≤ Gbound A' B' ξ := fun t ht =>
    TENSOR_A_row_bound A' B' ξ t ht
  set X : ℝ := ∑ s ∈ Finset.Icc (-(A' : ℤ)) A', ‖∑ t ∈ T, z t * eZ ξ (s * t)‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep : X ≤ ∑ t ∈ T, ∑ t' ∈ T, ‖z t‖ * ‖z t'‖ * w (t - t') := by
    have h1 : X = ‖(X : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
    rw [h1, hX, TENSOR_A_expand A' B' ξ z]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (TENSOR_A_geom_bound A' _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine hstep.trans ?_
  calc ∑ t ∈ T, ∑ t' ∈ T, ‖z t‖ * ‖z t'‖ * w (t - t')
      ≤ ∑ t ∈ T, ∑ t' ∈ T, (‖z t‖ ^ 2 * w (t - t') / 2 + ‖z t'‖ ^ 2 * w (t' - t) / 2) := by
        refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
        rw [hwsymm t t']
        have h2 := mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖z t‖ ‖z t'‖) (hw0 (t - t'))
        linarith
    _ = (∑ t ∈ T, ∑ t' ∈ T, ‖z t‖ ^ 2 * w (t - t') / 2) +
          ∑ t ∈ T, ∑ t' ∈ T, ‖z t'‖ ^ 2 * w (t' - t) / 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
    _ = (∑ t ∈ T, ∑ t' ∈ T, ‖z t‖ ^ 2 * w (t - t') / 2) +
          ∑ t' ∈ T, ∑ t ∈ T, ‖z t'‖ ^ 2 * w (t' - t) / 2 := by
        congr 1
        exact Finset.sum_comm
    _ = ∑ t ∈ T, ‖z t‖ ^ 2 * ∑ t' ∈ T, w (t - t') := by
        rw [← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        ring
    _ ≤ ∑ t ∈ T, ‖z t‖ ^ 2 * Gbound A' B' ξ :=
        Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hrow t ht) (sq_nonneg _)
    _ = Gbound A' B' ξ * ∑ t ∈ T, ‖z t‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem TENSOR_B_eZ_sub (ξ : ℝ) (a b : ℤ) : eZ ξ (a - b) = star (eZ ξ b) * eZ ξ a := by
  simp only [eZ]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast
  ring

theorem TENSOR_B_main (A' B' : ℕ) (ξ G : ℝ) (hG : 0 ≤ G)
    (hgram : ∀ z : ℤ → ℂ, ∑ s ∈ Finset.Icc (-(A' : ℤ)) A',
      ‖∑ t ∈ Finset.Icc (-(B' : ℤ)) B', z t * eZ ξ (s * t)‖ ^ 2 ≤
        G * ∑ t ∈ Finset.Icc (-(B' : ℤ)) B', ‖z t‖ ^ 2)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ m ∈ S, |m.1| ≤ (A' : ℤ) ∧ |m.2| ≤ (B' : ℤ)) :
    OpBound S (fun m m' => eZ ξ (m.1 * m'.2 - m.2 * m'.1)) G := by
  classical
  intro x y
  set I := Finset.Icc (-(A' : ℤ)) A' with hI
  set J := Finset.Icc (-(B' : ℤ)) B' with hJ
  have hSB : S ⊆ I ×ˢ J := by
    intro m hm
    obtain ⟨h1, h2⟩ := hS m hm
    rw [Finset.mem_product, hI, hJ, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  set xt : ℤ × ℤ → ℂ := fun w => if w ∈ S then x w else 0 with hxt
  set yt : ℤ × ℤ → ℂ := fun w => if w ∈ S then y w else 0 with hyt
  have hX : ∑ w ∈ S, ‖x w‖ ^ 2 = ∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2 := by
    rw [← Finset.sum_subset hSB]
    · apply Finset.sum_congr rfl
      intro w hw
      simp [hxt, hw]
    · intro w _ hw
      simp [hxt, hw]
  have hY : ∑ w ∈ S, ‖y w‖ ^ 2 = ∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2 := by
    rw [← Finset.sum_subset hSB]
    · apply Finset.sum_congr rfl
      intro w hw
      simp [hyt, hw]
    · intro w _ hw
      simp [hyt, hw]
  have hsum : ∑ w ∈ S, ∑ w' ∈ S, star (x w) * y w' * eZ ξ (w.1 * w'.2 - w.2 * w'.1) =
      ∑ w ∈ I ×ˢ J, ∑ w' ∈ I ×ˢ J, star (xt w) * yt w' * eZ ξ (w.1 * w'.2 - w.2 * w'.1) := by
    rw [← Finset.sum_subset hSB]
    · apply Finset.sum_congr rfl
      intro w hw
      rw [← Finset.sum_subset hSB]
      · apply Finset.sum_congr rfl
        intro w' hw'
        simp [hxt, hyt, hw, hw']
      · intro w' _ hw'
        simp [hyt, hw']
    · intro w _ hw
      simp [hxt, hw]
  set U : ℤ → ℤ → ℂ := fun a s => ∑ t ∈ J, xt (a, t) * eZ ξ (s * t) with hU
  set V : ℤ → ℤ → ℂ := fun a s => ∑ t ∈ J, yt (s, t) * eZ ξ (a * t) with hV
  have hfac : ∑ w ∈ I ×ˢ J, ∑ w' ∈ I ×ˢ J,
      star (xt w) * yt w' * eZ ξ (w.1 * w'.2 - w.2 * w'.1) =
      ∑ a ∈ I, ∑ s ∈ I, star (U a s) * V a s := by
    simp only [hU, hV, star_sum, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro t' _
    rw [TENSOR_B_eZ_sub, star_mul, mul_comm t s]
    ring
  have hU2 : ∑ a ∈ I, ∑ s ∈ I, ‖U a s‖ ^ 2 ≤ G * ∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    exact hgram (fun t => xt (a, t))
  have hV2 : ∑ a ∈ I, ∑ s ∈ I, ‖V a s‖ ^ 2 ≤ G * ∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    exact hgram (fun t => yt (s, t))
  have hnorm : ‖∑ a ∈ I, ∑ s ∈ I, star (U a s) * V a s‖ ≤
      ∑ p ∈ I ×ˢ I, ‖U p.1 p.2‖ * ‖V p.1 p.2‖ := by
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_star]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (I ×ˢ I) (fun p => ‖U p.1 p.2‖)
    (fun p => ‖V p.1 p.2‖)
  simp only [← Finset.sum_product'] at hU2 hV2
  rw [hsum, hfac, hX, hY]
  refine hnorm.trans (hCS.trans ?_)
  have hXn : 0 ≤ ∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hYn : 0 ≤ ∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc Real.sqrt (∑ p ∈ I ×ˢ I, ‖U p.1 p.2‖ ^ 2) * Real.sqrt (∑ p ∈ I ×ˢ I, ‖V p.1 p.2‖ ^ 2)
      ≤ Real.sqrt (G * ∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2) *
          Real.sqrt (G * ∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hU2) (Real.sqrt_le_sqrt hV2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = G * Real.sqrt (∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2) * Real.sqrt (∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2) := by
        rw [Real.sqrt_mul hG, Real.sqrt_mul hG]
        have := Real.mul_self_sqrt hG
        calc Real.sqrt G * Real.sqrt (∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2) *
              (Real.sqrt G * Real.sqrt (∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2))
            = (Real.sqrt G * Real.sqrt G) * Real.sqrt (∑ w ∈ I ×ˢ J, ‖xt w‖ ^ 2) *
                Real.sqrt (∑ w ∈ I ×ˢ J, ‖yt w‖ ^ 2) := by ring
          _ = _ := by rw [this]

theorem TENSOR_B_Gbound_nonneg (A' B' : ℕ) (ξ : ℝ) : 0 ≤ Gbound A' B' ξ := by
  unfold Gbound
  have h0 : (0 : ℝ) ≤ 2 * (A' : ℝ) + 1 := by positivity
  have h1 : 0 ≤ ∑ t ∈ Finset.Icc 1 (2 * B'), linearExpBound (2 * (A' : ℝ) + 1) (ξ * (t : ℝ)) :=
    Finset.sum_nonneg fun _ _ => LW.linearExpBound_nonneg h0 _
  linarith

theorem tensor_box_bound (A' B' : ℕ) (S : Finset (ℤ × ℤ))
    (hS : ∀ m ∈ S, |m.1| ≤ (A' : ℤ) ∧ |m.2| ≤ (B' : ℤ)) (ξ : ℝ) :
    OpBound S (fun m m' => eZ ξ (m.1 * m'.2 - m.2 * m'.1)) (Gbound A' B' ξ) :=
  TENSOR_B_main A' B' ξ (Gbound A' B' ξ) (TENSOR_B_Gbound_nonneg A' B' ξ)
    (gram_row_bound A' B' ξ) S hS

/-- `y ^ (9/10) = y * y ^ (-1/10)` for `y > 0`. -/
theorem GBOUND_rpow_nine_tenths {y : ℝ} (hy : 0 < y) :
    y ^ ((9 : ℝ) / 10) = y * y ^ (-(1 : ℝ) / 10) := by
  rw [show (9 : ℝ) / 10 = 1 + (-(1 : ℝ) / 10) by norm_num, Real.rpow_add hy, Real.rpow_one]

/-- For `y ≥ 1` and `r ≤ 9/10`, `y ^ r ≤ y * y ^ (-1/10)`. -/
theorem GBOUND_rpow_le_mul {y : ℝ} (hy : 1 ≤ y) {r : ℝ} (hr : r ≤ (9 : ℝ) / 10) :
    y ^ r ≤ y * y ^ (-(1 : ℝ) / 10) := by
  rw [← GBOUND_rpow_nine_tenths (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hy hr

/-- For `y ≥ 1` and `r ≤ 1`, `y ^ r ≤ y`. -/
theorem GBOUND_rpow_le_self {y : ℝ} (hy : 1 ≤ y) {r : ℝ} (hr : r ≤ 1) : y ^ r ≤ y := by
  calc y ^ r ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy hr
    _ = y := Real.rpow_one y

/-- The trivial bound on the Gram sum: each term is at most `2A'+1`. -/
theorem GBOUND_sum_le (A' B' : ℕ) (ξ : ℝ) :
    ∑ t ∈ Finset.Icc 1 (2 * B'), linearExpBound (2 * (A' : ℝ) + 1) (ξ * (t : ℝ)) ≤
      4 * ((A' : ℝ) * (B' : ℝ)) + 2 * (B' : ℝ) := by
  calc ∑ t ∈ Finset.Icc 1 (2 * B'), linearExpBound (2 * (A' : ℝ) + 1) (ξ * (t : ℝ))
      ≤ ∑ t ∈ Finset.Icc 1 (2 * B'), (2 * (A' : ℝ) + 1) :=
        Finset.sum_le_sum fun t _ => LW.linearExpBound_le_left _ _
    _ = 4 * ((A' : ℝ) * (B' : ℝ)) + 2 * (B' : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring

theorem Gbound_minor {K P : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P) {Y : ℕ} (hY : 1 ≤ Y) {A' B' : ℕ}
    (hA : (A' : ℝ) ≤ K * (Y : ℝ) ^ ((4 : ℝ) / 5))
    (hB : (B' : ℝ) ≤ K * (Y : ℝ) ^ ((1 : ℝ) / 2))
    (hAB : (A' : ℝ) * (B' : ℝ) ≤ K * (Y : ℝ)) {ξ : ℝ} {q : ℕ} {c : ℤ}
    (hq1 : P < (q : ℝ)) (hq2 : (q : ℝ) ≤ (Y : ℝ) / P)
    (hcop : Nat.Coprime c.natAbs q) (hξ : |ξ - (c : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    Gbound A' B' ξ ≤
      200 * K * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) := by
  have hy : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hy0 : (0 : ℝ) < (Y : ℝ) := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hP0 : (0 : ℝ) < P := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hqN : 1 ≤ q := by exact_mod_cast hqR
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hy
  have hu0 : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hy0.le _
  have hyu1 : 1 ≤ (Y : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 10) := by
    rw [← GBOUND_rpow_nine_tenths hy0]
    exact Real.one_le_rpow hy (by norm_num)
  set u : ℝ := (Y : ℝ) ^ (-(1 : ℝ) / 10) with hu_def
  set L : ℝ := Real.log (Y : ℝ) + 1 with hL_def
  have hL1 : 1 ≤ L := by linarith
  have hA2 : (A' : ℝ) ≤ K * ((Y : ℝ) * u) :=
    hA.trans (mul_le_mul_of_nonneg_left (GBOUND_rpow_le_mul hy (by norm_num)) hK0.le)
  have hB2 : (B' : ℝ) ≤ K * ((Y : ℝ) * u) :=
    hB.trans (mul_le_mul_of_nonneg_left (GBOUND_rpow_le_mul hy (by norm_num)) hK0.le)
  have hBY : (B' : ℝ) ≤ K * (Y : ℝ) :=
    hB.trans (mul_le_mul_of_nonneg_left (GBOUND_rpow_le_self hy (by norm_num)) hK0.le)
  have ha1 : 1 ≤ K * ((Y : ℝ) * u) := by nlinarith
  have hKY : (Y : ℝ) ≤ K * (Y : ℝ) := by nlinarith
  have hqY : (q : ℝ) ≤ (Y : ℝ) := hq2.trans (div_le_self hy0.le hP)
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ L := by
    rw [Real.log_mul (by norm_num) hq0.ne']
    have h1 := Real.log_le_log hq0 hqY
    have h2 := Real.log_two_lt_d9
    rw [hL_def]
    norm_num at h2
    linarith
  have hlog2q0 : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hmain := sum_Icc_linearExpBound_le hqN hcop hξ (2 * B')
    (show (0 : ℝ) ≤ 2 * (A' : ℝ) + 1 by positivity)
  push_cast at hmain
  have hT2 : 2 * (B' : ℝ) * Real.log (2 * (q : ℝ)) ≤ 2 * (K * ((Y : ℝ) * u)) * L :=
    mul_le_mul (by linarith) hlog2q hlog2q0 (by positivity)
  have hYP : (Y : ℝ) / P ≤ K * (Y : ℝ) / P := by gcongr
  have hT3 : (q : ℝ) * Real.log (2 * (q : ℝ)) ≤ K * (Y : ℝ) / P * L :=
    mul_le_mul (hq2.trans hYP) hlog2q hlog2q0 (by positivity)
  have hnum : 2 * (B' : ℝ) * (2 * (A' : ℝ) + 1) ≤ 6 * (K * (Y : ℝ)) := by nlinarith
  have hT4 : 2 * (B' : ℝ) * (2 * (A' : ℝ) + 1) / (q : ℝ) ≤ 6 * (K * (Y : ℝ)) / P * L := by
    calc 2 * (B' : ℝ) * (2 * (A' : ℝ) + 1) / (q : ℝ) ≤ 6 * (K * (Y : ℝ)) / (q : ℝ) := by
          gcongr
      _ ≤ 6 * (K * (Y : ℝ)) / P := by gcongr
      _ ≤ 6 * (K * (Y : ℝ)) / P * L := le_mul_of_one_le_right (by positivity) hL1
  have hT4' : 2 * (B' : ℝ) * (2 * (A' : ℝ) + 1) / (q : ℝ) ≤ 6 * (K * (Y : ℝ) / P * L) :=
    hT4.trans_eq (by ring)
  have hT1 : 2 * (A' : ℝ) + 1 ≤ 3 * (K * ((Y : ℝ) * u)) * L := by nlinarith
  have hR : 200 * K * (Y : ℝ) * (1 / P + u) * L =
      200 * (K * (Y : ℝ) / P * L) + 200 * (K * ((Y : ℝ) * u) * L) := by ring
  rw [hR]
  have hX1 : 0 ≤ K * (Y : ℝ) / P * L := by positivity
  have hX2 : 0 ≤ K * ((Y : ℝ) * u) * L := by positivity
  have hsplit : 9 * ((2 * (B' : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) +
      2 * (B' : ℝ) * (2 * (A' : ℝ) + 1) / (q : ℝ)) =
      9 * (2 * (B' : ℝ) * Real.log (2 * (q : ℝ))) + 9 * ((q : ℝ) * Real.log (2 * (q : ℝ))) +
        9 * (2 * (B' : ℝ) * (2 * (A' : ℝ) + 1) / (q : ℝ)) := by ring
  rw [hsplit] at hmain
  unfold Gbound
  linarith

theorem Gbound_trivial {K : ℝ} (hK : 1 ≤ K) {Y : ℕ} (hY : 1 ≤ Y) {A' B' : ℕ}
    (hA : (A' : ℝ) ≤ K * (Y : ℝ) ^ ((4 : ℝ) / 5))
    (hB : (B' : ℝ) ≤ K * (Y : ℝ) ^ ((1 : ℝ) / 2))
    (hAB : (A' : ℝ) * (B' : ℝ) ≤ K * (Y : ℝ)) (ξ : ℝ) :
    Gbound A' B' ξ ≤ 15 * K * (Y : ℝ) := by
  have hy : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hK0 : (0 : ℝ) < K := by linarith
  have hAY : (A' : ℝ) ≤ K * (Y : ℝ) :=
    hA.trans (mul_le_mul_of_nonneg_left (GBOUND_rpow_le_self hy (by norm_num)) hK0.le)
  have hBY : (B' : ℝ) ≤ K * (Y : ℝ) :=
    hB.trans (mul_le_mul_of_nonneg_left (GBOUND_rpow_le_self hy (by norm_num)) hK0.le)
  have hKY : 1 ≤ K * (Y : ℝ) := by nlinarith
  have hs := GBOUND_sum_le A' B' ξ
  unfold Gbound
  linarith

/-! ## 4. Two-dimensional lattice reduction (groups SHORT, REDUCE, LATOP) -/

/-- Dirichlet approximation with a primitive pair. -/
theorem SHORT_dirichlet_primitive (α : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ k j : ℤ, 1 ≤ k ∧ k ≤ (n : ℤ) ∧ Int.gcd k j = 1 ∧
      |(k : ℝ) * α - (j : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨j, k, hk0, hkn, hd⟩ := Real.exists_int_int_abs_mul_sub_le α hn
  have hgpos : 0 < Int.gcd k j := Int.gcd_pos_of_ne_zero_left j hk0.ne'
  obtain ⟨k', hk'⟩ := Int.gcd_dvd_left (a := k) (b := j)
  obtain ⟨j', hj'⟩ := Int.gcd_dvd_right (a := k) (b := j)
  set g : ℕ := Int.gcd k j with hg
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hgpos
  have hk'pos : 0 < k' := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  refine ⟨k', j', by omega, ?_, ?_, ?_⟩
  · nlinarith
  · have h1 : Int.gcd k j = g * Int.gcd k' j' := by
      conv_lhs => rw [hk', hj']
      rw [Int.gcd_mul_left]
      simp
    have h2 : g * Int.gcd k' j' = g * 1 := by rw [← h1, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hgpos h2
  · have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
    have hkR : (k : ℝ) = (g : ℝ) * (k' : ℝ) := by rw [hk']; push_cast; ring
    have hjR : (j : ℝ) = (g : ℝ) * (j' : ℝ) := by rw [hj']; push_cast; ring
    have hrel : (k : ℝ) * α - (j : ℝ) = (g : ℝ) * ((k' : ℝ) * α - (j' : ℝ)) := by
      rw [hkR, hjR]; ring
    rw [hrel, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (g : ℝ))] at hd
    have hnn : 0 ≤ |(k' : ℝ) * α - (j' : ℝ)| := abs_nonneg _
    nlinarith

theorem SHORT_rpow_aux (Y : ℕ) (hY : 1 ≤ Y) :
    ((Y : ℝ) ^ ((1 : ℝ) / 5) / (Y : ℝ)) ^ 2 = (Y : ℝ) ^ (-(8 : ℝ) / 5) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  rw [← Real.rpow_sub_one hYpos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
  norm_num

/-- Dirichlet + gcd reduction + Diophantine lower bound: a primitive vector whose scaled
image `(ℓ / Y, h + ℓ α)` has squared length in `[Y ^ (-8/5), 2 / Y]`. -/
theorem short_vector (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α)) :
    ∃ ℓ₁ h₁ : ℤ, Int.gcd ℓ₁ h₁ = 1 ∧
      ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2 ≤ 2 / (Y : ℝ) ∧
      (Y : ℝ) ^ (-(8 : ℝ) / 5) ≤ ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2 := by
  have hN : 0 < Nat.sqrt Y := Nat.sqrt_pos.mpr hY
  obtain ⟨k, j, hk1, hkN, hcop, hd⟩ := SHORT_dirichlet_primitive α hN
  set N := Nat.sqrt Y with hNdef
  have hNY : N * N ≤ Y := Nat.sqrt_le Y
  have hYN : Y < (N + 1) * (N + 1) := Nat.lt_succ_sqrt Y
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hNR : (N : ℝ) * (N : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hNY
  have hYNR : (Y : ℝ) < ((N : ℝ) + 1) * ((N : ℝ) + 1) := by exact_mod_cast hYN
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkNR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  have hsq : ((-(j : ℤ) : ℤ) : ℝ) + (k : ℝ) * α = (k : ℝ) * α - (j : ℝ) := by
    push_cast; ring
  refine ⟨k, -j, by rw [Int.gcd_neg]; exact hcop, ?_, ?_⟩
  · rw [hsq]
    have h1 : ((k : ℝ) / (Y : ℝ)) ^ 2 ≤ 1 / (Y : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hYpos]
      have hk2 : (k : ℝ) ^ 2 ≤ (Y : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hk2 hYpos.le]
    have h2 : ((k : ℝ) * α - (j : ℝ)) ^ 2 ≤ 1 / (Y : ℝ) := by
      have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have habs : |(k : ℝ) * α - (j : ℝ)| ^ 2 ≤ (1 / ((N : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at habs
      refine habs.trans ?_
      rw [div_pow, one_pow, one_div_le_one_div (by positivity) hYpos]
      nlinarith
    have : 2 / (Y : ℝ) = 1 / (Y : ℝ) + 1 / (Y : ℝ) := by ring
    rw [this]
    exact add_le_add h1 h2
  · rw [hsq]
    by_cases hsmall : (k : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 5)
    · -- Diophantine case
      have hknat : (k.toNat : ℝ) = (k : ℝ) := by
        have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by
          rw [Int.toNat_of_nonneg (by omega)]
        exact_mod_cast this
      have hmem : k.toNat ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
        rw [Finset.mem_Icc]
        refine ⟨by omega, ?_⟩
        apply Nat.le_floor
        rw [hknat]; exact hsmall
      have hlt := hdioph _ hmem
      rw [hknat] at hlt
      have hround : distInt ((k : ℝ) * α) ≤ |(k : ℝ) * α - (j : ℝ)| := round_le _ j
      have hlt2 : (Y : ℝ) ^ (-(7 : ℝ) / 10) < |(k : ℝ) * α - (j : ℝ)| := lt_of_lt_of_le hlt hround
      have hpos7 : 0 ≤ (Y : ℝ) ^ (-(7 : ℝ) / 10) := by positivity
      have hsq2 : ((Y : ℝ) ^ (-(7 : ℝ) / 10)) ^ 2 ≤ ((k : ℝ) * α - (j : ℝ)) ^ 2 := by
        rw [← sq_abs ((k : ℝ) * α - (j : ℝ))]
        exact pow_le_pow_left₀ hpos7 hlt2.le 2
      have hpow : ((Y : ℝ) ^ (-(7 : ℝ) / 10)) ^ 2 = (Y : ℝ) ^ (-(7 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
        norm_num
      have hmono : (Y : ℝ) ^ (-(8 : ℝ) / 5) ≤ (Y : ℝ) ^ (-(7 : ℝ) / 5) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast hY
        · norm_num
      have h0 : 0 ≤ ((k : ℝ) / (Y : ℝ)) ^ 2 := sq_nonneg _
      linarith
    · rw [not_le] at hsmall
      have hpos5 : 0 ≤ (Y : ℝ) ^ ((1 : ℝ) / 5) := by positivity
      have hdiv : (Y : ℝ) ^ ((1 : ℝ) / 5) / (Y : ℝ) ≤ (k : ℝ) / (Y : ℝ) :=
        div_le_div_of_nonneg_right hsmall.le hYpos.le
      have hsq3 : ((Y : ℝ) ^ ((1 : ℝ) / 5) / (Y : ℝ)) ^ 2 ≤ ((k : ℝ) / (Y : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      rw [SHORT_rpow_aux Y hY] at hsq3
      have h0 : 0 ≤ ((k : ℝ) * α - (j : ℝ)) ^ 2 := sq_nonneg _
      linarith

theorem REDUCE_floor_sqrt {x : ℤ} {R : ℝ} (h : (x : ℝ) ^ 2 ≤ R) :
    |x| ≤ ((⌊Real.sqrt R⌋₊ : ℕ) : ℤ) := by
  have h1 : |(x : ℝ)| ≤ Real.sqrt R := Real.abs_le_sqrt h
  have h2 : (x.natAbs : ℝ) ≤ Real.sqrt R := by
    have : (x.natAbs : ℝ) = |(x : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact h1
  have h3 : x.natAbs ≤ ⌊Real.sqrt R⌋₊ := Nat.le_floor h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

theorem REDUCE_floor_sqrt_sq {R : ℝ} (hR : 0 ≤ R) :
    ((⌊Real.sqrt R⌋₊ : ℕ) : ℝ) ^ 2 ≤ R := by
  have h1 : ((⌊Real.sqrt R⌋₊ : ℕ) : ℝ) ≤ Real.sqrt R := Nat.floor_le (Real.sqrt_nonneg R)
  calc ((⌊Real.sqrt R⌋₊ : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt R) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = R := Real.sq_sqrt hR

theorem REDUCE_le_of_sq {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem REDUCE_key {Yr u1 v1 u2 v2 : ℝ} (hYpos : 0 < Yr)
    (hdet : u1 * v2 - v1 * u2 = 1 / Yr)
    (hround : |u1 * u2 + v1 * v2| ≤ (u1 ^ 2 + v1 ^ 2) / 2)
    (hYn1 : Yr * (u1 ^ 2 + v1 ^ 2) ≤ 2) :
    Yr ^ 2 * ((u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2)) ≤ 2 := by
  have hlag : (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) =
      (u1 * u2 + v1 * v2) ^ 2 + (u1 * v2 - v1 * u2) ^ 2 := by ring
  rw [hlag, hdet]
  have hn1 : 0 ≤ u1 ^ 2 + v1 ^ 2 := by positivity
  have hsq : (u1 * u2 + v1 * v2) ^ 2 ≤ ((u1 ^ 2 + v1 ^ 2) / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hround 2
  have h1 : Yr ^ 2 * (u1 * u2 + v1 * v2) ^ 2 ≤ 1 := by
    calc Yr ^ 2 * (u1 * u2 + v1 * v2) ^ 2 ≤ Yr ^ 2 * ((u1 ^ 2 + v1 ^ 2) / 2) ^ 2 := by gcongr
      _ = (Yr * (u1 ^ 2 + v1 ^ 2)) ^ 2 / 4 := by ring
      _ ≤ 2 ^ 2 / 4 := by gcongr
      _ = 1 := by norm_num
  have h2 : Yr ^ 2 * (1 / Yr) ^ 2 = 1 := by field_simp
  nlinarith

/-- Cauchy-Schwarz in determinant form. -/
theorem REDUCE_det_sq_le (x y u v : ℝ) : (x * v - y * u) ^ 2 ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (x * u + y * v)]

theorem REDUCE_region {Yr x y : ℝ} {ℓ h : ℤ} (α : ℝ) (hYpos : 0 < Yr)
    (hx : x = (ℓ : ℝ) / Yr) (_hy : y = (h : ℝ) + (ℓ : ℝ) * α)
    (hl : |(ℓ : ℝ)| ≤ 17280 * Yr) (h1 : 1 / 16 ≤ y) (h2 : y ≤ 16) :
    x ^ 2 + y ^ 2 ≤ 17280 ^ 2 + 256 := by
  have hxa : |x| ≤ 17280 := by
    rw [hx, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos]; exact hl
  have hx2 : x ^ 2 ≤ 17280 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
  have hy2 : y ^ 2 ≤ 256 := by nlinarith
  linarith

/-- Bezout completion + size reduction (Lagrange identity) + Cramer. -/
theorem reduced_basis_box (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ) (ℓ₁ h₁ : ℤ) (hcop : Int.gcd ℓ₁ h₁ = 1)
    (hup : ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2 ≤ 2 / (Y : ℝ))
    (hlow : (Y : ℝ) ^ (-(8 : ℝ) / 5) ≤
      ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2) :
    ∃ a b c e : ℤ, a * e - b * c = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ∧
      ∀ ℓ h : ℤ, |(ℓ : ℝ)| ≤ 17280 * (Y : ℝ) → 1 / 16 ≤ (h : ℝ) + (ℓ : ℝ) * α →
        (h : ℝ) + (ℓ : ℝ) * α ≤ 16 →
        |a * ℓ + b * h| ≤ (A' : ℤ) ∧ |c * ℓ + e * h| ≤ (B' : ℤ) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  obtain ⟨Yr, hYr⟩ : ∃ r : ℝ, r = (Y : ℝ) := ⟨_, rfl⟩
  rw [← hYr] at hup hlow hYpos ⊢
  obtain ⟨u1, hu1⟩ : ∃ r : ℝ, r = (ℓ₁ : ℝ) / Yr := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ r : ℝ, r = (h₁ : ℝ) + (ℓ₁ : ℝ) * α := ⟨_, rfl⟩
  rw [← hu1, ← hv1] at hup hlow
  obtain ⟨n1, hn1⟩ : ∃ r : ℝ, r = u1 ^ 2 + v1 ^ 2 := ⟨_, rfl⟩
  rw [← hn1] at hup hlow
  have hn1pos : 0 < n1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos _) hlow
  -- Bezout completion
  obtain ⟨ℓ20, hℓ20⟩ : ∃ r : ℤ, r = -(Int.gcdB ℓ₁ h₁) := ⟨_, rfl⟩
  obtain ⟨h20, hh20⟩ : ∃ r : ℤ, r = Int.gcdA ℓ₁ h₁ := ⟨_, rfl⟩
  have hbez : ℓ₁ * h20 - h₁ * ℓ20 = 1 := by
    have := Int.gcd_eq_gcd_ab ℓ₁ h₁
    rw [hcop] at this
    rw [hℓ20, hh20]; push_cast at this; linarith
  -- size reduction
  obtain ⟨s0, hs0⟩ : ∃ r : ℝ, r = ((ℓ20 : ℝ) / Yr) * u1 + ((h20 : ℝ) + (ℓ20 : ℝ) * α) * v1 :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ r : ℤ, r = round (s0 / n1) := ⟨_, rfl⟩
  obtain ⟨ℓ2, hℓ2⟩ : ∃ r : ℤ, r = ℓ20 - m * ℓ₁ := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ r : ℤ, r = h20 - m * h₁ := ⟨_, rfl⟩
  have hdet2 : ℓ₁ * h2 - h₁ * ℓ2 = 1 := by rw [hℓ2, hh2]; linear_combination hbez
  obtain ⟨u2, hu2⟩ : ∃ r : ℝ, r = (ℓ2 : ℝ) / Yr := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ r : ℝ, r = (h2 : ℝ) + (ℓ2 : ℝ) * α := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ r : ℝ, r = u2 ^ 2 + v2 ^ 2 := ⟨_, rfl⟩
  have hdetR : u1 * v2 - v1 * u2 = 1 / Yr := by
    have h' : ((ℓ₁ * h2 - h₁ * ℓ2 : ℤ) : ℝ) = 1 := by exact_mod_cast hdet2
    push_cast at h'
    rw [hu1, hv1, hu2, hv2]
    field_simp
    linear_combination h'
  have hinner : u1 * u2 + v1 * v2 = s0 - (m : ℝ) * n1 := by
    rw [hu2, hv2, hℓ2, hh2, hs0, hn1, hu1, hv1]; push_cast; ring
  have hround : |u1 * u2 + v1 * v2| ≤ n1 / 2 := by
    rw [hinner]
    have e1 : s0 - (m : ℝ) * n1 = (s0 / n1 - m) * n1 := by field_simp
    rw [e1, abs_mul, abs_of_pos hn1pos, hm]
    have := mul_le_mul_of_nonneg_right (abs_sub_round (s0 / n1)) hn1pos.le
    linarith
  have hYn1 : Yr * n1 ≤ 2 := by rw [le_div_iff₀ hYpos] at hup; linarith
  have hkey : Yr ^ 2 * (n1 * n2) ≤ 2 := by
    rw [hn1, hn2]; rw [hn1] at hround hYn1
    exact REDUCE_key hYpos hdetR hround hYn1
  have hn2nn : 0 ≤ n2 := by rw [hn2]; positivity
  -- rpow facts
  have hp85 : 0 < Yr ^ ((8 : ℝ) / 5) := Real.rpow_pos_of_pos hYpos _
  have hn1p : 1 ≤ n1 * Yr ^ ((8 : ℝ) / 5) := by
    have hE : Yr ^ (-(8 : ℝ) / 5) = (Yr ^ ((8 : ℝ) / 5))⁻¹ := by
      rw [neg_div, Real.rpow_neg hYpos.le]
    rw [hE] at hlow
    have := mul_le_mul_of_nonneg_right hlow hp85.le
    rwa [inv_mul_cancel₀ hp85.ne'] at this
  have h45 : (Yr ^ ((4 : ℝ) / 5)) ^ 2 = Yr ^ ((8 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have h12 : (Yr ^ ((1 : ℝ) / 2)) ^ 2 = Yr := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have hY2n2 : Yr ^ 2 * n2 ≤ 2 * Yr ^ ((8 : ℝ) / 5) := by
    have hY2n2nn : 0 ≤ Yr ^ 2 * n2 := by positivity
    calc Yr ^ 2 * n2 ≤ Yr ^ 2 * n2 * (n1 * Yr ^ ((8 : ℝ) / 5)) := le_mul_of_one_le_right hY2n2nn hn1p
      _ = (Yr ^ 2 * (n1 * n2)) * Yr ^ ((8 : ℝ) / 5) := by ring
      _ ≤ 2 * Yr ^ ((8 : ℝ) / 5) := by gcongr
  have hY2n1 : Yr ^ 2 * n1 ≤ 2 * Yr := by
    calc Yr ^ 2 * n1 = Yr * (Yr * n1) := by ring
      _ ≤ Yr * 2 := by gcongr
      _ = 2 * Yr := by ring
  -- the box
  obtain ⟨RA, hRA⟩ : ∃ r : ℝ, r = Yr ^ 2 * (17280 ^ 2 + 256) * n2 := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ r : ℝ, r = Yr ^ 2 * (17280 ^ 2 + 256) * n1 := ⟨_, rfl⟩
  have hRA0 : 0 ≤ RA := by rw [hRA]; positivity
  have hRB0 : 0 ≤ RB := by rw [hRB]; positivity
  refine ⟨h2, -ℓ2, -h₁, ℓ₁, by linear_combination hdet2, ⌊Real.sqrt RA⌋₊, ⌊Real.sqrt RB⌋₊,
    ?_, ?_, ?_, ?_⟩
  · have hA2 := REDUCE_floor_sqrt_sq hRA0
    apply REDUCE_le_of_sq (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow, h45]
    calc ((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) ^ 2 ≤ RA := hA2
      _ ≤ (10 ^ 12) ^ 2 * Yr ^ ((8 : ℝ) / 5) := by
        rw [hRA]
        calc Yr ^ 2 * (17280 ^ 2 + 256) * n2 = (17280 ^ 2 + 256) * (Yr ^ 2 * n2) := by ring
          _ ≤ (17280 ^ 2 + 256) * (2 * Yr ^ ((8 : ℝ) / 5)) := by gcongr
          _ = ((17280 ^ 2 + 256) * 2) * Yr ^ ((8 : ℝ) / 5) := by ring
          _ ≤ (10 ^ 12) ^ 2 * Yr ^ ((8 : ℝ) / 5) := by gcongr; norm_num
  · have hB2 := REDUCE_floor_sqrt_sq hRB0
    apply REDUCE_le_of_sq (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow, h12]
    calc ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ) ^ 2 ≤ RB := hB2
      _ ≤ (10 ^ 12) ^ 2 * Yr := by
        rw [hRB]
        calc Yr ^ 2 * (17280 ^ 2 + 256) * n1 = (17280 ^ 2 + 256) * (Yr ^ 2 * n1) := by ring
          _ ≤ (17280 ^ 2 + 256) * (2 * Yr) := by gcongr
          _ = ((17280 ^ 2 + 256) * 2) * Yr := by ring
          _ ≤ (10 ^ 12) ^ 2 * Yr := by gcongr; norm_num
  · have hA2 := REDUCE_floor_sqrt_sq hRA0
    have hB2 := REDUCE_floor_sqrt_sq hRB0
    apply REDUCE_le_of_sq (by positivity) (by positivity)
    have hprod : RA * RB ≤ (10 ^ 12 * Yr) ^ 2 := by
      rw [hRA, hRB]
      have : Yr ^ 2 * (17280 ^ 2 + 256) * n2 * (Yr ^ 2 * (17280 ^ 2 + 256) * n1) =
          (17280 ^ 2 + 256) ^ 2 * Yr ^ 2 * (Yr ^ 2 * (n1 * n2)) := by ring
      rw [this]
      have hY2 : 0 ≤ Yr ^ 2 := by positivity
      calc (17280 ^ 2 + 256) ^ 2 * Yr ^ 2 * (Yr ^ 2 * (n1 * n2))
          ≤ (17280 ^ 2 + 256) ^ 2 * Yr ^ 2 * 2 := by gcongr
        _ = ((17280 ^ 2 + 256) ^ 2 * 2) * Yr ^ 2 := by ring
        _ ≤ (10 ^ 12) ^ 2 * Yr ^ 2 := by gcongr; norm_num
        _ = (10 ^ 12 * Yr) ^ 2 := by ring
    calc (((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) * ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ)) ^ 2
        = ((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) ^ 2 * ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ RA * RB := mul_le_mul hA2 hB2 (by positivity) hRA0
      _ ≤ (10 ^ 12 * Yr) ^ 2 := hprod
  · intro ℓ h hl hh1 hh2
    obtain ⟨x, hx⟩ : ∃ r : ℝ, r = (ℓ : ℝ) / Yr := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ r : ℝ, r = (h : ℝ) + (ℓ : ℝ) * α := ⟨_, rfl⟩
    rw [← hy] at hh1 hh2
    have hreg := REDUCE_region α hYpos hx hy hl hh1 hh2
    have hxy0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hY2 : 0 ≤ Yr ^ 2 := by positivity
    constructor
    · apply REDUCE_floor_sqrt
      have e1 : (((h2 * ℓ + -ℓ2 * h : ℤ)) : ℝ) = Yr * (x * v2 - y * u2) := by
        rw [hx, hy, hu2, hv2]; push_cast; field_simp; ring
      rw [e1, hRA]
      have hcs := REDUCE_det_sq_le x y u2 v2
      rw [← hn2] at hcs
      calc (Yr * (x * v2 - y * u2)) ^ 2 = Yr ^ 2 * (x * v2 - y * u2) ^ 2 := by ring
        _ ≤ Yr ^ 2 * ((x ^ 2 + y ^ 2) * n2) := by gcongr
        _ ≤ Yr ^ 2 * ((17280 ^ 2 + 256) * n2) := by gcongr
        _ = Yr ^ 2 * (17280 ^ 2 + 256) * n2 := by ring
    · apply REDUCE_floor_sqrt
      have e1 : (((-h₁ * ℓ + ℓ₁ * h : ℤ)) : ℝ) = Yr * (u1 * y - v1 * x) := by
        rw [hx, hy, hu1, hv1]; push_cast; field_simp; ring
      rw [e1, hRB]
      have hcs := REDUCE_det_sq_le u1 v1 x y
      rw [← hn1] at hcs
      calc (Yr * (u1 * y - v1 * x)) ^ 2 = Yr ^ 2 * (u1 * y - v1 * x) ^ 2 := by ring
        _ ≤ Yr ^ 2 * (n1 * (x ^ 2 + y ^ 2)) := by gcongr
        _ ≤ Yr ^ 2 * (n1 * (17280 ^ 2 + 256)) := by gcongr
        _ = Yr ^ 2 * (17280 ^ 2 + 256) * n1 := by ring

theorem lattice_box (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α)) :
    ∃ a b c e : ℤ, a * e - b * c = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ∧
      ∀ ℓ h : ℤ, |(ℓ : ℝ)| ≤ 17280 * (Y : ℝ) → 1 / 16 ≤ (h : ℝ) + (ℓ : ℝ) * α →
        (h : ℝ) + (ℓ : ℝ) * α ≤ 16 →
        |a * ℓ + b * h| ≤ (A' : ℤ) ∧ |c * ℓ + e * h| ≤ (B' : ℤ) := by
  obtain ⟨ℓ₁, h₁, hcop, hup, hlow⟩ := short_vector Y hY α hdioph
  exact reduced_basis_box Y hY α ℓ₁ h₁ hcop hup hlow

/-- LATOP helper: the unimodular map `(p₁, p₂) ↦ (a p₁ + b p₂, c p₁ + e p₂)` is injective. -/
theorem LATOP_unimod_injective {a b c e : ℤ} (hdet : a * e - b * c = 1) :
    Function.Injective (fun p : ℤ × ℤ => (a * p.1 + b * p.2, c * p.1 + e * p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext
  · linear_combination e * h1 - b * h2 - (p.1 - q.1) * hdet
  · linear_combination a * h2 - c * h1 - (p.2 - q.2) * hdet

/-- LATOP helper: transport an `OpBound` along a map injective on the index set. -/
theorem LATOP_opBound_of_injOn {ι κ : Type*} [DecidableEq κ] [Nonempty ι]
    (W : Finset ι) (f : ι → κ) (hf : Set.InjOn f (W : Set ι))
    (K : ι → ι → ℂ) (K' : κ → κ → ℂ) (hK : ∀ w ∈ W, ∀ w' ∈ W, K w w' = K' (f w) (f w'))
    (N : ℝ) (h : OpBound (W.image f) K' N) : OpBound W K N := by
  intro x y
  have hinv : ∀ w ∈ W, Function.invFunOn f (W : Set ι) (f w) = w :=
    fun w hw => hf.leftInvOn_invFunOn (Finset.mem_coe.mpr hw)
  have key := h (fun m => x (Function.invFunOn f (W : Set ι) m))
    (fun m => y (Function.invFunOn f (W : Set ι) m))
  rw [Finset.sum_image hf, Finset.sum_image hf, Finset.sum_image hf] at key
  have e1 : ∑ w ∈ W, ∑ w' ∈ W, star (x w) * y w' * K w w' =
      ∑ w ∈ W, ∑ w' ∈ W.image f,
        star (x (Function.invFunOn f (W : Set ι) (f w))) *
          y (Function.invFunOn f (W : Set ι) w') * K' (f w) w' := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_image hf]
    refine Finset.sum_congr rfl fun w' hw' => ?_
    rw [hinv w hw, hinv w' hw', hK w hw w' hw']
  have e2 : ∑ w ∈ W, ‖x (Function.invFunOn f (W : Set ι) (f w))‖ ^ 2 = ∑ w ∈ W, ‖x w‖ ^ 2 :=
    Finset.sum_congr rfl fun w hw => by rw [hinv w hw]
  have e3 : ∑ w ∈ W, ‖y (Function.invFunOn f (W : Set ι) (f w))‖ ^ 2 = ∑ w ∈ W, ‖y w‖ ^ 2 :=
    Finset.sum_congr rfl fun w hw => by rw [hinv w hw]
  rw [e1]
  rw [e2, e3] at key
  exact key

/-- Transfer of the box bound to a finite set embedded injectively in the region, with the
phase given by the determinant of the embedded coordinates. -/
theorem lattice_operator (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α))
    (W : Finset (ℤ × ℤ)) (κ : ℤ × ℤ → ℤ × ℤ) (hκ : Set.InjOn κ (W : Set (ℤ × ℤ)))
    (hreg : ∀ w ∈ W, |((κ w).1 : ℝ)| ≤ 17280 * (Y : ℝ) ∧
      1 / 16 ≤ ((κ w).2 : ℝ) + ((κ w).1 : ℝ) * α ∧ ((κ w).2 : ℝ) + ((κ w).1 : ℝ) * α ≤ 16)
    (n : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hn : ∀ w ∈ W, ∀ w' ∈ W, n w w' = (κ w).1 * (κ w').2 - (κ w).2 * (κ w').1) :
    ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ∧
      ∀ ξ : ℝ, OpBound W (fun w w' => eZ ξ (n w w')) (Gbound A' B' ξ) := by
  obtain ⟨a, b, c, e, hdet, A', B', hA, hB, hAB, hbox⟩ := lattice_box Y hY α hdioph
  refine ⟨A', B', hA, hB, hAB, fun ξ => ?_⟩
  set μ : ℤ × ℤ → ℤ × ℤ := fun p => (a * p.1 + b * p.2, c * p.1 + e * p.2) with hμ
  have hμinj : Function.Injective μ := LATOP_unimod_injective hdet
  have hf : Set.InjOn (fun w => μ (κ w)) (W : Set (ℤ × ℤ)) := hμinj.comp_injOn hκ
  refine LATOP_opBound_of_injOn W (fun w => μ (κ w)) hf (fun w w' => eZ ξ (n w w'))
    (fun m m' => eZ ξ (m.1 * m'.2 - m.2 * m'.1)) ?_ (Gbound A' B' ξ) ?_
  · intro w hw w' hw'
    simp only [hμ]
    rw [hn w hw w' hw']
    congr 1
    linear_combination (-((κ w).1 * (κ w').2 - (κ w).2 * (κ w').1)) * hdet
  · refine tensor_box_bound A' B' _ ?_ ξ
    intro m hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    exact hbox (κ w).1 (κ w).2 h1 h2 h3

/-! ## 5. Lattice coordinates on `W_good` (group COORDS) -/

/-- The Bezout partner `w* = (-gcdB, gcdA)`, so that `det(z, w*) = gcd = 1`. -/
def wstar (z : ℤ × ℤ) : ℤ × ℤ := (-(Int.gcdB z.1 z.2), Int.gcdA z.1 z.2)

/-- Lattice coordinates `(ℓ, h) = (det(z*, z) / d, det(z, w*))` relative to `z*`. -/
def kap (zs : ℤ × ℤ) (d : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((zs.1 * z.2 - zs.2 * z.1) / (d : ℤ), z.1 * (wstar zs).2 - z.2 * (wstar zs).1)

theorem COORDS_det_wstar (z : ℤ × ℤ) (hz : Int.gcd z.1 z.2 = 1) :
    z.1 * (wstar z).2 - z.2 * (wstar z).1 = 1 := by
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  simp only [hz, Nat.cast_one] at h
  simp only [wstar]
  linear_combination -h

theorem dvd_det_of_primitive {d : ℤ} {v z z' : ℤ × ℤ} (hv : Int.gcd v.1 v.2 = 1)
    (hz : d ∣ z.1 * v.2 - z.2 * v.1) (hz' : d ∣ z'.1 * v.2 - z'.2 * v.1) :
    d ∣ z.1 * z'.2 - z.2 * z'.1 := by
  have h1 := COORDS_det_wstar v hv
  have key : z.1 * z'.2 - z.2 * z'.1 =
      (z.1 * v.2 - z.2 * v.1) * (z'.1 * (wstar v).2 - z'.2 * (wstar v).1) -
        (z'.1 * v.2 - z'.2 * v.1) * (z.1 * (wstar v).2 - z.2 * (wstar v).1) := by
    linear_combination -(z.1 * z'.2 - z.2 * z'.1) * h1
  rw [key]
  exact dvd_sub (Dvd.dvd.mul_right hz _) (Dvd.dvd.mul_right hz' _)

theorem COORDS_mem {H M N₀ Y D d : ℕ} {s t₀ r : ℝ} {v w : ℤ × ℤ}
    (hw : w ∈ Wgood H M N₀ Y D d s t₀ r v) :
    -Wbd D Y ≤ w.1 ∧ w.1 ≤ Wbd D Y ∧ -Wbd D Y ≤ w.2 ∧ w.2 ≤ Wbd D Y ∧
    Int.gcd w.1 w.2 = 1 ∧ 1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧
    s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧ (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w)) := by
  unfold Wgood at hw
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hw
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, hg, hs1, hs2, -, -, hdv, hdio⟩ := hw
  exact ⟨a1, a2, b1, b2, hg, hs1, hs2, hdv, hdio⟩

theorem COORDS_decomp (zs w : ℤ × ℤ) (hD0 : zs.1 * (wstar zs).2 - zs.2 * (wstar zs).1 = 1) :
    w.1 = (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * zs.1 +
        (zs.1 * w.2 - zs.2 * w.1) * (wstar zs).1 ∧
    w.2 = (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * zs.2 +
        (zs.1 * w.2 - zs.2 * w.1) * (wstar zs).2 := by
  constructor
  · linear_combination (-w.1) * hD0
  · linear_combination (-w.2) * hD0

/-- Real-variable core of the region bound. -/
theorem COORDS_region_real (s τz τs τw w2 z2 ℓ h d D Y : ℝ)
    (hs : 1 ≤ s) (hsz1 : 1 ≤ s * τz) (hsz2 : s * τz ≤ 16)
    (hsw1 : 1 ≤ s * τw) (hsw2 : s * τw ≤ 16)
    (hD : 1 ≤ D) (hDd : D ≤ d) (hY : 1 ≤ Y)
    (hw2 : |w2| ≤ 520 * D * Y + 20) (hz2 : |z2| ≤ 520 * D * Y + 20)
    (hdet : ℓ * d = τz * w2 - z2 * τw)
    (hτw : τw = h * τz + ℓ * d * τs) :
    |ℓ| ≤ 17280 * Y ∧ 1 / 16 ≤ h + ℓ * (d * (τs / τz)) ∧ h + ℓ * (d * (τs / τz)) ≤ 16 := by
  have hs0 : 0 < s := by linarith
  have hτz : 0 < τz := by nlinarith
  have hτw0 : 0 < τw := by nlinarith
  have hd0 : 0 < d := by linarith
  have hτz16 : |τz| ≤ 16 := by rw [abs_of_pos hτz]; nlinarith
  have hτw16 : |τw| ≤ 16 := by rw [abs_of_pos hτw0]; nlinarith
  have hWnn : 0 ≤ 520 * D * Y + 20 := by positivity
  have hrat : h + ℓ * (d * (τs / τz)) = τw / τz := by
    rw [hτw]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hprod : |ℓ * d| ≤ 32 * (520 * D * Y + 20) := by
      rw [hdet]
      calc |τz * w2 - z2 * τw| ≤ |τz * w2| + |z2 * τw| := abs_sub _ _
        _ = |τz| * |w2| + |z2| * |τw| := by rw [abs_mul, abs_mul]
        _ ≤ 16 * (520 * D * Y + 20) + (520 * D * Y + 20) * 16 := by
            exact add_le_add (mul_le_mul hτz16 hw2 (abs_nonneg _) (by norm_num))
              (mul_le_mul hz2 hτw16 (abs_nonneg _) hWnn)
        _ = 32 * (520 * D * Y + 20) := by ring
    rw [abs_mul, abs_of_pos hd0] at hprod
    have h1 : 32 * (520 * D * Y + 20) ≤ 17280 * Y * d := by nlinarith
    have h2 : |ℓ| * d ≤ 17280 * Y * d := le_trans hprod h1
    exact le_of_mul_le_mul_right h2 hd0
  · rw [hrat, le_div_iff₀ hτz]; nlinarith
  · rw [hrat, div_le_iff₀ hτz]; nlinarith

theorem Wgood_coords {H M N₀ Y D d : ℕ} {s t₀ r : ℝ} {v : ℤ × ℤ}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1)
    {zs : ℤ × ℤ} (hzs : zs ∈ Wgood H M N₀ Y D d s t₀ r v) :
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel r zs))) ∧
    Set.InjOn (kap zs d) (Wgood H M N₀ Y D d s t₀ r v : Set (ℤ × ℤ)) ∧
    (∀ w ∈ Wgood H M N₀ Y D d s t₀ r v,
        |((kap zs d w).1 : ℝ)| ≤ 17280 * (Y : ℝ) ∧
        1 / 16 ≤ ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ∧
        ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ≤ 16) ∧
    (∀ w ∈ Wgood H M N₀ Y D d s t₀ r v, ∀ w' ∈ Wgood H M N₀ Y D d s t₀ r v,
        (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) =
          (kap zs d w).1 * (kap zs d w').2 - (kap zs d w).2 * (kap zs d w').1) := by
  have hd1 : 1 ≤ d := le_trans hD hDd
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
  have hdne : (d : ℤ) ≠ 0 := hdpos.ne'
  obtain ⟨-, -, hz2l, hz2u, hgz, -, -, hdvz, hdioz⟩ := COORDS_mem hzs
  have hD0 := COORDS_det_wstar zs hgz
  have hdvw : ∀ w ∈ Wgood H M N₀ Y D d s t₀ r v, (d : ℤ) ∣ zs.1 * w.2 - zs.2 * w.1 :=
    fun w hw => dvd_det_of_primitive hv hdvz (COORDS_mem hw).2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [← mul_assoc]
    exact hdioz l hl
  · intro w hw w' hw' heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only [kap] at e1 e2
    have hq : zs.1 * w.2 - zs.2 * w.1 = zs.1 * w'.2 - zs.2 * w'.1 := by
      rw [← Int.ediv_mul_cancel (hdvw w hw), ← Int.ediv_mul_cancel (hdvw w' hw'), e1]
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    obtain ⟨b1, b2⟩ := COORDS_decomp zs w' hD0
    refine Prod.ext ?_ ?_
    · linear_combination a1 - b1 + zs.1 * e2 + (wstar zs).1 * hq
    · linear_combination a2 - b2 + zs.2 * e2 + (wstar zs).2 * hq
  · intro w hw
    obtain ⟨-, -, hw2l, hw2u, -, hsw1, hsw2, -, -⟩ := COORDS_mem hw
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    rw [← hℓ] at a1 a2
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ a1 a2 ⊢
    generalize w.1 * (wstar zs).2 - w.2 * (wstar zs).1 = h at a1 a2 ⊢
    have hWR : ((Wbd D Y : ℤ) : ℝ) = 520 * (D : ℝ) * (Y : ℝ) + 20 := by
      simp only [Wbd]; push_cast; ring
    have habs : ∀ x : ℤ, -Wbd D Y ≤ x → x ≤ Wbd D Y →
        |(x : ℝ)| ≤ 520 * (D : ℝ) * (Y : ℝ) + 20 := by
      intro x hx1 hx2
      rw [← hWR, abs_le]
      constructor
      · have := (Int.cast_le (R := ℝ)).mpr hx1
        push_cast at this
        linarith
      · exact_mod_cast hx2
    have a1R : (w.1 : ℝ) = (h : ℝ) * zs.1 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).1 : ℝ) := by
      exact_mod_cast a1
    have a2R : (w.2 : ℝ) = (h : ℝ) * zs.2 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).2 : ℝ) := by
      exact_mod_cast a2
    have hℓR : (ℓ : ℝ) * (d : ℝ) = (zs.1 : ℝ) * w.2 - (zs.2 : ℝ) * w.1 := by
      exact_mod_cast hℓ
    have hrrel : rrel r zs = (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ)) /
        ((zs.1 : ℝ) + r * (zs.2 : ℝ)) := by
      simp only [rrel, wstar]; push_cast; ring
    rw [hrrel]
    refine COORDS_region_real s ((zs.1 : ℝ) + r * (zs.2 : ℝ))
      (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ)) ((w.1 : ℝ) + r * (w.2 : ℝ))
      (w.2 : ℝ) (zs.2 : ℝ) (ℓ : ℝ) (h : ℝ) (d : ℝ) (D : ℝ) (Y : ℝ)
      hs.1 ?_ ?_ hsw1 hsw2 (by exact_mod_cast hD) (by exact_mod_cast hDd)
      (by exact_mod_cast hY) (habs _ hw2l hw2u) (habs _ hz2l hz2u) ?_ ?_
    · exact (COORDS_mem hzs).2.2.2.2.2.1
    · exact (COORDS_mem hzs).2.2.2.2.2.2.1
    · rw [hℓR]; ring
    · rw [a1R, a2R]; ring
  · intro w hw w' hw'
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    have hℓ' := Int.ediv_mul_cancel (hdvw w' hw')
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ ⊢
    generalize (zs.1 * w'.2 - zs.2 * w'.1) / (d : ℤ) = ℓ' at hℓ' ⊢
    have key : -(w.1 * w'.2 - w.2 * w'.1) = (d : ℤ) *
        (ℓ * (w'.1 * (wstar zs).2 - w'.2 * (wstar zs).1) -
          (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * ℓ') := by
      linear_combination (w.1 * w'.2 - w.2 * w'.1) * hD0 -
        (w'.1 * (wstar zs).2 - w'.2 * (wstar zs).1) * hℓ +
        (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * hℓ'
    rw [key, Int.mul_ediv_cancel_left _ hdne]

/-! ## 6. Minor arcs (group DIRICHLET) -/

theorem DIRICHLET_Marc_measurable (P Yr : ℝ) : MeasurableSet (Marc P Yr) := by
  have hEq : Marc P Yr = Set.Icc (0 : ℝ) 1 ∩
      ⋃ q ∈ (Finset.Icc 1 ⌊P⌋₊ : Set ℕ),
        ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
          Set.Icc ((j : ℝ) / (q : ℝ) - 2 * P / Yr) ((j : ℝ) / (q : ℝ) + 2 * P / Yr) := by
    ext θ
    simp only [Marc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, abs_sub_le_iff]
    constructor
    · rintro ⟨h0, h1, q, hq, j, hj, hgcd, hle1, hle2⟩
      exact ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, hle1, hle2⟩
      exact ⟨h0, h1, q, hq, j, hj, hgcd, by linarith, by linarith⟩
  rw [hEq]
  refine measurableSet_Icc.inter ?_
  refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 ⌊P⌋₊)) fun q _ => ?_
  exact MeasurableSet.biUnion
    (Finset.countable_toSet ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter
      (fun j => Int.gcd j q = 1)))
    fun j _ => measurableSet_Icc

theorem marc_measurable (P Yr : ℝ) : MeasurableSet (marc P Yr) :=
  measurableSet_Icc.diff (DIRICHLET_Marc_measurable P Yr)

theorem marc_subset (P Yr : ℝ) : marc P Yr ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset

theorem minor_arc_dirichlet {P Yr θ v : ℝ} (hP : 1 ≤ P) (hPY : 2 * P ≤ Yr)
    (hθ : θ ∈ marc P Yr) (hv : |v| ≤ P / 2) :
    ∃ q : ℕ, ∃ c : ℤ, P < (q : ℝ) ∧ (q : ℝ) ≤ Yr / P ∧ Nat.Coprime c.natAbs q ∧
      |(θ + v / Yr) - (c : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hY0 : 0 < Yr := by linarith
  have hYP : 2 ≤ Yr / P := by rw [le_div_iff₀ hP0]; linarith
  set Q : ℕ := ⌊Yr / P⌋₊ with hQ
  have hQ2 : 2 ≤ Q := Nat.le_floor (by exact_mod_cast hYP)
  have hQpos : 0 < Q := by omega
  have hQle : (Q : ℝ) ≤ Yr / P := Nat.floor_le (by linarith)
  have hQlt : Yr / P < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (θ + v / Yr) hQpos
  have hdpos : 0 < r.den := r.pos
  have hdR : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hdpos
  have hrcast : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hrcast] at hr
  have hdQ : (r.den : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hden
  have hQ1pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  -- the approximation is within 1 / (Q + 1) < P / Yr of θ + v / Yr
  have hinvQ : 1 / ((Q : ℝ) + 1) < P / Yr := by
    rw [div_lt_div_iff₀ hQ1pos hY0]
    have := (div_lt_iff₀ hP0).mp hQlt
    linarith
  have hr' : |(θ + v / Yr) - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
    refine hr.trans ?_
    apply one_div_le_one_div_of_le hQ1pos
    have : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hdpos
    nlinarith
  have hvY : |v / Yr| ≤ P / (2 * Yr) := by
    rw [abs_div, abs_of_pos hY0, div_le_div_iff₀ hY0 (by positivity)]
    nlinarith
  refine ⟨r.den, r.num, ?_, ?_, r.reduced, ?_⟩
  · by_contra hcon'
    have hcon : (r.den : ℝ) ≤ P := not_lt.mp hcon'
    apply hθ.2
    have hθ01 := hθ.1
    have hclose : |θ - (r.num : ℝ) / (r.den : ℝ)| ≤ 2 * P / Yr := by
      have h1 : |θ - (r.num : ℝ) / (r.den : ℝ)| ≤
          |(θ + v / Yr) - (r.num : ℝ) / (r.den : ℝ)| + |v / Yr| := by
        have : θ - (r.num : ℝ) / (r.den : ℝ) =
            ((θ + v / Yr) - (r.num : ℝ) / (r.den : ℝ)) + (-(v / Yr)) := by ring
        rw [this]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have h2 : P / (2 * Yr) ≤ P / Yr := by
        apply div_le_div_of_nonneg_left hP0.le hY0; linarith
      have h3 : 2 * P / Yr = P / Yr + P / Yr := by ring
      rw [h3]
      linarith
    have hsmall : 2 * P / Yr ≤ 1 := by rw [div_le_one hY0]; exact hPY
    have hab := abs_sub_le_iff.mp (hclose.trans hsmall)
    have hlo : -1 ≤ (r.num : ℝ) / (r.den : ℝ) := by linarith [hθ01.1]
    have hhi : (r.num : ℝ) / (r.den : ℝ) ≤ 2 := by linarith [hθ01.2]
    have hlo' : -(r.den : ℝ) ≤ (r.num : ℝ) := by
      rw [le_div_iff₀ hdR] at hlo; linarith
    have hhi' : (r.num : ℝ) ≤ 2 * (r.den : ℝ) := by
      rw [div_le_iff₀ hdR] at hhi; linarith
    refine ⟨hθ01.1, hθ01.2, r.den, ?_, r.num, ?_, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hdpos, Nat.le_floor hcon⟩
    · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact_mod_cast hlo'
      · exact_mod_cast hhi'
    · rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact r.reduced
    · exact hclose
  · exact hdQ.trans hQle
  · refine hr.trans ?_
    rw [one_div_le_one_div (by positivity) (by positivity)]
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ hdR.le
    linarith

/-! ## 7. Fourier expansion of `ψ` (groups FOURIER_REPR, FOURIER_OP) -/

/-- Operator-norm transfer through `ψ(n / Yr) = ∫ 𝓕ψ(v) e(v n / Yr) dv`. -/
def PsiFourierProp (ψ : ℝ → ℝ) (Kψ : ℝ) : Prop :=
  ∀ (W : Finset (ℤ × ℤ)) (n : ℤ × ℤ → ℤ × ℤ → ℤ) (Yr θ V N₁ N₂ : ℝ),
    0 < Yr → 0 < V → 0 ≤ N₁ → 0 ≤ N₂ →
    (∀ ξ : ℝ, |ξ - θ| ≤ V / Yr → OpBound W (fun w w' => eZ ξ (n w w')) N₁) →
    (∀ ξ : ℝ, OpBound W (fun w w' => eZ ξ (n w w')) N₂) →
    OpBound W (fun w w' => ((ψ ((n w w' : ℝ) / Yr) : ℝ) : ℂ) * eZ θ (n w w'))
      (Kψ * (N₁ + N₂ / V))

theorem FOURIER_REPR_integrable_iteratedDeriv {f : ℝ → ℂ} (hd : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k f) := by
  intro k hk
  have hcont : Continuous (iteratedDeriv k f) :=
    (hd.of_le (by exact_mod_cast hk)).continuous_iteratedDeriv' k
  have hs : HasCompactSupport (iteratedDeriv k f) := by
    clear hcont
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hc
    | succ k ih =>
      simpa only [iteratedDeriv_succ] using (ih (Nat.le_of_succ_le hk)).deriv
  exact hcont.integrable_of_hasCompactSupport hs

open scoped FourierTransform in
theorem psi_fourier_repr (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ (F : ℝ → ℂ) (K : ℝ), 0 < K ∧ Continuous F ∧ (∀ v, ‖F v‖ ≤ K / (1 + v ^ 2)) ∧
      ∀ t : ℝ, ((ψ t : ℝ) : ℂ) =
        ∫ v : ℝ, F v * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((v * t : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun x => ((ψ x : ℝ) : ℂ)
  have hd : ContDiff ℝ 2 f :=
    Complex.ofRealCLM.contDiff.comp (hψ.of_le (WithTop.coe_le_coe.mpr le_top))
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -5) (b := 5))
    intro t ht
    by_contra h
    apply ht
    have h5 : 5 ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [f, hψ0 t h5]
  have hf : MeasureTheory.Integrable f := hd.continuous.integrable_of_hasCompactSupport hc
  have hfd := FOURIER_REPR_integrable_iteratedDeriv hd hc
  set K : ℝ := (∫ x, ‖f x‖) + (4 * Real.pi ^ 2)⁻¹ * (∫ x, ‖iteratedDeriv 2 f x‖) + 1 with hKdef
  have hK : 0 < K := by
    have h1 : 0 ≤ ∫ x, ‖f x‖ := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    have h2 : 0 ≤ ∫ x, ‖iteratedDeriv 2 f x‖ :=
      MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    positivity
  have hCF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hdecay : ∀ v, ‖𝓕 f v‖ ≤ K / (1 + v ^ 2) := by
    intro v
    rw [le_div_iff₀ (by positivity)]
    have := Real.one_add_sq_mul_norm_fourier_le hd hfd v
    rw [hKdef]
    linarith [mul_comm (1 + v ^ 2) ‖𝓕 f v‖]
  have hFi : MeasureTheory.Integrable (𝓕 f) := by
    apply (integrable_inv_one_add_sq.const_mul K).mono' hCF.aestronglyMeasurable
    filter_upwards with u
    rw [← div_eq_mul_inv]
    exact hdecay u
  refine ⟨𝓕 f, K, hK, hCF, hdecay, ?_⟩
  intro t
  have hinv := congrFun (hd.continuous.fourierInv_fourier_eq hf hFi) t
  change f t = _
  rw [← hinv, Real.fourierInv_eq']
  congr 1
  ext v
  rw [smul_eq_mul, mul_comm]
  congr 1
  simp only [Real.inner_apply]
  push_cast
  ring_nf

theorem FOURIER_OP_norm_eZ (θ : ℝ) (k : ℤ) : ‖eZ θ k‖ = 1 := by
  unfold eZ
  have : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ) =
      ((2 * Real.pi * θ * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem FOURIER_OP_continuous_eZ (θ Yr : ℝ) (k : ℤ) :
    Continuous fun v : ℝ => eZ (θ + v / Yr) k := by
  unfold eZ
  fun_prop

theorem FOURIER_OP_integrable_F {F : ℝ → ℂ} {K : ℝ} (hFc : Continuous F)
    (hFdecay : ∀ v, ‖F v‖ ≤ K / (1 + v ^ 2)) : MeasureTheory.Integrable F := by
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
    hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  simpa [div_eq_mul_inv] using hFdecay v

theorem FOURIER_OP_integrable_FeZ {F : ℝ → ℂ} {K : ℝ} (hFc : Continuous F)
    (hFdecay : ∀ v, ‖F v‖ ≤ K / (1 + v ^ 2)) (θ Yr : ℝ) (k : ℤ) :
    MeasureTheory.Integrable fun v => F v * eZ (θ + v / Yr) k := by
  refine MeasureTheory.Integrable.mono' (FOURIER_OP_integrable_F hFc hFdecay).norm
    (hFc.mul (FOURIER_OP_continuous_eZ θ Yr k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, FOURIER_OP_norm_eZ, mul_one]

theorem FOURIER_OP_term (ψ : ℝ → ℝ) (F : ℝ → ℂ)
    (hrepr : ∀ t : ℝ, ((ψ t : ℝ) : ℂ) =
      ∫ v : ℝ, F v * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((v * t : ℝ) : ℂ)))
    (θ Yr : ℝ) (k : ℤ) :
    ((ψ ((k : ℝ) / Yr) : ℝ) : ℂ) * eZ θ k = ∫ v : ℝ, F v * eZ (θ + v / Yr) k := by
  rw [hrepr, ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [eZ]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem FOURIER_OP_tail (V : ℝ) (hV : 0 < V) :
    ∫ v : ℝ, (Set.Iic (-V) ∪ Set.Ioi V).indicator (fun v : ℝ => (1 + v ^ 2)⁻¹) v ≤ 2 / V := by
  rw [MeasureTheory.integral_indicator (measurableSet_Iic.union measurableSet_Ioi),
    MeasureTheory.setIntegral_union _ measurableSet_Ioi
      integrable_inv_one_add_sq.integrableOn integrable_inv_one_add_sq.integrableOn]
  · rw [integral_Iic_inv_one_add_sq, integral_Ioi_inv_one_add_sq, Real.arctan_neg]
    have h1 := Real.arctan_inv_of_pos hV
    have h2 := Real.arctan_le_self (inv_nonneg.mpr hV.le)
    have h3 : 2 / V = 2 * V⁻¹ := by rw [div_eq_mul_inv]
    linarith
  · rw [Set.disjoint_left]
    intro a ha hb
    simp only [Set.mem_Iic, Set.mem_Ioi] at ha hb
    linarith

theorem psi_fourier_operator_of_repr (ψ : ℝ → ℝ) (F : ℝ → ℂ) (K : ℝ) (hK : 0 < K)
    (hFc : Continuous F) (hFdecay : ∀ v, ‖F v‖ ≤ K / (1 + v ^ 2))
    (hrepr : ∀ t : ℝ, ((ψ t : ℝ) : ℂ) =
      ∫ v : ℝ, F v * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((v * t : ℝ) : ℂ))) :
    PsiFourierProp ψ (4 * K) := by
  intro W n Yr θ V N₁ N₂ hYr hV hN₁ hN₂ h1 h2 x y
  set X : ℝ := Real.sqrt (∑ w ∈ W, ‖x w‖ ^ 2) * Real.sqrt (∑ w ∈ W, ‖y w‖ ^ 2) with hX
  have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set B : ℝ → ℂ := fun v => ∑ w ∈ W, ∑ w' ∈ W,
    star (x w) * y w' * eZ (θ + v / Yr) (n w w') with hB
  -- step 1: the sum is an integral
  have hsum : ∑ w ∈ W, ∑ w' ∈ W, star (x w) * y w' *
      (((ψ ((n w w' : ℝ) / Yr) : ℝ) : ℂ) * eZ θ (n w w')) = ∫ v : ℝ, F v * B v := by
    have hint : ∀ w w', MeasureTheory.Integrable fun v =>
        F v * (star (x w) * y w' * eZ (θ + v / Yr) (n w w')) := by
      intro w w'
      have := (FOURIER_OP_integrable_FeZ hFc hFdecay θ Yr (n w w')).const_mul
        (star (x w) * y w')
      refine this.congr (Filter.Eventually.of_forall fun v => ?_)
      simp only
      ring
    have e1 : (fun v => F v * B v) = fun v => ∑ w ∈ W, ∑ w' ∈ W,
        F v * (star (x w) * y w' * eZ (θ + v / Yr) (n w w')) := by
      funext v
      simp only [hB, Finset.mul_sum]
    rw [e1, MeasureTheory.integral_finsetSum _ (fun w _ =>
      MeasureTheory.integrable_finsetSum _ (fun w' _ => hint w w'))]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [MeasureTheory.integral_finsetSum _ (fun w' _ => hint w w')]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [FOURIER_OP_term ψ F hrepr θ Yr (n w w'), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only
    ring
  -- step 2: pointwise bound
  set S : Set ℝ := Set.Iic (-V) ∪ Set.Ioi V with hS
  set M : ℝ → ℝ := fun v => X * K * N₁ * (1 + v ^ 2)⁻¹ +
    X * K * N₂ * S.indicator (fun v : ℝ => (1 + v ^ 2)⁻¹) v with hM
  have hpt : ∀ v, ‖F v * B v‖ ≤ M v := by
    intro v
    have hg0 : 0 ≤ (1 + v ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hF : ‖F v‖ ≤ K * (1 + v ^ 2)⁻¹ := by
      simpa [div_eq_mul_inv] using hFdecay v
    have hBv2 : ‖B v‖ ≤ N₂ * X := by
      have := h2 (θ + v / Yr) x y
      rw [hX, ← mul_assoc]
      exact this
    rw [norm_mul]
    by_cases hv : v ∈ S
    · have hind : S.indicator (fun v : ℝ => (1 + v ^ 2)⁻¹) v = (1 + v ^ 2)⁻¹ :=
        Set.indicator_of_mem hv _
      simp only [hM, hind]
      have hA : ‖F v‖ * ‖B v‖ ≤ (K * (1 + v ^ 2)⁻¹) * (N₂ * X) :=
        mul_le_mul hF hBv2 (norm_nonneg _) (by positivity)
      have hC : 0 ≤ X * K * N₁ * (1 + v ^ 2)⁻¹ := by positivity
      nlinarith
    · have hind : S.indicator (fun v : ℝ => (1 + v ^ 2)⁻¹) v = 0 :=
        Set.indicator_of_notMem hv _
      simp only [hM, hind, mul_zero, add_zero]
      have hvV : |v| ≤ V := by
        simp only [hS, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, not_or, not_le] at hv
        rw [abs_le]
        constructor <;> linarith [hv.1, hv.2]
      have hBv1 : ‖B v‖ ≤ N₁ * X := by
        have hξ : |(θ + v / Yr) - θ| ≤ V / Yr := by
          rw [add_sub_cancel_left, abs_div, abs_of_pos hYr]
          exact div_le_div_of_nonneg_right hvV hYr.le
        have := h1 (θ + v / Yr) hξ x y
        rw [hX, ← mul_assoc]
        exact this
      have hA : ‖F v‖ * ‖B v‖ ≤ (K * (1 + v ^ 2)⁻¹) * (N₁ * X) :=
        mul_le_mul hF hBv1 (norm_nonneg _) (by positivity)
      nlinarith
  -- step 3: integrate
  have hMint : MeasureTheory.Integrable M := by
    refine (integrable_inv_one_add_sq.const_mul (X * K * N₁)).add ?_
    exact (integrable_inv_one_add_sq.indicator
      (measurableSet_Iic.union measurableSet_Ioi)).const_mul (X * K * N₂)
  have hMval : ∫ v : ℝ, M v ≤ X * K * N₁ * Real.pi + X * K * N₂ * (2 / V) := by
    simp only [hM]
    rw [MeasureTheory.integral_add (integrable_inv_one_add_sq.const_mul (X * K * N₁))
      ((integrable_inv_one_add_sq.indicator
        (measurableSet_Iic.union measurableSet_Ioi)).const_mul (X * K * N₂)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_univ_inv_one_add_sq]
    have := FOURIER_OP_tail V hV
    have hc : 0 ≤ X * K * N₂ := by positivity
    nlinarith
  rw [hsum]
  calc ‖∫ v : ℝ, F v * B v‖ ≤ ∫ v : ℝ, ‖F v * B v‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ, M v := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun v => norm_nonneg _) hMint
          (Filter.Eventually.of_forall hpt)
    _ ≤ X * K * N₁ * Real.pi + X * K * N₂ * (2 / V) := hMval
    _ ≤ 4 * K * (N₁ + N₂ / V) * Real.sqrt (∑ w ∈ W, ‖x w‖ ^ 2) *
          Real.sqrt (∑ w ∈ W, ‖y w‖ ^ 2) := by
        rw [mul_assoc (4 * K * (N₁ + N₂ / V)), ← hX]
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        have h1' : X * K * N₁ * Real.pi ≤ X * K * N₁ * 4 :=
          mul_le_mul_of_nonneg_left hpi (by positivity)
        have h2' : X * K * N₂ * (2 / V) ≤ X * K * N₂ * (4 / V) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (by norm_num) hV.le
        have h3' : 4 * K * (N₁ + N₂ / V) * X = X * K * N₁ * 4 + X * K * N₂ * (4 / V) := by
          ring
        linarith

theorem psi_fourier_exists (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ Kψ : ℝ, 0 < Kψ ∧ PsiFourierProp ψ Kψ := by
  obtain ⟨F, K, hK, hFc, hFd, hrepr⟩ := psi_fourier_repr ψ hψ hψ0
  exact ⟨4 * K, by positivity, psi_fourier_operator_of_repr ψ F K hK hFc hFd hrepr⟩

/-! ## 8. Parseval in `θ` (group PARSEVAL) -/

theorem PARSEVAL_A_orth (k : ℤ) :
    ∫ θ in Set.Icc (0 : ℝ) 1, eZ θ k = if k = 0 then 1 else 0 := by
  simp only [eZ]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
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

theorem PARSEVAL_A_mul_conj (θ : ℝ) (a b : ℤ) :
    eZ θ a * (starRingEnd ℂ) (eZ θ b) = eZ θ (a - b) := by
  simp only [eZ]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast
  ring

theorem PARSEVAL_A_integrable (k : ℤ) :
    MeasureTheory.Integrable (fun θ : ℝ => eZ θ k)
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hc : Continuous (fun θ : ℝ => eZ θ k) := by
    unfold eZ; fun_prop
  exact hc.integrableOn_Icc

theorem PARSEVAL_A_pt (A : Finset ℕ) (x : ℕ → ℂ) (θ : ℝ) :
    ((‖∑ a ∈ A, x a * eZ θ (a : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, (x a * (starRingEnd ℂ) (x b)) * eZ θ ((a : ℤ) - (b : ℤ)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [← PARSEVAL_A_mul_conj, map_mul]
  ring

theorem parseval_Icc (A : Finset ℕ) (x : ℕ → ℂ) :
    ∫ θ in Set.Icc (0 : ℝ) 1, ‖∑ a ∈ A, x a * eZ θ (a : ℤ)‖ ^ 2 = ∑ a ∈ A, ‖x a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [PARSEVAL_A_pt]
  rw [MeasureTheory.integral_finsetSum _ (fun a _ => MeasureTheory.integrable_finsetSum _
    (fun b _ => (PARSEVAL_A_integrable _).const_mul _))]
  push_cast
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun b _ => (PARSEVAL_A_integrable _).const_mul _)]
  simp only [MeasureTheory.integral_const_mul, PARSEVAL_A_orth, sub_eq_zero, Nat.cast_inj,
    mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, ha, ↓reduceIte]
  rw [Complex.mul_conj']

theorem PARSEVAL_B_eZ_add (θ : ℝ) (x y : ℤ) : eZ θ (x + y) = eZ θ x * eZ θ y := by
  unfold eZ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem PARSEVAL_B_eZ_star (θ : ℝ) (x : ℤ) : star (eZ θ x) = eZ θ (-x) := by
  unfold eZ
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast
  ring

theorem PARSEVAL_B_eZ_cont (k : ℤ) : Continuous (fun θ : ℝ => eZ θ k) := by
  unfold eZ
  fun_prop

theorem PARSEVAL_B_G_cont (A : Finset ℕ) (x : ℕ → ℂ) :
    Continuous (fun θ : ℝ => ∑ a ∈ A, x a * eZ θ (a : ℤ)) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (PARSEVAL_B_eZ_cont _))

theorem PARSEVAL_B_pointwise (W : Finset (ℤ × ℤ)) (A : Finset ℕ) (c : ℕ → ℝ)
    (Ω : ℕ → ℕ → ℂ) (hΩ : ∀ a ∈ A, ∀ a' ∈ A, Ω a' a = ((c a' * c a : ℝ) : ℂ))
    (φ : ℤ × ℤ → ℤ × ℤ → ℂ) (n : ℤ × ℤ → ℤ × ℤ → ℤ) (g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ) (θ : ℝ) :
    ∑ u ∈ W ×ˢ A, ∑ u' ∈ W ×ˢ A, star (g₁ u) * g₂ u' * Ω u'.2 u.2 *
        (φ u.1 u'.1 * eZ θ (n u.1 u'.1 - (u.2 : ℤ) + (u'.2 : ℤ))) =
    ∑ w ∈ W, ∑ w' ∈ W, star (∑ a ∈ A, (g₁ (w, a) * (c a : ℂ)) * eZ θ (a : ℤ)) *
        (∑ a' ∈ A, (g₂ (w', a') * (c a' : ℂ)) * eZ θ (a' : ℤ)) * (φ w w' * eZ θ (n w w')) := by
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [star_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' ha' => ?_
  rw [hΩ a ha a' ha', sub_eq_add_neg, PARSEVAL_B_eZ_add, PARSEVAL_B_eZ_add, star_mul', star_mul',
    PARSEVAL_B_eZ_star, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem PARSEVAL_B_int (k : ℤ) (K L : ℂ) (m : Set ℝ) (hm01 : m ⊆ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (fun θ : ℝ => K * (L * eZ θ k)) (MeasureTheory.volume.restrict m) :=
  ((continuous_const.mul (continuous_const.mul (PARSEVAL_B_eZ_cont k))).integrableOn_Icc).mono_set
    hm01

theorem PARSEVAL_B_swap (W : Finset (ℤ × ℤ)) (A : Finset ℕ) (Ω : ℕ → ℕ → ℂ)
    (φ : ℤ × ℤ → ℤ × ℤ → ℂ) (n : ℤ × ℤ → ℤ × ℤ → ℤ) (m : Set ℝ)
    (hm01 : m ⊆ Set.Icc (0 : ℝ) 1) (g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ) :
    ∑ u ∈ W ×ˢ A, ∑ u' ∈ W ×ˢ A, star (g₁ u) * g₂ u' * Ω u'.2 u.2 *
        (φ u.1 u'.1 * ∫ θ in m, eZ θ (n u.1 u'.1 - (u.2 : ℤ) + (u'.2 : ℤ))) =
    ∫ θ in m, ∑ u ∈ W ×ˢ A, ∑ u' ∈ W ×ˢ A, star (g₁ u) * g₂ u' * Ω u'.2 u.2 *
        (φ u.1 u'.1 * eZ θ (n u.1 u'.1 - (u.2 : ℤ) + (u'.2 : ℤ))) := by
  rw [MeasureTheory.integral_finsetSum _ (fun u _ => MeasureTheory.integrable_finsetSum _
    (fun u' _ => PARSEVAL_B_int _ _ _ m hm01))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MeasureTheory.integral_finsetSum _ (fun u' _ => PARSEVAL_B_int _ _ _ m hm01)]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

theorem PARSEVAL_B_amgm (N t X Y : ℝ) (hN : 0 ≤ N) (ht : 0 < t) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    N * Real.sqrt X * Real.sqrt Y ≤ N / 2 * t * X + N / (2 * t) * Y := by
  have ha := Real.sq_sqrt hX
  have hb := Real.sq_sqrt hY
  calc N * Real.sqrt X * Real.sqrt Y
      ≤ N * Real.sqrt X * Real.sqrt Y + N / (2 * t) * (t * Real.sqrt X - Real.sqrt Y) ^ 2 := by
        have : 0 ≤ N / (2 * t) * (t * Real.sqrt X - Real.sqrt Y) ^ 2 := by positivity
        linarith
    _ = N / 2 * t * Real.sqrt X ^ 2 + N / (2 * t) * Real.sqrt Y ^ 2 := by
        field_simp
        ring
    _ = N / 2 * t * X + N / (2 * t) * Y := by rw [ha, hb]

theorem PARSEVAL_B_energy (W : Finset (ℤ × ℤ)) (A : Finset ℕ) (c : ℕ → ℝ) (cmax : ℝ)
    (hc : ∀ a ∈ A, c a ^ 2 ≤ cmax) (g : (ℤ × ℤ) × ℕ → ℂ) :
    ∫ θ in Set.Icc (0 : ℝ) 1, ∑ w ∈ W, ‖∑ a ∈ A, (g (w, a) * (c a : ℂ)) * eZ θ (a : ℤ)‖ ^ 2 ≤
      cmax * ∑ u ∈ W ×ˢ A, ‖g u‖ ^ 2 := by
  have hint : ∀ w ∈ W, MeasureTheory.Integrable
      (fun θ : ℝ => ‖∑ a ∈ A, (g (w, a) * (c a : ℂ)) * eZ θ (a : ℤ)‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := fun w _ =>
    ((PARSEVAL_B_G_cont A (fun a => g (w, a) * (c a : ℂ))).norm.pow 2).integrableOn_Icc
  rw [MeasureTheory.integral_finsetSum _ hint]
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [parseval_Icc, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm cmax]
  exact mul_le_mul_of_nonneg_left (hc a ha) (by positivity)

theorem PARSEVAL_B_alg (N cmax S1 S2 : ℝ) (h1 : 0 < S1) (h2 : 0 < S2) :
    N / 2 * (Real.sqrt S2 / Real.sqrt S1) * (cmax * S1) +
      N / (2 * (Real.sqrt S2 / Real.sqrt S1)) * (cmax * S2) =
      N * cmax * Real.sqrt S1 * Real.sqrt S2 := by
  have hp := Real.sqrt_pos.mpr h1
  have hq := Real.sqrt_pos.mpr h2
  have e1 := Real.sq_sqrt h1.le
  have e2 := Real.sq_sqrt h2.le
  calc N / 2 * (Real.sqrt S2 / Real.sqrt S1) * (cmax * S1) +
        N / (2 * (Real.sqrt S2 / Real.sqrt S1)) * (cmax * S2)
      = N / 2 * (Real.sqrt S2 / Real.sqrt S1) * (cmax * Real.sqrt S1 ^ 2) +
        N / (2 * (Real.sqrt S2 / Real.sqrt S1)) * (cmax * Real.sqrt S2 ^ 2) := by rw [e1, e2]
    _ = N * cmax * Real.sqrt S1 * Real.sqrt S2 := by
        field_simp
        ring

theorem PARSEVAL_B_core (W : Finset (ℤ × ℤ)) (A : Finset ℕ) (c : ℕ → ℝ)
    (Ω : ℕ → ℕ → ℂ) (hΩ : ∀ a ∈ A, ∀ a' ∈ A, Ω a' a = ((c a' * c a : ℝ) : ℂ))
    (φ : ℤ × ℤ → ℤ × ℤ → ℂ) (n : ℤ × ℤ → ℤ × ℤ → ℤ) (m : Set ℝ) (hm : MeasurableSet m)
    (hm01 : m ⊆ Set.Icc (0 : ℝ) 1) (N cmax : ℝ) (hN : 0 ≤ N) (hc : ∀ a ∈ A, c a ^ 2 ≤ cmax)
    (hθ : ∀ θ ∈ m, OpBound W (fun w w' => φ w w' * eZ θ (n w w')) N)
    (g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ) (t : ℝ) (ht : 0 < t) :
    ‖∑ u ∈ W ×ˢ A, ∑ u' ∈ W ×ˢ A, star (g₁ u) * g₂ u' * Ω u'.2 u.2 *
        (φ u.1 u'.1 * ∫ θ in m, eZ θ (n u.1 u'.1 - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
      N / 2 * t * (cmax * ∑ u ∈ W ×ˢ A, ‖g₁ u‖ ^ 2) +
        N / (2 * t) * (cmax * ∑ u ∈ W ×ˢ A, ‖g₂ u‖ ^ 2) := by
  rw [PARSEVAL_B_swap W A Ω φ n m hm01 g₁ g₂]
  have hpt : (fun θ : ℝ => ∑ u ∈ W ×ˢ A, ∑ u' ∈ W ×ˢ A, star (g₁ u) * g₂ u' * Ω u'.2 u.2 *
        (φ u.1 u'.1 * eZ θ (n u.1 u'.1 - (u.2 : ℤ) + (u'.2 : ℤ)))) =
      fun θ : ℝ => ∑ w ∈ W, ∑ w' ∈ W,
        star (∑ a ∈ A, (g₁ (w, a) * (c a : ℂ)) * eZ θ (a : ℤ)) *
        (∑ a' ∈ A, (g₂ (w', a') * (c a' : ℂ)) * eZ θ (a' : ℤ)) * (φ w w' * eZ θ (n w w')) :=
    funext fun θ => PARSEVAL_B_pointwise W A c Ω hΩ φ n g₁ g₂ θ
  rw [hpt]
  set X : ℝ → ℝ := fun θ => ∑ w ∈ W, ‖∑ a ∈ A, (g₁ (w, a) * (c a : ℂ)) * eZ θ (a : ℤ)‖ ^ 2
    with hXdef
  set Y : ℝ → ℝ := fun θ => ∑ w ∈ W, ‖∑ a ∈ A, (g₂ (w, a) * (c a : ℂ)) * eZ θ (a : ℤ)‖ ^ 2
    with hYdef
  have hXc : Continuous X := continuous_finsetSum _ (fun w _ =>
    ((PARSEVAL_B_G_cont A (fun a => g₁ (w, a) * (c a : ℂ))).norm.pow 2))
  have hYc : Continuous Y := continuous_finsetSum _ (fun w _ =>
    ((PARSEVAL_B_G_cont A (fun a => g₂ (w, a) * (c a : ℂ))).norm.pow 2))
  have hX0 : ∀ θ, 0 ≤ X θ := fun θ => Finset.sum_nonneg (fun w _ => by positivity)
  have hY0 : ∀ θ, 0 ≤ Y θ := fun θ => Finset.sum_nonneg (fun w _ => by positivity)
  have hXI : ∫ θ in Set.Icc (0 : ℝ) 1, X θ ≤ cmax * ∑ u ∈ W ×ˢ A, ‖g₁ u‖ ^ 2 :=
    PARSEVAL_B_energy W A c cmax hc g₁
  have hYI : ∫ θ in Set.Icc (0 : ℝ) 1, Y θ ≤ cmax * ∑ u ∈ W ×ˢ A, ‖g₂ u‖ ^ 2 :=
    PARSEVAL_B_energy W A c cmax hc g₂
  have hA : 0 ≤ N / 2 * t := by positivity
  have hB : 0 ≤ N / (2 * t) := by positivity
  have hgc : Continuous (fun θ => N / 2 * t * X θ + N / (2 * t) * Y θ) :=
    (continuous_const.mul hXc).add (continuous_const.mul hYc)
  have hgI : MeasureTheory.IntegrableOn (fun θ => N / 2 * t * X θ + N / (2 * t) * Y θ)
      (Set.Icc (0 : ℝ) 1) := hgc.integrableOn_Icc
  have hXi : MeasureTheory.IntegrableOn X (Set.Icc (0 : ℝ) 1) := hXc.integrableOn_Icc
  have hYi : MeasureTheory.IntegrableOn Y (Set.Icc (0 : ℝ) 1) := hYc.integrableOn_Icc
  calc _ ≤ ∫ θ in m, (N / 2 * t * X θ + N / (2 * t) * Y θ) := by
        refine MeasureTheory.norm_integral_le_of_norm_le (hgI.mono_set hm01) ?_
        refine MeasureTheory.ae_restrict_of_forall_mem hm (fun θ hθm => ?_)
        have h := hθ θ hθm (fun w => ∑ a ∈ A, (g₁ (w, a) * (c a : ℂ)) * eZ θ (a : ℤ))
          (fun w => ∑ a ∈ A, (g₂ (w, a) * (c a : ℂ)) * eZ θ (a : ℤ))
        exact h.trans (PARSEVAL_B_amgm N t (X θ) (Y θ) hN ht (hX0 θ) (hY0 θ))
    _ ≤ ∫ θ in Set.Icc (0 : ℝ) 1, (N / 2 * t * X θ + N / (2 * t) * Y θ) := by
        refine MeasureTheory.setIntegral_mono_set hgI ?_ (Filter.Eventually.of_forall hm01)
        exact Filter.Eventually.of_forall (fun θ => by
          have := hX0 θ
          have := hY0 θ
          positivity)
    _ = N / 2 * t * (∫ θ in Set.Icc (0 : ℝ) 1, X θ) +
          N / (2 * t) * (∫ θ in Set.Icc (0 : ℝ) 1, Y θ) := by
        rw [MeasureTheory.integral_add (hXi.const_mul _) (hYi.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hXI hA) (mul_le_mul_of_nonneg_left hYI hB)

theorem PARSEVAL_B_zero_left (W : Finset (ℤ × ℤ)) (A : Finset ℕ) (g : (ℤ × ℤ) × ℕ → ℂ)
    (h : ∑ u ∈ W ×ˢ A, ‖g u‖ ^ 2 = 0) : ∀ u ∈ W ×ˢ A, g u = 0 := by
  intro u hu
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by positivity)).mp h u hu
  simpa using this

theorem theta_parseval_bound (W : Finset (ℤ × ℤ)) (A : Finset ℕ) (c : ℕ → ℝ)
    (Ω : ℕ → ℕ → ℂ) (hΩ : ∀ a ∈ A, ∀ a' ∈ A, Ω a' a = ((c a' * c a : ℝ) : ℂ))
    (φ : ℤ × ℤ → ℤ × ℤ → ℂ) (n : ℤ × ℤ → ℤ × ℤ → ℤ) (m : Set ℝ) (hm : MeasurableSet m)
    (hm01 : m ⊆ Set.Icc (0 : ℝ) 1) (N cmax : ℝ) (hN : 0 ≤ N) (hc : ∀ a ∈ A, c a ^ 2 ≤ cmax)
    (hθ : ∀ θ ∈ m, OpBound W (fun w w' => φ w w' * eZ θ (n w w')) N)
    (g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ) :
    ‖∑ u ∈ W ×ˢ A, ∑ u' ∈ W ×ˢ A, star (g₁ u) * g₂ u' * Ω u'.2 u.2 *
        (φ u.1 u'.1 * ∫ θ in m, eZ θ (n u.1 u'.1 - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
      N * cmax * Real.sqrt (∑ u ∈ W ×ˢ A, ‖g₁ u‖ ^ 2) *
        Real.sqrt (∑ u ∈ W ×ˢ A, ‖g₂ u‖ ^ 2) := by
  by_cases h1 : ∑ u ∈ W ×ˢ A, ‖g₁ u‖ ^ 2 = 0
  · have hz := PARSEVAL_B_zero_left W A g₁ h1
    rw [Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun u' _ => by
      rw [hz u hu]
      simp)), h1]
    simp
  by_cases h2 : ∑ u ∈ W ×ˢ A, ‖g₂ u‖ ^ 2 = 0
  · have hz := PARSEVAL_B_zero_left W A g₂ h2
    rw [Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun u' hu' => by
      rw [hz u' hu']
      simp)), h2]
    simp
  have hS1 : 0 < ∑ u ∈ W ×ˢ A, ‖g₁ u‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun u _ => by positivity) (Ne.symm h1)
  have hS2 : 0 < ∑ u ∈ W ×ˢ A, ‖g₂ u‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun u _ => by positivity) (Ne.symm h2)
  have ht : 0 < Real.sqrt (∑ u ∈ W ×ˢ A, ‖g₂ u‖ ^ 2) / Real.sqrt (∑ u ∈ W ×ˢ A, ‖g₁ u‖ ^ 2) :=
    div_pos (Real.sqrt_pos.mpr hS2) (Real.sqrt_pos.mpr hS1)
  refine (PARSEVAL_B_core W A c Ω hΩ φ n m hm hm01 N cmax hN hc hθ g₁ g₂ _ ht).trans
    (le_of_eq ?_)
  exact PARSEVAL_B_alg N cmax _ _ hS1 hS2

/-! ## 9. Moebius removal of the coprimality filter (group MOBIUS) -/

/-- MOBIUS: `∑_{e ∣ n} μ(e) = [n = 1]`, cast to `ℂ`. -/
theorem MOBIUS_sum_divisors_moebius (n : ℕ) :
    ∑ e ∈ n.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

/-- MOBIUS: the coprimality indicator as a Moebius sum over a common divisor set. -/
theorem MOBIUS_coprime_indicator {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    (ha0 : ∀ u ∈ S, a u ≠ 0) {u u' : ι} (hu : u ∈ S) :
    ∑ e ∈ S.biUnion (fun u => (a u).divisors),
        (if e ∣ a u ∧ e ∣ a u' then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) =
      if Nat.Coprime (a u) (a u') then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hE : (S.biUnion (fun u => (a u).divisors)).filter (fun e => e ∣ a u ∧ e ∣ a u') =
      (Nat.gcd (a u) (a u')).divisors := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left (ha0 u hu)⟩
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨⟨u, hu, h1, ha0 u hu⟩, h1, h2⟩
  rw [hE, MOBIUS_sum_divisors_moebius]

/-- MOBIUS: swap the Moebius expansion of the coprimality filter outside. -/
theorem MOBIUS_swap {ι : Type*} (S : Finset ι) (a : ι → ℕ) (ha0 : ∀ u ∈ S, a u ≠ 0)
    (K₁ K₂ : ι → ι → ℂ) (g₁ g₂ : ι → ℂ) :
    ∑ u ∈ S, ∑ u' ∈ S.filter (fun u' => Nat.Coprime (a u) (a u')),
        star (g₁ u) * g₂ u' * K₁ u u' * K₂ u u' =
      ∑ e ∈ S.biUnion (fun u => (a u).divisors), ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ u ∈ S, ∑ u' ∈ S, star (if e ∣ a u then g₁ u else 0) *
          (if e ∣ a u' then g₂ u' else 0) * K₁ u u' * K₂ u u' := by
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have hterm : ∀ e : ℕ, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
      (star (if e ∣ a u then g₁ u else 0) * (if e ∣ a u' then g₂ u' else 0) *
        K₁ u u' * K₂ u u') =
      (if e ∣ a u ∧ e ∣ a u' then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) *
        (star (g₁ u) * g₂ u' * K₁ u u' * K₂ u u') := by
    intro e
    by_cases h1 : e ∣ a u <;> by_cases h2 : e ∣ a u' <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hterm e), ← Finset.sum_mul,
    MOBIUS_coprime_indicator S a ha0 hu]
  split_ifs <;> simp

/-- MOBIUS: the total mass of the divisor-restricted vectors. -/
theorem MOBIUS_weight_sum {ι : Type*} (S : Finset ι) (a : ι → ℕ) (ha0 : ∀ u ∈ S, a u ≠ 0)
    (T : ℝ) (hT : ∀ u ∈ S, ((a u).divisors.card : ℝ) ≤ T) (g : ι → ℂ) :
    ∑ e ∈ S.biUnion (fun u => (a u).divisors), ∑ u ∈ S, ‖(if e ∣ a u then g u else 0)‖ ^ 2 ≤
      T * ∑ u ∈ S, ‖g u‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hfil : (S.biUnion (fun u => (a u).divisors)).filter (fun e => e ∣ a u) =
      (a u).divisors := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h, ha0 u hu⟩
    · rintro ⟨h, h0⟩
      exact ⟨⟨u, hu, h, h0⟩, h⟩
  have hsq : ∀ e : ℕ, ‖(if e ∣ a u then g u else 0)‖ ^ 2 =
      if e ∣ a u then ‖g u‖ ^ 2 else 0 := by
    intro e
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun e _ => hsq e), ← Finset.sum_filter, hfil, Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hT u hu) (sq_nonneg _)

theorem MOBIUS_norm_moebius_le_one (e : ℕ) :
    ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have hi : |(ArithmeticFunction.moebius e : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast hi

theorem coprime_filter_bound {ι : Type*} (S : Finset ι) (a : ι → ℕ) (K₁ K₂ : ι → ι → ℂ)
    (T N : ℝ) (hN : 0 ≤ N) (ha0 : ∀ u ∈ S, a u ≠ 0)
    (hT : ∀ u ∈ S, ((a u).divisors.card : ℝ) ≤ T)
    (hfull : ∀ g₁ g₂ : ι → ℂ,
      ‖∑ u ∈ S, ∑ u' ∈ S, star (g₁ u) * g₂ u' * K₁ u u' * K₂ u u'‖ ≤
        N * Real.sqrt (∑ u ∈ S, ‖g₁ u‖ ^ 2) * Real.sqrt (∑ u ∈ S, ‖g₂ u‖ ^ 2))
    (g₁ g₂ : ι → ℂ) :
    ‖∑ u ∈ S, ∑ u' ∈ S.filter (fun u' => Nat.Coprime (a u) (a u')),
        star (g₁ u) * g₂ u' * K₁ u u' * K₂ u u'‖ ≤
      T * N * Real.sqrt (∑ u ∈ S, ‖g₁ u‖ ^ 2) * Real.sqrt (∑ u ∈ S, ‖g₂ u‖ ^ 2) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨u₀, hu₀⟩
  · subst hS
    simp
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans (hT u₀ hu₀)
  rw [MOBIUS_swap S a ha0 K₁ K₂ g₁ g₂]
  set E := S.biUnion (fun u => (a u).divisors) with hE
  set X₁ : ℕ → ℝ := fun e => ∑ u ∈ S, ‖(if e ∣ a u then g₁ u else 0)‖ ^ 2 with hX₁
  set X₂ : ℕ → ℝ := fun e => ∑ u ∈ S, ‖(if e ∣ a u then g₂ u else 0)‖ ^ 2 with hX₂
  have hX₁0 : ∀ e, 0 ≤ X₁ e := fun e => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX₂0 : ∀ e, 0 ≤ X₂ e := fun e => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW₁ : ∑ e ∈ E, X₁ e ≤ T * ∑ u ∈ S, ‖g₁ u‖ ^ 2 := MOBIUS_weight_sum S a ha0 T hT g₁
  have hW₂ : ∑ e ∈ E, X₂ e ≤ T * ∑ u ∈ S, ‖g₂ u‖ ^ 2 := MOBIUS_weight_sum S a ha0 T hT g₂
  have hS₁ : 0 ≤ ∑ u ∈ S, ‖g₁ u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS₂ : 0 ≤ ∑ u ∈ S, ‖g₂ u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ e ∈ E, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ u ∈ S, ∑ u' ∈ S, star (if e ∣ a u then g₁ u else 0) *
            (if e ∣ a u' then g₂ u' else 0) * K₁ u u' * K₂ u u'‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ E, N * (Real.sqrt (X₁ e) * Real.sqrt (X₂ e)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul]
        have hB := hfull (fun u => if e ∣ a u then g₁ u else 0)
          (fun u => if e ∣ a u then g₂ u else 0)
        have hR : 0 ≤ N * (Real.sqrt (X₁ e) * Real.sqrt (X₂ e)) := by positivity
        calc _ ≤ 1 * (N * (Real.sqrt (X₁ e) * Real.sqrt (X₂ e))) := by
              refine mul_le_mul (MOBIUS_norm_moebius_le_one e) ?_ (norm_nonneg _) zero_le_one
              rw [← mul_assoc]
              exact hB
          _ = _ := one_mul _
    _ = N * ∑ e ∈ E, Real.sqrt (X₁ e) * Real.sqrt (X₂ e) := by rw [Finset.mul_sum]
    _ ≤ N * (Real.sqrt (∑ e ∈ E, X₁ e) * Real.sqrt (∑ e ∈ E, X₂ e)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le E hX₁0 hX₂0) hN
    _ ≤ N * (Real.sqrt (T * ∑ u ∈ S, ‖g₁ u‖ ^ 2) * Real.sqrt (T * ∑ u ∈ S, ‖g₂ u‖ ^ 2)) := by
        gcongr
    _ = T * N * Real.sqrt (∑ u ∈ S, ‖g₁ u‖ ^ 2) * Real.sqrt (∑ u ∈ S, ‖g₂ u‖ ^ 2) := by
        rw [Real.sqrt_mul hT0, Real.sqrt_mul hT0]
        have hTT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0
        linear_combination (N * Real.sqrt (∑ u ∈ S, ‖g₁ u‖ ^ 2) *
          Real.sqrt (∑ u ∈ S, ‖g₂ u‖ ^ 2)) * hTT

/-! ## 10. Arithmetic parameters (groups VJ, ADPARAMS) -/

theorem VJ_one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

open Classical in
theorem VJ_sum_inv_primes_quad_ge {x : ℝ} (hx : (10 : ℝ) ^ 16 ≤ x) :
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
theorem VJ_sum_inv_primes_exp_interval_ge {T : ℝ} (hT : 40 ≤ T) :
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
      (VJ_sum_inv_primes_quad_ge hx16)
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

theorem VJ_primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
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
theorem VJ_Vj_lower {H j : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hjB : j < BB ε H)
    (hT40 : 40 ≤ LL H ^ (ε / 8)) (hExpH : 2 * LL H ^ (1 / 2 - ε / 8) ≤ LL H)
    (hHsub : 2 * LL H * Real.exp (-(LL H ^ (ε / 8))) ≤ 1 / 120) :
    (1 : ℝ) / 30 ≤ Vj ε H j := by
  have hL : (1 : ℝ) < LL H := VJ_one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < LL H := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hjB' : j < ⌊(1 / 2 - ε / 4) * Real.log (LL H) / Real.log 2⌋₊ := hjB
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hLe : 0 ≤ LL H ^ (ε / 8) := Real.rpow_nonneg hLpos.le _
  have hT1 : LL H ^ (ε / 8) ≤ (2 : ℝ) ^ j * LL H ^ (ε / 8) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h2j_ge1 hLe
  have hT_ge : 40 ≤ (2 : ℝ) ^ j * LL H ^ (ε / 8) := by linarith
  have h2j_le : (2 : ℝ) ^ j ≤ LL H ^ (1 / 2 - ε / 4) := by
    have hj_le : (j : ℝ) ≤ (1 / 2 - ε / 4) * Real.log (LL H) / Real.log 2 := by
      have hlt : (j : ℝ) < (⌊(1 / 2 - ε / 4) * Real.log (LL H) / Real.log 2⌋₊ : ℝ) := by
        exact_mod_cast hjB'
      have hfl := Nat.floor_le (a := (1 / 2 - ε / 4) * Real.log (LL H) / Real.log 2)
        (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL.le)) hlog2_pos.le)
      linarith
    have h1 : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have h2 : LL H ^ (1 / 2 - ε / 4) = Real.exp ((1 / 2 - ε / 4) * Real.log (LL H)) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    rw [h1, h2]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hj_le)
  have h2T_le : 2 * ((2 : ℝ) ^ j * LL H ^ (ε / 8)) ≤ LL H := by
    have hmul : 2 * ((2 : ℝ) ^ j * LL H ^ (ε / 8)) ≤
        2 * (LL H ^ (1 / 2 - ε / 4) * LL H ^ (ε / 8)) := by
      nlinarith [mul_le_mul_of_nonneg_right h2j_le hLe]
    rw [← Real.rpow_add hLpos] at hmul
    have hexp_eq : (1 : ℝ) / 2 - ε / 4 + ε / 8 = 1 / 2 - ε / 8 := by ring
    rw [hexp_eq] at hmul
    linarith
  have hexpL : Real.exp (LL H) = (H : ℝ) := Real.exp_log hHpos
  have hexp2T_le_H : Real.exp (2 * ((2 : ℝ) ^ j * LL H ^ (ε / 8))) ≤ (H : ℝ) := by
    rw [← hexpL]; exact Real.exp_le_exp.mpr h2T_le
  set T : ℝ := (2 : ℝ) ^ j * LL H ^ (ε / 8) with hTdef
  set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
    (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) with hFull
  set Hbad : Finset ℕ := H.primeFactors.filter (fun p : ℕ => Real.exp T < (p : ℝ)) with hHbad
  have hFsub : Full ⊆ Pj ε H j ∪ Hbad := by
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
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, ?_⟩)
      exact ⟨hpr, hdvd, hgt, hp_le_exp⟩
  have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
    have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-(LL H ^ (ε / 8))) := by
      intro p hp
      have hgt := (Finset.mem_filter.mp hp).2
      have hge : Real.exp (LL H ^ (ε / 8)) < (p : ℝ) := by
        have h1 : Real.exp (LL H ^ (ε / 8)) ≤ Real.exp T := Real.exp_le_exp.mpr hT1
        linarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hge.le
    calc
      ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ Hbad, Real.exp (-(LL H ^ (ε / 8))) := Finset.sum_le_sum hterm
      _ = (Hbad.card : ℝ) * Real.exp (-(LL H ^ (ε / 8))) := by simp
      _ ≤ (H.primeFactors.card : ℝ) * Real.exp (-(LL H ^ (ε / 8))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ ≤ (2 * LL H) * Real.exp (-(LL H ^ (ε / 8))) :=
            mul_le_mul_of_nonneg_right (VJ_primeFactors_card_le_two_log (by omega)) (by positivity)
      _ ≤ 1 / 120 := hHsub
  have hF_ge : (1 : ℝ) / 24 ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
    VJ_sum_inv_primes_exp_interval_ge hT_ge
  have hF_le : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤
      Vj ε H j + ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) := by
    have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Pj ε H j ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
    have hunion := Finset.sum_union_inter (s₁ := Pj ε H j) (s₂ := Hbad)
      (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    have hinter : 0 ≤ ∑ p ∈ Pj ε H j ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hVj : Vj ε H j = ∑ p ∈ Pj ε H j, (1 : ℝ) / (p : ℝ) := rfl
    linarith
  linarith


theorem VJ_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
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

theorem VV_lower {ε : ℝ} {H k : ℕ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Jp : Finset ℕ} (hJp : Jp ∈ (Finset.range (BB ε H)).powersetCard k)
    (hT40 : 40 ≤ LL H ^ (ε / 8)) (hExpH : 2 * LL H ^ (1 / 2 - ε / 8) ≤ LL H)
    (hHsub : 2 * LL H * Real.exp (-(LL H ^ (ε / 8))) ≤ 1 / 120) :
    ((1 : ℝ) / 30) ^ k ≤ VV ε H Jp := by
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hper : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj ε H j := fun j hj =>
    VJ_Vj_lower hH hε0 hε1 (Finset.mem_range.mp (hJp_sub hj)) hT40 hExpH hHsub
  calc ((1 : ℝ) / 30) ^ k = ∏ _j ∈ Jp, ((1 : ℝ) / 30) := by rw [Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, Vj ε H j := VJ_prod_le_prod_nonneg (fun _ _ => by positivity) hper
    _ = VV ε H Jp := rfl

theorem ADPARAMS_prime_dvd_prod {s : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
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

theorem ADPARAMS_sqfree_prod (s : Finset ℕ) (f : ℕ → ℕ) (hprime : ∀ i ∈ s, (f i).Prime)
    (hinj : Set.InjOn f (s : Set ℕ)) :
    Squarefree (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i).primeFactors = s.image f ∧
      (∏ i ∈ s, f i).divisors.card = 2 ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ℕ) :=
      hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s, hcard_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := ADPARAMS_prime_dvd_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert, Finset.card_insert_of_notMem ha]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_, ?_⟩
    · rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
      ext x; simp
    · rw [Nat.Coprime.card_divisors_mul hcop, hpa.divisors, hcard_s,
        Finset.card_pair hpa.one_lt.ne, pow_succ]
      ring

theorem ADPARAMS_inInt_disjoint {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂)
    (h1 : Real.exp ((2 : ℝ) ^ j₁ * LL H ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₁ * LL H ^ (ε / 8))))
    (h2 : Real.exp ((2 : ℝ) ^ j₂ * LL H ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₂ * LL H ^ (ε / 8)))) :
    False := by
  have hL0 : 0 ≤ LL H := by
    unfold LL
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hLeps : 0 ≤ LL H ^ (ε / 8) := Real.rpow_nonneg hL0 _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := by
      have : j₁ + 1 ≤ j₂ := hlt
      calc (2 : ℝ) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ (j₁ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₁ * LL H ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₂ * LL H ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps
      linarith
    linarith [h1.2, h2.1, hexp]
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ j₁ := by
      have : j₂ + 1 ≤ j₁ := hgt
      calc (2 : ℝ) * (2 : ℝ) ^ j₂ = (2 : ℝ) ^ (j₂ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₁ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₂ * LL H ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₁ * LL H ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps
      linarith
    linarith [h2.2, h1.1, hexp]

theorem ADPARAMS_tendsto (s c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => x ^ s * Real.exp (-(x ^ c))) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / c) 1 one_pos).comp
    (tendsto_rpow_atTop hc)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  have hcs : c * (s / c) = s := by field_simp
  show (x ^ c) ^ (s / c) * Real.exp (-1 * x ^ c) = x ^ s * Real.exp (-(x ^ c))
  rw [← Real.rpow_mul hx, hcs, neg_one_mul]

theorem Ad_facts {ε : ℝ} {H k : ℕ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k)
    {Jp : Finset ℕ} (hJp : Jp ∈ (Finset.range (BB ε H)).powersetCard k)
    (hT40 : 40 ≤ LL H ^ (ε / 8)) (hExpH : 2 * LL H ^ (1 / 2 - ε / 8) ≤ LL H)
    (hHsub : 2 * LL H * Real.exp (-(LL H ^ (ε / 8))) ≤ 1 / 120)
    {Y d : ℕ} (hY : 1 ≤ Y) (a : ℕ) (ha : a ∈ Ad ε H Jp Y d) :
    a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧ 0 ≤ mwt ε H Jp a ∧
      mwt ε H Jp a ≤ 30 ^ k / (Y : ℝ) := by
  classical
  have haY : a ∈ AY ε H Jp Y := (Finset.mem_filter.mp ha).1
  unfold AY at haY
  obtain ⟨haIcc, hact⟩ := Finset.mem_filter.mp haY
  obtain ⟨f, hf, ha_eq⟩ := hact
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact ADPARAMS_inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, _hpf, hdiv⟩ := ADPARAMS_sqfree_prod Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hdiv
  have hcard : Jp.card = k := (Finset.mem_powersetCard.mp hJp).2
  have hV := VV_lower hH hε0 hε1 hJp hT40 hExpH hHsub
  have hVpos : 0 < VV ε H Jp := lt_of_lt_of_le (by positivity) hV
  have hYa : Y ≤ a := (Finset.mem_Icc.mp haIcc).1
  have hprod : (a : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) := by
    calc (a : ℝ) = ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.prod_primeFactors_of_squarefree hsq]
      _ = ∏ p ∈ a.primeFactors, (p : ℝ) := by push_cast; rfl
      _ ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => by linarith)
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYa' : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast hYa
  have hPpos : 0 < ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) := by linarith
  refine ⟨hsq.ne_zero, ?_, ?_, ?_⟩
  · rw [hdiv, hcard]
    push_cast
    exact le_refl _
  · unfold mwt
    exact (one_div_pos.mpr (mul_pos hVpos hPpos)).le
  · unfold mwt
    rw [div_le_div_iff₀ (mul_pos hVpos hPpos) (by linarith)]
    have h30 : (1 : ℝ) ≤ 30 ^ k * VV ε H Jp := by
      calc (1 : ℝ) = 30 ^ k * (1 / 30) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ 30 ^ k * VV ε H Jp := mul_le_mul_of_nonneg_left hV (by positivity)
    have h3 : (Y : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) := le_trans hYa' hprod
    have h4 := mul_le_mul h30 h3 (by linarith) (by linarith)
    linarith [h4]

theorem params_exist {ε A₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA₀ : 0 < A₀) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      40 ≤ LL H ^ (ε / 8) ∧
      2 * LL H ^ (1 / 2 - ε / 8) ≤ LL H ∧
      2 * LL H * Real.exp (-(LL H ^ (ε / 8))) ≤ 1 / 120 ∧
      1 ≤ LL H ^ A₀ ∧
      2 * LL H ^ A₀ ≤ Real.exp (LL H ^ (ε / 8)) / 4 := by
  have hc : 0 < ε / 8 := by linarith
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      40 ≤ x ^ (ε / 8) ∧ 2 * x ^ (1 / 2 - ε / 8) ≤ x ∧
      2 * x * Real.exp (-(x ^ (ε / 8))) ≤ 1 / 120 ∧ 1 ≤ x ^ A₀ ∧
      2 * x ^ A₀ ≤ Real.exp (x ^ (ε / 8)) / 4 := by
    have e1 : ∀ᶠ x : ℝ in Filter.atTop, 40 ≤ x ^ (ε / 8) :=
      (tendsto_rpow_atTop hc).eventually_ge_atTop 40
    have e2 : ∀ᶠ x : ℝ in Filter.atTop, (4 : ℝ) ≤ x := Filter.eventually_ge_atTop 4
    have e3 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (1 : ℝ) * Real.exp (-(x ^ (ε / 8))) < 1 / 240 :=
      (ADPARAMS_tendsto 1 (ε / 8) hc).eventually (gt_mem_nhds (by norm_num))
    have e4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ A₀ * Real.exp (-(x ^ (ε / 8))) < 1 / 8 :=
      (ADPARAMS_tendsto A₀ (ε / 8) hc).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
    have hx0 : 0 ≤ x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hE : 0 < Real.exp (x ^ (ε / 8)) := Real.exp_pos _
    have hEE : Real.exp (-(x ^ (ε / 8))) * Real.exp (x ^ (ε / 8)) = 1 := by
      rw [← Real.exp_add]; simp
    refine ⟨h1, ?_, ?_, Real.one_le_rpow hx1 hA₀.le, ?_⟩
    · have hs : x ^ (1 / 2 - ε / 8) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hsq : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
      have h2s : 2 ≤ Real.sqrt x := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← h4]
        exact Real.sqrt_le_sqrt h2
      have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
      nlinarith
    · rw [Real.rpow_one] at h3
      nlinarith
    · have heq : x ^ A₀ = x ^ A₀ * Real.exp (-(x ^ (ε / 8))) * Real.exp (x ^ (ε / 8)) := by
        rw [mul_assoc, hEE, mul_one]
      have hm := mul_lt_mul_of_pos_right h4 hE
      linarith
  have hL : Filter.Tendsto (fun H : ℕ => LL H) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL.eventually hev)
  exact ⟨max N 4, le_max_right _ _, fun H hH => hN H (le_trans (le_max_left _ _) hH)⟩

/-! ## 11. Assembly -/

/-- For every minor-arc `θ`, the `W_good` kernel `ψ(n / Y) e(θ n)` has operator norm
`≪ Y (L ^ (-A₀) + Y ^ (-1/10)) (log Y + 1)`. -/
theorem W_theta_operator_bound (ψ : ℝ → ℝ) {Kψ : ℝ} (hKψ0 : 0 < Kψ)
    (hKψ : PsiFourierProp ψ Kψ)
    {H M N₀ Y D d : ℕ} {s t₀ r P : ℝ} {v : ℤ × ℤ}
    (hY : 1 ≤ Y) (hP : 1 ≤ P) (hPY : 2 * P ≤ (Y : ℝ)) (hD : 1 ≤ D) (hDd : D ≤ d)
    (hs : s ∈ Set.Icc (1 : ℝ) 16) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1)
    (θ : ℝ) (hθ : θ ∈ marc P (Y : ℝ)) :
    OpBound (Wgood H M N₀ Y D d s t₀ r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := by
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hPpos : (0 : ℝ) < P := by linarith
  rcases (Wgood H M N₀ Y D d s t₀ r v).eq_empty_or_nonempty with hWe | ⟨zs, hzs⟩
  · exact OpBound.of_empty hWe _ _
  obtain ⟨hdioph, hinj, hreg, hnform⟩ := Wgood_coords (H := H) (M := M) (N₀ := N₀) (t₀ := t₀)
    hY hD hDd hs hr hv hzs
  obtain ⟨A', B', hA', hB', hAB', hop⟩ := lattice_operator Y hY ((d : ℝ) * rrel r zs) hdioph
    (Wgood H M N₀ Y D d s t₀ r v) (kap zs d) hinj hreg
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) hnform
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / P := one_div_pos.mpr hPpos
  have hP0 : P ≠ 0 := hPpos.ne'
  have hEnn : 0 ≤ 200 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hN1 : ∀ ξ : ℝ, |ξ - θ| ≤ (P / 2) / (Y : ℝ) →
      OpBound (Wgood H M N₀ Y D d s t₀ r v)
        (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
        (200 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) := by
    intro ξ hξ
    have hv' : |(ξ - θ) * (Y : ℝ)| ≤ P / 2 := by
      rw [abs_mul, abs_of_pos hYpos]
      rw [le_div_iff₀ hYpos] at hξ
      exact hξ
    obtain ⟨q, c, hq1, hq2, hcop, happrox⟩ := minor_arc_dirichlet hP hPY hθ hv'
    have hξeq : θ + (ξ - θ) * (Y : ℝ) / (Y : ℝ) = ξ := by
      rw [mul_div_assoc, div_self hYpos.ne', mul_one]
      ring
    rw [hξeq] at happrox
    exact (hop ξ).mono
      (Gbound_minor (K := 10 ^ 12) (by norm_num) hP hY hA' hB' hAB' hq1 hq2 hcop happrox)
  have hN2 : ∀ ξ : ℝ, OpBound (Wgood H M N₀ Y D d s t₀ r v)
      (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))) (15 * 10 ^ 12 * (Y : ℝ)) :=
    fun ξ => (hop ξ).mono (Gbound_trivial (K := 10 ^ 12) (by norm_num) hY hA' hB' hAB' ξ)
  have hmain := hKψ (Wgood H M N₀ Y D d s t₀ r v)
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) (Y : ℝ) θ (P / 2)
    (200 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))
    (15 * 10 ^ 12 * (Y : ℝ)) hYpos (by linarith) hEnn (by positivity) hN1 hN2
  refine hmain.mono ?_
  refine mul_le_mul_of_nonneg_left ?_ hKψ0.le
  have key : 1 / P ≤ (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) := by
    nlinarith [mul_nonneg hinvP.le hl, mul_nonneg hy hl]
  have hdiv : 15 * 10 ^ 12 * (Y : ℝ) / (P / 2) = 30 * 10 ^ 12 * (Y : ℝ) * (1 / P) := by
    field_simp
    ring
  rw [hdiv]
  have hYP := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 30 * 10 ^ 12 * (Y : ℝ))
  linarith [hYP]

theorem Hrel_eq (ψ : ℝ → ℝ) (P : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    Hrel ψ P Y u a b = ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      ∫ θ in marc P (Y : ℝ), eZ θ (u - (b : ℤ) + (a : ℤ)) := rfl

set_option maxHeartbeats 1000000 in
theorem mainProp_holds : MainProp := by
  intro ε hε0 hε1 A₀ hA₀ k hk η _hη _hη0 hη01 ψ hψ _hψ1 hψ0 _hψeven _hψ01
  obtain ⟨Kψ, hKψ0, hKψ⟩ := psi_fourier_exists ψ hψ hψ0
  obtain ⟨H₀, hH₀4, hpar⟩ := params_exist hε0 hε1 hA₀
  refine ⟨2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ,
    mul_pos (mul_pos (mul_pos (mul_pos (pow_pos two_pos k) (pow_pos (by norm_num) k))
      (by norm_num)) (by norm_num)) hKψ0, H₀, hH₀4, ?_⟩
  intro H hH _hEven Jp hJp _hsep M N₀ Y D _hM _hN₀ _hMN hY hYlow _hYup _hHY _hAY hD _hDlow
    _hDup s hs t₀ _ht₀ r hr d _hd hDd _hd2 v hv g₁ g₂
  simp only [Hrel_eq]
  obtain ⟨hT40, hExpH, hHsub, hP1, hPY⟩ := hpar H hH
  have hH4 : 4 ≤ H := le_trans hH₀4 hH
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hL0 : 0 ≤ LL H := by
    unfold LL
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hPY' : 2 * LL H ^ A₀ ≤ (Y : ℝ) := by linarith
  have hPpos : 0 < LL H ^ A₀ := by linarith
  have hAf : ∀ a ∈ Ad ε H Jp Y d, a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧
      0 ≤ mwt ε H Jp a ∧ mwt ε H Jp a ≤ 30 ^ k / (Y : ℝ) := fun a ha =>
    Ad_facts hH4 hε0 hε1 hk hJp hT40 hExpH hHsub hY a ha
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / LL H ^ A₀ := one_div_pos.mpr hPpos
  have hN0 : 0 ≤ Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1)) :=
    mul_nonneg hKψ0.le (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hθ : ∀ θ ∈ marc (LL H ^ A₀) (Y : ℝ), OpBound (Wgood H M N₀ Y D d s t₀ r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := fun θ hθ =>
    W_theta_operator_bound ψ hKψ0 hKψ (H := H) (M := M) (N₀ := N₀) (t₀ := t₀)
      hY hP1 hPY' hD hDd hs hr hv θ hθ
  have hω : ∀ a ∈ Ad ε H Jp Y d, ∀ a' ∈ Ad ε H Jp Y d,
      ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt ε H Jp a' * mwt ε H Jp a)) : ℂ) =
        (((η ((a' : ℝ) / (Y : ℝ)) * Real.sqrt (mwt ε H Jp a')) *
          (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt ε H Jp a)) : ℝ) : ℂ) := by
    intro a _ha a' ha'
    rw [Real.sqrt_mul (hAf a' ha').2.2.1]
    push_cast
    ring
  have hc : ∀ a ∈ Ad ε H Jp Y d,
      (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt ε H Jp a)) ^ 2 ≤ 30 ^ k / (Y : ℝ) := by
    intro a ha
    have h1 := hAf a ha
    have hη := hη01 ((a : ℝ) / (Y : ℝ))
    rw [mul_pow, Real.sq_sqrt h1.2.2.1]
    have hη2 : η ((a : ℝ) / (Y : ℝ)) ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    nlinarith [mul_le_mul_of_nonneg_right hη2 h1.2.2.1, h1.2.2.2]
  have hfull : ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
      ‖∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad ε H Jp Y d,
          ∑ u' ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad ε H Jp Y d,
          star (g₁ u) * g₂ u' *
            ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
              Real.sqrt (mwt ε H Jp u'.2 * mwt ε H Jp u.2)) : ℂ) *
            (((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
                eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
        Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ)) *
          Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad ε H Jp Y d, ‖g₁ u‖ ^ 2) *
          Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad ε H Jp Y d, ‖g₂ u‖ ^ 2) :=
    fun g₁ g₂ => theta_parseval_bound (Wgood H M N₀ Y D d s t₀ r v) (Ad ε H Jp Y d)
      (fun a => η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt ε H Jp a))
      (fun a' a => ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt ε H Jp a' * mwt ε H Jp a)) : ℂ)) hω
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
      (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))
      (marc (LL H ^ A₀) (Y : ℝ)) (marc_measurable _ _) (marc_subset _ _) _ (30 ^ k / (Y : ℝ))
      hN0 hc hθ g₁ g₂
  have hmob := coprime_filter_bound (Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad ε H Jp Y d)
    (fun u => u.2)
    (fun u u' => ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
      Real.sqrt (mwt ε H Jp u'.2 * mwt ε H Jp u.2)) : ℂ))
    (fun u u' => ((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
        eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))
    (2 ^ k) _ (mul_nonneg hN0 (by positivity))
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).1)
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).2.1)
    hfull g₁ g₂
  have hPinv : LL H ^ (-A₀) = 1 / LL H ^ A₀ := by
    rw [Real.rpow_neg hL0, one_div]
  have hY0 : (Y : ℝ) ≠ 0 := hYpos.ne'
  have hP0 : LL H ^ A₀ ≠ 0 := hPpos.ne'
  have hconst : (2 : ℝ) ^ k * (Kψ * (230 * 10 ^ 12 * (Y : ℝ) *
      (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ))) =
      2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1) := by
    rw [hPinv, div_eq_mul_inv (30 ^ k : ℝ) (Y : ℝ)]
    have hYY : (Y : ℝ) * (Y : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hY0
    linear_combination (2 ^ k * Kψ * 230 * 10 ^ 12 * 30 ^ k *
      ((1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))) * hYY
  rw [hconst] at hmob
  exact hmob
end

end ChowlaRUON

/-- Bridge: the frozen statement is definitionally the def-based `MainProp`. -/
theorem ChowlaRUON.bridge : (by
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
              Real.sqrt (∑ u' ∈ W_good ×ˢ A_d, ‖g₂ u'‖ ^ 2)) ↔ ChowlaRUON.MainProp :=
  Iff.rfl

/-- The frozen target, proved from the def-based form via the definitional bridge. -/
theorem Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm : (by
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
              Real.sqrt (∑ u' ∈ W_good ×ˢ A_d, ‖g₂ u'‖ ^ 2)) := by
  exact ChowlaRUON.bridge.mpr ChowlaRUON.mainProp_holds
