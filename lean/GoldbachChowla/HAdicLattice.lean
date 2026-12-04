import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# H-adic Sublattice and Reduced Basis Geometry

Machine-checked algebraic and modular identities for the $H$-adic sublattice $\Lambda_\alpha$,
its reduced basis $\widetilde{G}_H$, transported completion parameters, returning prime
congruences, and residue-class fiber decomposition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GoldbachChowla

/-- Cofactor equation determinant identity: if `b * (H - m * n) = a * (H - r * s)` over `ℤ`,
then `b * m * n - a * r * s = H * (b - a)` and in particular `H` divides `b * m * n - a * r * s`. -/
theorem goldbach_cofactor_eq_det {a b H m n r s : ℤ}
    (h : b * (H - m * n) = a * (H - r * s)) :
    b * m * n - a * r * s = H * (b - a) ∧ H ∣ (b * m * n - a * r * s) := by
  have h1 : b * m * n - a * r * s = H * (b - a) := by
    linear_combination -h
  exact ⟨h1, ⟨b - a, h1⟩⟩

/-- Exact zero cross-fiber determinant divisibility on $\Lambda_\alpha$:
if `v₁, v₂ ∈ ℤ × ℤ` both lie on the $\alpha$-fiber modulo `H`, then `H` divides their
`2 × 2` determinant `v₁.1 * v₂.2 - v₁.2 * v₂.1`. -/
theorem lambda_alpha_det_dvd {H α : ℤ} {v₁ v₂ : ℤ × ℤ}
    (h₁ : H ∣ (v₁.2 - α * v₁.1)) (h₂ : H ∣ (v₂.2 - α * v₂.1)) :
    H ∣ (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  refine ⟨v₁.1 * k₂ - k₁ * v₂.1, ?_⟩
  linear_combination v₁.1 * hk₂ - v₂.1 * hk₁

/-- Reduced basis determinant and fiber membership for $\Lambda_\alpha$:
given `y = α * x + H * z`, Bézout relation `z * x₀ - x * z₀ = 1`, and `y₀ = α * x₀ + H * z₀`,
the basis `(x, y), (x₀, y₀)` has determinant `-H` and `(x₀, y₀)` lies in $\Lambda_\alpha$. -/
theorem reduced_basis_det {α H x y z x₀ y₀ z₀ : ℤ}
    (hy : y = α * x + H * z) (hbez : z * x₀ - x * z₀ = 1) (hy₀ : y₀ = α * x₀ + H * z₀) :
    x * y₀ - y * x₀ = -H ∧ H ∣ (y₀ - α * x₀) := by
  refine ⟨?_, ⟨z₀, by linear_combination hy₀⟩⟩
  linear_combination x * hy₀ - x₀ * hy - H * hbez

/-- Determinant pull-back in reduced basis coordinates: if `x * y₀ - y * x₀ = -H`, then
the `2 × 2` determinant of the transported vectors `v₁, v₂` equals `-H` times the coordinate
determinant `w₁.1 * w₂.2 - w₁.2 * w₂.1`. -/
theorem reduced_basis_rel_det {H x y x₀ y₀ : ℤ} (hdet : x * y₀ - y * x₀ = -H)
    (w₁ w₂ : ℤ × ℤ) :
    let v₁ : ℤ × ℤ := (x * w₁.1 + x₀ * w₁.2, y * w₁.1 + y₀ * w₁.2)
    let v₂ : ℤ × ℤ := (x * w₂.1 + x₀ * w₂.2, y * w₂.1 + y₀ * w₂.2)
    v₁.1 * v₂.2 - v₁.2 * v₂.1 = -H * (w₁.1 * w₂.2 - w₁.2 * w₂.1) := by
  intro v₁ v₂
  dsimp only [v₁, v₂]
  linear_combination (w₁.1 * w₂.2 - w₁.2 * w₂.1) * hdet

/-- Transported completion parameter over `ℚ`: factoring `x ≠ 0` out of the linear form
`x * w.1 + x₀ * w.2` writes the completion ratio in terms of `r = x₀ / x`. -/
theorem transported_completion_param {x x₀ : ℤ} {w wh : ℤ × ℤ}
    (hx : (x : ℚ) ≠ 0) (hw : (x : ℚ) * (w.1 : ℚ) + (x₀ : ℚ) * (w.2 : ℚ) ≠ 0) :
    let r : ℚ := (x₀ : ℚ) / (x : ℚ)
    ((x : ℚ) * (wh.1 : ℚ) + (x₀ : ℚ) * (wh.2 : ℚ)) /
        ((x : ℚ) * (w.1 : ℚ) + (x₀ : ℚ) * (w.2 : ℚ)) =
      ((wh.1 : ℚ) + r * (wh.2 : ℚ)) / ((w.1 : ℚ) + r * (w.2 : ℚ)) := by
  intro r
  have hden : (w.1 : ℚ) + r * (w.2 : ℚ) ≠ 0 := by
    intro h0
    apply hw
    have hmul : (x : ℚ) * ((w.1 : ℚ) + r * (w.2 : ℚ)) = 0 := by rw [h0, mul_zero]
    dsimp only [r] at hmul
    field_simp [hx] at hmul
    linarith
  dsimp only [r] at hden ⊢
  field_simp [hx, hw, hden]

/-- Returning-prime congruence along a linked step: when `j₁ = p * U - c` and
`p ∣ (x * w'₁ + x₀ * w'₂)`, the step coordinate `j₀` satisfies the linear congruence
`p ∣ ((x * w₁ + x₀ * w₂) * j₀ - c * (x * wh₁ + x₀ * wh₂))`. -/
theorem linked_step_returning_prime_congruence
    {p U c j₀ j₁ x x₀ w₁ w₂ wh₁ wh₂ w'₁ w'₂ : ℤ}
    (hw'₁ : w'₁ = j₁ * wh₁ + j₀ * w₁)
    (hw'₂ : w'₂ = j₁ * wh₂ + j₀ * w₂)
    (hj₁ : j₁ = p * U - c)
    (hdvd : p ∣ (x * w'₁ + x₀ * w'₂)) :
    p ∣ ((x * w₁ + x₀ * w₂) * j₀ - c * (x * wh₁ + x₀ * wh₂)) := by
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k - U * (x * wh₁ + x₀ * wh₂), ?_⟩
  linear_combination hk - x * hw'₁ - x₀ * hw'₂ - (x * wh₁ + x₀ * wh₂) * hj₁

/-- Linked-step window ratio identity over `ℚ`. -/
theorem linked_step_window_ratio
    {p U c j₀ r w₁ w₂ wh₁ wh₂ w'₁ w'₂ : ℚ}
    (hw'₁ : w'₁ = (p * U - c) * wh₁ + j₀ * w₁)
    (hw'₂ : w'₂ = (p * U - c) * wh₂ + j₀ * w₂)
    (hden : w₁ + r * w₂ ≠ 0) :
    (w'₁ + r * w'₂) / (w₁ + r * w₂) =
      j₀ + (p * U - c) * ((wh₁ + r * wh₂) / (w₁ + r * w₂)) := by
  subst hw'₁ hw'₂
  field_simp [hden]
  ring

/-- Invertibility of the reduced basis modulo any active prime (or integer) `p` not dividing `H`. -/
theorem active_prime_basis_invertible_mod_p {p H : ℕ} {x y x₀ y₀ : ℤ}
    (hdet : x * y₀ - y * x₀ = -(H : ℤ)) (hndvd : ¬ (p ∣ H)) :
    ((x : ZMod p) * (y₀ : ZMod p) - (y : ZMod p) * (x₀ : ZMod p)) ≠ 0 := by
  intro hzero
  have hcast :
      ((x : ZMod p) * (y₀ : ZMod p) - (y : ZMod p) * (x₀ : ZMod p)) = -(H : ZMod p) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hdet
    simpa using h
  rw [hcast, neg_eq_zero] at hzero
  exact hndvd ((ZMod.natCast_eq_zero_iff H p).mp hzero)

/-- Exact Euclidean fiber bijection `(Fin H × ℤ) ≃ ℤ` given by `(r, q) ↦ r + q * H`. -/
theorem fiber_bijection_mod_H {H : ℕ} (hH : 0 < H) :
    Function.Bijective (fun p : Fin H × ℤ => (p.1.val : ℤ) + p.2 * (H : ℤ)) := by
  have hHpos : (0 : ℤ) < (H : ℤ) := Int.natCast_pos.mpr hH
  constructor
  · rintro ⟨⟨r₁, hr₁⟩, q₁⟩ ⟨⟨r₂, hr₂⟩, q₂⟩ heq
    dsimp only at heq
    have hr₁' : (r₁ : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hr₁
    have hr₂' : (r₂ : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hr₂
    have hq : q₁ = q₂ := by
      rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
      · exfalso
        have hstep : (1 : ℤ) ≤ q₂ - q₁ := by omega
        nlinarith only [heq, hstep, hHpos, hr₁', hr₂']
      · rfl
      · exfalso
        have hstep : (1 : ℤ) ≤ q₁ - q₂ := by omega
        nlinarith only [heq, hstep, hHpos, hr₁', hr₂']
    subst hq
    have hr : r₁ = r₂ := by omega
    subst hr
    rfl
  · intro n
    have hmod_nonneg : 0 ≤ n % (H : ℤ) := Int.emod_nonneg n (ne_of_gt hHpos)
    have hmod_lt : n % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos n hHpos
    have htoNat_eq : ((n % (H : ℤ)).toNat : ℤ) = n % (H : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have htoNat_lt : (n % (H : ℤ)).toNat < H := by omega
    refine ⟨(⟨(n % (H : ℤ)).toNat, htoNat_lt⟩, n / (H : ℤ)), ?_⟩
    dsimp only
    rw [htoNat_eq]
    have hdiv := Int.emod_add_mul_ediv n (H : ℤ)
    linarith

/-- Coprime coordinate fiber uniqueness: if `0 < H` and `Nat.Coprime x H`, then every `y : ℤ`
determines a unique fiber parameter `α : ZMod H` with `(y : ZMod H) = α * (x : ZMod H)`. -/
theorem coprime_unique_fiber {H x : ℕ} (hH : 0 < H) (hcop : Nat.Coprime x H) (y : ℤ) :
    ∃! α : ZMod H, (y : ZMod H) = α * (x : ZMod H) := by
  have : NeZero H := ⟨Nat.ne_of_gt hH⟩
  let u : (ZMod H)ˣ := ZMod.unitOfCoprime x hcop
  have hu : (u : ZMod H) = (x : ZMod H) := ZMod.coe_unitOfCoprime x hcop
  refine ⟨(y : ZMod H) * ((u⁻¹ : (ZMod H)ˣ) : ZMod H), ?_, ?_⟩
  · dsimp only
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  · intro β hβ
    rw [← hu] at hβ
    calc
      β = β * ((u : ZMod H) * ((u⁻¹ : (ZMod H)ˣ) : ZMod H)) := by
        rw [Units.mul_inv, mul_one]
      _ = (β * (u : ZMod H)) * ((u⁻¹ : (ZMod H)ˣ) : ZMod H) := by rw [mul_assoc]
      _ = (y : ZMod H) * ((u⁻¹ : (ZMod H)ˣ) : ZMod H) := by rw [← hβ]

end GoldbachChowla
