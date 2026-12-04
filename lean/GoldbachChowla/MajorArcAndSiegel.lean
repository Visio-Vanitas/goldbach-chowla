import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Option-2 Major Arcs, Conductor-8 Engine, and Siegel Zero Barrier

Machine-checked proofs of the mod-`H` Parseval identity, mod-`qH` Cauchy-Schwarz inequality,
orthogonal GCD split, Hensel `2`-adic square lifting and conductor-8 real character triviality
(Theorem A), and the Siegel-zero character lock identity and perturbation bound (Theorem D).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachChowla

/-! ### Section 1: Option-2 Mod-`H` Parseval and Mod-`qH` Cauchy-Schwarz -/

/-- Additive character `t ↦ exp(2πi t / H)`. -/
private noncomputable def eH (H : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t / (H : ℂ))

/-- Finite geometric sum identity proved directly by induction on `Finset.range`. -/
private lemma geom_sum_mul_sub_one (w : ℂ) (n : ℕ) :
    (w - 1) * ∑ u ∈ Finset.range n, w ^ u = w ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma eH_mod_eq {H : ℕ} (hH : 1 ≤ H) (u k : ℕ) :
    eH H ((u * k : ℕ) : ℂ) = eH H ((u * (k % H) : ℕ) : ℂ) := by
  unfold eH
  have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : u * k = u * (k / H) * H + u * (k % H) := by
    have hk := (Nat.div_add_mod k H).symm
    calc u * k = u * (H * (k / H) + k % H) := by rw [← hk]
      _ = u * (k / H) * H + u * (k % H) := by ring
  have hmul : ((u * k : ℕ) : ℂ) =
      ((u * (k / H) : ℕ) : ℂ) * (H : ℂ) + ((u * (k % H) : ℕ) : ℂ) := by exact_mod_cast hnat
  have hexp :
      2 * Real.pi * Complex.I * ((u * k : ℕ) : ℂ) / (H : ℂ) =
        ((u * (k / H) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((u * (k % H) : ℕ) : ℂ) / (H : ℂ) := by
    rw [hmul]; field_simp [hHne]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma eH_orthogonality {H : ℕ} (hH : 1 ≤ H) {r₁ r₂ : ℕ} (hr₁ : r₁ < H) (hr₂ : r₂ < H) :
    ∑ u ∈ Finset.range H, eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) =
      if r₁ = r₂ then (H : ℂ) else 0 := by
  have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℂ := eH H (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ)
  have hterm : ∀ u : ℕ,
      eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) = w ^ u := by
    intro u
    dsimp only [w]; unfold eH
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * Complex.I * ((u * r₂ : ℕ) : ℂ) / (H : ℂ)) =
          -(2 * Real.pi * Complex.I * ((u * r₂ : ℕ) : ℂ) / (H : ℂ)) := by
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [hconj, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  split_ifs with heq
  · subst heq
    have hw1 : w = 1 := by simp [w, eH]
    simp [hw1]
  · have hwH : w ^ H = 1 := by
      dsimp only [w]; unfold eH; rw [← Complex.exp_nat_mul]
      have harg :
          (H : ℂ) * (2 * Real.pi * Complex.I * (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) / (H : ℂ)) =
            (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hHne]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I ((r₁ : ℤ) - (r₂ : ℤ))
    have hw_ne : w ≠ 1 := by
      intro hw1
      dsimp only [w] at hw1; unfold eH at hw1
      rcases Complex.exp_eq_one_iff.mp hw1 with ⟨m, hm⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : 2 * Real.pi * Complex.I * (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) * (H : ℂ) := by
        have h' := congrArg (· * (H : ℂ)) hm; rwa [div_mul_cancel₀ _ hHne] at h'
      have hcancel : (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) = ((m * (H : ℤ) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2piI; push_cast at hmul ⊢; linear_combination hmul
      have hint : (r₁ : ℤ) - (r₂ : ℤ) = m * (H : ℤ) := Int.cast_injective hcancel
      have hr₁' : (r₁ : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hr₁
      have hr₂' : (r₂ : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hr₂
      have hHpos : (0 : ℤ) < (H : ℤ) := Int.natCast_pos.mpr (by omega)
      rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
      · have hle : m ≤ -1 := by omega
        nlinarith only [hint, hle, hHpos, hr₁', hr₂']
      · exact heq (by omega)
      · have hge : 1 ≤ m := by omega
        nlinarith only [hint, hge, hHpos, hr₁', hr₂']
    have hgeom := geom_sum_mul_sub_one w H
    rw [hwH, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)

private lemma parseval_coeff {H : ℕ} (hH : 1 ≤ H) (c : ℕ → ℂ) :
    ∑ u ∈ Finset.range H, ‖∑ r ∈ Finset.range H, c r * eH H ((u * r : ℕ) : ℂ)‖ ^ 2 =
      (H : ℝ) * ∑ r ∈ Finset.range H, ‖c r‖ ^ 2 := by
  have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
    hnormSq]
  calc
    ∑ u ∈ Finset.range H,
        (∑ r₁ ∈ Finset.range H, c r₁ * eH H ((u * r₁ : ℕ) : ℂ)) *
          starRingEnd ℂ (∑ r₂ ∈ Finset.range H, c r₂ * eH H ((u * r₂ : ℕ) : ℂ))
      = ∑ u ∈ Finset.range H, ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
          c r₁ * starRingEnd ℂ (c r₂) *
            (eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ))) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => by rw [map_mul]; ring
    _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
          c r₁ * starRingEnd ℂ (c r₂) *
            ∑ u ∈ Finset.range H,
              eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => by rw [← Finset.mul_sum]
    _ = ∑ r₁ ∈ Finset.range H, (H : ℂ) * (c r₁ * starRingEnd ℂ (c r₁)) := by
          refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
          have hcol : ∑ r₂ ∈ Finset.range H, c r₁ * starRingEnd ℂ (c r₂) *
              ∑ u ∈ Finset.range H,
                eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) =
              ∑ r₂ ∈ Finset.range H, if r₁ = r₂ then c r₁ * starRingEnd ℂ (c r₂) * (H : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
            rw [eH_orthogonality hH (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂)]
            split_ifs <;> ring
          rw [hcol, Finset.sum_ite_eq]; simp only [hr₁, ↓reduceIte]; ring
    _ = (H : ℂ) * ∑ r ∈ Finset.range H, c r * starRingEnd ℂ (c r) := by rw [← Finset.mul_sum]

/-- Mod-`H` Parseval identity for Option-2 major arcs. -/
theorem option2_mod_H_parseval {H : ℕ} (hH : 1 ≤ H) (S : Finset ℕ) (f : ℕ → ℂ) :
    let eH_fn : ℂ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * t / (H : ℂ))
    ∑ u ∈ Finset.range H, ‖∑ k ∈ S, f k * eH_fn ((u * k : ℕ) : ℂ)‖ ^ 2 =
      (H : ℝ) * ∑ r ∈ Finset.range H, ‖∑ k ∈ S.filter (fun k => k % H = r), f k‖ ^ 2 := by
  intro eH_fn
  let c : ℕ → ℂ := fun r => ∑ k ∈ S.filter (fun k => k % H = r), f k
  have hgroup : ∀ u : ℕ,
      ∑ k ∈ S, f k * eH_fn ((u * k : ℕ) : ℂ) =
        ∑ r ∈ Finset.range H, c r * eH H ((u * r : ℕ) : ℂ) := by
    intro u
    rw [(Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range H) (g := fun k => k % H)
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
      (fun k => f k * eH_fn ((u * k : ℕ) : ℂ))).symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [c]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hmod : k % H = r := (Finset.mem_filter.mp hk).2
    change f k * eH H ((u * k : ℕ) : ℂ) = f k * eH H ((u * r : ℕ) : ℂ)
    rw [eH_mod_eq hH u k, hmod]
  calc
    ∑ u ∈ Finset.range H, ‖∑ k ∈ S, f k * eH_fn ((u * k : ℕ) : ℂ)‖ ^ 2
      = ∑ u ∈ Finset.range H, ‖∑ r ∈ Finset.range H, c r * eH H ((u * r : ℕ) : ℂ)‖ ^ 2 :=
          Finset.sum_congr rfl fun u _ => by rw [hgroup u]
    _ = (H : ℝ) * ∑ r ∈ Finset.range H, ‖c r‖ ^ 2 := parseval_coeff hH c

private lemma sum_range_mul_eq_double_sum {q H : ℕ} (hH : 1 ≤ H) (F : ℕ → ℝ) :
    ∑ r ∈ Finset.range H, ∑ c ∈ Finset.range q, F (r + c * H) =
      ∑ r' ∈ Finset.range (q * H), F r' := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p : ℕ × ℕ => p.1 + p.2 * H) (fun r' => (r' % H, r' / H))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hr, hc⟩
    rw [Finset.mem_range] at hr hc ⊢
    have hmul : (p.2 + 1) * H ≤ q * H := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hc)
    linarith
  · intro r' hr'
    rw [Finset.mem_range] at hr'
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r' (by omega)), ?_⟩
    rw [Finset.mem_range]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < H)).mpr (by simpa [mul_comm] using hr')
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hr, _⟩
    rw [Finset.mem_range] at hr
    exact Prod.ext
      (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])
      (by simp [Nat.add_mul_div_right _ _ (by omega : 0 < H), Nat.div_eq_of_lt hr])
  · intro r' _; exact Nat.mod_add_div' r' H

/-- Mod-`qH` Cauchy-Schwarz inequality over residue classes. -/
theorem option2_mod_qH_cauchy_schwarz {q H : ℕ} (_hq : 1 ≤ q) (hH : 1 ≤ H)
    (ζ G : ℕ → ℂ) (hζ : ∀ c, ‖ζ c‖ ≤ 1) :
    ∑ r ∈ Finset.range H, ‖∑ c ∈ Finset.range q, ζ c * G (r + c * H)‖ ^ 2 ≤
      (q : ℝ) * ∑ r' ∈ Finset.range (q * H), ‖G r'‖ ^ 2 := by
  calc
    ∑ r ∈ Finset.range H, ‖∑ c ∈ Finset.range q, ζ c * G (r + c * H)‖ ^ 2
      ≤ ∑ r ∈ Finset.range H, (q : ℝ) * ∑ c ∈ Finset.range q, ‖G (r + c * H)‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          have htri : ‖∑ c ∈ Finset.range q, ζ c * G (r + c * H)‖ ≤
              ∑ c ∈ Finset.range q, ‖G (r + c * H)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
              rw [norm_mul]
              simpa using mul_le_mul_of_nonneg_right (hζ c) (norm_nonneg (G (r + c * H))))
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
            simpa using
              sq_sum_le_card_mul_sum_sq (s := Finset.range q) (f := fun c => ‖G (r + c * H)‖))
    _ = (q : ℝ) * ∑ r ∈ Finset.range H, ∑ c ∈ Finset.range q, ‖G (r + c * H)‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (q : ℝ) * ∑ r' ∈ Finset.range (q * H), ‖G r'‖ ^ 2 := by
          rw [sum_range_mul_eq_double_sum hH (fun r' => ‖G r'‖ ^ 2)]

/-- Orthogonal decomposition of a sum modulo `M` by `gcd(r, M)`. -/
theorem orthogonal_gcd_split {M : ℕ} (hM : 1 ≤ M) (F : ℕ → ℝ) :
    ∑ r ∈ Finset.range M, F r =
      ∑ g ∈ M.divisors, ∑ r ∈ (Finset.range M).filter (fun r => Nat.gcd r M = g), F r := by
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r M, by omega⟩) F

/-! ### Section 2: Hensel Lifting and Conductor-8 Engine (Theorem A) -/

/-- Hensel's lemma for `2`-adic squares: every integer `u ≡ 1 (mod 8)` is an odd square modulo `2^k`
for all `k ≥ 3`. -/
theorem exists_odd_sq_mod_two_pow {k : ℕ} (hk : 3 ≤ k) {u : ℕ} (hu : u % 8 = 1) :
    ∃ a : ℕ, Odd a ∧ a * a ≡ u [MOD 2 ^ k] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, ⟨0, rfl⟩, by rw [Nat.ModEq]; omega⟩
  | succ m hm ih =>
    rcases ih with ⟨a, ⟨q, hq⟩, hmod⟩
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ ((a : ℤ) * (a : ℤ) - (u : ℤ)) := by
      simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod).symm
    rcases hdvd with ⟨t, ht⟩
    rcases Int.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · refine ⟨a, ⟨q, hq⟩, ?_⟩
      apply Int.natCast_modEq_iff.mp; symm; rw [Int.modEq_iff_dvd]
      refine ⟨s, ?_⟩
      push_cast at ht ⊢; rw [pow_succ]; linear_combination ht + (2 : ℤ) ^ m * hs
    · refine ⟨a + 2 ^ (m - 1), ?_, ?_⟩
      · refine ⟨q + 2 ^ (m - 2), ?_⟩
        have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
          have hm2 : m - 1 = (m - 2) + 1 := by omega
          rw [hm2, pow_succ, mul_comm]
        omega
      · apply Int.natCast_modEq_iff.mp; symm; rw [Int.modEq_iff_dvd]
        refine ⟨s + (q : ℤ) + 1 + (2 : ℤ) ^ (m - 3), ?_⟩
        have hpow1 : (2 : ℤ) * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm1, pow_succ, mul_comm]
        have hpow2 : ((2 : ℤ) ^ (m - 1)) ^ 2 = (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m - 3) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have haZ : (a : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast hq
        push_cast at ht ⊢
        calc
          ((a : ℤ) + (2 : ℤ) ^ (m - 1)) * ((a : ℤ) + (2 : ℤ) ^ (m - 1)) - (u : ℤ)
            = ((a : ℤ) * (a : ℤ) - (u : ℤ)) +
                (2 * (2 : ℤ) ^ (m - 1)) * (a : ℤ) + ((2 : ℤ) ^ (m - 1)) ^ 2 := by ring
          _ = (2 : ℤ) ^ m * t + (2 : ℤ) ^ m * (2 * (q : ℤ) + 1) +
                (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m - 3) := by rw [ht, hpow1, haZ, hpow2]
          _ = (2 : ℤ) ^ (m + 1) * (s + (q : ℤ) + 1 + (2 : ℤ) ^ (m - 3)) := by
                rw [hs, pow_succ]; ring

/-- Algebraic conductor-8 engine (Theorem A): every quadratic character on `(ZMod (2^k))ˣ` (`k ≥ 3`)
is trivial on all units `u ≡ 1 (mod 8)`. -/
theorem real_char_two_pow_trivial_mod_eight {k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod (2 ^ k))ˣ →* ℂ) (hreal : ∀ x, χ x * χ x = 1)
    (u : (ZMod (2 ^ k))ˣ) (hu : u.val.val % 8 = 1) :
    χ u = 1 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  rcases exists_odd_sq_mod_two_pow hk hu with ⟨a, ⟨m, rfl⟩, hmod⟩
  have hcop2 : Nat.Coprime (2 * m + 1) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  let aU : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime (2 * m + 1) (hcop2.pow_right k)
  have haU_sq : aU * aU = u := by
    apply Units.ext
    rw [Units.val_mul, ZMod.coe_unitOfCoprime]
    have hcast : (((2 * m + 1) * (2 * m + 1) : ℕ) : ZMod (2 ^ k)) = (u.val.val : ZMod (2 ^ k)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
  rw [← haU_sq, map_mul, hreal]

/-! ### Section 3: Siegel-Zero Character Lock and Perturbation Bound (Theorem D) -/

private lemma card_coprime_Ico_two_mul {q : ℕ} (hq : 2 ≤ q) :
    ((Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q)).card = 2 * q.totient := by
  have hpart1 : Finset.Ico 1 (2 * q) = Finset.Ico 1 q ∪ Finset.Ico q (2 * q) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hpart2 : Finset.Ico q (2 * q) = insert q (Finset.Ico (q + 1) (2 * q)) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hdisj1 : Disjoint (Finset.Ico 1 q) (Finset.Ico q (2 * q)) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by rw [Finset.mem_Ico] at h1 h2; omega
  have hnotcop_q : ¬ Nat.Coprime q q := by rw [Nat.coprime_self]; omega
  have hcard_lo : ((Finset.Ico 1 q).filter (fun n => Nat.Coprime n q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    refine ⟨fun ⟨⟨_, hn⟩, hc⟩ => ⟨hn, hc.symm⟩, fun ⟨hn, hc⟩ => ⟨⟨?_, hn⟩, hc.symm⟩⟩
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; rw [Nat.coprime_zero_right] at hc; omega
  have hcard_hi :
      ((Finset.Ico (q + 1) (2 * q)).filter (fun n => Nat.Coprime n q)).card = q.totient := by
    rw [← hcard_lo]; symm
    refine Finset.card_nbij' (fun m => m + q) (fun n => n - q) ?_ ?_ ?_ ?_
    · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmI, hcop⟩
      rw [Finset.mem_Ico] at hmI; dsimp only
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Nat.coprime_add_self_left.mpr hcop⟩
    · intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hcop⟩
      rw [Finset.mem_Ico] at hnI; dsimp only
      have hrew : (n - q) + q = n := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Nat.coprime_add_self_left.mp (by rwa [hrew])⟩
    · intro m _; dsimp only; omega
    · intro n hn; dsimp only; have hnI := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_Ico] at hnI; omega
  rw [hpart1, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1),
    hpart2, Finset.filter_insert]
  simp only [hnotcop_q, ↓reduceIte, hcard_lo, hcard_hi]; ring

private lemma chi_reflected {q : ℕ} (χ : ℤ → ℤ)
    (hper : ∀ n, χ (n + (q : ℤ)) = χ n) (hneg : ∀ n, χ (-n) = χ (-1) * χ n)
    {n : ℕ} (hn : n ≤ 2 * q) :
    χ ((2 * q - n : ℕ) : ℤ) = χ (-1) * χ (n : ℤ) := by
  have hsub : ((2 * q - n : ℕ) : ℤ) = (-(n : ℤ) + (q : ℤ)) + (q : ℤ) := by omega
  rw [hsub, hper, hper, hneg]

/-- Exact Siegel-zero character lock identity over `Ico 1 (2 * q)`. -/
theorem siegel_zero_character_lock_identity {q : ℕ} (hq : 3 ≤ q) (_hq_odd : Odd q)
    (χ : ℤ → ℤ) (hper : ∀ n, χ (n + (q : ℤ)) = χ n) (hneg : ∀ n, χ (-n) = χ (-1) * χ n)
    (hsq : ∀ n : ℕ, Nat.Coprime n q → χ (n : ℤ) * χ (n : ℤ) = 1)
    (hzero : ∀ n : ℕ, ¬ Nat.Coprime n q → χ (n : ℤ) = 0) :
    ∑ n ∈ Finset.Ico 1 (2 * q), χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ) =
      χ (-1) * (2 * (Nat.totient q : ℤ)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * q)) (fun n => Nat.Coprime n q)]
  have hnoncop : ∑ n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => ¬ Nat.Coprime n q),
      χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ) = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hzero n (Finset.mem_filter.mp hn).2, zero_mul]
  have hcop : ∑ n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q),
      χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ) =
      ∑ _n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q), χ (-1) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hnI, hcopn⟩
    rw [chi_reflected χ hper hneg (by rw [Finset.mem_Ico] at hnI; omega)]
    calc χ (n : ℤ) * (χ (-1) * χ (n : ℤ)) = χ (-1) * (χ (n : ℤ) * χ (n : ℤ)) := by ring
      _ = χ (-1) := by rw [hsq n hcopn, mul_one]
  rw [hnoncop, add_zero, hcop, Finset.sum_const, nsmul_eq_mul,
    card_coprime_Ico_two_mul (by omega)]
  push_cast; ring

private lemma coprime_two_mul_sub {q n : ℕ} (hn : n ≤ 2 * q) (hcop : Nat.Coprime n q) :
    Nat.Coprime (2 * q - n) q := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  apply Nat.eq_one_of_dvd_one; rw [← hcop]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  have hd1 : Nat.gcd (2 * q - n) q ∣ 2 * q - n := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (2 * q - n) q ∣ 2 * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
  exact (Nat.dvd_add_right hd1).mp (by rwa [Nat.sub_add_cancel hn])

/-- Quantitative Siegel-zero perturbation bound: deviations from `χ` on coprime integers and
non-coprime residue classes are tightly controlled. -/
theorem siegel_zero_perturbation_bound {q : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (χ : ℤ → ℤ) (hper : ∀ n, χ (n + (q : ℤ)) = χ n) (hneg : ∀ n, χ (-n) = χ (-1) * χ n)
    (hsq : ∀ n : ℕ, Nat.Coprime n q → χ (n : ℤ) * χ (n : ℤ) = 1)
    (hzero : ∀ n : ℕ, ¬ Nat.Coprime n q → χ (n : ℤ) = 0)
    (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) :
    let E := (Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q ∧ f n ≠ χ (n : ℤ))
    |((∑ n ∈ Finset.Ico 1 (2 * q), f n * f (2 * q - n)) -
        χ (-1) * (2 * (Nat.totient q : ℤ)))| ≤
      4 * (E.card : ℤ) + ((2 * (q : ℤ) - 1) - 2 * (Nat.totient q : ℤ)) := by
  intro E
  rw [← siegel_zero_character_lock_identity hq hq_odd χ hper hneg hsq hzero,
    ← Finset.sum_sub_distrib]
  have habs_chi : ∀ n : ℕ, Nat.Coprime n q → |χ (n : ℤ)| ≤ 1 := by
    intro n hcop
    have hprod : (χ (n : ℤ) - 1) * (χ (n : ℤ) + 1) = 0 := by linear_combination hsq n hcop
    rcases mul_eq_zero.mp hprod with h | h
    · rw [show χ (n : ℤ) = 1 by omega]; decide
    · rw [show χ (n : ℤ) = -1 by omega]; decide
  have hprod_le : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * q)) (fun n => Nat.Coprime n q)]
  apply add_le_add
  · let w : ℕ → ℤ := fun n => if n ∈ E then 2 else 0
    have hw_nonneg : ∀ n, 0 ≤ w n := fun n => by dsimp only [w]; split_ifs <;> omega
    have hpt : ∀ n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q),
        |f n * f (2 * q - n) - χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ)| ≤ w n + w (2 * q - n) := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hcop⟩
      rw [Finset.mem_Ico] at hnI
      have hcop' := coprime_two_mul_sub (by omega) hcop
      have hrefI : 2 * q - n ∈ Finset.Ico 1 (2 * q) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      by_cases hE : n ∈ E ∨ 2 * q - n ∈ E
      · have hbound : |f n * f (2 * q - n) - χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ)| ≤ 2 := by
          have hf2 := hprod_le (f n) (f (2 * q - n)) (hf n) (hf (2 * q - n))
          have hχ2 := hprod_le (χ (n : ℤ)) (χ ((2 * q - n : ℕ) : ℤ))
            (habs_chi n hcop) (habs_chi (2 * q - n) hcop')
          linarith [abs_sub (f n * f (2 * q - n)) (χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ))]
        rcases hE with h1 | h2
        · have hw1 : w n = 2 := by simp [w, h1]
          linarith [hw_nonneg (2 * q - n)]
        · have hw2 : w (2 * q - n) = 2 := by simp [w, h2]
          linarith [hw_nonneg n]
      · push Not at hE
        have heq1 : f n = χ (n : ℤ) := by
          by_contra hne; exact hE.1 (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hnI, hcop, hne⟩)
        have heq2 : f (2 * q - n) = χ ((2 * q - n : ℕ) : ℤ) := by
          by_contra hne; exact hE.2 (Finset.mem_filter.mpr ⟨hrefI, hcop', hne⟩)
        rw [heq1, heq2, sub_self, abs_zero]
        linarith [hw_nonneg n, hw_nonneg (2 * q - n)]
    have hsum_w : ∑ n ∈ Finset.Ico 1 (2 * q), w n = 2 * (E.card : ℤ) := by
      have hsub : E ⊆ Finset.Ico 1 (2 * q) := Finset.filter_subset _ _
      have heq : ∑ n ∈ Finset.Ico 1 (2 * q), w n = ∑ _n ∈ E, (2 : ℤ) := by
        rw [← Finset.sum_filter]; congr 1; ext n; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [heq, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_w_ref :
        ∑ n ∈ Finset.Ico 1 (2 * q), w (2 * q - n) = ∑ n ∈ Finset.Ico 1 (2 * q), w n :=
      Finset.sum_nbij' (fun n => 2 * q - n) (fun n => 2 * q - n)
        (fun n hn => by rw [Finset.mem_Ico] at hn ⊢; omega)
        (fun n hn => by rw [Finset.mem_Ico] at hn ⊢; omega)
        (fun n hn => by rw [Finset.mem_Ico] at hn; omega)
        (fun n hn => by rw [Finset.mem_Ico] at hn; omega)
        (fun _ _ => rfl)
    calc
      ∑ n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q),
          |f n * f (2 * q - n) - χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ)|
        ≤ ∑ n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => Nat.Coprime n q), (w n + w (2 * q - n)) :=
            Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ Finset.Ico 1 (2 * q), (w n + w (2 * q - n)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => add_nonneg (hw_nonneg n) (hw_nonneg (2 * q - n)))
      _ = 4 * (E.card : ℤ) := by rw [Finset.sum_add_distrib, hsum_w_ref, hsum_w]; ring
  · have hnoncop_le : ∑ n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => ¬ Nat.Coprime n q),
        |f n * f (2 * q - n) - χ (n : ℤ) * χ ((2 * q - n : ℕ) : ℤ)| ≤
        ∑ _n ∈ (Finset.Ico 1 (2 * q)).filter (fun n => ¬ Nat.Coprime n q), (1 : ℤ) :=
      Finset.sum_le_sum fun n hn => by
        rw [hzero n (Finset.mem_filter.mp hn).2, zero_mul, sub_zero]
        exact hprod_le (f n) (f (2 * q - n)) (hf n) (hf (2 * q - n))
    have hcop_card := card_coprime_Ico_two_mul (by omega : 2 ≤ q)
    have hcard_noncop : (((Finset.Ico 1 (2 * q)).filter (fun n => ¬ Nat.Coprime n q)).card : ℤ) =
        (2 * (q : ℤ) - 1) - 2 * (Nat.totient q : ℤ) := by
      have htot := Finset.sum_filter_add_sum_filter_not
        (Finset.Ico 1 (2 * q)) (fun n => Nat.Coprime n q) (fun _ => (1 : ℤ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, hcop_card] at htot; omega
    exact hnoncop_le.trans (by simp [hcard_noncop])

end GoldbachChowla
