import Mathlib
import GoldbachChowlaUpstream.ChowlaMajorArcRoughMoebius

/- Major arcs for the Chowla bilinear form.

The congruence condition turns the original sixfold integral into a sum of
squares. At a rational centre j/q we refine each residue modulo H to q
residues modulo qH, paying q in the squared norm. On the refined fibres
the rational phase is constant. The remaining phase is approximated on
a product grid; its error is charged once against the unweighted energy.

To bound a box, separate the fibres by d = gcd(n,qH) before applying
multiplicative orthogonality modulo Q = qH/d. Small character values of
the b sum use a divisor second moment. On the exceptional set use the
rough Moebius bound in m and the restricted mean square in n. Large d
are discarded using the elementary divisor estimate below.

The common scale P is a fixed power of log H. We ask for saving P^40,
use a grid of order P^9 and retain P^6 in the pointwise energy bound.
The last comparison absorbs the arc volume and the desired log power. -/
noncomputable section
open Finset
open scoped Classical
namespace CM55
def ee (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
def eng (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  ∑ y ∈ range R, ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
    if b*m*n % R = y then f b m n else 0‖^2
def cvx (I S : Finset ℕ) : Prop :=
  S ⊆ I ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ I, a ≤ x → x ≤ b → x ∈ S
def ch (Q : ℕ) (S : Finset ℕ) (w : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) : ℂ :=
  ∑ n ∈ S, w n * χ (n : ZMod Q)
def divset (J : Finset ℕ) (d : ℕ) : Finset ℕ := (J.filter (fun n => d ∣ n)).image (fun n => n / d)
def layer (Q : ℕ) [NeZero Q] (A I J : Finset ℕ) (w u v : ℕ → ℂ) : ℝ :=
  (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
    ‖ch Q A w χ * ch Q I u χ * ch Q J v χ‖^2
def lay (R d : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ) : ℝ :=
  if h : R/d = 0 then 0 else
    letI : NeZero (R/d) := ⟨h⟩
    layer (R/d) A I (divset J d) w u (fun l => v (d*l))
end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

theorem ee_plus (x y : ℝ) : ee (x+y) = ee x * ee y := by
  simp [ee, mul_add, Complex.exp_add]

theorem ee_size (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp]

theorem ee_mod (j : ℤ) (u R : ℕ) (hR : 0 < R) :
    ee (j * (u : ℝ) / R) = ee (j * ((u % R : ℕ) : ℝ) / R) := by
  have h : (u : ℝ) = ((u % R : ℕ) : ℝ) + R * ((u / R : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div u R).symm
  rw [show (j:ℝ)*u/R = j*((u % R : ℕ):ℝ)/R + ((j * (u / R : ℕ) : ℤ) : ℝ) by
        rw [Int.cast_mul, Int.cast_natCast]
        field_simp
        linear_combination (j:ℝ) * h, ee_plus]
  simp only [ee, Complex.ofReal_intCast, mul_comm _ (((j * (u / R : ℕ) : ℤ)) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem refine_energy (H q : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ)
    (j : ℤ) (hH : 0 < H) (hq : 0 < q) :
    eng H A I J (fun b m n => f b m n * ee (j * (↑(b*m*n) : ℝ) / ↑(q*H))) ≤
    q * eng (q*H) A I J f := by
  let R := q*H
  have hR : 0 < R := Nat.mul_pos hq hH
  let G := fun y : ℕ => ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
    if b*m*n % R = y then f b m n else 0
  let S := fun x => (range R).filter fun y => y % H = x
  have he (x : ℕ) :
      (∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b*m*n % H = x then
        f b m n * ee (j * (↑(b*m*n) : ℝ) / (R:ℝ)) else 0) =
      ∑ y ∈ S x, G y * ee (j * (y:ℝ) / (R:ℝ)) := by
    simp only [G, sum_mul]
    rw [sum_comm (s := S x)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm (s := S x)]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm (s := S x)]
    refine sum_congr rfl fun n _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, S, mem_filter, mem_range, Nat.mod_lt _ hR,
      true_and, Nat.mod_mod_of_dvd _ (show H ∣ R from dvd_mul_left H q)]
    rw [ee_mod j (b*m*n) R hR]
  have hs (x : ℕ) : (S x).card ≤ q := by
    rw [← card_range q]
    apply card_le_card_of_injOn (fun y => y / H)
    · intro y hy
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (mem_range.mp (mem_filter.mp hy).1))
    · intro a ha b hb hab
      change a / H = b / H at hab
      calc
        a = a % H + H * (a / H) := (Nat.mod_add_div a H).symm
        _ = b % H + H * (b / H) := by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, hab]
        _ = b := Nat.mod_add_div b H
  have hm : ∀ y ∈ range R, y % H ∈ range H := fun y _ => mem_range.mpr (Nat.mod_lt _ hH)
  change _ ≤ (q:ℝ) * ∑ y ∈ range R, ‖G y‖^2
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  unfold eng
  refine sum_le_sum fun x _ => ?_
  change ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b*m*n % H = x then
        f b m n * ee (j * (↑(b*m*n) : ℝ) / (R:ℝ)) else 0‖^2 ≤ _
  rw [he]
  calc
    _ ≤ (∑ y ∈ S x, ‖G y * ee (j * (y:ℝ) / (R:ℝ))‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ y ∈ S x, ‖G y‖)^2 := by simp [ee_size]
    _ ≤ ((S x).card : ℝ) * ∑ y ∈ S x, ‖G y‖^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (S x) (fun _ => (1:ℝ)) (fun y => ‖G y‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs x)) (by positivity)

end CM55
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace CM55
def arcs (W : ℝ) (Y : ℕ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊W⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * W / (Y : ℝ)}

theorem arc_bound (W : ℝ) (Y : ℕ) (hW : 1 ≤ W) (hY : 0 < Y) :
    volume.real (arcs W Y) ≤ 16 * W^3 / Y := by
  have hw : 0 ≤ W := by linarith
  let D := 2 * W / (Y : ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  let P := fun (q : ℕ) (j : ℤ) =>
    Set.Icc (0:ℝ) 1 ∩ Set.Icc ((j:ℝ)/q - D) ((j:ℝ)/q + D)
  let T := fun (q : ℕ) => Finset.Icc (-(q:ℤ)) (2 * (q:ℤ))
  let S := Finset.Icc 1 ⌊W⌋₊
  let U := fun q => ⋃ j ∈ T q, P q j
  have hsub : arcs W Y ⊆ ⋃ q ∈ S, U q := by
    rintro θ ⟨h0,h1,q,hq,j,hj,_,hh⟩
    obtain ⟨ha,hb⟩ := abs_le.mp (show |θ - (j:ℝ)/q| ≤ D from hh)
    exact Set.mem_iUnion₂.mpr ⟨q,hq,Set.mem_iUnion₂.mpr ⟨j,hj,⟨h0,h1⟩,by linarith,by linarith⟩⟩
  have hf : (⋃ q ∈ S, U q) ⊆ Set.Icc (0:ℝ) 1 := by
    apply Set.iUnion₂_subset
    intro q _
    exact Set.iUnion₂_subset fun j _ => Set.inter_subset_left
  have hp (q : ℕ) (j : ℤ) : volume.real (P q j) ≤ 2 * D := by
    refine (measureReal_mono (μ := volume)
      (show P q j ⊆ Set.Icc ((j:ℝ)/q - D) ((j:ℝ)/q + D) from Set.inter_subset_right)
      isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have hc : (S.card : ℝ) ≤ W := by
    simpa [S, Nat.card_Icc] using Nat.floor_le hw
  calc
    _ ≤ volume.real (⋃ q ∈ S, U q) :=
      measureReal_mono hsub (ne_of_lt ((measure_mono hf).trans_lt isCompact_Icc.measure_lt_top))
    _ ≤ ∑ q ∈ S, volume.real (U q) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, 4 * W * (2 * D) := by
      refine sum_le_sum fun q hq => (measureReal_biUnion_finset_le (μ := volume) (T q) (P q)).trans ?_
      refine (sum_le_sum fun j _ => hp q j).trans ?_
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hq' : (q:ℝ) ≤ W := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hw)
      have ht : (T q).card = 3*q+1 := by unfold T; rw [Int.card_Icc]; omega
      rw [ht]
      push_cast
      linarith
    _ ≤ W * (4 * W * (2 * D)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold D; ring
end CM55
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace CM55

theorem expand_eng (H : ℕ) (hH : 0 < H) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    (eng H A I J f : ℂ) =
      ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, ∑ a ∈ A, ∑ r ∈ I, ∑ s ∈ J,
        if b*m*n % H = a*r*s % H then f b m n * conj (f a r s) else 0 := by
  unfold eng
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]

  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.mod_lt _ hH, ite_true,
    apply_ite (conj : ℂ → ℂ), map_zero, mul_ite, mul_zero]

theorem swap6 (A I J : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, ∑ a ∈ A, ∑ r ∈ I, ∑ s ∈ J, g a b m r n s) =
    ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s := by
  rw [sum_comm (s := A) (t := A)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := A) (t := I)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s := J) (t := A)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem integrate6 (A I J : Finset ℕ) (S : Set ℝ) (hS : S ⊆ Set.Icc 0 1)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ)
    (hg : ∀ a b m r n s, Continuous (g a b m r n s)) :
    (∫ t in S, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s t) =
    ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, ∫ t in S, g a b m r n s t := by
  have aux (T : Finset ℕ) (k : ℕ → ℝ → ℂ) (hk : ∀ i, Continuous (k i)) :
      (∫ t in S, ∑ i ∈ T, k i t) = ∑ i ∈ T, ∫ t in S, k i t :=
    integral_finsetSum T fun i _ => ((hk i).integrableOn_Icc).mono_set hS
  rw [aux A]
  case hk => intro; fun_prop
  refine sum_congr rfl fun a _ => ?_
  rw [aux A]
  case hk => intro; fun_prop
  refine sum_congr rfl fun b _ => ?_
  rw [aux I]
  case hk => intro; fun_prop
  refine sum_congr rfl fun m _ => ?_
  rw [aux I]
  case hk => intro; fun_prop
  refine sum_congr rfl fun r _ => ?_
  rw [aux J]
  case hk => intro; fun_prop
  refine sum_congr rfl fun n _ => ?_
  exact aux J _ (hg a b m r n)
end CM55
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace CM55
def ker (S : Set ℝ) (ψ : ℝ → ℝ) (H Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if (H : ℤ) ∣ t then
    ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict S)
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

set_option maxHeartbeats 900000 in
theorem kernel_eval (S : Set ℝ) (ψ : ℝ → ℝ) (H Y u v a b : ℕ)
    (hψ : ∀ x, |x| ≤ 4 → ψ x = 1) (hH : 0 < H) (hY : 0 < Y)
    (hu : u ≤ 4*Y*H) (hv : v ≤ 4*Y*H) (c d : ℂ) :
    c * conj d * ker S ψ H Y ((u : ℤ) - v) a b =
    ∫ θ in S, if u % H = v % H then
      c * ee (θ * ((u:ℝ)/H - b)) * conj (d * ee (θ * ((v:ℝ)/H - a))) else 0 := by
  have he : ((H:ℤ) ∣ (u:ℤ) - v) ↔ u % H = v % H :=
    Nat.modEq_iff_dvd.symm.trans eq_comm
  unfold ker
  rw [if_congr he rfl rfl]
  by_cases h : u % H = v % H
  · have hp : |(((u:ℤ)-v:ℤ):ℝ) / ((H:ℝ)*Y)| ≤ 4 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < H* (Y:ℝ) by positivity), div_le_iff₀ (by positivity)]
      push_cast
      have hu' : (u:ℝ) ≤ 4*Y*(H:ℝ) := by exact_mod_cast hu
      have hv' : (v:ℝ) ≤ 4*Y*(H:ℝ) := by exact_mod_cast hv
      exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) u],
        by nlinarith [Nat.cast_nonneg (α := ℝ) v]⟩
    have hq : ((((u:ℤ)-v) / H:ℤ):ℂ) = ((u:ℂ)-v)/H := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hH.ne')]
      exact_mod_cast Int.ediv_mul_cancel (he.mpr h)
    rw [ite_eq_left h, hψ _ hp, Complex.ofReal_one, one_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    rw [ite_eq_left h, map_mul, show ∀ x : ℝ, conj (ee x) = ee (-x) from by
      intro x
      simp [ee, ← Complex.exp_conj, Complex.conj_I, map_ofNat]]
    rw [mul_mul_mul_comm c _ (conj d), ← ee_plus]
    apply congrArg (fun z => c * conj d * z)
    unfold ee
    apply congrArg Complex.exp
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hq, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast]
    ring
  · simp [h]

def mu (m : ℕ) : ℂ := ((ArithmeticFunction.moebius m : ℤ) : ℂ)
def phase (H : ℕ) (w u v : ℕ → ℂ) (θ : ℝ) (b m n : ℕ) :=
  w b * u m * v n * ee (θ * ((↑(b*m*n) : ℝ)/H - b))

theorem phase_le (H q : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (j : ℤ) (θ : ℝ) (hH : 0 < H) (hq : 0 < q) :
    eng H A I J (phase H w u v θ) ≤
    q * eng (q*H) A I J (fun b m n => w b * ee (-θ*b) * u m * v n *
      ee ((θ - (j:ℝ)/q) * (↑(b*m*n) : ℝ) / H)) := by
  refine le_trans (le_of_eq ?_) (refine_energy H q A I J _ j hH hq)
  congr 1
  funext b m n
  unfold phase
  rw [show θ * ((↑(b*m*n) : ℝ)/H - b) =
        -θ*b + ((θ - (j:ℝ)/q) * (↑(b*m*n) : ℝ) / H) +
        j * (↑(b*m*n) : ℝ) / ↑(q*H) by push_cast; field_simp; ring,
      ee_plus, ee_plus]
  ring
end CM55
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace CM55

def major (S : Set ℝ) (H Y : ℕ) (A I J : Finset ℕ) (η ψ : ℝ → ℝ) (β : ℕ → ℂ) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
      β n * star (β s) * ker S ψ H Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

def etaW (η : ℝ → ℝ) (Y : ℕ) (b : ℕ) : ℂ := η ((b:ℝ)/Y)

set_option maxHeartbeats 800000 in
theorem major_bound (H Y : ℕ) (A I J : Finset ℕ) (η ψ : ℝ → ℝ) (β : ℕ → ℂ)
    (W E : ℝ) (hW : 1 ≤ W) (hH : 0 < H) (hY : 0 < Y)
    (hψ : ∀ x, |x| ≤ 4 → ψ x = 1)
    (hmn : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, b*m*n ≤ 4*Y*H)
    (hE : 0 ≤ E)
    (hb : ∀ θ ∈ arcs W Y, eng H A I J (phase H (etaW η Y) mu β θ) ≤ E) :
    ‖major (arcs W Y) H Y A I J η ψ β‖ ≤ E * (16 * W^3 / Y) := by
  let S := arcs W Y
  have hS : S ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1,h.2.1⟩
  let f := phase H (etaW η Y) mu β
  let g := fun a b m r n s (θ : ℝ) =>
    if b*m*n % H = a*r*s % H then f θ b m n * conj (f θ a r s) else 0
  have hg : ∀ a b m r n s, Continuous (g a b m r n s) := by
    intro a b m r n s
    unfold g
    by_cases h : b*m*n % H = a*r*s % H
    · simp only [h, ite_true, f, phase, ee]; fun_prop
    · simp only [h, ite_false]; exact continuous_const
  have he : major S H Y A I J η ψ β = ∫ θ in S, (eng H A I J (f θ) : ℂ) := by
    have hex (θ : ℝ) : (eng H A I J (f θ) : ℂ) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s θ :=
      (expand_eng H hH A I J (f θ)).trans (swap6 A I J (fun a b m r n s => g a b m r n s θ))
    simp_rw [hex]
    rw [integrate6 A I J S hS g hg]
    unfold major
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb' =>
      sum_congr rfl fun m hm => sum_congr rfl fun r hr =>
      sum_congr rfl fun n hn => sum_congr rfl fun s hs => ?_
    refine Eq.trans ?_ (kernel_eval S ψ H Y (b*m*n) (a*r*s) a b hψ hH hY
      (hmn b hb' m hm n hn) (hmn a ha r hr s hs)
      (etaW η Y b * mu m * β n) (etaW η Y a * mu r * β s))
    simp only [Nat.cast_mul, etaW, mu, Complex.ofReal_intCast, map_mul,
      Complex.conj_ofReal, map_intCast, Complex.star_def]
    ring
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono hS).trans_lt isCompact_Icc.measure_lt_top) ?_).trans
      (mul_le_mul_of_nonneg_left (arc_bound W Y hW hY) hE)
  intro θ hθ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eng H A I J (f θ) by
    unfold eng; positivity)]
  exact hb θ hθ
end CM55
end

/- The divided n interval is covered by two adjacent dyadic intervals. This includes the possible extra endpoint after rounding. -/
noncomputable section
open Finset
open scoped Classical
namespace CM55
def Dyad (C : ℝ) : Prop :=
  ∀ (Q U : ℕ) [NeZero Q], 1 ≤ U → ∀ (T : Finset (DirichletCharacter ℂ Q))
    (v : ℕ → ℂ) (P : ℝ), 0 ≤ P → (∀ n ∈ Ioc U (2*U), ‖v n‖ ≤ P) →
    (∑ χ ∈ T, ‖(U:ℂ)⁻¹ * ch Q (Ioc U (2*U)) v χ‖^2) ≤
      P^2 * (1 + 2*C*(T.card:ℝ)*(Q:ℝ)^((1:ℝ)/10000)*
        ((2*U:ℕ):ℝ)^((3:ℝ)/4+1/10000)/(U:ℝ))

theorem dyad_bound (C : ℝ) (hC : 1 ≤ C) (hd : Dyad C)
    (Q U : ℕ) [NeZero Q] (T : Finset (DirichletCharacter ℂ Q))
    (v : ℕ → ℂ) (P t : ℝ) (hP : 0 ≤ P) (ht : 1 ≤ t)
    (hv : ∀ n, ‖v n‖ ≤ P) (hT : (T.card:ℝ) ≤ t) (hQ : (Q:ℝ)^((1:ℝ)/10000) ≤ t^2)
    (hU : t^15 ≤ (U:ℝ)) :
    (∑ χ ∈ T, ‖ch Q (Ioc U (2*U)) v χ‖^2) ≤ (U:ℝ)^2 * (P^2 * (1 + 4*C)) := by
  have hu : (1:ℝ) ≤ U := (one_le_pow₀ ht).trans hU
  have hu' : 1 ≤ U := by exact_mod_cast hu
  have hp : 0 < (U:ℝ) := by linarith
  have hc : 0 ≤ C := by linarith
  have ht' : 0 ≤ t := by linarith
  have h1 : t^3 ≤ (U:ℝ)^((1:ℝ)/5) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hU (by norm_num : (0:ℝ) ≤ 1/5))
    rw [← Real.rpow_natCast_mul ht']
    norm_num
  have h2 : ((2*U:ℕ):ℝ)^((3:ℝ)/4+1/10000) ≤ 2 * (U:ℝ)^((4:ℝ)/5) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) (by positivity) (by norm_num)
  have h3 : 2*C*(T.card:ℝ)*(Q:ℝ)^((1:ℝ)/10000)*
        ((2*U:ℕ):ℝ)^((3:ℝ)/4+1/10000)/(U:ℝ) ≤ 4*C := by
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ 2*C*t*t^2*(2 * (U:ℝ)^((4:ℝ)/5)) := by gcongr
      _ = 4*C*t^3*(U:ℝ)^((4:ℝ)/5) := by ring
      _ ≤ 4*C*(U:ℝ)^((1:ℝ)/5)*(U:ℝ)^((4:ℝ)/5) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; norm_num
  have hh := hd Q U hu' T v P hP (fun n _ => hv n)
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum] at hh
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hh
  exact hh.trans (by gcongr)

theorem mean_bound (C : ℝ) (hC : 1 ≤ C) (hd : Dyad C)
    (Q N d : ℕ) [NeZero Q] (T : Finset (DirichletCharacter ℂ Q))
    (J : Finset ℕ) (v : ℕ → ℂ) (P t : ℝ) (hP : 0 ≤ P) (ht : 2 ≤ t)
    (hv : ∀ n, ‖v n‖ ≤ P) (hT : (T.card:ℝ) ≤ t) (hQ : (Q:ℝ)^((1:ℝ)/10000) ≤ t^2)
    (hd' : 0 < d) (hN : t^50 ≤ (N:ℝ)/d) (hJ : J ⊆ Ioc N (2*N)) :
    (∑ χ ∈ T, ‖ch Q (divset J d) (fun l => v (d*l)) χ‖^2) ≤
      10 * (1+4*C) * P^2 * ((N:ℝ)/d)^2 := by
  let U := N / d
  have hd0 : (0:ℝ) < d := by positivity
  have hU : (U:ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  have hU' : (N:ℝ)/d < (U:ℝ)+1 := (div_lt_iff₀ hd0).mpr (by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd').mp (show N / d < U + 1 from Nat.lt_succ_self _))
  have ht1 : 1 ≤ t := by linarith
  have hu : t^15 ≤ (U:ℝ) := by
    have hg : t^16 ≤ t^50 := pow_le_pow_right₀ ht1 (by decide)
    rw [pow_succ] at hg
    nlinarith [one_le_pow₀ (n:=15) ht1]
  have hu1 : 1 ≤ U := by exact_mod_cast (one_le_pow₀ ht1).trans hu
  let B := divset J d
  let w := fun l => if l ∈ B then v (d*l) else 0
  have hw (l) : ‖w l‖ ≤ P := by unfold w; split; exact hv _; simpa
  have hs : B ⊆ Ioc U (2*U) ∪ Ioc (2*U) (2*(2*U)) := by
    intro l hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hl
    obtain ⟨hjn,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp (hJ hjn)
    have h1 : U < n / d := (Nat.div_lt_iff_lt_mul hd').mpr (by rwa [Nat.div_mul_cancel hdiv])
    have h2 : n / d < 2*U+2 := (Nat.div_lt_iff_lt_mul hd').mpr (by
      have hh := (Nat.div_lt_iff_lt_mul hd').mp (show N / d < U + 1 from Nat.lt_succ_self _)
      nlinarith)
    simp only [mem_union, mem_Ioc]; omega
  have he (χ : DirichletCharacter ℂ Q) :
      ch Q B (fun l => v (d*l)) χ =
      ch Q (Ioc U (2*U)) w χ + ch Q (Ioc (2*U) (2*(2*U))) w χ := by
    unfold ch
    rw [← sum_union (by simp [disjoint_left]; omega : Disjoint (Ioc U (2*U)) (Ioc (2*U) (2*(2*U))))]
    simp only [w, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  have hA := dyad_bound C hC hd Q U T w P t hP ht1 hw hT hQ hu
  have hB := dyad_bound C hC hd Q (2*U) T w P t hP ht1 hw hT hQ (by push_cast; linarith)
  have hc : 0 ≤ C := by linarith
  change (∑ χ ∈ T, ‖ch Q B _ χ‖^2) ≤ _
  calc
    _ ≤ ∑ χ ∈ T, (2 * ‖ch Q (Ioc U (2*U)) w χ‖^2 +
                     2 * ‖ch Q (Ioc (2*U) (2*(2*U))) w χ‖^2) := by
      refine sum_le_sum fun χ _ => ?_
      rw [he]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖ch Q (Ioc U (2*U)) w χ‖ - ‖ch Q (Ioc (2*U) (2*(2*U))) w χ‖)])
    _ ≤ 10 * (1+4*C) * P^2 * (U:ℝ)^2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      push_cast at hB
      linear_combination 2*hA + 2*hB
    _ ≤ _ := by gcongr
end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

theorem ch_triv (Q Y : ℕ) (A : Finset ℕ) (w : ℕ → ℂ)
    (hY : 1 ≤ Y) (hA : A ⊆ Icc Y (4*Y)) (hw : ∀ b ∈ A, ‖w b‖ ≤ 1)
    (χ : DirichletCharacter ℂ Q) : ‖ch Q A w χ‖ ≤ 4*(Y:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ A, (1:ℝ) := by
      refine sum_le_sum fun b hb => ?_
      rw [norm_mul]
      exact (mul_le_mul (hw b hb) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (A.card : ℝ) := by simp
    _ ≤ _ := by
      have hh := card_le_card hA
      rw [Nat.card_Icc] at hh
      exact_mod_cast (show A.card ≤ 4*Y by omega)

theorem medium_layer {ι : Type} [Fintype ι] (a u v : ι → ℂ) (Z P Y M T F : ℝ)
    (hP : 100 ≤ P) (_hY : 0 ≤ Y) (hM : 0 ≤ M) (hT : 0 ≤ T) (hF : 0 ≤ F) (hZ : 0 < Z)
    (ha : ∀ i, ‖a i‖ ≤ 4*Y)
    (hu : ∀ i, ‖u i‖ ≤ P*M/Z)
    (hm : F * (∑ i, ‖u i * v i‖^2) ≤ P^2 * (4*(M*T)) * P^3)
    (hf : F*(M*T) ≤ P)
    (hv : (∑ i ∈ univ.filter (fun i => Y/Z < ‖a i‖), ‖v i‖^2) ≤ P*P^2*T^2) :
    F * (∑ i, ‖a i * u i * v i‖^2) ≤ P^8 * Y^2 * (M*T) / Z^2 := by
  have hp : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  let S := univ.filter (fun i => Y/Z < ‖a i‖)
  have hx : (∑ i, ‖a i * u i * v i‖^2) ≤
      (Y/Z)^2 * (∑ i, ‖u i * v i‖^2) + (4*Y)^2 * (P*M/Z)^2 * ∑ i ∈ S, ‖v i‖^2 := by
    unfold S
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      gcongr
      · exact ha i
      · exact hu i
    · rw [mul_zero, add_zero, mul_assoc, norm_mul, mul_pow]
      gcongr
      exact le_of_not_gt (by assumption)
  calc
    _ ≤ F*((Y/Z)^2 * (∑ i, ‖u i * v i‖^2) + (4*Y)^2 * (P*M/Z)^2 * ∑ i ∈ S, ‖v i‖^2) :=
      mul_le_mul_of_nonneg_left hx hF
    _ = (Y/Z)^2 * (F * ∑ i, ‖u i * v i‖^2) +
        F * ((4*Y)^2 * (P*M/Z)^2) * ∑ i ∈ S, ‖v i‖^2 := by ring
    _ ≤ (Y/Z)^2 * (P^2 * (4*(M*T)) * P^3) + F * ((4*Y)^2 * (P*M/Z)^2) * (P*P^2*T^2) :=
      (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity)))
    _ = (4 + 16*(F*(M*T))) * P^5 * Y^2 * (M*T) / Z^2 := by ring
    _ ≤ P^3 * P^5 * Y^2 * (M*T) / Z^2 := by
      have ht : 4 + 16*(F*(M*T)) ≤ P^3 := by
        have hh : P^2 ≤ P^3 := pow_le_pow_right₀ hp (by decide)
        nlinarith
      gcongr
    _ = _ := by ring

theorem big_layer {ι : Type} [Fintype ι] (a u v : ι → ℂ) (P Y M T F : ℝ)
    (hP : 100 ≤ P) (_hY : 0 ≤ Y) (hM : 0 ≤ M) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (ha : ∀ i, ‖a i‖ ≤ 4*Y)
    (hm : F * (∑ i, ‖u i * v i‖^2) ≤ P^2 * (4*(M*T)) * P^3) :
    F * (∑ i, ‖a i * u i * v i‖^2) ≤ P^8 * Y^2 * (M*T) := by
  have hp : 0 < P := by linarith
  calc
    _ ≤ F * ((4*Y)^2 * ∑ i, ‖u i * v i‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hF
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc, norm_mul, mul_pow]
      gcongr
      exact ha i
    _ = (4*Y)^2 * (F * ∑ i, ‖u i * v i‖^2) := by ring
    _ ≤ (4*Y)^2 * (P^2 * (4*(M*T)) * P^3) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 64 * P^5 * Y^2 * (M*T) := by ring
    _ ≤ P^3 * P^5 * Y^2 * (M*T) := by
      have hh : (64:ℝ) ≤ P^3 := by
        exact le_trans (by norm_num : (64:ℝ) ≤ 100^3) (by gcongr)
      gcongr
    _ = _ := by ring
end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

def PairEst : Prop :=
  ∀ (Q X : ℕ) [NeZero Q] (I J : Finset ℕ) (u v : ℕ → ℂ)
    (V : ℝ), 0 ≤ V → (∀ m ∈ I, ‖u m‖ ≤ 1) → (∀ l ∈ J, ‖v l‖ ≤ V) →
    (∀ m ∈ I, ∀ l ∈ J, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l < Q) →
    (Q.totient : ℝ)⁻¹ * (∑ χ : DirichletCharacter ℂ Q, ‖ch Q I u χ * ch Q J v χ‖ ^ 2) ≤
      V ^ 2 * X * (1+Real.log (X:ℝ))^3

def CountEst : Prop :=
  ∀ (R X : ℕ) (A I J : Finset ℕ), 0 < R → (∀ b ∈ A, b.Coprime R) →
    (∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X ∧ m * n < R) →
    eng R A I J (fun _ _ _ => 1) ≤ (A.card : ℝ)^2 * X * (1+Real.log (X:ℝ))^3

theorem mu_le (m : ℕ) : ‖mu m‖ ≤ 1 := by
  rw [mu, Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one : |ArithmeticFunction.moebius m| ≤ 1)

structure Frame (H R M N Y : ℕ) (P Z t : ℝ) (A I J : Finset ℕ) (v : ℕ → ℂ) : Prop where
  hP : 100 ≤ P
  hZ : 0 < Z
  ht : 2 ≤ t
  hM : 0 < M
  hN : 0 < N
  hY : 1 ≤ Y
  hMN : M*N < H
  hHR : H ≤ R
  hR : R ≤ H^2
  hlog : 1 + Real.log ((4:ℝ)*H) ≤ P
  hA : A ⊆ Icc Y (4*Y)
  hI : I ⊆ Ioc M (2*M)
  hJ : J ⊆ Ioc N (2*N)
  hab : ∀ b ∈ A, b.Coprime R
  him : ∀ m ∈ I, m.Coprime R
  hmn : ∀ m ∈ I, ∀ n ∈ J, m*n < H
  hv : ∀ n, ‖v n‖ ≤ P
  hnum : t^100 ≤ (N:ℝ)
  hcut : (H:ℝ)^((1:ℝ)/2) * t^50 ≤ (H:ℝ)
  htQ : ∀ Q : ℕ, Q ≤ R → (Q:ℝ)^((1:ℝ)/10000) ≤ t^2
  hphi : ∀ Q : ℕ, 1 ≤ Q → Q ≤ R → (Q:ℝ) ≤ (Q.totient:ℝ)*P
  hsum : (∑ d ∈ R.divisors, (1:ℝ)/d) ≤ P
  htail : (R.divisors.card:ℝ) * Z^2 ≤ t^50
  hu : ∀ (Q : ℕ) [NeZero Q], Q ∣ R → ∀ i, cvx I i →
      ∀ χ : DirichletCharacter ℂ Q, ‖ch Q i mu χ‖ ≤ P*M/Z
  hs : ∀ (Q : ℕ) [NeZero Q], Q ∣ R → (H:ℝ)^((1:ℝ)/2) ≤ Q →
      ∀ a ⊆ A, ∀ w : ℕ → ℂ, (∀ b ∈ a, ‖w b‖ ≤ 1) →
        ((univ.filter (fun χ : DirichletCharacter ℂ Q => (Y:ℝ)/Z < ‖ch Q a w χ‖)).card:ℝ) ≤ t

variable {H R M N Y : ℕ} {P Z t : ℝ} {A I J : Finset ℕ} {v : ℕ → ℂ}
variable (f : Frame H R M N Y P Z t A I J v)
include f

theorem Frame.prod (m : ℕ) (hm : m ∈ I) (n : ℕ) (hn : n ∈ J) :
    1 ≤ m*n ∧ m*n ≤ 4*M*N ∧ m*n < R := by
  obtain ⟨hm1,hm2⟩ := mem_Ioc.mp (f.hI hm)
  obtain ⟨hn1,hn2⟩ := mem_Ioc.mp (f.hJ hn)
  exact ⟨Nat.mul_pos (by omega) (by omega),
    (Nat.mul_le_mul hm2 hn2).trans_eq (by ring), (f.hmn m hm n hn).trans_le f.hHR⟩

theorem Frame.xlog (X : ℕ) (hX : X ≤ 4*M*N) : 1 + Real.log (X:ℝ) ≤ P := by
  by_cases hx : X = 0
  · rw [hx, Nat.cast_zero, Real.log_zero, add_zero]; exact le_trans (by norm_num) f.hP
  refine le_trans (add_le_add_right (Real.log_le_log (by positivity : (0:ℝ) < X) ?_) _) f.hlog
  exact_mod_cast hX.trans (show 4*M*N ≤ 4*H by rw [mul_assoc]; gcongr; exact f.hMN.le)

theorem Frame.count (hc : CountEst) :
    eng R A I J (fun _ _ _ => 1) ≤ P^4 * (Y:ℝ)^2 * ((M:ℝ)*N) := by
  have hP := f.hP
  have hp : 0 < P := by linarith
  have hR : 0 < R := (Nat.zero_le _).trans_lt (f.hMN.trans_le f.hHR)
  have ha : (A.card:ℝ) ≤ 4*Y := by
    have hh := card_le_card f.hA
    have hy := f.hY
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show A.card ≤ 4*Y by omega)
  refine (hc R (4*M*N) A I J hR f.hab f.prod).trans ?_
  have hx := f.xlog (4*M*N) le_rfl
  have hl := Real.log_nonneg (show (1:ℝ) ≤ ↑(4*M*N) by
    exact_mod_cast (show 1 ≤ 4*M*N from Nat.mul_pos (Nat.mul_pos (by decide) f.hM) f.hN))
  calc
    _ ≤ (4*(Y:ℝ))^2 * ↑(4*M*N) * P^3 := by gcongr
    _ = 64 * P^3 * (Y:ℝ)^2 * ((M:ℝ)*N) := by push_cast; ring
    _ ≤ P * P^3 * (Y:ℝ)^2 * ((M:ℝ)*N) := by gcongr; linarith
    _ = _ := by ring

theorem Frame.pair (hp : PairEst) (i j : Finset ℕ) (hi : i ⊆ I) (hj : j ⊆ J)
    (d Q : ℕ) [NeZero Q] (hd : 0 < d) (hdQ : d*Q = R) :
    (Q.totient:ℝ)⁻¹ * (∑ χ : DirichletCharacter ℂ Q,
      ‖ch Q i mu χ * ch Q (divset j d) (fun l => v (d*l)) χ‖^2) ≤
      P^2 * (4*((M:ℝ)*((N:ℝ)/d))) * P^3 := by
  let X := 4*M*N/d
  have hP := f.hP
  have hp0 : 0 < P := by linarith
  have hmn : ∀ m ∈ i, ∀ l ∈ divset j d, 1 ≤ m*l ∧ m*l ≤ X ∧ m*l < Q := by
    intro m hm l hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hl
    obtain ⟨hn',hdn⟩ := mem_filter.mp hn
    obtain ⟨h1,h2,h3⟩ := f.prod m (hi hm) n (hj hn')
    have he : m*(n/d)*d = m*n := by rw [mul_assoc, Nat.div_mul_cancel hdn]
    refine ⟨Nat.pos_of_mul_pos_right (show 0 < m*(n/d)*d by omega),
      (Nat.le_div_iff_mul_le hd).mpr (he.le.trans h2), ?_⟩
    exact (Nat.mul_lt_mul_right hd).mp (by rw [he, mul_comm Q, hdQ]; exact h3)
  refine (hp Q X i (divset j d) mu (fun l => v (d*l)) P hp0.le (fun m _ => mu_le m)
    (fun l _ => f.hv _) hmn).trans ?_
  have hx : (X:ℝ) ≤ 4*((M:ℝ)*((N:ℝ)/d)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_assoc]
    exact_mod_cast Nat.div_mul_le_self (4*M*N) d
  have hl := f.xlog X (Nat.div_le_self _ _)
  have hlog : 0 ≤ Real.log (X:ℝ) := by
    by_cases hh : X = 0
    · simp [hh]
    exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh))
  gcongr
end CM55
end

/- Small d and large d are bounded separately. The two terms in the majorant sum by a harmonic estimate and a divisor count, respectively. -/
noncomputable section
open Finset
open scoped Classical
namespace CM55

def FiberEst : Prop :=
  ∀ (R : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ),
    0 < R → (∀ b ∈ A, b.Coprime R) → (∀ m ∈ I, m.Coprime R) →
    eng R A I J (fun b m n => w b * u m * v n) =
      ∑ d ∈ R.divisors, lay R d A I J w u v

variable {H R M N Y : ℕ} {P Z t : ℝ} {A I J : Finset ℕ} {v : ℕ → ℂ}
variable (f : Frame H R M N Y P Z t A I J v)
include f

set_option maxHeartbeats 900000 in
theorem Frame.each (hp : PairEst) (C : ℝ) (hc : 1 ≤ C) (hc' : 10*(1+4*C) ≤ P) (hdy : Dyad C)
    (w : ℕ → ℂ) (hw : ∀ b ∈ A, ‖w b‖ ≤ 1)
    (a : Finset ℕ) (ha : a ⊆ A) (i : Finset ℕ) (hi : cvx I i) (j : Finset ℕ) (hj : j ⊆ J)
    (d : ℕ) (hd : d ∈ R.divisors) :
    lay R d a i j w mu v ≤ P^8 * (Y:ℝ)^2 * ((M:ℝ)*N) * ((1:ℝ)/d / Z^2 + 1/t^50) := by
  have hP := f.hP
  have hP0 : 0 < P := by linarith
  have ht := f.ht
  have ht0 : 0 < t := by linarith
  have hZ := f.hZ
  obtain ⟨hdr,hr⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdr (Nat.pos_of_ne_zero hr)
  have hd' : (0:ℝ) < d := by positivity
  let Q := R/d
  have hQ : 0 < Q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hdr) hd0
  let : NeZero Q := ⟨hQ.ne'⟩
  have hdQ : d*Q = R := Nat.mul_div_cancel' hdr
  have hQR : Q ∣ R := ⟨d,by rw [mul_comm,hdQ]⟩
  have hq : Q ≤ R := Nat.div_le_self _ _
  have hpr : (H:ℝ) ≤ (d:ℝ)*Q := by exact_mod_cast f.hHR.trans_eq hdQ.symm
  have hw' : ∀ b ∈ a, ‖w b‖ ≤ 1 := fun b hb => hw b (ha hb)
  have hab := ch_triv Q Y a w f.hY (ha.trans f.hA) hw'
  have hm := f.pair hp i j hi.1 hj d Q hd0 hdQ
  let U := ch Q i mu
  let V := ch Q (divset j d) (fun l => v (d*l))
  let L := ch Q a w
  let F := (Q.totient:ℝ)⁻¹
  have hf : 0 ≤ F := by unfold F; positivity
  unfold lay
  rw [dite_eq_right (show R / d ≠ 0 from hQ.ne')]
  change F * (∑ χ, ‖L χ * U χ * V χ‖^2) ≤ _
  rw [mul_add]
  by_cases h : (d:ℝ) ≤ t^50
  · have hlo : (H:ℝ)^((1:ℝ)/2) ≤ Q := by
      apply le_of_mul_le_mul_right _ hd'
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
        (f.hcut.trans (hpr.trans_eq (mul_comm _ _)))
    have hN : t^50 ≤ (N:ℝ)/d := by
      rw [le_div_iff₀ hd']
      calc
        _ ≤ t^50*t^50 := by gcongr
        _ = t^100 := by ring
        _ ≤ _ := f.hnum
    let S := univ.filter (fun χ => (Y:ℝ)/Z < ‖L χ‖)
    have hs : (S.card:ℝ) ≤ t := f.hs Q hQR hlo a ha w hw'
    have hv : (∑ χ ∈ S, ‖V χ‖^2) ≤ P*P^2*((N:ℝ)/d)^2 :=
      (mean_bound C hc hdy Q N d S j v P t hP0.le ht f.hv hs (f.htQ Q hq) hd0 hN
        (hj.trans f.hJ)).trans (by gcongr)
    have hf' : F*((M:ℝ)*((N:ℝ)/d)) ≤ P := by
      have hφ : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
      unfold F
      rw [inv_mul_le_iff₀ hφ, ← mul_div_assoc]
      apply le_trans _ (f.hphi Q hQ hq)
      rw [div_le_iff₀ hd', mul_comm (Q:ℝ)]
      exact le_trans (by exact_mod_cast f.hMN.le) hpr
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (medium_layer L U V Z P Y M ((N:ℝ)/d) F hP (by positivity) (by positivity)
      (by positivity) hf hZ hab (f.hu Q hQR i hi) hm hf' hv).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (big_layer L U V P Y M ((N:ℝ)/d) F hP (by positivity) (by positivity)
      (by positivity) hf hab hm).trans ?_
    calc
      _ = P^8 * (Y:ℝ)^2 * ((M:ℝ)*N) * (1/(d:ℝ)) := by ring
      _ ≤ _ := by gcongr; exact le_of_not_ge h

theorem Frame.total (hp : PairEst) (he : FiberEst) (C : ℝ) (hc : 1 ≤ C)
    (hc' : 10*(1+4*C) ≤ P) (hdy : Dyad C) (w : ℕ → ℂ) (hw : ∀ b ∈ A, ‖w b‖ ≤ 1)
    (a : Finset ℕ) (ha : a ⊆ A) (i : Finset ℕ) (hi : cvx I i) (j : Finset ℕ) (hj : j ⊆ J) :
    eng R a i j (fun b m n => w b * mu m * v n) ≤ P^10 * (Y:ℝ)^2 * ((M:ℝ)*N) / Z^2 := by
  have hP := f.hP
  have hP0 : 0 < P := by linarith
  have ht := f.ht
  have ht0 : 0 < t := by linarith
  have hZ := f.hZ
  have hR : 0 < R := (Nat.zero_le _).trans_lt (f.hMN.trans_le f.hHR)
  rw [he R a i j w mu v hR (fun b hb => f.hab b (ha hb)) (fun m hm => f.him m (hi.1 hm))]
  refine (sum_le_sum (f.each hp C hc hc' hdy w hw a ha i hi j hj)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]
  have hh : (R.divisors.card:ℝ)*(1/t^50) ≤ 1/Z^2 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact f.htail
  calc
    _ ≤ P^8 * (Y:ℝ)^2 * ((M:ℝ)*N) * (P/Z^2 + 1/Z^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right f.hsum (by positivity)) hh)
        (by positivity)
    _ = P^8 * (Y:ℝ)^2 * ((M:ℝ)*N) * ((P+1)/Z^2) := by ring
    _ ≤ P^8 * (Y:ℝ)^2 * ((M:ℝ)*N) * (P^2/Z^2) := by gcongr; nlinarith
    _ = _ := by ring
end CM55
end

noncomputable section
namespace CM55
theorem budget (P W C q X Y : ℝ)
    (hP : 100 ≤ P) (hW : 1 ≤ W) (hw : W ≤ P)
    (hc : 0 < C) (hc' : C ≤ P) (_hq : 0 ≤ q) (hq' : q ≤ W)
    (hx : 0 ≤ X) (_hy : 0 ≤ Y) :
    q * (C * (((⌈P^9⌉₊:ℕ):ℝ)^6 * (P^10 * Y^2 * X / (P^40)^2) +
      (W / ((⌈P^9⌉₊:ℕ):ℝ))^2 * P^2 * (P^4 * Y^2 * X))) ≤ Y^2 * X / P^6 := by
  have hp : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  have hw0 : 0 < W := by linarith
  have hk : P^9 ≤ (⌈P^9⌉₊:ℝ) := Nat.le_ceil _
  have hk' : (⌈P^9⌉₊:ℝ) ≤ 2*P^9 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ P^9 by positivity), one_le_pow₀ (n:=9) hp]
  have hqP := hq'.trans hw
  calc
    _ ≤ P * (P * ((2*P^9)^6 * (P^10 * Y^2 * X / (P^40)^2) +
        (P / P^9)^2 * P^2 * (P^4 * Y^2 * X))) := by gcongr
    _ = Y^2 * X / P^6 * (64 / P^8 + 1 / P^2) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      have h₁ : (64:ℝ) / P^8 ≤ 1/2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact le_trans (by norm_num : (64:ℝ)*2 ≤ 100^8) (by gcongr)
      have h₂ : (1:ℝ) / P^2 ≤ 1/2 := by gcongr; nlinarith
      linarith

theorem last_budget (P W D X Y : ℝ) (hp : 100 ≤ P) (hw : 1 ≤ W) (hw' : W ≤ P)
    (hd : 0 < D) (hd' : D ≤ P) (hx : 0 ≤ X) (hy : 0 < Y) :
    Y^2 * X / P^6 * (16 * W^3 / Y) ≤ 1 * X * Y / D := by
  have hp0 : 0 < P := by linarith
  have hw0 : 0 < W := by linarith
  calc
    _ ≤ Y^2 * X / P^6 * (16 * P^3 / Y) := by gcongr
    _ = 1 * X * Y / P * (16/P^2) := by field_simp
    _ ≤ 1 * X * Y / P := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith))
    _ ≤ _ := by gcongr
end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55
def BoxEst (C : ℝ) : Prop :=
    ∀ (H M N Y R K : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
      (W V E F δ : ℝ),
      0 < M → 0 < N → 0 < Y → 0 < K → 0 ≤ W → 0 ≤ V →
      0 ≤ E → 0 ≤ F → M * N < H →
      A ⊆ Finset.Icc Y (4 * Y) → I ⊆ Finset.Ioc M (2 * M) →
      J ⊆ Finset.Ioc N (2 * N) →
      (∀ b ∈ A, ‖w b‖ ≤ 1) → (∀ m ∈ I, ‖u m‖ ≤ 1) →
      (∀ n ∈ J, ‖v n‖ ≤ V) → |δ| ≤ 2 * W / (Y : ℝ) →
      eng R A I J (fun _ _ _ => 1) ≤ F →
      (∀ a ⊆ A, ∀ i, cvx I i → ∀ j ⊆ J,
        eng R a i j (fun b m n => w b * u m * v n) ≤ E) →
      eng R A I J (fun b m n => w b * u m * v n * ee (δ * (↑(b * m * n) : ℝ) / H)) ≤
        C * ((K : ℝ)^6 * E + (W / K)^2 * V^2 * F)

set_option maxHeartbeats 800000 in
theorem finish (H M N Y : ℕ) (A I J : Finset ℕ) (η ψ : ℝ → ℝ) (β : ℕ → ℂ)
    (W D P t C K : ℝ) (hW : 1 ≤ W) (hw : W ≤ P) (hd : 0 < D) (hd' : D ≤ P)
    (hc : 1 ≤ C) (hc' : 10*(1+4*C) ≤ P) (hdy : Dyad C)
    (hk : 0 < K) (hk' : K ≤ P) (hbox : BoxEst K)
    (hp : PairEst) (he : FiberEst) (hct : CountEst)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hψ : ∀ x, |x| ≤ 4 → ψ x = 1)
    (hf : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ W → Frame H (q*H) M N Y P (P^40) t A I J β) :
    ‖major (arcs W Y) H Y A I J η ψ β‖ ≤ 1 * ((M:ℝ)*N) * Y / D := by
  have f := hf 1 le_rfl (by simpa)
  have hH : 0 < H := (Nat.zero_le _).trans_lt f.hMN
  have hY : 0 < Y := f.hY
  have hP := f.hP
  have hp0 : 0 < P := by linarith
  have hw0 : 0 < W := by linarith
  have hmn : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, b*m*n ≤ 4*Y*H := by
    intro b hb m hm n hn
    rw [mul_assoc]
    exact Nat.mul_le_mul (mem_Icc.mp (f.hA hb)).2 (f.hmn m hm n hn).le
  refine le_trans (major_bound H Y A I J η ψ β W ((Y:ℝ)^2*((M:ℝ)*N)/P^6)
    hW hH hY hψ hmn (by positivity) ?_) (last_budget _ _ _ _ _ hP hW hw hd hd' (by positivity)
      (by positivity))
  rintro θ ⟨_,_,q,hq,j,_,_,hδ⟩
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have hqW := (Nat.cast_le.mpr hq2).trans (Nat.floor_le hw0.le)
  have g := hf q hq1 hqW
  let w := fun b : ℕ => etaW η Y b * ee (-θ*b)
  have hb : ∀ b ∈ A, ‖w b‖ ≤ 1 := by
    intro b _
    unfold w
    rw [norm_mul, ee_size, mul_one, etaW, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hη _).1]
    exact (hη _).2
  have hb' := hbox H M N Y (q*H) ⌈P^9⌉₊ A I J w mu β W P
    (P^10*(Y:ℝ)^2*((M:ℝ)*N)/(P^40)^2) (P^4*(Y:ℝ)^2*((M:ℝ)*N))
    (θ - (j:ℝ)/q) g.hM g.hN hY (by positivity) hw0.le hp0.le (by positivity)
    (by positivity) g.hMN g.hA g.hI g.hJ hb (fun m _ => mu_le m)
    (fun n _ => g.hv n) hδ (g.count hct) (g.total hp he C hc hc' hdy w hb)
  exact (phase_le H q A I J (etaW η Y) mu β j θ hH hq1).trans
    ((mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg q)).trans
      (budget P W K q ((M:ℝ)*N) Y hP hW hw hk hk' (by positivity) hqW (by positivity)
        (by positivity)))
end CM55
end

/- Grid geometry and uniform approximation for the residual phase. -/
noncomputable section
open Finset
open scoped Classical

namespace CM55

theorem box_ee_norm (x : ℝ) : ‖ee x‖ = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

private theorem box_ee_sub (x y : ℝ) : ‖ee x - ee y‖ ≤ 8 * |x - y| := by
  have hmul : ee x = ee y * ee (x - y) := by
    rw [ee, ee, ee, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, ← mul_sub_one, norm_mul, box_ee_norm, one_mul, ee]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |Real.sin (2 * Real.pi * (x - y) / 2)|
        ≤ 2 * |2 * Real.pi * (x - y) / 2| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * Real.pi * |x - y| := by
      rw [show 2 * Real.pi * (x - y) / 2 = Real.pi * (x - y) by ring,
        abs_mul, abs_of_pos Real.pi_pos]
      ring
    _ ≤ _ := by gcongr; linarith [Real.pi_lt_four]

def box_index (K T n : ℕ) : ℕ := ⌊(K : ℝ) * ((n : ℝ) / (T : ℝ))⌋₊

def box_center (K i : ℕ) : ℝ := (i : ℝ) / K

theorem box_index_mono (K T : ℕ) : Monotone (box_index K T) := by
  intro a b hab
  unfold box_index
  apply Nat.floor_mono
  gcongr

theorem box_index_mem {K T n : ℕ} (hT : 0 < T) (hn : n ≤ 4 * T) :
    box_index K T n ∈ range (4 * K + 1) := by
  rw [mem_range, Nat.lt_succ_iff, box_index]
  apply Nat.floor_le_of_le
  push_cast
  rw [mul_comm (4 : ℝ)]
  have hn' : (n : ℝ) / T ≤ 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < T)).2
    exact_mod_cast hn
  gcongr

private theorem box_center_bounds {K T n : ℕ} (hK : 0 < K) :
    0 ≤ box_center K (box_index K T n) ∧
    box_center K (box_index K T n) ≤ (n : ℝ) / T ∧
    (n : ℝ) / T - box_center K (box_index K T n) ≤ 1 / (K : ℝ) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hkn : (0 : ℝ) ≤ (K : ℝ) * ((n : ℝ) / T) := by positivity
  refine ⟨by unfold box_center; positivity, ?_, ?_⟩
  · rw [box_center, div_le_iff₀ hk, mul_comm]
    exact Nat.floor_le hkn
  · have h := Nat.lt_floor_add_one ((K : ℝ) * ((n : ℝ) / T))
    rw [box_center, sub_le_iff_le_add, ← add_div, le_div_iff₀ hk, mul_comm]
    exact (by simpa [box_index, add_comm] using h.le)

private theorem box_product_bound {x y z a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z)
    (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4)
    (hx' : x-a ≤ t) (hy' : y-b ≤ t) (hz' : z-c ≤ t) :
    |x*y*z-a*b*c| ≤ 48*t := by
  have hx0 := ha.trans hax
  have hy0 := hb.trans hby
  have hz0 := hc.trans hcz
  have ht : 0 ≤ t := (sub_nonneg.mpr hax).trans hx'
  have hxyz : a*b*c ≤ x*y*z := by gcongr
  rw [abs_of_nonneg (sub_nonneg.mpr hxyz)]
  calc
    x*y*z-a*b*c = (x-a)*y*z + a*(y-b)*z + a*b*(z-c) := by ring
    _ ≤ t*4*4 + 4*t*4 + 4*4*t := by
      gcongr
      · exact hax.trans hx
      · exact hax.trans hx
      · exact hby.trans hy
    _ = _ := by ring

theorem box_phase_bound {H M N Y K b m n : ℕ} {W δ : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hK : 0 < K) (hW : 0 ≤ W)
    (hMN : M*N < H) (hb : b ≤ 4*Y) (hm : m ≤ 4*M) (hn : n ≤ 4*N)
    (hδ : |δ| ≤ 2*W / (Y : ℝ)) :
    ‖ee (δ * (↑(b * m * n) : ℝ) / H) -
      ee ((δ * (Y : ℝ) * M * N / H) * box_center K (box_index K Y b) *
        box_center K (box_index K M m) * box_center K (box_index K N n))‖ ≤
      768 * (W / K) := by
  have hH : (0 : ℝ) < H := by exact_mod_cast (Nat.zero_le _ |>.trans_lt hMN)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hMN' : (M : ℝ) * N ≤ H := by exact_mod_cast hMN.le
  let τ := δ * (Y : ℝ) * M * N / H
  have hτ : |τ| ≤ 2 * W := by
    dsimp [τ]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hY', abs_of_pos hM',
      abs_of_pos hN', abs_of_pos hH, div_le_iff₀ hH]
    calc
      |δ| * Y * M * N ≤ 2 * W * M * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_div_iff₀ hY').1 hδ) hM'.le) hN'.le
      _ = 2 * W * (M * N) := by ring
      _ ≤ _ := by gcongr
  let x := (b : ℝ) / Y
  let y := (m : ℝ) / M
  let z := (n : ℝ) / N
  have hx : x ≤ 4 := (div_le_iff₀ hY').2 (by exact_mod_cast hb)
  have hy : y ≤ 4 := (div_le_iff₀ hM').2 (by exact_mod_cast hm)
  have hz : z ≤ 4 := (div_le_iff₀ hN').2 (by exact_mod_cast hn)
  obtain ⟨ha, hax, hx'⟩ := box_center_bounds (T := Y) (n := b) hK
  obtain ⟨hb, hby, hy'⟩ := box_center_bounds (T := M) (n := m) hK
  obtain ⟨hc, hcz, hz'⟩ := box_center_bounds (T := N) (n := n) hK
  have he : δ * (↑(b * m * n) : ℝ) / H = τ * (x*y*z) := by
    dsimp [τ, x, y, z]
    push_cast
    field_simp
  rw [he]
  refine (box_ee_sub _ _).trans ?_
  rw [show δ * (Y : ℝ) * M * N / H * box_center K (box_index K Y b) *
      box_center K (box_index K M m) * box_center K (box_index K N n) =
      τ * (box_center K (box_index K Y b) * box_center K (box_index K M m) *
        box_center K (box_index K N n)) by dsimp [τ]; ring, ← mul_sub, abs_mul]
  calc
    _ ≤ 8 * (2*W * (48*(1 / (K : ℝ)))) := by
      gcongr
      exact box_product_bound ha hb hc hax hby hcz hx hy hz hx' hy' hz'
    _ = _ := by ring

end CM55
end

noncomputable section
open Finset
open scoped Classical

namespace CM55

private theorem box_sum_partition {α β : Type*} [DecidableEq β] (S : Finset α)
    (Q : Finset β) (g : α → β) (hg : ∀ p ∈ S, g p ∈ Q) (f : β → α → ℂ) :
    ∑ p ∈ S, f (g p) p = ∑ i ∈ Q, ∑ p ∈ S.filter (fun p => g p = i), f i p := by
  calc
    _ = ∑ i ∈ Q, ∑ p ∈ S.filter (fun p => g p = i), f (g p) p :=
      (Finset.sum_fiberwise_of_maps_to hg _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2]

private theorem box_energy_approx {α : Type*} (S : Finset α) (Q : Finset ℕ)
    (g : α → ℕ) (f f₀ : α → ℂ) (T : ℝ) (_hT : 0 ≤ T)
    (herr : ∀ p ∈ S, ‖f p - f₀ p‖ ≤ T) :
    (∑ y ∈ Q, ‖∑ p ∈ S.filter (fun p => g p = y), f p‖^2) ≤
      2 * (∑ y ∈ Q, ‖∑ p ∈ S.filter (fun p => g p = y), f₀ p‖^2) +
      2 * T^2 * (∑ y ∈ Q, ‖∑ _p ∈ S.filter (fun p => g p = y), (1 : ℂ)‖^2) := by
  calc
    _ ≤ ∑ y ∈ Q, (2 * ‖∑ p ∈ S.filter (fun p => g p = y), f₀ p‖^2 +
          2 * T^2 * ‖∑ _p ∈ S.filter (fun p => g p = y), (1 : ℂ)‖^2) := by
      apply Finset.sum_le_sum
      intro y hy
      let U := S.filter (fun p => g p = y)
      have hcount : ‖∑ _p ∈ U, (1 : ℂ)‖ = (U.card : ℝ) := by simp
      have hf₀ : ‖∑ p ∈ U, (f p - f₀ p)‖ ≤ T * (U.card : ℝ) := by
        calc
          _ ≤ ∑ p ∈ U, ‖f p - f₀ p‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ U, T := Finset.sum_le_sum fun p hp => herr p (Finset.mem_filter.1 hp).1
          _ = _ := by simp [nsmul_eq_mul, mul_comm]
      have hnorm : ‖∑ p ∈ U, f p‖ ≤ ‖∑ p ∈ U, f₀ p‖ + T * (U.card : ℝ) := by
        rw [show (∑ p ∈ U, f p) = (∑ p ∈ U, f₀ p) + (∑ p ∈ U, (f p - f₀ p)) by
          rw [Finset.sum_sub_distrib]; abel]
        exact (norm_add_le _ _).trans (add_le_add_right hf₀ _)
      change ‖∑ p ∈ U, f p‖^2 ≤ 2 * ‖∑ p ∈ U, f₀ p‖^2 + 2 * T^2 * ‖∑ _p ∈ U, (1 : ℂ)‖^2
      rw [hcount]
      calc
        _ ≤ (‖∑ p ∈ U, f₀ p‖ + T * (U.card : ℝ))^2 := by gcongr
        _ ≤ _ := by nlinarith only [sq_nonneg (‖∑ p ∈ U, f₀ p‖ - T * (U.card : ℝ))]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem box_energy_triangle {α : Type*} (Q : Finset α) (R : Finset ℕ)
    (f : α → ℕ → ℂ) (E : ℝ) (_hE : 0 ≤ E)
    (hf : ∀ i ∈ Q, (∑ y ∈ R, ‖f i y‖^2) ≤ E) :
    (∑ y ∈ R, ‖∑ i ∈ Q, f i y‖^2) ≤ (Q.card : ℝ)^2 * E := by
  calc
    _ ≤ ∑ y ∈ R, (Q.card : ℝ) * ∑ i ∈ Q, ‖f i y‖^2 := by
      apply Finset.sum_le_sum
      intro y hy
      calc
        _ ≤ (∑ i ∈ Q, ‖f i y‖)^2 := by gcongr; exact norm_sum_le _ _
        _ ≤ _ := sq_sum_le_card_mul_sum_sq
    _ = (Q.card : ℝ) * ∑ i ∈ Q, ∑ y ∈ R, ‖f i y‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Q.card : ℝ) * ∑ _i ∈ Q, E := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf)
      positivity
    _ = _ := by simp [nsmul_eq_mul]; ring

private abbrev BoxTriple := ℕ × ℕ × ℕ

private def box_triples (A I J : Finset ℕ) : Finset BoxTriple := A ×ˢ (I ×ˢ J)

private def box_fiber (R y : ℕ) (S : Finset BoxTriple) : Finset BoxTriple :=
  S.filter (fun p => p.1 * p.2.1 * p.2.2 % R = y)

private theorem box_eng_eq (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    eng R A I J f = ∑ y ∈ range R, ‖∑ p ∈ box_fiber R y (box_triples A I J),
      f p.1 p.2.1 p.2.2‖^2 := by
  simp only [eng, box_fiber, box_triples, Finset.sum_filter, Finset.sum_product]

private def box_key (K M N Y : ℕ) (p : BoxTriple) : BoxTriple :=
  (box_index K Y p.1, box_index K M p.2.1, box_index K N p.2.2)

private theorem box_key_fiber (R y K M N Y : ℕ) (A I J : Finset ℕ) (i : BoxTriple) :
    (box_fiber R y (box_triples A I J)).filter (fun p => box_key K M N Y p = i) =
      box_fiber R y (box_triples
        (A.filter (fun b => box_index K Y b = i.1))
        (I.filter (fun m => box_index K M m = i.2.1))
        (J.filter (fun n => box_index K N n = i.2.2))) := by
  rcases i with ⟨ib, im, in'⟩
  ext ⟨b,m,n⟩
  simp only [box_fiber, box_triples, box_key, Finset.mem_filter, Finset.mem_product,
    Prod.mk.injEq]
  tauto

private theorem box_index_cvx (K T : ℕ) (I : Finset ℕ) (i : ℕ) :
    cvx I (I.filter (fun a => box_index K T a = i)) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb x hx hax hxb
  refine Finset.mem_filter.2 ⟨hx, le_antisymm ?_ ?_⟩
  · simpa only [(Finset.mem_filter.1 hb).2] using box_index_mono K T hxb
  · simpa only [(Finset.mem_filter.1 ha).2] using box_index_mono K T hax

theorem box_phase : ∃ C : ℝ, 0 < C ∧
    ∀ (H M N Y R K : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
      (W V E F δ : ℝ),
      0 < M → 0 < N → 0 < Y → 0 < K → 0 ≤ W → 0 ≤ V →
      0 ≤ E → 0 ≤ F → M * N < H →
      A ⊆ Finset.Icc Y (4 * Y) → I ⊆ Finset.Ioc M (2 * M) →
      J ⊆ Finset.Ioc N (2 * N) →
      (∀ b ∈ A, ‖w b‖ ≤ 1) → (∀ m ∈ I, ‖u m‖ ≤ 1) →
      (∀ n ∈ J, ‖v n‖ ≤ V) → |δ| ≤ 2 * W / (Y : ℝ) →
      eng R A I J (fun _ _ _ => 1) ≤ F →
      (∀ a ⊆ A, ∀ i, cvx I i → ∀ j ⊆ J,
        eng R a i j (fun b m n => w b * u m * v n) ≤ E) →
      eng R A I J (fun b m n => w b * u m * v n * ee (δ * (↑(b * m * n) : ℝ) / H)) ≤
        C * ((K : ℝ)^6 * E + (W / K)^2 * V^2 * F) := by
  refine ⟨1200000, by norm_num, ?_⟩
  intro H M N Y R K A I J w u v W V E F δ hM hN hY hK hW hV hE hF hMN
    hA hI hJ hw hu hv hδ hcoll hbox
  let grid := range (4 * K + 1)
  let Q := box_triples grid grid grid
  let S := box_triples A I J
  let c : BoxTriple → ℂ := fun p => w p.1 * u p.2.1 * v p.2.2
  let phase : BoxTriple → ℂ := fun p => ee (δ * (↑(p.1 * p.2.1 * p.2.2) : ℝ) / H)
  let coeff : BoxTriple → ℂ := fun i =>
    ee ((δ * (Y : ℝ) * M * N / H) * box_center K i.1 * box_center K i.2.1 * box_center K i.2.2)
  let T := 768 * (W / (K : ℝ)) * V
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hmem {p : BoxTriple} (hp : p ∈ S) : p.1 ∈ A ∧ p.2.1 ∈ I ∧ p.2.2 ∈ J := by
    simpa only [S, box_triples, mem_product] using hp
  have hcoord {p : BoxTriple} (hp : p ∈ S) : p.1 ≤ 4*Y ∧ p.2.1 ≤ 4*M ∧ p.2.2 ≤ 4*N := by
    obtain ⟨hb, hm, hn⟩ := hmem hp
    have hm' := (mem_Ioc.1 (hI hm)).2
    have hn' := (mem_Ioc.1 (hJ hn)).2
    exact ⟨(mem_Icc.1 (hA hb)).2, by omega, by omega⟩
  have hkey {p : BoxTriple} (hp : p ∈ S) : box_key K M N Y p ∈ Q := by
    obtain ⟨hb, hm, hn⟩ := hcoord hp
    exact mem_product.2 ⟨box_index_mem hY hb, mem_product.2 ⟨box_index_mem hM hm, box_index_mem hN hn⟩⟩
  have herr (p : BoxTriple) (hp : p ∈ S) : ‖c p * phase p - c p * coeff (box_key K M N Y p)‖ ≤ T := by
    obtain ⟨hb, hm, hn⟩ := hmem hp
    obtain ⟨hb', hm', hn'⟩ := hcoord hp
    rw [← mul_sub, norm_mul]
    have hc : ‖c p‖ ≤ V := by
      dsimp [c]
      rw [norm_mul, norm_mul]
      calc
        ‖w p.1‖ * ‖u p.2.1‖ * ‖v p.2.2‖ ≤ 1 * 1 * V := by gcongr <;> first | exact hw _ hb | exact hu _ hm | exact hv _ hn
        _ = _ := by ring
    calc
      _ ≤ V * (768 * (W / (K : ℝ))) := by
        gcongr
        exact box_phase_bound hM hN hY hK hW hMN hb' hm' hn' hδ
      _ = T := by dsimp [T]; ring
  let a (i : BoxTriple) := A.filter (fun b => box_index K Y b = i.1)
  let m (i : BoxTriple) := I.filter (fun b => box_index K M b = i.2.1)
  let j (i : BoxTriple) := J.filter (fun b => box_index K N b = i.2.2)
  let G (i : BoxTriple) (y : ℕ) := coeff i * ∑ p ∈ box_fiber R y (box_triples (a i) (m i) (j i)), c p
  have hG (i : BoxTriple) : (∑ y ∈ range R, ‖G i y‖^2) ≤ E := by
    have h := hbox (a i) (filter_subset _ _) (m i) (box_index_cvx K M I i.2.1) (j i) (filter_subset _ _)
    rw [box_eng_eq] at h
    simpa only [G, coeff, norm_mul, box_ee_norm, one_mul, c] using h
  have hsum (y : ℕ) : (∑ p ∈ box_fiber R y S, c p * coeff (box_key K M N Y p)) =
      ∑ i ∈ Q, G i y := by
    calc
      _ = ∑ i ∈ Q, ∑ p ∈ (box_fiber R y S).filter (fun p => box_key K M N Y p = i), c p * coeff i :=
        box_sum_partition _ _ _ (fun p hp => hkey (mem_filter.1 hp).1) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show S = box_triples A I J from rfl, box_key_fiber]
        simp only [G, Finset.mul_sum, a, m, j]
        exact Finset.sum_congr rfl fun p hp => mul_comm _ _
  have hgrid : (Q.card : ℝ) ^ 2 ≤ (5 : ℝ)^6 * (K : ℝ)^6 := by
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hcard : (Q.card : ℝ) = (4 * (K : ℝ) + 1)^3 := by
      simp only [Q, box_triples, grid, card_product, card_range, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hcard, ← pow_mul]
    norm_num only
    calc
      _ ≤ (5 * (K : ℝ))^6 := by
        gcongr
        linarith only [hK']
      _ = _ := by ring
  have hmodel : (∑ y ∈ range R, ‖∑ p ∈ box_fiber R y S, c p * coeff (box_key K M N Y p)‖^2) ≤
      (5 : ℝ)^6 * (K : ℝ)^6 * E := by
    simp_rw [hsum]
    exact (box_energy_triangle Q (range R) G E hE (fun i _ => hG i)).trans
      (mul_le_mul_of_nonneg_right hgrid hE)
  rw [box_eng_eq]
  rw [box_eng_eq] at hcoll
  calc
    _ ≤ 2 * (∑ y ∈ range R, ‖∑ p ∈ box_fiber R y S, c p * coeff (box_key K M N Y p)‖^2) +
        2 * T^2 * (∑ y ∈ range R, ‖∑ _p ∈ box_fiber R y S, (1 : ℂ)‖^2) :=
      box_energy_approx S (range R) (fun p => p.1 * p.2.1 * p.2.2 % R)
        (fun p => c p * phase p) (fun p => c p * coeff (box_key K M N Y p)) T hT herr
    _ ≤ 2 * ((5 : ℝ)^6 * (K : ℝ)^6 * E) + 2 * T^2 * F := by
      apply add_le_add (mul_le_mul_of_nonneg_left hmodel (by norm_num))
      exact mul_le_mul_of_nonneg_left hcoll (by positivity)
    _ = 31250 * ((K : ℝ)^6 * E) + 1179648 * ((W / K)^2 * V^2 * F) := by dsimp [T]; ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end CM55
end

/- Orthogonality and the exact decomposition into gcd layers. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CM55

lemma fiber_ite_and {p q : Prop} [Decidable p] [Decidable q] (z : ℂ) :
    (if p ∧ q then z else 0) = (if p then (if q then z else 0) else 0) := by
  split_ifs <;> tauto

lemma fiber_square_expand {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ S, f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, star (f i) * f j := by
  rw [← Finset.sum_mul_sum, ← star_sum, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fiber_residue_expand {ι : Type*} (S : Finset ι) (Q : ℕ)
    (k : ι → ℕ) (c : ι → ℂ) (hk : ∀ i ∈ S, k i < Q) :
    ((∑ y ∈ range Q, ‖∑ i ∈ S, if k i = y then c i else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, if k i = k j then star (c i) * c j else 0 := by
  simp only [Complex.ofReal_sum, fiber_square_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  calc
    _ = ∑ y ∈ range Q, if y = k i then
        (if k i = k j then star (c i) * c j else 0) else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hi' : y = k i
      · subst y
        by_cases hj' : k i = k j
        · simp [hj']
        · simp [hj', Ne.symm hj']
      · simp [hi', Ne.symm hi']
    _ = _ := by simp [hk i hi]

lemma fiber_character_orthogonal {Q : ℕ} [NeZero Q] {a b : ℕ}
    (ha : a.Coprime Q) :
    (∑ χ : DirichletCharacter ℂ Q, star (χ (a : ZMod Q)) * χ (b : ZMod Q)) =
      if a % Q = b % Q then (Q.totient : ℂ) else 0 := by
  have hu : IsUnit (a : ZMod Q) := (ZMod.isUnit_iff_coprime a Q).2 ha
  have hz : ((a : ZMod Q) = (b : ZMod Q)) ↔ a % Q = b % Q :=
    ZMod.natCast_eq_natCast_iff' a b Q
  calc
    _ = ∑ χ : DirichletCharacter ℂ Q, χ ((a : ZMod Q)⁻¹) * χ (b : ZMod Q) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      obtain ⟨u, hu⟩ := hu
      rw [← hu, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    _ = _ := by
      simpa only [hz] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (b : ZMod Q)

lemma fiber_parseval_units {ι : Type*} {Q : ℕ} [NeZero Q] (S : Finset ι)
    (k : ι → ℕ) (c : ι → ℂ) (hU : ∀ i ∈ S, (k i).Coprime Q) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
      ‖∑ i ∈ S, c i * χ (k i : ZMod Q)‖ ^ 2 =
    ∑ y ∈ range Q, ‖∑ i ∈ S, if k i % Q = y then c i else 0‖ ^ 2 := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  have ht : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hQ).ne'
  have hsum :
      ((∑ χ : DirichletCharacter ℂ Q, ‖∑ i ∈ S, c i * χ (k i : ZMod Q)‖ ^ 2 : ℝ) : ℂ) =
      (Q.totient : ℂ) *
        ∑ i ∈ S, ∑ j ∈ S, if k i % Q = k j % Q then star (c i) * c j else 0 := by
    simp only [Complex.ofReal_sum, fiber_square_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    calc
      _ = (star (c i) * c j) * ∑ χ : DirichletCharacter ℂ Q,
          star (χ (k i : ZMod Q)) * χ (k j : ZMod Q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [star_mul]
        ring
      _ = _ := by
        rw [fiber_character_orthogonal (hU i hi)]
        split_ifs <;> ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hsum,
    fiber_residue_expand S Q (fun i => k i % Q) c
    (fun i _ => Nat.mod_lt _ hQ), ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

lemma fiber_parseval {ι : Type*} {Q : ℕ} [NeZero Q] (S : Finset ι)
    (k : ι → ℕ) (c : ι → ℂ) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
      ‖∑ i ∈ S, c i * χ (k i : ZMod Q)‖ ^ 2 =
    ∑ y ∈ range Q, ‖∑ i ∈ S,
      if (k i).Coprime Q ∧ k i % Q = y then c i else 0‖ ^ 2 := by
  let T := S.filter (fun i => (k i).Coprime Q)
  have hT : ∀ i ∈ T, (k i).Coprime Q := fun i hi => (Finset.mem_filter.mp hi).2
  have hχ (χ : DirichletCharacter ℂ Q) :
      (∑ i ∈ S, c i * χ (k i : ZMod Q)) = ∑ i ∈ T, c i * χ (k i : ZMod Q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (k i).Coprime Q
    · simp [h]
    · have hu : ¬ IsUnit (k i : ZMod Q) := fun u => h ((ZMod.isUnit_iff_coprime _ _).1 u)
      simp [h, MulChar.map_nonunit χ hu]
  have hy (y : ℕ) : (∑ i ∈ S, if (k i).Coprime Q ∧ k i % Q = y then c i else 0) =
      ∑ i ∈ T, if k i % Q = y then c i else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact fiber_ite_and (c i)
  simp_rw [hχ, hy]
  exact fiber_parseval_units T k c hT

end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

lemma fiber_gcd_mod (R k : ℕ) : (k % R).gcd R = k.gcd R :=
  (Nat.gcd_rec R k).symm.trans (Nat.gcd_comm R k)

private lemma fiber_ch_three (Q : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) :
    ch Q A w χ * ch Q I u χ * ch Q J v χ =
    ∑ p ∈ A ×ˢ (I ×ˢ J), (w p.1 * u p.2.1 * v p.2.2) *
      χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod Q) := by
  simp only [ch, Finset.sum_product, Nat.cast_mul, map_mul]
  rw [Finset.sum_mul_sum A I, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma fiber_layer_eq (R d : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (hR : 0 < R) (hdR : d ∣ R) (hA : ∀ b ∈ A, b.Coprime R)
    (hI : ∀ m ∈ I, m.Coprime R) :
    (∑ y ∈ (range R).filter (fun y => y.gcd R = d),
      ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
        if b * m * n % R = y then w b * u m * v n else 0‖ ^ 2) =
      lay R d A I J w u v := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
  let Q := R / d
  have hRQ : d * Q = R := Nat.mul_div_cancel' hdR
  have hQ : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hcopR (b m : ℕ) (hb : b ∈ A) (hm : m ∈ I) : (b * m).Coprime R :=
    Nat.coprime_mul_iff_left.mpr ⟨hA b hb, hI m hm⟩
  have hgcd (b m n : ℕ) (hb : b ∈ A) (hm : m ∈ I) :
      (b * m * n % R).gcd R = n.gcd R :=
    (fiber_gcd_mod _ _).trans ((hcopR b m hb hm).gcd_mul_left_cancel n)
  have hgd (z : ℕ) (hz : z.Coprime Q) : (d * z).gcd R = d := by
    rw [← hRQ, Nat.gcd_mul_left, hz.gcd_eq_one, Nat.mul_one]
  have hdiv (y : ℕ) (hy : y.gcd R = d) : d * (y / d) = y :=
    Nat.mul_div_cancel' (hy ▸ Nat.gcd_dvd_left y R)
  have hdivinj : Set.InjOn (fun n : ℕ => n / d) ↑(J.filter fun n => d ∣ n) := by
    intro n hn n' hn' h
    have hnD := (Finset.mem_filter.mp hn).2
    have hnD' := (Finset.mem_filter.mp hn').2
    calc n = d * (n / d) := (Nat.mul_div_cancel' hnD).symm
         _ = d * (n' / d) := congrArg (d * ·) h
         _ = n' := Nat.mul_div_cancel' hnD'
  let F : ℕ → ℝ := fun y =>
    ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
      if b * m * n % R = y then w b * u m * v n else 0‖ ^ 2
  let G : ℕ → ℝ := fun z =>
    ‖∑ b ∈ A, ∑ m ∈ I, ∑ l ∈ divset J d,
      if (b * m * l).Coprime Q ∧ b * m * l % Q = z
      then w b * u m * v (d * l) else 0‖ ^ 2
  have hFG (z : ℕ) (hz : z.Coprime Q) : F (d * z) = G z := by
    dsimp only [F, G]
    congr 2
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun m hm => ?_
    rw [divset, Finset.sum_image hdivinj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hnD : d ∣ n
    · have hnd : d * (n / d) = n := Nat.mul_div_cancel' hnD
      have hmul : d * (b * m * (n / d)) = b * m * n := by
        calc
          _ = b * m * (d * (n / d)) := by ac_rfl
          _ = _ := by rw [hnd]
      have hmod : b * m * n % R = d * (b * m * (n / d) % Q) := by
        calc
          _ = (d * (b * m * (n / d))) % (d * Q) := by rw [hmul, hRQ]
          _ = _ := Nat.mul_mod_mul_left d _ _
      have hmodEq : b * m * n % R = d * z ↔ b * m * (n / d) % Q = z := by
        rw [hmod]
        exact ⟨Nat.mul_left_cancel hd, congrArg (d * ·)⟩
      by_cases hnz : b * m * (n / d) % Q = z
      · have hnC : (b * m * (n / d)).Coprime Q := by
          change (b * m * (n / d)).gcd Q = 1
          rw [← fiber_gcd_mod Q (b * m * (n / d)), hnz]
          exact hz.gcd_eq_one
        simp [hnD, hnd, hnC, hnz, hmodEq.mpr hnz]
      · simp [hnD, hnz, mt hmodEq.mp hnz]
    · have hnz : b * m * n % R ≠ d * z := by
        intro hnz
        have eq := hgcd b m n hb hm
        rw [hnz, hgd z hz] at eq
        exact hnD (by rw [eq]; exact Nat.gcd_dvd_left n R)
      simp [hnD, hnz]
  have hsplit : (∑ y ∈ (range R).filter (fun y => y.gcd R = d), F y) =
      ∑ z ∈ (range Q).filter (fun z => z.Coprime Q), G z := by
    refine Finset.sum_nbij' (fun y => y / d) (fun z => d * z) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have hyR := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hyg := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · apply (Nat.mul_lt_mul_left hd).mp
        rwa [hdiv y hyg, hRQ]
      · have h := Nat.coprime_div_gcd_div_gcd
          (show 0 < y.gcd R by rwa [hyg])
        simpa only [hyg] using h
    · intro z hz
      have hzQ := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hgd z (Finset.mem_filter.mp hz).2⟩
      rw [← hRQ]
      exact (Nat.mul_lt_mul_left hd).mpr hzQ
    · intro y hy
      exact hdiv y (Finset.mem_filter.mp hy).2
    · intro z _
      exact Nat.mul_div_cancel_left z hd
    · intro y hy
      have hyg := (Finset.mem_filter.mp hy).2
      have h := Nat.coprime_div_gcd_div_gcd (show 0 < y.gcd R by rwa [hyg])
      have hyQ : (y / d).Coprime Q := by simpa only [hyg] using h
      simpa only [hdiv y hyg] using hFG (y / d) hyQ
  have hfilter : (∑ z ∈ (range Q).filter (fun z => z.Coprime Q), G z) =
      ∑ z ∈ range Q, G z := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hzc => ?_
    have hz' : ¬ z.Coprime Q := fun h => hzc (Finset.mem_filter.mpr ⟨hz, h⟩)
    have hz₀ : ∀ b m l : ℕ, ¬ ((b * m * l).Coprime Q ∧ b * m * l % Q = z) := by
      rintro b m l ⟨hC, hmod⟩
      apply hz'
      change z.gcd Q = 1
      rw [← hmod, fiber_gcd_mod]
      exact hC.gcd_eq_one
    simp [G, hz₀]
  change (∑ y ∈ (range R).filter (fun y => y.gcd R = d), F y) = _
  rw [hsplit, hfilter, lay, dite_eq_right (show R / d ≠ 0 from hQ.ne')]
  change (∑ z ∈ range Q, G z) = layer Q A I (divset J d) w u (fun l => v (d * l))
  unfold layer
  simp_rw [fiber_ch_three Q A I (divset J d) w u (fun l => v (d * l))]
  rw [fiber_parseval (A ×ˢ (I ×ˢ divset J d))
    (fun p : ℕ × (ℕ × ℕ) => p.1 * p.2.1 * p.2.2)
    (fun p : ℕ × (ℕ × ℕ) => w p.1 * u p.2.1 * v (d * p.2.2))]
  simp only [G, Finset.sum_product]

theorem fiber_eq (R : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (hR : 0 < R) (hA : ∀ b ∈ A, b.Coprime R) (hI : ∀ m ∈ I, m.Coprime R) :
    eng R A I J (fun b m n => w b * u m * v n) =
      ∑ d ∈ R.divisors, lay R d A I J w u v := by
  have hmaps : ∀ y ∈ range R, y.gcd R ∈ R.divisors := fun y _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hR.ne'⟩
  unfold eng
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun d hd =>
    fiber_layer_eq R d A I J w u v hR (Nat.mem_divisors.mp hd).1 hA hI

end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

lemma fiber_sum_sq_le {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

private lemma fiber_product_representations (S : Finset (ℕ × ℕ)) (x : ℕ)
    (hx : 0 < x) : ((S.filter fun p => p.1 * p.2 = x).card) ≤ x.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, hx.ne'⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
    change a = a' at he
    subst a'
    have hp₁ := (Finset.mem_filter.mp hp).2
    have hp₂ := (Finset.mem_filter.mp hp').2
    change a * b = x at hp₁
    change a * b' = x at hp₂
    have ha : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro ha
      have h : 0 = x := by simpa [ha] using hp₁
      exact hx.ne' h.symm
    exact Prod.ext rfl (Nat.mul_left_cancel ha (hp₁.trans hp₂.symm))

lemma fiber_product_energy_bound (Q X : ℕ) (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (k : ℕ → ℕ) (V : ℝ) (hV : 0 ≤ V)
    (hc : ∀ p ∈ S, ‖c p‖ ≤ V)
    (hprod : ∀ p ∈ S, 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ X ∧ p.1 * p.2 < Q)
    (hk : ∀ x < Q, k x < Q) (hinj : Set.InjOn k (Set.Iio Q)) :
    (∑ y ∈ range Q, ‖∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0‖ ^ 2) ≤
      V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
  let T := (Icc 1 X).filter (fun x => x < Q)
  have hT : ∀ p ∈ S, p.1 * p.2 ∈ T := by
    intro p hp
    obtain ⟨hlo, hhi, hQ⟩ := hprod p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hQ⟩
  have htQ : ∀ x ∈ T, x < Q := fun x hx => (Finset.mem_filter.mp hx).2
  have hTQ : T.image k ⊆ range Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hk x (htQ x hx))
  have hinj' : Set.InjOn k ↑T := fun a ha b hb h => hinj (htQ a ha) (htQ b hb) h
  let F : ℕ → ℝ := fun y => ‖∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0‖ ^ 2
  have hE : (∑ y ∈ range Q, F y) = ∑ x ∈ T, F (k x) := by
    rw [← Finset.sum_image hinj']
    symm
    refine Finset.sum_subset hTQ fun y _ hy => ?_
    have he : ∀ p ∈ S, k (p.1 * p.2) ≠ y := fun p hp h =>
      hy (Finset.mem_image.mpr ⟨_, hT p hp, h⟩)
    have : (∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => ite_eq_right (he p hp)
    simp [F, this]
  have hB : ∀ x ∈ T, F (k x) ≤ V ^ 2 * (x.divisors.card : ℝ) ^ 2 := by
    intro x hx
    have hx₀ : 0 < x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have heq : (∑ p ∈ S, if k (p.1 * p.2) = k x then c p else 0) =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hiff : k (p.1 * p.2) = k x ↔ p.1 * p.2 = x :=
        ⟨hinj (hprod p hp).2.2 (htQ x hx), congrArg k⟩
      simp only [hiff]
    have hnorm : ‖∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p‖ ≤
        (x.divisors.card : ℝ) * V := by
      calc
        _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), ‖c p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), V :=
          Finset.sum_le_sum fun p hp => hc p (Finset.mem_filter.mp hp).1
        _ = ((S.filter fun p => p.1 * p.2 = x).card : ℝ) * V := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_product_representations S x hx₀) hV
    dsimp only [F]
    rw [heq, ← mul_pow, mul_comm V]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  change (∑ y ∈ range Q, F y) ≤ _
  rw [hE, Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ T, V ^ 2 * (x.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hB
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)

lemma fiber_mul_mod_inj {R b : ℕ} (hb : b.Coprime R) :
    Set.InjOn (fun x : ℕ => b * x % R) (Set.Iio R) := by
  intro x hx y hy h
  have hxy : (b : ZMod R) * (x : ZMod R) = (b : ZMod R) * (y : ZMod R) := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (b*x) (b*y) R).2 h
  have hu : IsUnit (b : ZMod R) := (ZMod.isUnit_iff_coprime _ _).2 hb
  have hc := hu.mul_right_injective hxy
  have hm := (ZMod.natCast_eq_natCast_iff' x y R).mp hc
  exact (Nat.mod_eq_of_lt hx).symm.trans (hm.trans (Nat.mod_eq_of_lt hy))

end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

lemma fiber_pair_bound (Q X : ℕ) [NeZero Q] (I J : Finset ℕ) (u v : ℕ → ℂ)
    (V : ℝ) (hV : 0 ≤ V) (hu : ∀ m ∈ I, ‖u m‖ ≤ 1) (hv : ∀ l ∈ J, ‖v l‖ ≤ V)
    (hmn : ∀ m ∈ I, ∀ l ∈ J, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l < Q) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖ch Q I u χ * ch Q J v χ‖ ^ 2 ≤
      V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
  let S := I ×ˢ J
  let k : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let c : ℕ × ℕ → ℂ := fun p => u p.1 * v p.2
  have hχ (χ : DirichletCharacter ℂ Q) :
      ch Q I u χ * ch Q J v χ = ∑ p ∈ S, c p * χ (k p : ZMod Q) := by
    simp only [S, k, c, ch, Finset.sum_product, Nat.cast_mul, map_mul]
    rw [Finset.sum_mul_sum I J]
    exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun l hl => by ring
  simp_rw [hχ]
  rw [fiber_parseval S k c]
  let T := S.filter (fun p => (k p).Coprime Q)
  have hy (y : ℕ) : (∑ p ∈ S, if (k p).Coprime Q ∧ k p % Q = y then c p else 0) =
      ∑ p ∈ T, if k p % Q = y then c p else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact fiber_ite_and (c p)
  simp_rw [hy]
  refine fiber_product_energy_bound Q X T c (fun x => x % Q) V hV ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    dsimp only [c]
    rw [norm_mul, ← one_mul V]
    exact mul_le_mul (hu p.1 hp'.1) (hv p.2 hp'.2) (norm_nonneg _) zero_le_one
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact hmn p.1 hp'.1 p.2 hp'.2
  · intro x _
    exact Nat.mod_lt x (Nat.pos_of_ne_zero (NeZero.ne Q))
  · intro x hx y hy h
    simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

lemma fiber_count_bound (R X : ℕ) (A I J : Finset ℕ)
    (hR : 0 < R) (hA : ∀ b ∈ A, b.Coprime R)
    (hmn : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X ∧ m * n < R) :
    eng R A I J (fun _ _ _ => 1) ≤ (A.card : ℝ) ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
  let F : ℕ → ℕ → ℂ := fun b y =>
    ∑ m ∈ I, ∑ n ∈ J, if b * m * n % R = y then 1 else 0
  let D : ℝ := ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2
  have hfixed (b : ℕ) (hb : b ∈ A) : (∑ y ∈ range R, ‖F b y‖ ^ 2) ≤ D := by
    have hprod : ∀ p ∈ I ×ˢ J, 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ X ∧ p.1 * p.2 < R := by
      intro p hp
      have h₁ := Finset.mem_product.mp hp
      exact hmn p.1 h₁.1 p.2 h₁.2
    have H := fiber_product_energy_bound R X (I ×ˢ J) (fun _ => 1) (fun x => b * x % R)
      1 zero_le_one (fun _ _ => by rw [norm_one]) hprod (fun x _ => Nat.mod_lt _ hR)
      (fiber_mul_mod_inj (hA b hb))
    simpa only [Finset.sum_product, one_pow, one_mul, F, D, mul_assoc] using H
  change (∑ y ∈ range R, ‖∑ b ∈ A, F b y‖ ^ 2) ≤ (A.card : ℝ) ^ 2 * D
  calc
    _ ≤ ∑ y ∈ range R, (A.card : ℝ) * ∑ b ∈ A, ‖F b y‖ ^ 2 :=
      Finset.sum_le_sum fun y hy => fiber_sum_sq_le A (fun b => F b y)
    _ = (A.card : ℝ) * ∑ b ∈ A, ∑ y ∈ range R, ‖F b y‖ ^ 2 := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm (s := range R) (t := A)]
    _ ≤ (A.card : ℝ) * ∑ b ∈ A, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfixed) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end CM55
end

noncomputable section
open Finset
open scoped Classical
namespace CM55

private lemma fiber_divisor_mean (X : ℕ) :
    (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ (X : ℝ) * (1 + Real.log X) ^ 3 := by
  by_cases hX : 1 ≤ X
  · exact GoldbachQuasiRh.qf4 hX
  · have h₀ : X = 0 := by omega
    subst X
    simp

theorem pair_bound (Q X : ℕ) [NeZero Q] (I J : Finset ℕ) (u v : ℕ → ℂ)
    (V : ℝ) (hV : 0 ≤ V) (hu : ∀ m ∈ I, ‖u m‖ ≤ 1) (hv : ∀ l ∈ J, ‖v l‖ ≤ V)
    (hmn : ∀ m ∈ I, ∀ l ∈ J, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l < Q) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖ch Q I u χ * ch Q J v χ‖ ^ 2 ≤
      V ^ 2 * X * (1 + Real.log X) ^ 3 := by
  calc
    _ ≤ V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 :=
      fiber_pair_bound Q X I J u v V hV hu hv hmn
    _ ≤ V ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) :=
      mul_le_mul_of_nonneg_left (fiber_divisor_mean X) (sq_nonneg V)
    _ = _ := by rw [mul_assoc]

theorem count_bound (R X : ℕ) (A I J : Finset ℕ)
    (hR : 0 < R) (hA : ∀ b ∈ A, b.Coprime R)
    (hmn : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X ∧ m * n < R) :
    eng R A I J (fun _ _ _ => 1) ≤ (A.card : ℝ) ^ 2 * X * (1 + Real.log X) ^ 3 := by
  calc
    _ ≤ (A.card : ℝ) ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 :=
      fiber_count_bound R X A I J hR hA hmn
    _ ≤ (A.card : ℝ) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) :=
      mul_le_mul_of_nonneg_left (fiber_divisor_mean X) (sq_nonneg (A.card : ℝ))
    _ = _ := by rw [mul_assoc]

end CM55
end

open scoped BigOperators Classical

namespace CM55

noncomputable def active (H Y : ℕ) (ε : ℝ) (Jp : Finset ℕ) : Finset ℕ :=
  (Finset.Icc Y (4*Y)).filter fun b =>
    ∃ f : ℕ → ℕ,
      (∀ j ∈ Jp, (f j).Prime ∧ ¬ f j ∣ H ∧
        Real.exp ((2 : ℝ)^j * Real.log (H : ℝ)^(ε/8)) < (f j : ℝ) ∧
        (f j : ℝ) ≤ Real.exp (2 * ((2 : ℝ)^j * Real.log (H : ℝ)^(ε/8)))) ∧
      b = ∏ j ∈ Jp, f j

theorem active_facts (H Y q : ℕ) (ε : ℝ) (Jp : Finset ℕ)
    (hj : Jp.Nonempty) (hq : 1 ≤ q) (hl : (q : ℝ) ≤ Real.exp (Real.log (H : ℝ)^(ε/8)))
    (b : ℕ) (hb : b ∈ active H Y ε Jp) :
    b ∈ Finset.Icc Y (4*Y) ∧ b.Coprime (q*H) ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Real.exp (Real.log (H : ℝ)^(ε/8)) < p := by
  obtain ⟨hbY, f, hf, hprod⟩ := Finset.mem_filter.mp hb
  have hlarge (j : ℕ) (hj' : j ∈ Jp) :
      Real.exp (Real.log (H : ℝ)^(ε/8)) < (f j : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt (hf j hj').2.2.1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)))
      (Real.rpow_nonneg (Real.log_natCast_nonneg H) (ε/8))
  refine ⟨hbY, ?_, ?_⟩
  · rw [hprod]
    apply Nat.coprime_prod_left_iff.mpr
    intro j hj'
    refine Nat.coprime_mul_iff_right.mpr ⟨(hf j hj').1.coprime_iff_not_dvd.mpr ?_,
      (hf j hj').1.coprime_iff_not_dvd.mpr (hf j hj').2.1⟩
    intro hD
    have hle : f j ≤ q := Nat.le_of_dvd (by omega) hD
    exact (not_le_of_gt ((hl.trans_lt (hlarge j hj')) : (q : ℝ) < (f j : ℝ)))
      (by exact_mod_cast hle)
  · obtain ⟨j, hj'⟩ := hj
    refine ⟨f j, (hf j hj').1, ?_, hlarge j hj'⟩
    rw [hprod]
    exact Finset.dvd_prod_of_mem f hj'

theorem rough_coprime (m H q : ℕ) (z : ℝ) (hq : 1 ≤ q) (hl : (q : ℝ) ≤ z)
    (_hm : 0 < m) (h : (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) :
    m.Coprime (q*H) := by
  rcases h.1 with h₁ | hr
  · simpa only [h₁] using Nat.coprime_one_left (q*H)
  · have hqmin : q < m.minFac := by exact_mod_cast hl.trans_lt hr
    exact Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_of_lt_minFac (by omega) hqmin, h.2⟩

end CM55

/- Choose one prime factor per active b. This permits arbitrary bounded complex weights on composite b. -/
open scoped BigOperators

namespace CM55

theorem sparse_grouped {Q Y : ℕ} [NeZero Q] (hY : 1 ≤ Y)
    {Z Δ T K : ℝ} (hΔ : 0 ≤ Δ)
    (hweight : (8 * (Y : ℝ) * (Nat.log 2 (4*Y) + 1 : ℕ)) * Δ ≤ T)
    (hseg : ∀ (P : ℕ), 2 ≤ P → P ≤ 4*Y → Z < (2*P : ℕ) →
      ∀ (S : Finset ℕ) (v : ℕ → ℂ),
        (∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P ∧ p.Coprime Q) →
        (∀ p ∈ S, ‖v p‖ ≤ 1) →
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
          Δ < ‖∑ p ∈ S, v p * χ (p : ZMod Q) / (p : ℂ)‖)).card : ℝ) ≤ K)
    (hK : 0 ≤ K)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc Y (4*Y))
    (hcop : ∀ b ∈ A, b.Coprime Q)
    (hlarge : ∀ b ∈ A, ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Z < p)
    (w : ℕ → ℂ) (hw : ∀ b ∈ A, ‖w b‖ ≤ 1) :
    ((Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
      T < ‖∑ b ∈ A, w b * χ (b : ZMod Q)‖)).card : ℝ) ≤
      (4 * (Y : ℝ) * (Nat.log 2 (4*Y) + 1 : ℕ)) * K := by
  classical
  let p (b : ℕ) := if hb : b ∈ A then Classical.choose (hlarge b hb) else 2
  have hp (b : ℕ) (hb : b ∈ A) : (p b).Prime ∧ p b ∣ b ∧ Z < p b := by
    simpa only [p, dite_eq_left hb] using Classical.choose_spec (hlarge b hb)
  let group (b : ℕ) : ℕ × ℕ := (Nat.log 2 (p b), b / p b)
  let P (g : ℕ × ℕ) : ℕ := 2^g.1
  let G := A.image group
  let F (g : ℕ × ℕ) := A.filter fun b => group b = g
  let S (g : ℕ × ℕ) := (F g).image p
  let v (g : ℕ × ℕ) (r : ℕ) : ℂ := (r : ℂ) / (2 * (P g : ℂ)) * w (g.2*r)
  let J := Finset.range (Nat.log 2 (4*Y) + 1)
  have bounds (b : ℕ) (hb : b ∈ A) : 1 ≤ b ∧ b ≤ 4*Y :=
    ⟨hY.trans (Finset.mem_Icc.mp (hA hb)).1, (Finset.mem_Icc.mp (hA hb)).2⟩
  have hprod (g : ℕ × ℕ) (b : ℕ) (hb : b ∈ F g) : g.2 * p b = b := by
    have hb' := Finset.mem_filter.mp hb
    rw [← hb'.2]
    exact Nat.div_mul_cancel (hp b hb'.1).2.1
  have hPp (g : ℕ × ℕ) (b : ℕ) (hb : b ∈ F g) :
      P g ≤ p b ∧ p b < 2*P g := by
    rw [← (Finset.mem_filter.mp hb).2]
    exact ⟨Nat.pow_log_le_self 2 (hp b (Finset.mem_filter.mp hb).1).1.ne_zero,
      by simpa only [P, group, Nat.succ_eq_add_one, pow_succ'] using
        Nat.lt_pow_succ_log_self (by omega : 1 < 2) (p b)⟩
  have hG (g : ℕ × ℕ) (hg : g ∈ G) :
      2 ≤ P g ∧ P g ≤ 4*Y ∧ Z < (2*P g : ℕ) ∧ g.1 ∈ J ∧
      1 ≤ g.2 ∧ g.2 ≤ 4*Y / P g := by
    obtain ⟨b, hb, hbg⟩ := Finset.mem_image.mp hg
    have hbF : b ∈ F g := Finset.mem_filter.mpr ⟨hb, hbg⟩
    have hbprod := hprod g b hbF
    have hb₁ := bounds b hb
    have hpb := Nat.le_of_dvd (by omega : 0 < b) (hp b hb).2.1
    have hg₂ : 1 ≤ g.2 := by
      by_contra! h
      have hz : g.2 = 0 := by omega
      rw [hz, zero_mul] at hbprod
      omega
    have hprange := hPp g b hbF
    refine ⟨?_, hprange.1.trans (hpb.trans hb₁.2), (hp b hb).2.2.trans ?_, ?_, hg₂, ?_⟩
    · rw [← hbg]
      change 2^1 ≤ 2^(Nat.log 2 (p b))
      exact Nat.pow_le_pow_right (by omega) (Nat.le_log_of_pow_le (by omega)
        (by simpa using (hp b hb).1.two_le : 2^1 ≤ p b))
    · exact_mod_cast hprange.2
    · rw [← hbg]
      apply Finset.mem_range.mpr
      change Nat.log 2 (p b) < Nat.log 2 (4*Y) + 1
      exact Nat.lt_succ_of_le (Nat.log_mono_right (hpb.trans hb₁.2))
    · apply (Nat.le_div_iff_mul_le (by positivity : 0 < P g)).mpr
      calc
        g.2 * P g ≤ g.2 * p b := Nat.mul_le_mul_left _ hprange.1
        _ = b := hbprod
        _ ≤ 4*Y := hb₁.2
  have hcardG : G.card ≤ J.card * (4*Y) := by
    have hsub : G ⊆ J ×ˢ Finset.Icc 1 (4*Y) := by
      intro g hg
      have hg' := hG g hg
      exact Finset.mem_product.mpr ⟨hg'.2.2.2.1, Finset.mem_Icc.mpr
        ⟨hg'.2.2.2.2.1, hg'.2.2.2.2.2.trans (Nat.div_le_self _ _)⟩⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hweighted : (∑ g ∈ G, (2 : ℝ) * (P g : ℝ)) ≤ 8 * (Y : ℝ) * J.card := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := G) (t := J) (g := Prod.fst) (fun g hg => (hG g hg).2.2.2.1)]
    calc
      (∑ j ∈ J, ∑ g ∈ G.filter (fun g => g.1 = j), (2 : ℝ) * (P g : ℝ)) ≤
          ∑ _j ∈ J, 8 * (Y : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        let D := G.filter (fun g => g.1 = j)
        have hD : D.card ≤ 4*Y / 2^j := by
          have hproj : Set.MapsTo Prod.snd (D : Set (ℕ × ℕ))
              (Finset.Icc 1 (4*Y / 2^j) : Set ℕ) := by
            intro g hg
            have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
            have hG' := (hG g hg'.1).2.2.2.2
            exact Finset.mem_Icc.mpr ⟨hG'.1, by simpa [P, hg'.2] using hG'.2⟩
          have hinj : Set.InjOn Prod.snd (D : Set (ℕ × ℕ)) := by
            intro g hg g' hg' h
            have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
            have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hg')).2
            exact Prod.ext (h₁.trans h₂.symm) h
          simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn Prod.snd hproj hinj
        have hfactor : D.card * 2^j ≤ 4*Y :=
          (Nat.mul_le_mul_right _ hD).trans (Nat.div_mul_le_self _ _)
        have hfactorR : (D.card : ℝ) * ((2^j : ℕ) : ℝ) ≤ 4*(Y : ℝ) := by
          exact_mod_cast hfactor
        change (∑ g ∈ D, (2 : ℝ) * (P g : ℝ)) ≤ _
        calc
          (∑ g ∈ D, (2 : ℝ) * (P g : ℝ)) =
              ∑ _g ∈ D, (2 : ℝ) * ((2^j : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro g hg
            simp only [P, show g.1 = j from (Finset.mem_filter.mp hg).2]
          _ = 2 * ((D.card : ℝ) * ((2^j : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          _ ≤ 8*(Y : ℝ) := by linarith only [hfactorR]
      _ = 8 * (Y : ℝ) * J.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS (g : ℕ × ℕ) (r : ℕ) (hr : r ∈ S g) :
      r.Prime ∧ P g ≤ r ∧ r < 2*P g ∧ r.Coprime Q := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    have hba := (Finset.mem_filter.mp hb).1
    exact ⟨(hp b hba).1, (hPp g b hb).1, (hPp g b hb).2,
      (hcop b hba).of_dvd_left (hp b hba).2.1⟩
  have hv (g : ℕ × ℕ) (r : ℕ) (hr : r ∈ S g) : ‖v g r‖ ≤ 1 := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    have hd : ‖(p b : ℂ) / (2 * (P g : ℂ))‖ ≤ 1 := by
      simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_two]
      rw [div_le_one (by positivity : 0 < (2 : ℝ) * (P g : ℝ))]
      exact_mod_cast (hPp g b hb).2.le
    dsimp only [v]
    rw [hprod g b hb, norm_mul]
    simpa only [one_mul] using
      mul_le_mul hd (hw b (Finset.mem_filter.mp hb).1) (norm_nonneg _) zero_le_one
  have hsum (χ : DirichletCharacter ℂ Q) (g : ℕ × ℕ) :
      (∑ b ∈ F g, w b * χ (b : ZMod Q)) =
        ((2 * (P g : ℂ)) * χ (g.2 : ZMod Q)) *
          (∑ r ∈ S g, v g r * χ (r : ZMod Q) / (r : ℂ)) := by
    have hinj : Set.InjOn p (F g : Set ℕ) := by
      intro b hb b' hb' h
      rw [← hprod g b (Finset.mem_coe.mp hb), ← hprod g b' (Finset.mem_coe.mp hb'), h]
    rw [Finset.mul_sum, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro b hb
    have hr : (p b : ℂ) ≠ 0 := by
      exact_mod_cast (hp b (Finset.mem_filter.mp hb).1).1.ne_zero
    have hP0 : (P g : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < P g).ne'
    have hχb : χ (b : ZMod Q) = χ (g.2 : ZMod Q) * χ (p b : ZMod Q) := by
      calc
        χ (b : ZMod Q) = χ (((g.2 * p b : ℕ) : ZMod Q)) := by rw [hprod g b hb]
        _ = _ := by rw [Nat.cast_mul, map_mul]
    dsimp only [v]
    rw [hprod g b hb, hχb]
    field_simp [hr, hP0]
  let Bad (g : ℕ × ℕ) := Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
    Δ < ‖∑ r ∈ S g, v g r * χ (r : ZMod Q) / (r : ℂ)‖)
  have hsubset : (Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
      T < ‖∑ b ∈ A, w b * χ (b : ZMod Q)‖)) ⊆ G.biUnion Bad := by
    intro χ hχ
    by_contra h
    have hgood (g : ℕ × ℕ) (hg : g ∈ G) :
        ‖∑ r ∈ S g, v g r * χ (r : ZMod Q) / (r : ℂ)‖ ≤ Δ := by
      apply le_of_not_gt
      intro hg'
      exact h (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hg'⟩⟩)
    have hχ' := (Finset.mem_filter.mp hχ).2
    apply (not_lt_of_ge ?_) hχ'
    rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := G) (g := group)
      (fun b hb => Finset.mem_image_of_mem _ hb)]
    calc
      ‖∑ g ∈ G, ∑ b ∈ F g, w b * χ (b : ZMod Q)‖ ≤
          ∑ g ∈ G, ‖∑ b ∈ F g, w b * χ (b : ZMod Q)‖ := norm_sum_le _ _
      _ ≤ ∑ g ∈ G, (2 * (P g : ℝ)) * Δ := by
        apply Finset.sum_le_sum
        intro g hg
        rw [hsum, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_natCast]
        refine mul_le_mul ?_ (hgood g hg) (norm_nonneg _) (by positivity)
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (χ.norm_le_one (g.2 : ZMod Q)) (by positivity :
            0 ≤ 2 * (P g : ℝ))
      _ ≤ T := by
        rw [← Finset.sum_mul]
        apply (mul_le_mul_of_nonneg_right hweighted hΔ).trans
        simpa only [J, Finset.card_range] using hweight
  calc
    _ ≤ ((G.biUnion Bad).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ ≤ ∑ g ∈ G, ((Bad g).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := G) (t := Bad)
    _ ≤ ∑ _g ∈ G, K := by
      apply Finset.sum_le_sum
      intro g hg
      have hg' := hG g hg
      exact hseg _ hg'.1 hg'.2.1 hg'.2.2.1 _ _ (hS g) (hv g)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (G.card : ℝ) ≤ (J.card : ℝ) * (4 * (Y : ℝ)) := by exact_mod_cast hcardG
      simpa [J, mul_comm] using mul_le_mul_of_nonneg_right hc hK

end CM55

open Filter
open scoped BigOperators

namespace CM55

theorem sparse_sqrt_bound {L : ℝ} (hL : 1 ≤ L)
    (hs : 1000000 ≤ L ^ ((1 : ℝ)/2)) :
    1000000 * L ^ ((1 : ℝ)/2) ≤ L := by
  have hsq : L ^ ((1 : ℝ)/2) * L ^ ((1 : ℝ)/2) = L := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq hsq

theorem sparse_scale {L B : ℝ} (hL : 1 ≤ L) (hs : 1000000 ≤ L ^ ((1 : ℝ)/2))
    {Y : ℕ} (hY : 1 ≤ Y) (hy : Real.log (Y : ℝ) ≤ 2 * L ^ ((1 : ℝ)/2)) :
    (8 * (Y : ℝ) * (Nat.log 2 (4*Y) + 1 : ℕ)) * (L ^ (B+3))⁻¹ ≤ (Y : ℝ) / L ^ B ∧
    (4 * (Y : ℝ) * (Nat.log 2 (4*Y) + 1 : ℕ)) ≤ Real.exp (L / 20000) ∧
    (∀ (P : ℕ), 2 ≤ P → P ≤ 4*Y → Real.log (2 * (P : ℝ)) ≤ 3 * L ^ ((1 : ℝ)/2)) := by
  let s := L ^ ((1 : ℝ)/2)
  let J := Nat.log 2 (4*Y) + 1
  have hLpos : 0 < L := by linarith only [hL]
  have hypos : 0 < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hsL : 1000000 * s ≤ L := sparse_sqrt_bound hL hs
  change 1000000 ≤ s at hs
  have hlog4 : Real.log (4 : ℝ) ≤ s := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith only [h, hs]
  have hlog8 : Real.log (8 : ℝ) ≤ s := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
    linarith only [h, hs]
  have hlog4Y : Real.log (4 * (Y : ℝ)) ≤ 3 * s := by
    rw [Real.log_mul (by norm_num) hypos.ne']
    change Real.log (Y : ℝ) ≤ 2 * s at hy
    linarith only [hlog4, hy]
  have hlog2 : (1 : ℝ)/2 ≤ Real.log 2 :=
    (by norm_num : (1 : ℝ)/2 ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hj : (J : ℝ) ≤ L := by
    have hpw : (2 : ℝ) ^ Nat.log 2 (4*Y) ≤ 4 * (Y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4*Y ≠ 0)
    have hl := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hpw
    have hl' : ((Nat.log 2 (4*Y) : ℕ) : ℝ) * ((1 : ℝ)/2) ≤ 3 * s :=
      (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans (hl.trans hlog4Y)
    dsimp only [J]
    push_cast
    linarith only [hl', hsL, hs]
  have hjpos : 0 < (J : ℝ) := by exact_mod_cast (by dsimp [J]; omega : 0 < J)
  constructor
  · change 8 * (Y : ℝ) * (J : ℝ) * (L ^ (B+3))⁻¹ ≤ (Y : ℝ) / L ^ B
    have hA : 8 * (J : ℝ) ≤ L ^ (3 : ℕ) := by
      have hL8 : 8 ≤ L := by linarith only [hsL, hs]
      have hLsq : 8 ≤ L^2 := by
        nlinarith only [hL8, sq_nonneg (L-8)]
      calc
        8 * (J : ℝ) ≤ 8 * L := mul_le_mul_of_nonneg_left hj (by norm_num)
        _ ≤ L ^ 3 := by simpa [pow_succ] using mul_le_mul_of_nonneg_right hLsq hLpos.le
    rw [Real.rpow_add hLpos, Real.rpow_ofNat, div_eq_mul_inv]
    have heq : (Y : ℝ) * (L ^ B)⁻¹ =
        ((Y : ℝ) * L^3) * (L ^ B * L^3)⁻¹ := by
      have hL3 : L^3 ≠ 0 := by positivity
      field_simp [hL3]
    have hU : 8 * (Y : ℝ) * (J : ℝ) ≤ (Y : ℝ) * L^3 := by
      calc
        _ = (Y : ℝ) * (8 * (J : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hA hypos.le
    rw [heq]
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  constructor
  · change (4 * (Y : ℝ) * (J : ℝ)) ≤ Real.exp (L / 20000)
    apply Real.le_exp_of_log_le
    rw [Real.log_mul (by positivity) hjpos.ne']
    have hJlog := Real.log_le_log hjpos hj
    have hLlog : Real.log L ≤ 2 * s := by
      simpa [s, div_eq_mul_inv, mul_comm] using
        Real.log_le_rpow_div hLpos.le (show 0 < (1 : ℝ)/2 by norm_num)
    linarith only [hlog4Y, hJlog, hLlog, hsL, hs]
  intro P hP hpY
  have hPpos : 0 < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hPy : 2 * (P : ℝ) ≤ 8 * (Y : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hpY
    push_cast at h
    linarith only [h]
  refine (Real.log_le_log (by positivity) hPy).trans ?_
  rw [Real.log_mul (by norm_num) hypos.ne']
  change Real.log (Y : ℝ) ≤ 2 * s at hy
  linarith only [hlog8, hy]

theorem sparse_parameters (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∀ᶠ H : ℕ in atTop, 0 < H ∧
      1 ≤ Real.log (H : ℝ) ∧
      1000000 ≤ Real.log (H : ℝ) ^ ((1 : ℝ)/2) ∧
      Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) ^ a / (200000 * (2*B+9)) := by
  have ht : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun H : ℕ => Real.log (H : ℝ) ^ ((1 : ℝ)/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp ht
  have hc : 0 < 200000 * (2*B+9) := by positivity
  have hsmall := (isLittleO_log_rpow_atTop ha).bound (c := (200000 * (2*B+9))⁻¹)
    (inv_pos.mpr hc)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually_ge_atTop 1,
    hs.eventually_ge_atTop 1000000, ht.eventually hsmall] with H hH hL hs hsmallH
  refine ⟨hH, hL, hs, ?_⟩
  have hlogPos := Real.log_nonneg hL
  have hpowPos : 0 ≤ Real.log (H : ℝ) ^ a := by positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg hlogPos, abs_of_nonneg hpowPos,
    div_eq_mul_inv, mul_comm] using hsmallH

theorem sparse_moment_bound {L a B : ℝ}
    (hL : 1 ≤ L) (hs : 1000000 ≤ L ^ ((1 : ℝ)/2))
    (ha : 0 < a) (hB : 0 < B) (hsmall : Real.log L ≤ L^a / (200000 * (2*B+9)))
    {P Q : ℕ} (hP : 2 ≤ P) (hQ : 0 < Q)
    (hlow : L/2 ≤ Real.log (Q : ℝ)) (hup : Real.log (Q : ℝ) ≤ 2*L)
    (hloP : L^a < Real.log (2*(P : ℝ))) (hhiP : Real.log (2*(P : ℝ)) ≤ 3*L^((1 : ℝ)/2)) :
    let k := Nat.log (2*P) Q
    1 ≤ k ∧ (2*P)^k ≤ Q ∧
      (Q.totient : ℝ) * (k.factorial : ℝ) /
        (((L ^ (B+3))⁻¹)^(2*k) * (P : ℝ)^k) ≤ Real.exp (L / 20000) := by
  let k := Nat.log (2*P) Q
  change 1 ≤ k ∧ (2*P)^k ≤ Q ∧ _
  let C := L ^ (B+3)
  have hLpos : 0 < L := by linarith only [hL]
  have hC : 0 < C := by dsimp [C]; positivity
  have hsL := sparse_sqrt_bound hL hs
  have hp : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hq : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have h2P : (2*P) ≤ Q := by
    have h := (Real.log_le_log_iff (x := (2 : ℝ) * P) (y := (Q : ℝ))
      (by positivity) hq).mp (by linarith only [hhiP, hsL, hlow, hs])
    exact_mod_cast h
  have h₁ : 1 ≤ k :=
    Nat.le_log_of_pow_le (by omega) (by simpa only [pow_one] using h2P)
  have hkp : (2*P)^k ≤ Q := Nat.pow_log_le_self _ hQ.ne'
  have hkp' : Q < (2*P)^(k+1) := Nat.lt_pow_succ_log_self (by omega) Q
  refine ⟨h₁, hkp, ?_⟩
  have hk : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hka : (k : ℝ) ≤ 2 * L^(1-a) := by
    have hkpR : (2*(P : ℝ))^k ≤ (Q : ℝ) := by exact_mod_cast hkp
    have hlogpQ := Real.le_log_of_pow_le (show 0 < 2*(P : ℝ) by positivity) hkpR
    have hkLa : (k : ℝ) * L^a ≤ 2*L :=
      (mul_le_mul_of_nonneg_left hloP.le hk.le).trans (hlogpQ.trans hup)
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < L^a)).mp
    rw [mul_assoc, ← Real.rpow_add hLpos, show (1-a)+a=1 by ring, Real.rpow_one]
    exact hkLa
  have hkL : (k : ℝ) ≤ 2*L :=
    hka.trans (by gcongr; simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show 1-a ≤ 1 by linarith))
  have hA : Real.log (2*(k : ℝ)*C^2) ≤ (2*B+9)*Real.log L := by
    have hL2 : 2 ≤ L := by linarith only [hsL, hs]
    have hpow : 2 * (k : ℝ) ≤ L^3 := by
      have hLs : 4 ≤ L^2 := by nlinarith only [hL2, sq_nonneg (L-2)]
      calc
        _ ≤ 4*L := by linarith only [hkL]
        _ ≤ L^3 := by
          simpa [pow_succ] using mul_le_mul_of_nonneg_right hLs hLpos.le
    have hlog := Real.log_le_log (show 0 < 2*(k : ℝ) by positivity) hpow
    rw [Real.log_pow] at hlog
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    dsimp only [C]
    rw [Real.log_rpow hLpos]
    push_cast at hlog ⊢
    linarith only [hlog]
  have hBpos : 0 < 2*B+9 := by positivity
  have hkaLog : (k : ℝ) * Real.log (2*(k : ℝ)*C^2) ≤ L / 100000 := by
    calc
      _ ≤ (2 * L^(1-a)) * ((2*B+9)*Real.log L) := by
        exact mul_le_mul hka hA (Real.log_nonneg (by
          have hC1 : 1 ≤ C := by dsimp only [C]; exact Real.one_le_rpow hL (by positivity)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h₁
          calc
            1 ≤ (2 : ℝ) * 1 * 1 := by norm_num
            _ ≤ 2 * (k : ℝ) * C^2 := by
              gcongr
              exact one_le_pow₀ hC1)) (by positivity)
      _ ≤ (2 * L^(1-a)) * ((2*B+9) * (L^a / (200000*(2*B+9)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall hBpos.le) (by positivity)
      _ = L / 100000 := by
        have hCanc : (2*B+9) * (L^a / (200000*(2*B+9))) = L^a / 200000 := by
          field_simp [hBpos.ne']
        rw [hCanc, ← mul_div_assoc, mul_assoc, ← Real.rpow_add hLpos,
          show (1-a)+a=1 by ring, Real.rpow_one]
        ring
  have hmajorant : (2*(P : ℝ))*(2*(k : ℝ)*C^2)^k ≤ Real.exp (L/20000) := by
    apply Real.le_exp_of_log_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith only [hhiP, hkaLog, hsL, hs]
  calc
    _ ≤ (((2*(P : ℝ))^(k+1)) * (k : ℝ)^k) / ((C⁻¹)^(2*k) * (P : ℝ)^k) := by
      have ht : (Q.totient : ℝ) ≤ (2*(P : ℝ))^(k+1) := by
        exact_mod_cast (Nat.totient_le Q).trans hkp'.le
      have hf : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
      exact div_le_div_of_nonneg_right (mul_le_mul ht hf (by positivity) (by positivity))
        (by positivity)
    _ = (2*(P : ℝ)) * (2*(k : ℝ)*C^2)^k := by
      calc
        _ = (2*(P : ℝ)) * ((2*(P : ℝ)*(k : ℝ)) / ((C⁻¹)^2*(P : ℝ)))^k := by
          rw [pow_mul, ← mul_pow, pow_succ', mul_assoc, ← mul_pow, div_pow, mul_div_assoc]
        _ = _ := by
          congr 2
          field_simp [hp.ne', hC.ne']
    _ ≤ _ := hmajorant

end CM55

open Filter
open scoped BigOperators

namespace CM55

theorem sparse (ε B : ℝ) (he : 0 < ε) (_he1 : ε < 1) (hB : 0 < B) :
    ∀ᶠ H : ℕ in atTop, ∀ (Q Y : ℕ) [NeZero Q],
      (H : ℝ)^((1 : ℝ)/2) ≤ Q → Q ≤ H^2 → 1 ≤ Y →
      (Y : ℝ) ≤ Real.exp (2 * Real.log (H : ℝ)^((1 : ℝ)/2 - ε/8)) →
      ∀ (A : Finset ℕ), A ⊆ Finset.Icc Y (4*Y) →
        (∀ b ∈ A, b.Coprime Q) →
        (∀ b ∈ A, ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Real.exp (Real.log (H : ℝ)^(ε/8)) < p) →
        ∀ w : ℕ → ℂ, (∀ b ∈ A, ‖w b‖ ≤ 1) →
          ((Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
            (Y : ℝ) / Real.log (H : ℝ)^B < ‖∑ b ∈ A, w b * χ (b : ZMod Q)‖)).card : ℝ) ≤
              (H : ℝ)^((1 : ℝ)/10000) := by
  let a := ε/8
  have ha : 0 < a := by dsimp only [a]; positivity
  filter_upwards [sparse_parameters a B ha hB] with H hH
  rcases hH with ⟨hHp, hL, hs, hsmall⟩
  intro Q Y _ hqL hqU hY hy A hA hcop hlarge w hw
  let L := Real.log (H : ℝ)
  let Δ := (L^(B+3))⁻¹
  have hLpos : 0 < L := by linarith only [hL]
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hHp
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hQp : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQp
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hy' : Real.log (Y : ℝ) ≤ 2 * L^((1 : ℝ)/2) := by
    calc
      _ ≤ Real.log (Real.exp (2 * L^((1 : ℝ)/2 - a))) := Real.log_le_log hYpos hy
      _ ≤ _ := by
        rw [Real.log_exp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [ha])) (by norm_num)
  have hqL' : L/2 ≤ Real.log (Q : ℝ) := by
    have h := Real.le_log_of_rpow_le hHpos hqL
    dsimp only [L]
    linarith only [h]
  have hqU' : Real.log (Q : ℝ) ≤ 2*L := by
    have hqUreal : (Q : ℝ) ≤ (H : ℝ)^2 := by exact_mod_cast hqU
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hQpos hqUreal
  obtain ⟨hweight, hgroups, hpU⟩ := sparse_scale (B := B) hL hs hY hy'
  have hseg (P : ℕ) (hP : 2 ≤ P) (hpy : P ≤ 4*Y) (hpl : Real.exp (L^a) < (2*P : ℕ))
      (S : Finset ℕ) (v : ℕ → ℂ)
      (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P ∧ p.Coprime Q)
      (hv : ∀ p ∈ S, ‖v p‖ ≤ 1) :
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
        Δ < ‖∑ p ∈ S, v p * χ (p : ZMod Q) / (p : ℂ)‖)).card : ℝ) ≤ Real.exp (L/20000) := by
    have hplR : Real.exp (L^a) < 2*(P : ℝ) := by exact_mod_cast hpl
    have hpL : L^a < Real.log (2*(P : ℝ)) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hplR
    let k := Nat.log (2*P) Q
    obtain ⟨hk₁, hk₂, hm⟩ := sparse_moment_bound hL hs ha hB hsmall hP hQp hqL' hqU'
      hpL (hpU P hP hpy)
    have hmx := GoldbachQuasiRh.qmx (ℓ := k) hP hk₁ hk₂ hS hv 0 hΔ
    have hmx' : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ Q =>
        Δ < ‖∑ p ∈ S, v p * χ (p : ZMod Q) / (p : ℂ)‖)).card : ℝ) ≤
        (Q.totient : ℝ) * (k.factorial : ℝ) / (Δ^(2*k) * (P : ℝ)^k) := by
      simpa only [GoldbachQuasiRh.q2l, Complex.ofReal_zero, zero_mul, Complex.cpow_zero,
        mul_one] using hmx
    exact hmx'.trans hm
  calc
    _ ≤ (4 * (Y : ℝ) * (Nat.log 2 (4*Y) + 1 : ℕ)) * Real.exp (L/20000) :=
      sparse_grouped hY hΔ.le hweight hseg (Real.exp_pos _).le A hA hcop hlarge w hw
    _ ≤ Real.exp (L/20000) * Real.exp (L/20000) :=
      mul_le_mul_of_nonneg_right hgroups (Real.exp_pos _).le
    _ = (H : ℝ)^((1 : ℝ)/10000) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hHpos]
      congr 1
      dsimp only [L]
      ring

end CM55

open Filter

namespace CM55

private theorem eventually_rpow_le_exp_rpow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, t^a ≤ Real.exp (t^b) := by
  have hsmall := (isLittleO_log_rpow_atTop hb).bound (c := a⁻¹) (inv_pos.mpr ha)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with t ht h
  have htpos : 0 < t := by linarith only [ht]
  have hpos : 0 ≤ t^b := by positivity
  have hh : Real.log t ≤ t^b / a := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht), abs_of_nonneg hpos,
      div_eq_inv_mul] using h
  rw [Real.rpow_def_of_pos htpos, Real.exp_le_exp]
  exact (le_div_iff₀ ha).mp hh

theorem growth (ε A₀ Cβ A_Q D K : ℝ) (he : 0 < ε) (ha : 0 < A₀) (hc : 0 < Cβ)
    (hq : 0 < A_Q) (hd : 2 + A₀ + Cβ + A_Q ≤ D) :
    ∀ᶠ H : ℕ in atTop,
      let L := Real.log (H : ℝ)
      let P := L^D
      1 ≤ L ∧ K ≤ P ∧ L^A₀ ≤ P ∧ L^Cβ ≤ P ∧ L^A_Q ≤ P ∧ L^A₀ ≤ (H : ℝ) ∧
        L^A₀ ≤ Real.exp (L^(ε/8)) ∧ L^A₀ ≤ Real.exp (L^((3 : ℝ)/4)) ∧
        1 + Real.log ((4 : ℝ)*H) ≤ P ∧ 2 * Real.log ((H : ℝ)^2) + 2 ≤ P ∧
        2 ≤ (H : ℝ)^((1 : ℝ)/10000) := by
  have hD : 0 < D := by linarith only [ha, hc, hq, hd]
  have hnat : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hP : Tendsto (fun H : ℕ => Real.log (H : ℝ)^D) atTop atTop :=
    (tendsto_rpow_atTop hD).comp hlog
  have hlast : Tendsto (fun H : ℕ => (H : ℝ)^((1 : ℝ)/10000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10000)).comp hnat
  have he₈ : 0 < ε/8 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog.eventually_ge_atTop 8,
    hP.eventually_ge_atTop K, hlog.eventually (eventually_rpow_le_exp_rpow A₀ 1 ha one_pos),
    hlog.eventually (eventually_rpow_le_exp_rpow A₀ (ε/8) ha he₈),
    hlog.eventually (eventually_rpow_le_exp_rpow A₀ (3/4) ha (by norm_num)),
    hlast.eventually_ge_atTop 2] with H hH hL hK hE₁ hEε hE₃ hlastH
  let L := Real.log (H : ℝ)
  have hL8 : 8 ≤ L := hL
  have hL₁ : 1 ≤ L := by linarith only [hL8]
  have hH₀ : 0 < (H : ℝ) := by exact_mod_cast hH
  have hquad : L^2 ≤ L^D := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [ha, hc, hq, hd])
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    simpa only [show (4 : ℝ) - 1 = 3 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  refine ⟨hL₁, hK, Real.rpow_le_rpow_of_exponent_le hL₁ ?_,
    Real.rpow_le_rpow_of_exponent_le hL₁ ?_, Real.rpow_le_rpow_of_exponent_le hL₁ ?_,
    ?_, hEε, hE₃, ?_, ?_, hlastH⟩
  · linarith only [hc, hq, hd]
  · linarith only [ha, hq, hd]
  · linarith only [ha, hc, hd]
  · simpa only [Real.rpow_one, Real.exp_log hH₀] using hE₁
  · refine le_trans ?_ hquad
    rw [Real.log_mul (by norm_num) hH₀.ne']
    change 1 + (Real.log (4 : ℝ) + L) ≤ L^2
    nlinarith only [hL8, hlog4, sq_nonneg (L-8)]
  · refine le_trans ?_ hquad
    rw [Real.log_pow]
    change 2 * (2 * L) + 2 ≤ L^2
    nlinarith only [hL8, sq_nonneg (L-8)]

end CM55

/- An elementary subpower bound for the divisor count, with a fixed loss at small primes. -/
noncomputable section
open Finset Filter
open scoped Classical

namespace CM55

private theorem tau_rpow_prod {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
      rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hf a (mem_insert_self _ _))
        (prod_nonneg ht), ih ht]

private theorem tau_divisors_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (n.divisors.card : ℝ) ≤ C * (n : ℝ)^((1 : ℝ)/1000) := by
  let r : ℝ := 1 / 1000
  let s := (2 : ℝ)^r - 1
  let D := 1 + s⁻¹
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = (2 : ℕ)^1000 := ⟨_, rfl⟩
  have hr : 0 < r := by norm_num [r]
  have hs : 0 < s := sub_pos.2 (Real.one_lt_rpow (by norm_num) hr)
  have hD : 1 ≤ D := by dsimp [D]; linarith only [inv_pos.mpr hs]
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hDs : 1 ≤ D*s := by
    dsimp [D]
    rw [add_mul, inv_mul_cancel₀ hs.ne', one_mul]
    linarith only [hs]
  have hsmall (p a : ℕ) (hp : 2 ≤ p) : (a : ℝ) + 1 ≤ D * ((p : ℝ)^r)^a := by
    have hbase : (2 : ℝ)^r ≤ (p : ℝ)^r := by
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hr.le
    calc
      (a : ℝ) + 1 ≤ D * (1 + (a : ℝ)*s) := by
        rw [mul_add, mul_one, mul_left_comm D]
        have h := mul_le_mul_of_nonneg_left hDs (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))
        rw [mul_one] at h
        linarith only [hD, h]
      _ ≤ D * ((2 : ℝ)^r)^a := by
        apply mul_le_mul_of_nonneg_left _ hDpos.le
        have hbase' : (-1 : ℝ) ≤ (2 : ℝ)^r :=
          (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)
        have h := one_add_mul_sub_le_pow hbase' a
        simpa only [s] using h
      _ ≤ _ := by gcongr
  have hlarge (p a : ℕ) (hp : U ≤ p) : (a : ℝ) + 1 ≤ ((p : ℝ)^r)^a := by
    have hlarge' : (2 : ℝ) ≤ (p : ℝ)^r := calc
      _ = ((U : ℕ) : ℝ)^r := by
        rw [hU, Nat.cast_pow]
        change (2 : ℝ) = ((2 : ℝ)^(1000 : ℕ))^r
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hr1 : (1000 : ℝ) * r = 1 := by norm_num [r]
        simp only [Nat.cast_ofNat, hr1, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) hr.le
    calc
      (a : ℝ) + 1 ≤ (2 : ℝ)^a := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, add_comm] using
          (one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) a)
      _ ≤ _ := by gcongr
  refine ⟨D^U, pow_pos hDpos _, ?_⟩
  intro n hn
  let P := n.primeFactors
  let c : ℕ → ℝ := fun p => if p < U then D else 1
  have hC : (∏ p ∈ P, c p) ≤ D^U := by
    have hcount : (P.filter (fun p => p < U)).card ≤ U := calc
      _ ≤ (range U).card := card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
      _ = U := card_range U
    rw [show (∏ p ∈ P, c p) = D^(P.filter (fun p => p < U)).card by
      simp only [c, prod_ite, prod_const, one_pow, mul_one]]
    exact pow_le_pow_right₀ hD hcount
  have hprod : (∏ p ∈ P, ((p : ℝ)^r)^(n.factorization p)) = (n : ℝ)^r := calc
    _ = ∏ p ∈ P, ((p : ℝ)^(n.factorization p))^r := by
      apply prod_congr rfl
      intro p hp
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity), mul_comm]
    _ = (∏ p ∈ P, (p : ℝ)^(n.factorization p))^r :=
      (tau_rpow_prod P _ r (fun _ _ => by positivity)).symm
    _ = _ := by
      apply congrArg (fun z : ℝ => z ^ r)
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
      simpa only [Nat.cast_prod, Nat.cast_pow] using hcast.symm
  change (n.divisors.card : ℝ) ≤ D^U * (n : ℝ)^r
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ P, c p * ((p : ℝ)^r)^(n.factorization p) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      push_cast
      dsimp [c]
      split_ifs with h
      · exact hsmall p _ (Nat.prime_of_mem_primeFactors hp).two_le
      · rw [one_mul]
        exact hlarge p _ (le_of_not_gt h)
    _ = (∏ p ∈ P, c p) * (n : ℝ)^r := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

theorem tau_tail (B : ℝ) (_hB : 0 < B) : ∀ᶠ H : ℕ in Filter.atTop, ∀ R : ℕ,
    0 < R → R ≤ H^2 → (R.divisors.card : ℝ) * (Real.log (H : ℝ))^(2*B) ≤
      (H : ℝ)^((1 : ℝ)/200) := by
  obtain ⟨C, hC, hτ⟩ := tau_divisors_bound
  have htail := (isLittleO_log_rpow_rpow_atTop (2*B) (by norm_num : 0 < (3 : ℝ)/1000)).const_mul_left C
  have ht := (htail.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht] with H hH hlog
  intro R hR hRH
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlog₀ : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH'
  have habs : C * Real.log (H : ℝ)^(2*B) ≤ (H : ℝ)^((3 : ℝ)/1000) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (by positivity :
      0 ≤ C * Real.log (H : ℝ)^(2*B)), Real.norm_of_nonneg (by positivity :
      0 ≤ (H : ℝ)^((3 : ℝ)/1000)), one_mul] using hlog
  have hR' : (R : ℝ)^((1 : ℝ)/1000) ≤ (H : ℝ)^((2 : ℝ)/1000) := calc
    _ ≤ ((H : ℝ)^2)^((1 : ℝ)/1000) :=
      Real.rpow_le_rpow (Nat.cast_nonneg R) (by exact_mod_cast hRH) (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  calc
    _ ≤ (C * (R : ℝ)^((1 : ℝ)/1000)) * Real.log (H : ℝ)^(2*B) :=
      mul_le_mul_of_nonneg_right (hτ R hR) (by positivity)
    _ = (R : ℝ)^((1 : ℝ)/1000) * (C * Real.log (H : ℝ)^(2*B)) := by ring
    _ ≤ (H : ℝ)^((2 : ℝ)/1000) * (H : ℝ)^((3 : ℝ)/1000) :=
      mul_le_mul hR' habs (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hH')]; norm_num

end CM55
end

/- A relatively convex subinterval of the sifted m set is a difference of two initial segments. -/
noncomputable section
open Finset
open scoped Classical

namespace CM55

theorem prefix_convex_bound (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ)
    (M M₁ M₂ : ℕ) (i : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hM₁ : M ≤ M₁) (hM₂ : M₂ ≤ 2*M) (hi : cvx ((Ioc M₁ M₂).filter P) i)
    (hprefix : ∀ t : ℕ, M ≤ t → t ≤ 2*M → ‖∑ m ∈ (Icc 1 t).filter P, f m‖ ≤ C) :
    ‖∑ m ∈ i, f m‖ ≤ 2*C := by
  by_cases hne : i.Nonempty
  · let a := i.min' hne
    let b := i.max' hne
    let lo := a - 1
    let pref (t : ℕ) := (Icc 1 t).filter P
    have ha : a ∈ i := min'_mem _ _
    have hb : b ∈ i := max'_mem _ _
    have hAa := (mem_Ioc.1 (mem_filter.1 (hi.1 ha)).1).1
    have hBb := (mem_Ioc.1 (mem_filter.1 (hi.1 hb)).1).2
    have hAb : a ≤ b := le_max' i a ha
    have hlo : a = lo + 1 := by dsimp [lo]; omega
    have hs : pref lo ⊆ pref b := by
      intro m hm
      obtain ⟨hm, hp⟩ := mem_filter.1 hm
      obtain ⟨hm₁, hm₂⟩ := mem_Icc.1 hm
      exact mem_filter.2 ⟨mem_Icc.2 ⟨hm₁, by omega⟩, hp⟩
    have he : pref b \ pref lo = i := by
      ext m
      constructor
      · intro hm
        obtain ⟨hm, hnot⟩ := mem_sdiff.1 hm
        obtain ⟨hm, hp⟩ := mem_filter.1 hm
        obtain ⟨hm₁, hmb⟩ := mem_Icc.1 hm
        have hmA : lo < m := lt_of_not_ge fun h => hnot (mem_filter.2 ⟨mem_Icc.2 ⟨hm₁, h⟩, hp⟩)
        have hmi : m ∈ (Ioc M₁ M₂).filter P := mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hp⟩
        exact hi.2 a ha b hb m hmi (by omega) hmb
      · intro hm
        have ham : a ≤ m := min'_le _ _ hm
        have hmb : m ≤ b := le_max' _ _ hm
        have hp := (mem_filter.1 (hi.1 hm)).2
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hmb⟩, hp⟩, ?_⟩
        intro hloMem
        have h := (mem_Icc.1 (mem_filter.1 hloMem).1).2
        omega
    have hsum := Finset.sum_sdiff (f := f) hs
    rw [he] at hsum
    rw [eq_sub_iff_add_eq.mpr hsum]
    calc
      _ ≤ ‖∑ m ∈ pref b, f m‖ + ‖∑ m ∈ pref lo, f m‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hprefix b (by omega) (by omega)) (hprefix lo (by omega) (by omega))
      _ = _ := by ring
  · have he : i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he, hC]

end CM55
end

noncomputable section
open Finset Filter
open scoped Classical

namespace CM55

def roughSet (H M₁ M₂ : ℕ) : Finset ℕ :=
  (Ioc M₁ M₂).filter (fun m =>
    (m = 1 ∨ Real.exp ((Real.log (H : ℝ))^((3 : ℝ)/4)) < (m.minFac : ℝ)) ∧ m.Coprime H)

theorem rough_prefix_bound (hGRH : ChowlaMajorArcRM.DirichletGRH) (B A₀ : ℝ) (hB : 0 < B) (hA : 0 < A₀) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ H : ℕ in Filter.atTop, Even H →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log (H : ℝ))^A₀ →
    ∀ Q : ℕ, [NeZero Q] → Q ∣ q*H →
    ∀ M M₁ M₂ : ℕ, (H : ℝ)^((1 : ℝ)/100) ≤ M → M ≤ M₁ → M₁ ≤ M₂ →
      M₂ ≤ 2*M → M ≤ H → ∀ i, cvx (roughSet H M₁ M₂) i →
      ∀ χ : DirichletCharacter ℂ Q, ‖ch Q i mu χ‖ ≤ C * M / (Real.log (H : ℝ))^B := by
  obtain ⟨C, hC, H₀, hH₀, hraw⟩ := Conjectures.Goldbach.ChowlaMajorArcRoughMoebius hGRH B A₀ hB hA
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H₀] with H hH
  intro heven q hq hqL Q inst hQ M M₁ M₂ hM hM₁ _ hM₂ hMH i hi χ
  have hHr : (1 : ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hlog : 0 < Real.log (H : ℝ) := Real.log_pos hHr
  let P : ℕ → Prop := fun m =>
    (m = 1 ∨ Real.exp ((Real.log (H : ℝ))^((3 : ℝ)/4)) < (m.minFac : ℝ)) ∧ m.Coprime H
  let D := C * (2 * (M : ℝ)) / (Real.log (H : ℝ))^B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi' : cvx ((Ioc M₁ M₂).filter P) i := hi
  have hprefix (U : ℕ) (hMU : M ≤ U) (hU₂ : U ≤ 2*M) :
      ‖∑ m ∈ (Icc 1 U).filter P, mu m * χ (m : ZMod Q)‖ ≤ D := by
    have hU₁' : (H : ℝ)^((1 : ℝ)/200) ≤ (U : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hHr.le (by norm_num)).trans
        (hM.trans (by exact_mod_cast hMU))
    have hU₂' : (U : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast (hU₂.trans (Nat.mul_le_mul_left 2 hMH))
    have hτ : |(0 : ℝ)| ≤ 2 * (Real.log (H : ℝ))^(B + 25) := by
      rw [abs_zero]
      positivity
    have hh := hraw H hH heven q hq hqL Q hQ χ 0 hτ U hU₁' hU₂'
    calc
      _ ≤ C * (U : ℝ) / (Real.log (H : ℝ))^B := by
        simpa only [Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one, P, mu] using hh
      _ ≤ D := by
        dsimp [D]
        have hU₂r : (U : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hU₂
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU₂r hC.le) (by positivity)
  calc
    _ ≤ 2 * D := prefix_convex_bound P (fun m => mu m * χ (m : ZMod Q)) M M₁ M₂ i D hD hM₁ hM₂ hi' hprefix
    _ = _ := by dsimp [D]; ring

end CM55
end

/- Apply the verified character mean square at zero height and the elementary totient and harmonic bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace CM55

theorem dyad_input (hGRH : ChowlaMajorArcRM.DirichletGRH) : ∃ C : ℝ, 1 ≤ C ∧ Dyad C := by
  obtain ⟨C, hC, hDyad⟩ := GoldbachQuasiRh.qhj (Θ := (1 : ℝ) / 2)
    (eps := (1 : ℝ) / 10000) (by norm_num) (by norm_num)
    (ChowlaMajorArcRM.cm_q7f hGRH) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Q U inst hU T v P hP hv
  have h := @hDyad Q U inst hU T v P hP hv 0
  have he : GoldbachQuasiRh.q0a ((1 : ℝ) / 2) = (3 : ℝ) / 4 := by
    norm_num [GoldbachQuasiRh.q0a]
  simpa only [ch, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one, he] using h

theorem phi_input (H : ℕ) (P : ℝ) (hl : 2 * Real.log ((H : ℝ) ^ 2) + 2 ≤ P)
    (Q : ℕ) (hQ : 1 ≤ Q) (hu : Q ≤ H ^ 2) : (Q : ℝ) ≤ (Q.totient : ℝ) * P := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hHQ : (Q : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hu
  have hlog := Real.log_le_log (show (0 : ℝ) < Q by linarith) hHQ
  have hlog₀ := Real.log_nonneg hQ'
  have hden : 0 < 2 * Real.log (Q : ℝ) + 2 := by linarith
  have h₁ : (Q : ℝ) ≤ (Q.totient : ℝ) * (2 * Real.log (Q : ℝ) + 2) :=
    (div_le_iff₀ hden).mp (GoldbachQuasiRh.ql2 hQ)
  exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem sum_input (H R : ℕ) (P : ℝ) (hl : 2 * Real.log ((H : ℝ) ^ 2) + 2 ≤ P)
    (hR : 1 ≤ R) (hu : R ≤ H ^ 2) : (∑ d ∈ R.divisors, (1 : ℝ) / d) ≤ P := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hHR : (R : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hu
  have hlog := Real.log_le_log (show (0 : ℝ) < R by linarith) hHR
  have hlog₀ := Real.log_nonneg hR'
  have hsub : R.divisors ⊆ Icc 1 R := by
    intro d hd
    have hdR := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdR hR, Nat.le_of_dvd hR hdR⟩
  calc
    _ ≤ ∑ d ∈ Icc 1 R, (1 : ℝ) / d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 1 + Real.log (R : ℝ) := GoldbachQuasiRh.qhk hR
    _ ≤ _ := by linarith

end CM55
end

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.ChowlaMajorArcBilinearForm
    (hGRH : ChowlaMajorArcRM.DirichletGRH) : (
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
) := by
  classical
  intro ε he he1 A₀ ha k hk Cβ A_Q hc hq η _ _ hη ψ _ hψ _ _ _
  let D := 2 + A₀ + Cβ + A_Q
  let B := D * 40
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C, hC, hdy⟩ := CM55.dyad_input hGRH
  obtain ⟨K, hK, hbox⟩ := CM55.box_phase
  obtain ⟨U, hU, hpr⟩ := CM55.rough_prefix_bound hGRH B A₀ hB ha
  have hg := CM55.growth ε A₀ Cβ A_Q D (100 + 10*(1+4*C) + K + U) he ha hc hq le_rfl
  obtain ⟨H₀,hH₀⟩ := Filter.eventually_atTop.1
    (hg.and (hpr.and ((CM55.sparse ε B he he1 hB).and (CM55.tau_tail B hB))))
  refine ⟨1, one_pos, max 4 H₀, le_max_left _ _, ?_⟩
  intro H hH heven L B₀ z inInt Jp hjp _ M N M₁ M₂ N₁ N₂ Y hM hN hm₁ hm₁₂ hm₂ hn₁ hn₁₂ hn₂
    hmn hY _ hy _ β hβ isActiveProd A I J S kernel value
  have h4 := (le_max_left 4 H₀).trans hH
  have hpos : 0 < H := by omega
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hj : Jp.Nonempty := Finset.card_pos.mp ((Finset.mem_powersetCard.mp hjp).2.symm ▸ hk :
    0 < Jp.card)
  obtain ⟨hg',hu,hs,htail⟩ := hH₀ H ((le_max_right 4 H₀).trans hH)
  let P := L^D
  let t := (H:ℝ)^((1:ℝ)/10000)
  obtain ⟨hl,hp,hw,hv,hD',hwH,hwe,hwz,hlog,hlog',ht⟩ := hg'
  change 100 + 10*(1+4*C) + K + U ≤ P at hp
  have hp0 : 100 ≤ P := by linarith only [hp,hC,hK,hU]
  have hpp : 0 < P := by linarith only [hp0]
  have hll : 0 < L := by change 1 ≤ L at hl; linarith only [hl]
  have hW : 1 ≤ L^A₀ := Real.one_le_rpow hl ha.le
  have hZ : P^40 = L^B := by
    unfold P B
    rw [← Real.rpow_mul_natCast hll.le]; norm_num
  have ht50 : t^50 = (H:ℝ)^((1:ℝ)/200) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hM0 : 0 < M := by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < (H:ℝ)^((1:ℝ)/100)) hM
  have hN0 : 0 < N := by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < (H:ℝ)^((1:ℝ)/100)) hN
  have hMN := (Nat.mul_le_mul (hm₁.trans hm₁₂) (hn₁.trans hn₁₂)).trans_lt hmn
  have hmH : M ≤ H := (Nat.le_mul_of_pos_right M hN0).trans hMN.le
  change ‖CM55.major (CM55.arcs (L^A₀) Y) H Y (CM55.active H Y ε Jp)
    (CM55.roughSet H M₁ M₂) (Finset.Ioc N₁ N₂) η ψ β‖ ≤ _
  refine CM55.finish H M N Y _ _ _ η ψ β (L^A₀) (L^A_Q) P t C K hW hw
    (by positivity) hD' hC (by linarith only [hp,hU,hK]) hdy hK
    (by linarith only [hp,hC,hU]) hbox CM55.pair_bound CM55.fiber_eq CM55.count_bound hη hψ ?_
  intro q hq1 hqw
  have hqH : q ≤ H := by exact_mod_cast hqw.trans hwH
  have hR : q*H ≤ H^2 := by rw [sq]; gcongr
  have hR0 : 0 < q*H := Nat.mul_pos hq1 hpos
  have hact := CM55.active_facts H Y q ε Jp hj hq1 (hqw.trans hwe)
  have hsub : CM55.roughSet H M₁ M₂ ⊆ Finset.Ioc M (2*M) := by
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Ioc.mpr ⟨hm₁.trans_lt h1,h2.trans hm₂⟩
  refine ⟨hp0,by positivity,ht,hM0,hN0,hY,hMN,Nat.le_mul_of_pos_left H hq1,hR,hlog,
    (fun b hb => (hact b hb).1),hsub,?_,(fun b hb => (hact b hb).2.1),?_,?_,
    (fun n => (hβ n).trans hv),?_,?_,?_,?_,CM55.sum_input H _ P hlog' hR0 hR,?_,?_,?_⟩
  · intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨hn₁.trans_lt h1, h2.trans hn₂⟩
  · intro m hm
    exact CM55.rough_coprime m H q z hq1 (hqw.trans hwz)
      (hM0.trans (Finset.mem_Ioc.mp (hsub hm)).1) (Finset.mem_filter.mp hm).2
  · intro m hm n hn
    exact (Nat.mul_le_mul (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      (Finset.mem_Ioc.mp hn).2).trans_lt hmn
  · unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact hN
  · rw [ht50, ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_self_of_one_le hh (by norm_num)
  · intro Q hQ
    have hq' : (Q:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hQ.trans hR
    refine (Real.rpow_le_rpow (by positivity) hq' (by norm_num : (0:ℝ) ≤ 1/10000)).trans_eq ?_
    unfold t
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · intro Q hQ hQR
    exact CM55.phi_input H P hlog' Q hQ (hQR.trans hR)
  · rw [ht50,hZ,← Real.rpow_mul_natCast hll.le]
    convert htail (q*H) hR0 hR using 2
    congr 1
    push_cast
    ring
  · intro Q inst hQR i hi χ
    rw [hZ]
    exact (hu heven q hq1 hqw Q hQR M M₁ M₂ hM hm₁ hm₁₂ hm₂ hmH i hi χ).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hp,hC,hK] : U ≤ P) (by positivity)) (by positivity))
  · intro Q inst hQR hlo a ha' w hw'
    rw [hZ]
    exact hs Q Y hlo ((Nat.le_of_dvd hR0 hQR).trans hR) hY hy a
      (fun b hb => (hact b (ha' hb)).1)
      (fun b hb => (hact b (ha' hb)).2.1.of_dvd_right hQR)
      (fun b hb => (hact b (ha' hb)).2.2) w hw'
