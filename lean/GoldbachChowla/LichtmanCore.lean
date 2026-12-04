import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Lichtman / LWW Determinant Core Identities Adapted to `H - n`

Machine-checked proofs of:
1. Typical/exceptional reflected split and involution symmetry on `Ico 1 H`.
2. Exact Ramaré weight partition of unity (Lichtman Lemma 6.1).
3. Exact rough Möbius divisor identity (LWW (2.11)).
4. $H$-adic block-diagonal Cauchy-Schwarz interpolation bound (Goldbach Lemma 9.5).
5. Top-level conditional Goldbach-Chowla assembly theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GoldbachChowla

/-! ### 1. Typical/Exceptional Reflected Split and Involution Symmetry -/

/-- Complementary typical/exceptional split on `Ico 1 H` together with the reflection involution
symmetry `n ↦ H - n`. -/
theorem typical_exceptional_reflected_split (H : ℕ) (f g T E : ℕ → ℂ)
    (hTE : ∀ n, T n + E n = 1) :
    (∑ n ∈ Finset.Ico 1 H, f n * g (H - n) =
        (∑ n ∈ Finset.Ico 1 H, T n * f n * g (H - n)) +
        (∑ n ∈ Finset.Ico 1 H, E n * f n * (T (H - n) * g (H - n))) +
        (∑ n ∈ Finset.Ico 1 H, E n * f n * (E (H - n) * g (H - n)))) ∧
    (∑ n ∈ Finset.Ico 1 H, T n * f n * g (H - n) =
        ∑ v ∈ Finset.Ico 1 H, g v * (T (H - v) * f (H - v))) := by
  constructor
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    linear_combination -(f n * g (H - n)) * hTE n - (E n * f n * g (H - n)) * hTE (H - n)
  · refine Finset.sum_nbij' (fun n => H - n) (fun v => H - v) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
    · intro v hv; rw [Finset.mem_Ico] at hv ⊢; omega
    · intro n hn; rw [Finset.mem_Ico] at hn; omega
    · intro v hv; rw [Finset.mem_Ico] at hv; omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [show H - (H - n) = n by omega]
      ring

/-! ### 2. Exact Ramaré Weight Partition of Unity (Lichtman Lemma 6.1) -/

private lemma prod_dvd_of_disjoint_primes {k : ℕ} {P : Fin k → Finset ℕ}
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {v : ℕ} {a : Fin k → ℕ}
    (ha : ∀ j, a j ∈ P j ∧ a j ∣ v) :
    ∀ s : Finset (Fin k), (∏ j ∈ s, a j) ∣ v := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j₀ s' hj₀ ih =>
    rw [Finset.prod_insert hj₀]
    have hcop : Nat.Coprime (a j₀) (∏ j ∈ s', a j) := by
      refine Nat.Coprime.prod_right fun j hj => ?_
      have hne_idx : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
      have hne_val : a j₀ ≠ a j := fun h =>
        Finset.disjoint_left.mp (hdisj j₀ j hne_idx) (ha j₀).1 (h ▸ (ha j).1)
      exact (Nat.coprime_primes (hprime j₀ (a j₀) (ha j₀).1) (hprime j (a j) (ha j).1)).mpr hne_val
    exact hcop.mul_dvd_of_dvd_of_dvd (ha j₀).2 ih

/-- Exact Ramaré partition of unity (Lichtman Lemma 6.1): summing the reciprocal shifted divisor
counts over all `k`-tuples of active prime divisors of `v` in pairwise disjoint prime sets `P i`
equals `1`. -/
theorem ramare_exact_weight_identity (k : ℕ) (P : Fin k → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (v : ℕ) (_hv : 0 < v)
    (hhit : ∀ i, ((P i).filter (· ∣ v)).Nonempty)
    (hsqf : ∀ i, ∀ p ∈ P i, ¬ (p * p ∣ v)) :
    ∑ a ∈ Fintype.piFinset (fun i => (P i).filter (· ∣ v)),
        (∏ i : Fin k, (1 : ℚ) / (((P i).filter (· ∣ (v / ∏ j, a j))).card + 1 : ℚ)) = 1 := by
  let S : Fin k → Finset ℕ := fun i => (P i).filter (· ∣ v)
  have hterm : ∀ a ∈ Fintype.piFinset S,
      (∏ i : Fin k, (1 : ℚ) / (((P i).filter (· ∣ (v / ∏ j, a j))).card + 1 : ℚ)) =
        ∏ i : Fin k, (1 : ℚ) / ((S i).card : ℚ) := by
    intro a ha_mem
    have ha : ∀ j, a j ∈ P j ∧ a j ∣ v := fun j =>
      Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha_mem j)
    have hD_dvd : (∏ j : Fin k, a j) ∣ v :=
      prod_dvd_of_disjoint_primes hprime hdisj ha Finset.univ
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfilt : (P i).filter (· ∣ (v / ∏ j, a j)) = (S i).erase (a i) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase, S]
      constructor
      · rintro ⟨hp, hp_div⟩
        refine ⟨?_, hp, dvd_trans hp_div (Nat.div_dvd_of_dvd hD_dvd)⟩
        rintro rfl
        have hai_dvd_D : a i ∣ ∏ j : Fin k, a j :=
          Finset.dvd_prod_of_mem a (Finset.mem_univ i)
        have hsq : a i * a i ∣ v := by
          have hmul := Nat.mul_dvd_mul hai_dvd_D hp_div
          rwa [Nat.mul_div_cancel' hD_dvd] at hmul
        exact hsqf i (a i) (ha i).1 hsq
      · rintro ⟨hne, hp, hpv⟩
        refine ⟨hp, ?_⟩
        have hcop_D : Nat.Coprime p (∏ j : Fin k, a j) := by
          refine Nat.Coprime.prod_right fun j _ => ?_
          have hp_ne_aj : p ≠ a j := by
            by_cases hij : i = j
            · subst hij; exact hne
            · intro h; exact Finset.disjoint_left.mp (hdisj i j hij) hp (h ▸ (ha j).1)
          exact (Nat.coprime_primes (hprime i p hp) (hprime j (a j) (ha j).1)).mpr hp_ne_aj
        have hp_mul : p ∣ (∏ j : Fin k, a j) * (v / ∏ j : Fin k, a j) := by
          rwa [Nat.mul_div_cancel' hD_dvd]
        exact hcop_D.dvd_of_dvd_mul_left hp_mul
    have hai_mem : a i ∈ S i := Fintype.mem_piFinset.mp ha_mem i
    have hcard : ((P i).filter (· ∣ (v / ∏ j, a j))).card + 1 = (S i).card := by
      rw [hfilt, Finset.card_erase_add_one hai_mem]
    rw [show (((P i).filter (· ∣ (v / ∏ j, a j))).card + 1 : ℚ) = ((S i).card : ℚ) by
      exact_mod_cast hcard]
  calc
    ∑ a ∈ Fintype.piFinset S,
        (∏ i : Fin k, (1 : ℚ) / (((P i).filter (· ∣ (v / ∏ j, a j))).card + 1 : ℚ))
      = ∑ _a ∈ Fintype.piFinset S, (∏ i : Fin k, (1 : ℚ) / ((S i).card : ℚ)) :=
          Finset.sum_congr rfl hterm
    _ = ((Fintype.piFinset S).card : ℚ) * (∏ i : Fin k, (1 : ℚ) / ((S i).card : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ i : Fin k, ((S i).card : ℚ)) * (∏ i : Fin k, (1 : ℚ) / ((S i).card : ℚ)) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
    _ = ∏ i : Fin k, (((S i).card : ℚ) * ((1 : ℚ) / ((S i).card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ _i : Fin k, (1 : ℚ) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hpos : ((S i).card : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hhit i)).ne'
          field_simp [hpos]
    _ = 1 := Finset.prod_const_one

/-! ### 3. Exact Rough Möbius Divisor Identity (LWW (2.11)) -/

section RoughMobius
open scoped Classical

private noncomputable def roughMobiusAF (z : ℕ) : ArithmeticFunction ℤ where
  toFun n := ArithmeticFunction.moebius n * (if ∀ p, p.Prime → p ∣ n → z < p then 1 else 0)
  map_zero' := by simp

private noncomputable def smoothIndAF (z : ℕ) : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ (∀ p, p.Prime → p ∣ n → p ≤ z) then 1 else 0
  map_zero' := by simp

private lemma ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℤ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma roughMobiusAF_isMultiplicative (z : ℕ) : (roughMobiusAF z).IsMultiplicative := by
  constructor
  · simp [roughMobiusAF, Nat.not_prime_one]
  · intro m n hcop
    simp only [roughMobiusAF, ArithmeticFunction.coe_mk]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
    have hiff : (∀ p, p.Prime → p ∣ m * n → z < p) ↔
        (∀ p, p.Prime → p ∣ m → z < p) ∧ (∀ p, p.Prime → p ∣ n → z < p) := by
      refine ⟨fun h => ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
        fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩, fun ⟨hm, hn⟩ p hp hpmn => ?_⟩
      rcases hp.dvd_mul.mp hpmn with hpm | hpn
      · exact hm p hp hpm
      · exact hn p hp hpn
    simp only [hiff, ite_and_mul]
    ring

private lemma smoothIndAF_isMultiplicative (z : ℕ) : (smoothIndAF z).IsMultiplicative := by
  constructor
  · simp [smoothIndAF, Nat.not_prime_one]
  · intro m n _hcop
    simp only [smoothIndAF, ArithmeticFunction.coe_mk]
    have hiff : (m * n ≠ 0 ∧ ∀ p, p.Prime → p ∣ m * n → p ≤ z) ↔
        (m ≠ 0 ∧ ∀ p, p.Prime → p ∣ m → p ≤ z) ∧ (n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → p ≤ z) := by
      refine ⟨fun ⟨hmn0, h⟩ => ⟨⟨left_ne_zero_of_mul hmn0,
          fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n)⟩,
        ⟨right_ne_zero_of_mul hmn0, fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩⟩,
        fun ⟨⟨hm0, hm⟩, ⟨hn0, hn⟩⟩ => ⟨mul_ne_zero hm0 hn0, fun p hp hpmn => ?_⟩⟩
      rcases hp.dvd_mul.mp hpmn with hpm | hpn
      · exact hm p hp hpm
      · exact hn p hp hpn
    simp only [hiff, ite_and_mul]

private lemma smoothIndAF_mul_moebius_apply (z n : ℕ) :
    (smoothIndAF z * ArithmeticFunction.moebius) n =
      ∑ a ∈ n.divisors.filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ z),
        ArithmeticFunction.moebius (n / a) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => smoothIndAF z a * ArithmeticFunction.moebius b)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 : a ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors ha)
  simp only [smoothIndAF, ArithmeticFunction.coe_mk, ha0, ne_eq, not_false_eq_true, true_and]
  split_ifs <;> simp

/-- Exact LWW (2.11) rough Möbius divisor identity: for every `n ≥ 1` and cutoff `z`,
`μ(n) · 1_{P^-(n) > z} = ∑_{a ∣ n, P^+(a) ≤ z} μ(n / a)`. -/
theorem rough_mobius_divisor_identity {n : ℕ} (_hn : 1 ≤ n) (z : ℕ) :
    let Rz : ℕ → ℤ := fun m => if (∀ p, p.Prime → p ∣ m → z < p) then 1 else 0
    ArithmeticFunction.moebius n * Rz n =
      ∑ a ∈ n.divisors.filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ z),
        ArithmeticFunction.moebius (n / a) := by
  intro Rz
  have hmul_rhs : (smoothIndAF z * ArithmeticFunction.moebius).IsMultiplicative :=
    (smoothIndAF_isMultiplicative z).mul ArithmeticFunction.isMultiplicative_moebius
  have heq_af : roughMobiusAF z = smoothIndAF z * ArithmeticFunction.moebius := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (roughMobiusAF z) (roughMobiusAF_isMultiplicative z)
      (smoothIndAF z * ArithmeticFunction.moebius) hmul_rhs]
    intro p e hp
    rcases eq_or_ne e 0 with rfl | he0
    · rw [pow_zero, (roughMobiusAF_isMultiplicative z).1, hmul_rhs.1]
    · rw [smoothIndAF_mul_moebius_apply]
      simp only [roughMobiusAF, ArithmeticFunction.coe_mk]
      by_cases hgt : z < p
      · have hrough : ∀ q, q.Prime → q ∣ p ^ e → z < q := by
          intro q hq hqdvd
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
          rwa [hqp]
        have hfilt : (p ^ e).divisors.filter (fun a => ∀ q, q.Prime → q ∣ a → q ≤ z) = {1} := by
          ext a
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨ha_dvd, _⟩, ha_sm⟩
            rcases (Nat.dvd_prime_pow hp).mp ha_dvd with ⟨j, _, rfl⟩
            rcases eq_or_ne j 0 with rfl | hj0
            · rfl
            · exfalso
              have hple : p ≤ z := ha_sm p hp (dvd_pow_self p hj0)
              omega
          · rintro rfl
            exact ⟨⟨one_dvd _, pow_ne_zero e hp.ne_zero⟩,
              fun q hq hq1 => (hq.not_dvd_one hq1).elim⟩
        rw [hfilt, Finset.sum_singleton, Nat.div_one]
        split_ifs
        ring
      · have hnotrough : ¬ (∀ q, q.Prime → q ∣ p ^ e → z < q) := by
          intro h
          have := h p hp (dvd_pow_self p he0)
          omega
        have hfilt : (p ^ e).divisors.filter (fun a => ∀ q, q.Prime → q ∣ a → q ≤ z) =
            (p ^ e).divisors := by
          refine Finset.filter_true_of_mem fun a ha => ?_
          intro q hq hqa
          have hqpe : q ∣ p ^ e := dvd_trans hqa (Nat.dvd_of_mem_divisors ha)
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpe)
          omega
        rw [hfilt]
        split_ifs
        rw [mul_zero]
        have hzeta : (ArithmeticFunction.zeta * ArithmeticFunction.moebius :
            ArithmeticFunction ℤ) (p ^ e) = 0 := by
          rw [ArithmeticFunction.coe_zeta_mul_moebius]
          simp [hp.ne_one, he0]
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
          (fun a b => (ArithmeticFunction.zeta : ArithmeticFunction ℤ) a *
            ArithmeticFunction.moebius b)] at hzeta
        have hsum_eq : ∑ a ∈ (p ^ e).divisors,
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) a *
              ArithmeticFunction.moebius (p ^ e / a) =
            ∑ a ∈ (p ^ e).divisors, ArithmeticFunction.moebius (p ^ e / a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : a ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors ha)
          simp [ArithmeticFunction.zeta_apply, ha0]
        linarith
  have hval := congrArg (fun F : ArithmeticFunction ℤ => F n) heq_af
  rw [smoothIndAF_mul_moebius_apply] at hval
  exact hval

end RoughMobius

/-! ### 4. $H$-adic Block-Diagonal Cauchy-Schwarz Interpolation Bound (Goldbach Lemma 9.5) -/

/-- Exact $H$-adic block-diagonal Cauchy-Schwarz interpolation bound (Goldbach Lemma 9.5). -/
theorem block_diagonal_cauchy_schwarz {α β γ : Type*}
    (A : Finset α) (J : Finset γ) (Λ : α → Finset β) (Bmax : ℕ)
    (hcard : ∀ a ∈ A, (Λ a).card ≤ Bmax)
    (f : β → ℂ) (Mf : ℝ) (_hMf : 0 ≤ Mf) (hf : ∀ x, ‖f x‖ ≤ Mf)
    (w : α → β → γ → ℂ) :
    ∑ a ∈ A, ∑ j ∈ J, ‖∑ v ∈ Λ a, f v * w a v j‖ ^ 2 ≤
      Mf ^ 2 * (Bmax : ℝ) * ∑ a ∈ A, ∑ v ∈ Λ a, ∑ j ∈ J, ‖w a v j‖ ^ 2 := by
  have hinner : ∀ a ∈ A, ∑ j ∈ J, ‖∑ v ∈ Λ a, f v * w a v j‖ ^ 2 ≤
      Mf ^ 2 * (Bmax : ℝ) * ∑ v ∈ Λ a, ∑ j ∈ J, ‖w a v j‖ ^ 2 := by
    intro a ha
    have hpt : ∀ j ∈ J, ‖∑ v ∈ Λ a, f v * w a v j‖ ^ 2 ≤
        Mf ^ 2 * (Bmax : ℝ) * ∑ v ∈ Λ a, ‖w a v j‖ ^ 2 := by
      intro j _
      have htri : ‖∑ v ∈ Λ a, f v * w a v j‖ ≤ Mf * ∑ v ∈ Λ a, ‖w a v j‖ := by
        calc
          ‖∑ v ∈ Λ a, f v * w a v j‖
            ≤ ∑ v ∈ Λ a, ‖f v * w a v j‖ := norm_sum_le _ _
          _ ≤ ∑ v ∈ Λ a, Mf * ‖w a v j‖ := Finset.sum_le_sum fun v _ => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hf v) (norm_nonneg _)
          _ = Mf * ∑ v ∈ Λ a, ‖w a v j‖ := by rw [← Finset.mul_sum]
      have hcs : (∑ v ∈ Λ a, ‖w a v j‖) ^ 2 ≤ (Bmax : ℝ) * ∑ v ∈ Λ a, ‖w a v j‖ ^ 2 := by
        have h1 := sq_sum_le_card_mul_sum_sq (s := Λ a) (f := fun v => ‖w a v j‖)
        have hle : ((Λ a).card : ℝ) ≤ (Bmax : ℝ) := Nat.cast_le.mpr (hcard a ha)
        have hsum_nonneg : 0 ≤ ∑ v ∈ Λ a, ‖w a v j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact h1.trans (mul_le_mul_of_nonneg_right hle hsum_nonneg)
      calc
        ‖∑ v ∈ Λ a, f v * w a v j‖ ^ 2
          ≤ (Mf * ∑ v ∈ Λ a, ‖w a v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = Mf ^ 2 * (∑ v ∈ Λ a, ‖w a v j‖) ^ 2 := mul_pow _ _ 2
        _ ≤ Mf ^ 2 * ((Bmax : ℝ) * ∑ v ∈ Λ a, ‖w a v j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg Mf)
        _ = Mf ^ 2 * (Bmax : ℝ) * ∑ v ∈ Λ a, ‖w a v j‖ ^ 2 := by ring
    calc
      ∑ j ∈ J, ‖∑ v ∈ Λ a, f v * w a v j‖ ^ 2
        ≤ ∑ j ∈ J, Mf ^ 2 * (Bmax : ℝ) * ∑ v ∈ Λ a, ‖w a v j‖ ^ 2 := Finset.sum_le_sum hpt
      _ = Mf ^ 2 * (Bmax : ℝ) * ∑ j ∈ J, ∑ v ∈ Λ a, ‖w a v j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = Mf ^ 2 * (Bmax : ℝ) * ∑ v ∈ Λ a, ∑ j ∈ J, ‖w a v j‖ ^ 2 := by rw [Finset.sum_comm]
  calc
    ∑ a ∈ A, ∑ j ∈ J, ‖∑ v ∈ Λ a, f v * w a v j‖ ^ 2
      ≤ ∑ a ∈ A, Mf ^ 2 * (Bmax : ℝ) * ∑ v ∈ Λ a, ∑ j ∈ J, ‖w a v j‖ ^ 2 :=
          Finset.sum_le_sum hinner
    _ = Mf ^ 2 * (Bmax : ℝ) * ∑ a ∈ A, ∑ v ∈ Λ a, ∑ j ∈ J, ‖w a v j‖ ^ 2 := by
          rw [← Finset.mul_sum]

/-! ### 5. Conditional Goldbach-Chowla Assembly Theorem -/

/-- Top-level assembly combining `typical_exceptional_reflected_split` and its involution symmetry
with explicit typical and exceptional analytic bounds (zero axioms). -/
theorem goldbach_chowla_conditional_assembly (H : ℕ) (f T E : ℕ → ℂ)
    (hTE : ∀ n, T n + E n = 1)
    (hf : ∀ n, ‖f n‖ ≤ 1)
    (hE : ∀ n, ‖E n‖ ≤ 1)
    (B_typ B_exc : ℝ)
    (h_typ : ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
        ‖∑ n ∈ Finset.Ico 1 H, T n * f n * g (H - n)‖ ≤ B_typ)
    (h_exc : ‖∑ n ∈ Finset.Ico 1 H, E n * f n * (E (H - n) * f (H - n))‖ ≤ B_exc) :
    ‖∑ n ∈ Finset.Ico 1 H, f n * f (H - n)‖ ≤ 2 * B_typ + B_exc := by
  have hsplit := (typical_exceptional_reflected_split H f f T E hTE).1
  have hinv := (typical_exceptional_reflected_split H f (fun n => E n * f n) T E hTE).2
  have hEf_bound : ∀ n, ‖E n * f n‖ ≤ 1 := fun n => by
    rw [norm_mul]
    calc ‖E n‖ * ‖f n‖ ≤ 1 * 1 := mul_le_mul (hE n) (hf n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h1 : ‖∑ n ∈ Finset.Ico 1 H, T n * f n * f (H - n)‖ ≤ B_typ := h_typ f hf
  have h2 : ‖∑ n ∈ Finset.Ico 1 H, E n * f n * (T (H - n) * f (H - n))‖ ≤ B_typ := by
    rw [← hinv]
    exact h_typ (fun n => E n * f n) hEf_bound
  rw [hsplit]
  calc
    ‖(∑ n ∈ Finset.Ico 1 H, T n * f n * f (H - n)) +
        (∑ n ∈ Finset.Ico 1 H, E n * f n * (T (H - n) * f (H - n))) +
        (∑ n ∈ Finset.Ico 1 H, E n * f n * (E (H - n) * f (H - n)))‖
      ≤ ‖(∑ n ∈ Finset.Ico 1 H, T n * f n * f (H - n)) +
          (∑ n ∈ Finset.Ico 1 H, E n * f n * (T (H - n) * f (H - n)))‖ +
          ‖∑ n ∈ Finset.Ico 1 H, E n * f n * (E (H - n) * f (H - n))‖ := norm_add_le _ _
    _ ≤ (‖∑ n ∈ Finset.Ico 1 H, T n * f n * f (H - n)‖ +
          ‖∑ n ∈ Finset.Ico 1 H, E n * f n * (T (H - n) * f (H - n))‖) +
          ‖∑ n ∈ Finset.Ico 1 H, E n * f n * (E (H - n) * f (H - n))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 2 * B_typ + B_exc := by linarith

end GoldbachChowla
