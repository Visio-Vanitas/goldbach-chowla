import Mathlib
import GoldbachChowlaUpstream.ChowlaHadicFiberEquidistribution

namespace ChowlaBSR

open scoped BigOperators

/-! ### Region Ref -/

private lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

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

private lemma abs_moebius_real_le_one (x : ℕ) : |(ArithmeticFunction.moebius x : ℝ)| ≤ 1 := by
  have hi : |(ArithmeticFunction.moebius x : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast hi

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

/-! ### Region Defs -/

-- Per-cell base-point count supplied by the fiber equidistribution theorem
-- (box A = D*Y*M, B0 = N0, S = c*a, line data (1,0) on p | c and (j0, j1) on p | a,
-- r-window [i/G, (i+1)/G]).
open Classical in
def CellProp (H : ℕ) (c₀ C_F : ℝ) : Prop :=
  ∀ D Y M N₀ c a G i : ℕ, ∀ j₁ j₀ : ℤ,
    1 ≤ D → 1 ≤ Y → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) →
    (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
    (H : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
    Squarefree c → Squarefree a → Nat.Coprime c a → Nat.Coprime c H → Nat.Coprime a H →
    ((c * a : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) →
    (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) →
    1 ≤ G → i < G →
    ((((Finset.range H) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        (H : ℤ) ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ)) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        (i : ℝ) / (G : ℝ) ≤
          (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ∧
        (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ≤ ((i : ℝ) + 1) / (G : ℝ))).card : ℝ) ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))

-- Upper bound for the number of bad cells (main density times G plus a lower-order term).
noncomputable def NBmaxB (H k J Y D G : ℕ) (ε : ℝ) : ℝ :=
  (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) *
        Real.exp (-(5 / 28) * Real.log (H : ℝ) ^ (ε / 8))) +
    100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) *
      Real.exp (10 * Real.log (H : ℝ) ^ ((1 : ℝ) / 2))

-- The final normalised bound: RS ≤ D*Y*M*N0 * PhiB.
noncomputable def PhiB (H k J Y D G : ℕ) (ε A₀ c₀ C_F V κ : ℝ) : ℝ :=
  180 * (1 + 176 * Real.log (H : ℝ) ^ (3 * A₀)) * (NBmaxB H k J Y D G ε / (G : ℝ)) +
    κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * Real.log (H : ℝ) ^ (3 * A₀)) / V * 18 *
      NBmaxB H k J Y D G ε * C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)

-- Coordinates (b, a, m, j0) of u' relative to the base point u in the fiber α,
-- where j1 = d * m, d = gcd(c, c'), z = (y - α x)/H, x0 = z⁻¹ mod x, z0 = (z x0 - 1)/x,
-- j1 = z x' - x z', j0 = x0 z' - z0 x'.
def tupleOf (H α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℤ × ℤ :=
  let d := Nat.gcd u.2 u'.2
  let x : ℤ := (u.1.1 : ℤ)
  let x' : ℤ := (u'.1.1 : ℤ)
  let zz : ℤ := ((u.1.2 : ℤ) - (α : ℤ) * x) / (H : ℤ)
  let zz' : ℤ := ((u'.1.2 : ℤ) - (α : ℤ) * x') / (H : ℤ)
  let x₀ : ℤ := ((((zz : ZMod u.1.1)⁻¹).val : ℕ) : ℤ)
  let z₀ : ℤ := (zz * x₀ - 1) / x
  let j₁ : ℤ := zz * x' - x * zz'
  let j₀ : ℤ := x₀ * zz' - z₀ * x'
  (u.2 / d, u'.2 / d, j₁ / (d : ℤ), j₀)

/-! ### Region L1 -/

-- Termwise bound for the difference of the two kernels.
theorem L1_term_le {ι : Type*} (F : ℝ) (f : ι → ℂ) (K : ι → ι → ℂ) (KA : ℕ → ι → ι → ℂ)
    (good : ℕ → ι → Prop) (w : ℕ → ι → ℝ)
    (hf : ∀ u, ‖f u‖ ≤ F)
    (hKA1 : ∀ α u u', good α u → good α u' → KA α u u' = K u u')
    (hKA0 : ∀ α u u', ¬ (good α u ∧ good α u') → KA α u u' = 0)
    (hw0 : ∀ α u, 0 ≤ w α u)
    (hw1 : ∀ α u, f u ≠ 0 → ¬ good α u → 1 ≤ w α u) (α : ℕ) (u u' : ι) :
    ‖star (f u) * K u u' * f u' - star (f u) * KA α u u' * f u'‖ ≤
      F ^ 2 * (‖K u u'‖ * (w α u + w α u')) := by
  have hR : 0 ≤ F ^ 2 * (‖K u u'‖ * (w α u + w α u')) :=
    mul_nonneg (sq_nonneg F) (mul_nonneg (norm_nonneg _) (add_nonneg (hw0 α u) (hw0 α u')))
  by_cases hfu : f u = 0
  · simp only [hfu, star_zero, zero_mul, sub_self, norm_zero]; exact hR
  by_cases hfu' : f u' = 0
  · simp only [hfu', mul_zero, sub_self, norm_zero]; exact hR
  by_cases hg : good α u ∧ good α u'
  · rw [hKA1 α u u' hg.1 hg.2, sub_self, norm_zero]; exact hR
  · rw [hKA0 α u u' hg, mul_zero, zero_mul, sub_zero, norm_mul, norm_mul, norm_star]
    have hw : 1 ≤ w α u + w α u' := by
      by_cases hgu : good α u
      · have hgu' : ¬ good α u' := fun h => hg ⟨hgu, h⟩
        linarith [hw1 α u' hfu' hgu', hw0 α u]
      · linarith [hw1 α u hfu hgu, hw0 α u']
    have hKn : 0 ≤ ‖K u u'‖ := norm_nonneg _
    have hF : 0 ≤ F := le_trans (norm_nonneg _) (hf u)
    calc ‖f u‖ * ‖K u u'‖ * ‖f u'‖ ≤ F * ‖K u u'‖ * F :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hf u) hKn) (hf u') (norm_nonneg _)
            (mul_nonneg hF hKn)
      _ = F ^ 2 * (‖K u u'‖ * 1) := by ring
      _ ≤ F ^ 2 * (‖K u u'‖ * (w α u + w α u')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hKn) (sq_nonneg F)

-- Symmetrization of the weighted double sum.
theorem L1_sym_sum {ι : Type*} (s : Finset ι) (F : ℝ) (K : ι → ι → ℂ) (v : ι → ℝ)
    (hK : ∀ u u', ‖K u' u‖ = ‖K u u'‖) :
    ∑ u ∈ s, ∑ u' ∈ s, F ^ 2 * (‖K u u'‖ * (v u + v u')) =
      2 * F ^ 2 * ∑ u ∈ s, v u * ∑ u' ∈ s, ‖K u u'‖ := by
  have hswap : ∑ u ∈ s, ∑ u' ∈ s, ‖K u u'‖ * v u' =
      ∑ u ∈ s, ∑ u' ∈ s, ‖K u u'‖ * v u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [hK]
  have hsplit : ∑ u ∈ s, ∑ u' ∈ s, F ^ 2 * (‖K u u'‖ * (v u + v u')) =
      F ^ 2 * (∑ u ∈ s, ∑ u' ∈ s, ‖K u u'‖ * v u + ∑ u ∈ s, ∑ u' ∈ s, ‖K u u'‖ * v u') := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    ring
  have h2 : ∑ u ∈ s, ∑ u' ∈ s, ‖K u u'‖ * v u = ∑ u ∈ s, v u * ∑ u' ∈ s, ‖K u u'‖ := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    ring
  rw [hsplit, hswap, h2]
  ring

-- Abstract reduction: the difference of the two quadratic forms is controlled by the rows
-- issuing from bad active base points (uses norm symmetry of the kernel).
theorem L1_reduction {ι : Type*} (T : Finset ℕ) (S : ℕ → Finset ι) (κ F : ℝ)
    (hκ : 0 ≤ κ) (hF : 0 ≤ F) (f : ι → ℂ) (K : ι → ι → ℂ) (KA : ℕ → ι → ι → ℂ)
    (good : ℕ → ι → Prop) (w : ℕ → ι → ℝ)
    (hf : ∀ u, ‖f u‖ ≤ F) (hK : ∀ u u', ‖K u' u‖ = ‖K u u'‖)
    (hKA1 : ∀ α u u', good α u → good α u' → KA α u u' = K u u')
    (hKA0 : ∀ α u u', ¬ (good α u ∧ good α u') → KA α u u' = 0)
    (hw0 : ∀ α u, 0 ≤ w α u)
    (hw1 : ∀ α u, f u ≠ 0 → ¬ good α u → 1 ≤ w α u) :
    ‖∑ α ∈ T, (κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α, star (f u) * K u u' * f u' -
      ∑ α ∈ T, (κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α, star (f u) * KA α u u' * f u'‖ ≤
      2 * F ^ 2 * (κ * ∑ α ∈ T, ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖) := by
  have hrw : (∑ α ∈ T, (κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α, star (f u) * K u u' * f u' -
      ∑ α ∈ T, (κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α, star (f u) * KA α u u' * f u') =
      ∑ α ∈ T, (κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α,
        (star (f u) * K u u' * f u' - star (f u) * KA α u u' * f u') := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_sub_distrib]
  rw [hrw]
  calc ‖∑ α ∈ T, (κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α,
        (star (f u) * K u u' * f u' - star (f u) * KA α u u' * f u')‖
      ≤ ∑ α ∈ T, ‖(κ : ℂ) * ∑ u ∈ S α, ∑ u' ∈ S α,
        (star (f u) * K u u' * f u' - star (f u) * KA α u u' * f u')‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ T, κ * ∑ u ∈ S α, ∑ u' ∈ S α, F ^ 2 * (‖K u u'‖ * (w α u + w α u')) := by
      refine Finset.sum_le_sum (fun α _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun u _ => ?_))
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun u' _ => ?_))
      exact L1_term_le F f K KA good w hf hKA1 hKA0 hw0 hw1 α u u'
    _ = ∑ α ∈ T, κ * (2 * F ^ 2 * ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖) := by
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [L1_sym_sum (S α) F K (w α) hK]
    _ = 2 * F ^ 2 * (κ * ∑ α ∈ T, ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      ring

open Classical in
theorem L1b_fD_norm {I_M I_N : Finset ℕ} {β : ℕ → ℂ} {F : ℝ} (hF : 0 ≤ F)
    (hβ : ∀ n, ‖β n‖ ≤ F) (u : (ℕ × ℕ) × ℕ) :
    ‖(if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2
      else 0)‖ ≤ F := by
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |((ArithmeticFunction.moebius (u.1.1 / u.2) : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc |((ArithmeticFunction.moebius (u.1.1 / u.2) : ℤ) : ℝ)| * ‖β u.1.2‖ ≤ 1 * F :=
          mul_le_mul h1 (hβ _) (norm_nonneg _) zero_le_one
      _ = F := one_mul F
  · rw [norm_zero]; exact hF

open Classical in
theorem L1c_KT_symm {J k D Y : ℕ} {V : ℝ} {η : ℝ → ℝ} {A_Y : Finset ℕ} (hD : 1 ≤ D)
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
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
    K_T u' u = star (K_T u u') := by
  intro K_T
  dsimp only [K_T]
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

/-! ### Region L2 -/

-- Unimodular coordinates attached to a fiber point (x, z) with gcd(x, z) = 1.
theorem L2a_coords (x : ℕ) (z : ℤ) (hx : 1 ≤ x) (hgcd : Int.gcd (x : ℤ) z = 1) :
    let x₀ : ℤ := ((((z : ZMod x)⁻¹).val : ℕ) : ℤ)
    let z₀ : ℤ := (z * x₀ - 1) / (x : ℤ)
    0 ≤ x₀ ∧ x₀ < (x : ℤ) ∧ (x : ℤ) ∣ z * x₀ - 1 ∧ z * x₀ - (x : ℤ) * z₀ = 1 ∧
      ∀ x' z' : ℤ,
        x' = (x₀ * z' - z₀ * x') * (x : ℤ) + (z * x' - (x : ℤ) * z') * x₀ ∧
        z' = (x₀ * z' - z₀ * x') * z + (z * x' - (x : ℤ) * z') * z₀ := by
  intro x₀ z₀
  have : NeZero x := ⟨by omega⟩
  have hlt : (((z : ZMod x)⁻¹).val) < x := ZMod.val_lt _
  have hg : (z : ZMod x).val.gcd x = 1 := by
    have h1 : (((z : ZMod x).val : ℕ) : ℤ) = z % (x : ℤ) := ZMod.val_intCast z
    have h2 : Int.gcd (z % (x : ℤ)) (x : ℤ) = Int.gcd z (x : ℤ) := Int.gcd_emod z x
    rw [← h1, Int.gcd_natCast_natCast] at h2
    rw [h2, Int.gcd_comm]
    exact hgcd
  have hunit : (z : ZMod x) * (z : ZMod x)⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, hg, Nat.cast_one]
  have hcast : ((z * x₀ : ℤ) : ZMod x) = ((1 : ℤ) : ZMod x) := by
    have hx0 : ((x₀ : ℤ) : ZMod x) = (z : ZMod x)⁻¹ := by
      simp only [x₀, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Int.cast_mul, hx0, hunit, Int.cast_one]
  have hdvd : (x : ℤ) ∣ z * x₀ - 1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
  have hkey : z * x₀ - (x : ℤ) * z₀ = 1 := by
    have := Int.mul_ediv_cancel' hdvd
    simp only [z₀]
    linarith
  refine ⟨by positivity, by simp only [x₀]; exact_mod_cast hlt, hdvd, hkey, fun x' z' => ⟨?_, ?_⟩⟩
  · linear_combination (-x') * hkey
  · linear_combination (-z') * hkey

-- Inside one H-adic fiber the determinant is -H * j1.
theorem L2b_det (H α x y x' y' : ℕ) (hH : 1 ≤ H)
    (h : (H : ℤ) ∣ (y : ℤ) - (α : ℤ) * (x : ℤ)) (h' : (H : ℤ) ∣ (y' : ℤ) - (α : ℤ) * (x' : ℤ)) :
    (x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ) =
      -((H : ℤ) * ((((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ)) * (x' : ℤ) -
        (x : ℤ) * (((y' : ℤ) - (α : ℤ) * (x' : ℤ)) / (H : ℤ)))) := by
  have e1 := Int.mul_ediv_cancel' h
  have e2 := Int.mul_ediv_cancel' h'
  linear_combination (x' : ℤ) * e1 - (x : ℤ) * e2



theorem L2_memS {B_D : Finset (ℕ × ℕ)} {P : ℕ × ℕ → Prop} {Q : ℕ → Prop}
    {instP : DecidablePred P} {instQ : DecidablePred Q} {u : (ℕ × ℕ) × ℕ}
    (hu : u ∈ (B_D.filter P).biUnion
      (fun v => (v.1.divisors.filter Q).image (fun c => (v, c)))) :
    u.1 ∈ B_D ∧ P u.1 ∧ u.2 ∣ u.1.1 ∧ u.1.1 ≠ 0 ∧ Q u.2 := by
  obtain ⟨v, hv, hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hvB, hvP⟩ := Finset.mem_filter.mp hv
  obtain ⟨hcd, hcQ⟩ := Finset.mem_filter.mp hc'
  exact ⟨hvB, hvP, Nat.dvd_of_mem_divisors hcd, (Nat.mem_divisors.mp hcd).2, hcQ⟩

theorem L2_dvd_J1 {H d : ℕ} {detv J1 : ℤ} (hdH : Nat.Coprime d H)
    (hdet : detv = -((H : ℤ) * J1)) (hd : (d : ℤ) ∣ detv) : (d : ℤ) ∣ J1 := by
  rw [hdet, dvd_neg] at hd
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hd (by rw [Int.gcd_natCast_natCast]; exact hdH)

theorem L2_core (H α D Y M x y c x' y' c' : ℕ) (hH : 1 ≤ H) (hY1 : 1 ≤ Y)
    (hx1 : D * Y * M ≤ x) (hx2 : x ≤ 16 * D * Y * M)
    (hx'1 : D * Y * M ≤ x') (hx'2 : x' ≤ 16 * D * Y * M) (hx0 : x ≠ 0)
    (hfib : (H : ℤ) ∣ (y : ℤ) - (α : ℤ) * (x : ℤ))
    (hgcd : Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ)) = 1)
    (hfib' : (H : ℤ) ∣ (y' : ℤ) - (α : ℤ) * (x' : ℤ))
    (hgcd' : Int.gcd (x' : ℤ) (((y' : ℤ) - (α : ℤ) * (x' : ℤ)) / (H : ℤ)) = 1)
    (hc0 : c ≠ 0) (hcH : Nat.Coprime c H) (hc'x' : c' ∣ x') (hsq' : Squarefree c')
    (hd2D : Nat.gcd c c' < 2 * D)
    (hddet : ((Nat.gcd c c' : ℕ) : ℤ) ∣ (x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ))
    (hψ : |((((x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ)) / ((Nat.gcd c c' : ℕ) : ℤ) : ℤ) : ℝ) /
      ((H : ℝ) * (Y : ℝ))| < 5) :
    let tp := tupleOf H α ((x, y), c) ((x', y'), c')
    let j₁ : ℤ := ((c / tp.1 : ℕ) : ℤ) * tp.2.2.1
    let x0 : ℕ := ((((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ) : ZMod x)⁻¹).val
    tp.2.2.1 ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)) ∧
    tp.2.2.2 ∈ Finset.Icc (-((16 + 10 * D * Y : ℕ) : ℤ)) ((16 + 10 * D * Y : ℕ) : ℤ) ∧
    Nat.Coprime tp.2.1 c ∧
    (∀ p ∈ tp.2.1.primeFactors, ¬ ((p : ℤ) ∣ tp.2.2.2 ∧ (p : ℤ) ∣ j₁)) ∧
    (tp.2.1 : ℤ) ∣ tp.2.2.2 * (x : ℤ) + j₁ * (x0 : ℤ) ∧
    (1 : ℝ) / 16 ≤ (tp.2.2.2 : ℝ) + (j₁ : ℝ) * ((x0 : ℝ) / (x : ℝ)) ∧
    (tp.2.2.2 : ℝ) + (j₁ : ℝ) * ((x0 : ℝ) / (x : ℝ)) ≤ 16 := by
  intro tp j₁ x0
  set zz : ℤ := ((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ) with hzz
  set zz' : ℤ := ((y' : ℤ) - (α : ℤ) * (x' : ℤ)) / (H : ℤ) with hzz'
  set d : ℕ := Nat.gcd c c' with hd
  set z₀ : ℤ := (zz * (x0 : ℤ) - 1) / (x : ℤ) with hz₀
  set J1 : ℤ := zz * (x' : ℤ) - (x : ℤ) * zz' with hJ1
  set J0 : ℤ := (x0 : ℤ) * zz' - z₀ * (x' : ℤ) with hJ0
  obtain ⟨hx₀0, hx₀lt, -, -, hid⟩ := L2a_coords x zz (by omega) hgcd
  have hX : (x' : ℤ) = J0 * (x : ℤ) + J1 * (x0 : ℤ) := (hid (x' : ℤ) zz').1
  have hZ : zz' = J0 * zz + J1 * z₀ := (hid (x' : ℤ) zz').2
  have hx0nn : (0 : ℤ) ≤ (x0 : ℤ) := hx₀0
  have hx0lt : (x0 : ℤ) < (x : ℤ) := hx₀lt
  have hdet : (x : ℤ) * (y' : ℤ) - (y : ℤ) * (x' : ℤ) = -((H : ℤ) * J1) :=
    L2b_det H α x y x' y' hH hfib hfib'
  have hdc : d ∣ c := Nat.gcd_dvd_left c c'
  have hdc' : d ∣ c' := Nat.gcd_dvd_right c c'
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => hc0 (Nat.eq_zero_of_gcd_eq_zero_left h))
  have hdH : Nat.Coprime d H := Nat.Coprime.coprime_dvd_left hdc hcH
  have hdJ1 : (d : ℤ) ∣ J1 := L2_dvd_J1 hdH hdet hddet
  have htp : tp = (c / d, c' / d, J1 / (d : ℤ), J0) := rfl
  have hj₁ : j₁ = J1 := by
    show ((c / (c / d) : ℕ) : ℤ) * (J1 / (d : ℤ)) = J1
    rw [Nat.div_div_self hdc hc0]
    exact Int.mul_ediv_cancel' hdJ1
  rw [hj₁, htp]
  dsimp only
  clear_value tp j₁ x0 z₀ J0 J1 zz zz' d
  set m : ℤ := J1 / (d : ℤ) with hm
  have hJ1m : J1 = (d : ℤ) * m := (Int.mul_ediv_cancel' hdJ1).symm
  have hdiv : -((H : ℤ) * ((d : ℤ) * m)) / (d : ℤ) = -((H : ℤ) * m) := by
    rw [show -((H : ℤ) * ((d : ℤ) * m)) = (d : ℤ) * (-((H : ℤ) * m)) by ring]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hdpos.ne')
  rw [hdet, hJ1m, hdiv] at hψ
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hreal : (((-((H : ℤ) * m)) : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ)) = -((m : ℝ) / (Y : ℝ)) := by
    push_cast
    field_simp
  rw [hreal, abs_neg, abs_div, abs_of_pos hYpos, div_lt_iff₀ hYpos] at hψ
  have hmabs : |m| < 5 * (Y : ℤ) := by
    have h : ((|m| : ℤ) : ℝ) < ((5 * (Y : ℤ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]; push_cast; exact hψ
    exact_mod_cast h
  obtain ⟨hm1, hm2⟩ := abs_lt.mp hmabs
  have hJ1abs : |J1| ≤ 10 * (D : ℤ) * (Y : ℤ) := by
    rw [hJ1m, abs_mul, Nat.abs_cast]
    have h1 : (d : ℤ) ≤ 2 * (D : ℤ) := by exact_mod_cast hd2D.le
    calc (d : ℤ) * |m| ≤ (2 * (D : ℤ)) * (5 * (Y : ℤ)) :=
          mul_le_mul h1 hmabs.le (abs_nonneg m) (by positivity)
      _ = 10 * (D : ℤ) * (Y : ℤ) := by ring
  have hxx' : (x' : ℤ) ≤ 16 * (x : ℤ) := by
    have h : x' ≤ 16 * x :=
      calc x' ≤ 16 * D * Y * M := hx'2
        _ = 16 * (D * Y * M) := by ring
        _ ≤ 16 * x := Nat.mul_le_mul_left 16 hx1
    exact_mod_cast h
  have hx'x : (x : ℤ) ≤ 16 * (x' : ℤ) := by
    have h : x ≤ 16 * x' :=
      calc x ≤ 16 * D * Y * M := hx2
        _ = 16 * (D * Y * M) := by ring
        _ ≤ 16 * x' := Nat.mul_le_mul_left 16 hx'1
    exact_mod_cast h
  have hxpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
  have hx'nn : (0 : ℤ) ≤ (x' : ℤ) := Nat.cast_nonneg _
  have hA : J1 * (x0 : ℤ) ≤ |J1| * (x0 : ℤ) := mul_le_mul_of_nonneg_right (le_abs_self J1) hx0nn
  have hB : -J1 * (x0 : ℤ) ≤ |J1| * (x0 : ℤ) := mul_le_mul_of_nonneg_right (neg_le_abs J1) hx0nn
  have hC : |J1| * (x0 : ℤ) ≤ (10 * (D : ℤ) * (Y : ℤ)) * (x : ℤ) :=
    mul_le_mul hJ1abs hx0lt.le hx0nn (by positivity)
  have hJ0up : J0 * (x : ℤ) ≤ (16 + 10 * (D : ℤ) * (Y : ℤ)) * (x : ℤ) := by linarith
  have hJ0lo : (-(16 + 10 * (D : ℤ) * (Y : ℤ))) * (x : ℤ) ≤ J0 * (x : ℤ) := by linarith
  have hJ0up' := le_of_mul_le_mul_right hJ0up hxpos
  have hJ0lo' := le_of_mul_le_mul_right hJ0lo hxpos
  have hc'eq : d * (c' / d) = c' := Nat.mul_div_cancel' hdc'
  have hceq : d * (c / d) = c := Nat.mul_div_cancel' hdc
  have hXr : (x' : ℝ) = (J0 : ℝ) * (x : ℝ) + (J1 : ℝ) * (x0 : ℝ) := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) hX
    push_cast at h
    exact h
  have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
  have hval : (J0 : ℝ) + (J1 : ℝ) * ((x0 : ℝ) / (x : ℝ)) = (x' : ℝ) / (x : ℝ) := by
    rw [hXr]; field_simp
  have hxx'r : (x' : ℝ) ≤ 16 * (x : ℝ) := by exact_mod_cast hxx'
  have hx'xr : (x : ℝ) ≤ 16 * (x' : ℝ) := by exact_mod_cast hx'x
  refine ⟨Finset.mem_Icc.mpr ⟨hm1.le, hm2.le⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · have h1 : Nat.Coprime d (c' / d) := Nat.coprime_of_squarefree_mul (by rw [hc'eq]; exact hsq')
    have h2 : Nat.Coprime (c / d) (c' / d) := by
      rw [hd]; exact Nat.coprime_div_gcd_div_gcd (by rw [← hd]; exact hdpos)
    have h3 : Nat.Coprime (c' / d) (d * (c / d)) := Nat.Coprime.mul_right h1.symm h2.symm
    rw [hceq] at h3
    exact h3
  · intro p hp ⟨hp0, hp1⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpx' : (p : ℤ) ∣ (x' : ℤ) := by
      rw [hX]; exact dvd_add (dvd_mul_of_dvd_left hp0 _) (dvd_mul_of_dvd_left hp1 _)
    have hpz' : (p : ℤ) ∣ zz' := by
      rw [hZ]; exact dvd_add (dvd_mul_of_dvd_left hp0 _) (dvd_mul_of_dvd_left hp1 _)
    have h := Int.dvd_gcd hpx' hpz'
    rw [hgcd'] at h
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h)
  · rw [← hX]
    exact Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.div_dvd_of_dvd hdc') hc'x')
  · rw [hval, le_div_iff₀ hxr]; linarith
  · rw [hval, div_le_iff₀ hxr]; linarith

theorem L2_inj_core (H α x y c x₁ y₁ c₁ x₂ y₂ c₂ : ℕ) (hH : 1 ≤ H) (hx0 : x ≠ 0)
    (hgcd : Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ)) = 1)
    (hc0 : c ≠ 0) (hcH : Nat.Coprime c H)
    (hfib : (H : ℤ) ∣ (y : ℤ) - (α : ℤ) * (x : ℤ))
    (hfib₁ : (H : ℤ) ∣ (y₁ : ℤ) - (α : ℤ) * (x₁ : ℤ))
    (hfib₂ : (H : ℤ) ∣ (y₂ : ℤ) - (α : ℤ) * (x₂ : ℤ))
    (hddet₁ : ((Nat.gcd c c₁ : ℕ) : ℤ) ∣ (x : ℤ) * (y₁ : ℤ) - (y : ℤ) * (x₁ : ℤ))
    (hddet₂ : ((Nat.gcd c c₂ : ℕ) : ℤ) ∣ (x : ℤ) * (y₂ : ℤ) - (y : ℤ) * (x₂ : ℤ))
    (heq : tupleOf H α ((x, y), c) ((x₁, y₁), c₁) = tupleOf H α ((x, y), c) ((x₂, y₂), c₂)) :
    ((x₁, y₁), c₁) = ((x₂, y₂), c₂) := by
  set zz : ℤ := ((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ) with hzz
  set zz₁ : ℤ := ((y₁ : ℤ) - (α : ℤ) * (x₁ : ℤ)) / (H : ℤ) with hzz₁
  set zz₂ : ℤ := ((y₂ : ℤ) - (α : ℤ) * (x₂ : ℤ)) / (H : ℤ) with hzz₂
  set x0 : ℕ := ((zz : ZMod x)⁻¹).val with hx0def
  set z₀ : ℤ := (zz * (x0 : ℤ) - 1) / (x : ℤ) with hz₀
  set d₁ : ℕ := Nat.gcd c c₁ with hd₁
  set d₂ : ℕ := Nat.gcd c c₂ with hd₂
  set J1₁ : ℤ := zz * (x₁ : ℤ) - (x : ℤ) * zz₁ with hJ1₁
  set J1₂ : ℤ := zz * (x₂ : ℤ) - (x : ℤ) * zz₂ with hJ1₂
  set J0₁ : ℤ := (x0 : ℤ) * zz₁ - z₀ * (x₁ : ℤ) with hJ0₁
  set J0₂ : ℤ := (x0 : ℤ) * zz₂ - z₀ * (x₂ : ℤ) with hJ0₂
  have ht₁ : tupleOf H α ((x, y), c) ((x₁, y₁), c₁) = (c / d₁, c₁ / d₁, J1₁ / (d₁ : ℤ), J0₁) :=
    rfl
  have ht₂ : tupleOf H α ((x, y), c) ((x₂, y₂), c₂) = (c / d₂, c₂ / d₂, J1₂ / (d₂ : ℤ), J0₂) :=
    rfl
  rw [ht₁, ht₂, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq
  obtain ⟨hb, ha, hm, hj0⟩ := heq
  have hd₁c : d₁ ∣ c := Nat.gcd_dvd_left c c₁
  have hd₂c : d₂ ∣ c := Nat.gcd_dvd_left c c₂
  have hd₁c₁ : d₁ ∣ c₁ := Nat.gcd_dvd_right c c₁
  have hd₂c₂ : d₂ ∣ c₂ := Nat.gcd_dvd_right c c₂
  have hdd : d₁ = d₂ := by
    have e₁ := Nat.div_div_self hd₁c hc0
    have e₂ := Nat.div_div_self hd₂c hc0
    rw [hb] at e₁
    exact e₁.symm.trans e₂
  have hc12 : c₁ = c₂ := by
    calc c₁ = d₁ * (c₁ / d₁) := (Nat.mul_div_cancel' hd₁c₁).symm
      _ = d₂ * (c₂ / d₂) := by rw [ha, hdd]
      _ = c₂ := Nat.mul_div_cancel' hd₂c₂
  have hdet₁ : (x : ℤ) * (y₁ : ℤ) - (y : ℤ) * (x₁ : ℤ) = -((H : ℤ) * J1₁) :=
    L2b_det H α x y x₁ y₁ hH hfib hfib₁
  have hdet₂ : (x : ℤ) * (y₂ : ℤ) - (y : ℤ) * (x₂ : ℤ) = -((H : ℤ) * J1₂) :=
    L2b_det H α x y x₂ y₂ hH hfib hfib₂
  have hdJ₁ : (d₁ : ℤ) ∣ J1₁ :=
    L2_dvd_J1 (Nat.Coprime.coprime_dvd_left hd₁c hcH) hdet₁ hddet₁
  have hdJ₂ : (d₂ : ℤ) ∣ J1₂ :=
    L2_dvd_J1 (Nat.Coprime.coprime_dvd_left hd₂c hcH) hdet₂ hddet₂
  have hJ12 : J1₁ = J1₂ := by
    calc J1₁ = (d₁ : ℤ) * (J1₁ / (d₁ : ℤ)) := (Int.mul_ediv_cancel' hdJ₁).symm
      _ = (d₂ : ℤ) * (J1₂ / (d₂ : ℤ)) := by rw [hm, hdd]
      _ = J1₂ := Int.mul_ediv_cancel' hdJ₂
  obtain ⟨-, -, -, -, hid⟩ := L2a_coords x zz (by omega) hgcd
  have hX₁ : (x₁ : ℤ) = J0₁ * (x : ℤ) + J1₁ * (x0 : ℤ) := (hid (x₁ : ℤ) zz₁).1
  have hZ₁ : zz₁ = J0₁ * zz + J1₁ * z₀ := (hid (x₁ : ℤ) zz₁).2
  have hX₂ : (x₂ : ℤ) = J0₂ * (x : ℤ) + J1₂ * (x0 : ℤ) := (hid (x₂ : ℤ) zz₂).1
  have hZ₂ : zz₂ = J0₂ * zz + J1₂ * z₀ := (hid (x₂ : ℤ) zz₂).2
  have e₁ : (H : ℤ) * zz₁ = (y₁ : ℤ) - (α : ℤ) * (x₁ : ℤ) := Int.mul_ediv_cancel' hfib₁
  have e₂ : (H : ℤ) * zz₂ = (y₂ : ℤ) - (α : ℤ) * (x₂ : ℤ) := Int.mul_ediv_cancel' hfib₂
  clear_value J0₁ J0₂ J1₁ J1₂ d₁ d₂ z₀ x0 zz zz₁ zz₂
  have hx12i : (x₁ : ℤ) = (x₂ : ℤ) := by rw [hX₁, hX₂, hj0, hJ12]
  have hz12 : zz₁ = zz₂ := by rw [hZ₁, hZ₂, hj0, hJ12]
  have hx12 : x₁ = x₂ := by exact_mod_cast hx12i
  have hy12i : (y₁ : ℤ) = (y₂ : ℤ) := by
    rw [hz12] at e₁
    rw [hx12i] at e₁
    linarith
  have hy12 : y₁ = y₂ := by exact_mod_cast hy12i
  rw [hx12, hy12, hc12]

open Classical in
theorem L2c_tuple_props {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    ∀ α : ℕ, ∀ u ∈ S_fiber α, ∀ u' ∈ S_fiber α, K_T u u' ≠ 0 →
      let tp := tupleOf H α u u'
      let j₁ : ℤ := ((u.2 / tp.1 : ℕ) : ℤ) * tp.2.2.1
      tp.1 ∈ Bset u.2 ∧ tp.2.1 ∈ A_Y ∧
      tp.2.2.1 ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)) ∧
      tp.2.2.2 ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ) ∧
      Nat.Coprime tp.2.1 u.2 ∧
      (∀ p ∈ tp.2.1.primeFactors, ¬ ((p : ℤ) ∣ tp.2.2.2 ∧ (p : ℤ) ∣ j₁)) ∧
      (tp.2.1 : ℤ) ∣ tp.2.2.2 * (u.1.1 : ℤ) + j₁ * (x0f α u.1 : ℤ) ∧
      (1 : ℝ) / 16 ≤ (tp.2.2.2 : ℝ) + (j₁ : ℝ) * r_fib α u.1 ∧
      (tp.2.2.2 : ℝ) + (j₁ : ℝ) * r_fib α u.1 ≤ 16 := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp α u hu u' hu' hK tp j₁
  have hJc : Jp.card = k := (Finset.mem_powersetCard.mp hJp).2
  obtain ⟨huB, ⟨hfib, hgcd⟩, -, hx0, -, hcP⟩ := L2_memS hu
  obtain ⟨hu'B, ⟨hfib', hgcd'⟩, hc'x', -, -, hc'P⟩ := L2_memS hu'
  obtain ⟨hsq, hcH, -⟩ := prodCard_props (ε := ε) (m := J + 1) (c := u.2) hH hk hJc hcP
  obtain ⟨hsq', -, -⟩ := prodCard_props (ε := ε) (m := J + 1) (c := u'.2) hH hk hJc hc'P
  have hK' := hK
  simp only [K_T] at hK'
  rw [ite_ne_right_iff] at hK'
  obtain ⟨⟨hb, ha, hdD, hd2D, hddet⟩, hK2⟩ := hK'
  have hK3 := right_ne_zero_of_mul hK2
  simp only [H_min] at hK3
  rw [ite_ne_right_iff] at hK3
  obtain ⟨-, hK4⟩ := hK3
  have hK5 := left_ne_zero_of_mul hK4
  rw [Complex.ofReal_ne_zero] at hK5
  have hψ5 : |((((u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)) /
      ((Nat.gcd u.2 u'.2 : ℕ) : ℤ) : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))| < 5 := by
    by_contra hcon
    exact hK5 (hψ0 _ (not_lt.mp hcon))
  obtain ⟨hxI, -⟩ := Finset.mem_product.mp huB
  obtain ⟨hx'I, -⟩ := Finset.mem_product.mp hu'B
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
  obtain ⟨hx'1, hx'2⟩ := Finset.mem_Icc.mp hx'I
  have hc0 : u.2 ≠ 0 := hsq.ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := L2_core H α D Y M u.1.1 u.1.2 u.2 u'.1.1 u'.1.2 u'.2
    (le_trans (by norm_num) hH) hY1 hx1 hx2 hx'1 hx'2 hx0 hfib hgcd hfib' hgcd' hc0 hcH hc'x'
    hsq' hd2D hddet hψ5
  refine ⟨?_, ha, h1, h2, h3, h4, h5, h6, h7⟩
  have hdc : Nat.gcd u.2 u'.2 ∣ u.2 := Nat.gcd_dvd_left _ _
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdc, hc0⟩, hb, ?_, ?_⟩
  · show D ≤ u.2 / (u.2 / Nat.gcd u.2 u'.2)
    rw [Nat.div_div_self hdc hc0]
    exact hdD
  · show u.2 / (u.2 / Nat.gcd u.2 u'.2) < 2 * D
    rw [Nat.div_div_self hdc hc0]
    exact hd2D

open Classical in
theorem L2d_tuple_inj {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    ∀ α : ℕ, ∀ u ∈ S_fiber α, ∀ u₁ ∈ S_fiber α, ∀ u₂ ∈ S_fiber α,
      K_T u u₁ ≠ 0 → K_T u u₂ ≠ 0 → tupleOf H α u u₁ = tupleOf H α u u₂ → u₁ = u₂ := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp α u hu u₁ hu₁ u₂ hu₂ hK₁ hK₂ heq
  have hJc : Jp.card = k := (Finset.mem_powersetCard.mp hJp).2
  obtain ⟨-, ⟨hfib, hgcd⟩, -, hx0, -, hcP⟩ := L2_memS hu
  obtain ⟨-, ⟨hfib₁, -⟩, -, -, -, -⟩ := L2_memS hu₁
  obtain ⟨-, ⟨hfib₂, -⟩, -, -, -, -⟩ := L2_memS hu₂
  obtain ⟨hsq, hcH, -⟩ := prodCard_props (ε := ε) (m := J + 1) (c := u.2) hH hk hJc hcP
  have hK₁' := hK₁
  simp only [K_T] at hK₁'
  rw [ite_ne_right_iff] at hK₁'
  obtain ⟨⟨-, -, -, -, hddet₁⟩, -⟩ := hK₁'
  have hK₂' := hK₂
  simp only [K_T] at hK₂'
  rw [ite_ne_right_iff] at hK₂'
  obtain ⟨⟨-, -, -, -, hddet₂⟩, -⟩ := hK₂'
  exact L2_inj_core H α u.1.1 u.1.2 u.2 u₁.1.1 u₁.1.2 u₁.2 u₂.1.1 u₂.1.2 u₂.2
    (le_trans (by norm_num) hH) hx0 hgcd hsq.ne_zero hcH hfib hfib₁ hfib₂ hddet₁ hddet₂ heq

/-! ### Region L3 -/

-- L3 helpers: exact split of the minor-arc integral and a uniform bound.
theorem L3_split_bound {M : Set ℝ} (hMmeas : MeasurableSet M) (hMsub : M ⊆ Set.Icc (0 : ℝ) 1)
    {V : ℝ} (hV : 0 ≤ V) (hMvol : MeasureTheory.volume M ≤ ENNReal.ofReal V)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℤ) :
    ‖((c : ℝ) : ℂ) *
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1 \ M))
          (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ)))‖ ≤
      (if n = 0 then (1 : ℝ) else 0) + V := by
  set f : ℝ → ℂ := fun θ : ℝ =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ)) with hf
  have hdisj : Disjoint M (Set.Icc (0 : ℝ) 1 \ M) := disjoint_sdiff_self_right
  have hunion : M ∪ (Set.Icc (0 : ℝ) 1 \ M) = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hMsub
  have hm_meas : MeasurableSet (Set.Icc (0 : ℝ) 1 \ M) := measurableSet_Icc.diff hMmeas
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hint_Icc : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hcont.continuousOn.integrableOn_Icc
  have hsum : MeasureTheory.integral (MeasureTheory.volume.restrict M) f +
      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1 \ M)) f =
      if n = 0 then 1 else 0 := by
    rw [← MeasureTheory.setIntegral_union hdisj hm_meas (hint_Icc.mono_set hMsub)
        (hint_Icc.mono_set Set.sdiff_subset), hunion]
    exact fourier_orthogonality_Icc n
  have hbd : ∀ θ : ℝ, ‖f θ‖ ≤ 1 := by
    intro θ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ) =
        ((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hf]
    dsimp only
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict M) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hMvol ENNReal.ofReal_lt_top
  have hIM : ‖MeasureTheory.integral (MeasureTheory.volume.restrict M) f‖ ≤ V := by
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict M) (C := (1 : ℝ)) (MeasureTheory.ae_of_all _ hbd)
    rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
    have h2 : (MeasureTheory.volume M).toReal ≤ V := by
      calc (MeasureTheory.volume M).toReal
          ≤ (ENNReal.ofReal V).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMvol
        _ = V := ENNReal.toReal_ofReal hV
    exact h1.trans h2
  have hIm : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1 \ M)) f =
      (if n = 0 then (1 : ℂ) else 0) -
        MeasureTheory.integral (MeasureTheory.volume.restrict M) f := by
    rw [← hsum]; ring
  have hite : ‖(if n = 0 then (1 : ℂ) else 0)‖ = if n = 0 then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, hIm]
  calc c * ‖(if n = 0 then (1 : ℂ) else 0) -
          MeasureTheory.integral (MeasureTheory.volume.restrict M) f‖
      ≤ 1 * ‖(if n = 0 then (1 : ℂ) else 0) -
          MeasureTheory.integral (MeasureTheory.volume.restrict M) f‖ :=
        mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    _ ≤ ‖(if n = 0 then (1 : ℂ) else 0)‖ +
          ‖MeasureTheory.integral (MeasureTheory.volume.restrict M) f‖ := by
        rw [one_mul]; exact norm_sub_le _ _
    _ ≤ (if n = 0 then (1 : ℝ) else 0) + V := by rw [hite]; linarith [hIM]

theorem L3_ite_le (p q : Prop) [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ (if q then (1 : ℝ) else 0) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h hp)]
  · rw [ite_eq_right hp]; split_ifs <;> norm_num

-- The minor-arc kernel at a general t, bounded by the diagonal indicator plus the
-- major-arc volume 16 L^(3 A0) / Y.
theorem L3_core {H Y : ℕ} {L A₀ : ℝ} {ψ : ℝ → ℝ} (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hL : 1 ≤ L) (hA₀ : 0 < A₀) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (t : ℤ) (a b : ℕ) :
    ‖(if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict
            (Set.Icc (0 : ℝ) 1 \ {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0)‖ ≤
      (if t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
        16 * L ^ (3 * A₀) / (Y : ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hP1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  obtain ⟨hMmeas, hMsub, hMvol⟩ :=
    major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ
  have hQ0 : (0 : ℝ) ≤ (⌊L ^ A₀⌋₊ : ℝ) := Nat.cast_nonneg _
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by linarith)
  have hV0 : 0 ≤ (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) := by
    positivity
  have hR0 : 0 ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) := by positivity
  have hVle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) ≤
      16 * L ^ (3 * A₀) / (Y : ℝ) := by
    have h3 : L ^ (3 * A₀) = (L ^ A₀) ^ 3 := by
      rw [show (3 : ℝ) * A₀ = A₀ * ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hL0,
        Real.rpow_natCast]
    rw [h3]
    have e1 : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) =
        ((⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (4 * L ^ A₀)) / (Y : ℝ) := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hYpos.le
    have hA : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
      mul_le_mul hQ (by linarith) (by positivity) (by linarith)
    have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ 4 * L ^ A₀ by linarith)
    nlinarith [hB]
  by_cases hHt : (H : ℤ) ∣ t
  swap
  · rw [ite_eq_right hHt, norm_zero]
    exact add_nonneg (by split_ifs <;> norm_num) hR0
  rw [ite_eq_left hHt]
  obtain ⟨w, rfl⟩ := hHt
  have hH0 : (H : ℤ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  rw [Int.mul_ediv_cancel_left _ hH0]
  refine le_trans (L3_split_bound hMmeas hMsub hV0 hMvol _ (hψ01 _).1 (hψ01 _).2
    (w - (b : ℤ) + (a : ℤ))) ?_
  apply add_le_add _ hVle
  apply L3_ite_le
  intro h1
  rw [show w = (b : ℤ) - (a : ℤ) by linarith]

-- Kernel coefficient times the minor-arc kernel at t = detv / d, bounded by kb.
theorem L3_kernel_aux {H Y J k D d a b : ℕ} {L A₀ V : ℝ} {η ψ : ℝ → ℝ} (hH : 1 ≤ H)
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) (hV : 0 < V) (hD : D ≤ d) (hd1 : 1 ≤ d)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (detv j₁ : ℤ) (hdet : detv = -((H : ℤ) * j₁)) (hdvd : (d : ℤ) ∣ detv) :
    ‖(((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
        (if (H : ℤ) ∣ detv / (d : ℤ) then
          ((ψ (((detv / (d : ℤ) : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
            MeasureTheory.integral (MeasureTheory.volume.restrict
              (Set.Icc (0 : ℝ) 1 \ {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
                ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                  Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}))
              (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                (((detv / (d : ℤ) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
        else 0)‖ ≤
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if j₁ / (d : ℤ) = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) +
          16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hJV : 0 < ((J + 1 : ℝ) ^ k) * V := by positivity
  have hc0 : 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hDd : (D : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hdpos]; exact_mod_cast hD
  have hDd0 : 0 ≤ (D : ℝ) / (d : ℝ) := by positivity
  have hcoef0 : 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc0 hDd0) (hη01 _).1) (hη01 _).1
  have hcoef1 : (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) := by
    have a1 := mul_le_mul_of_nonneg_left hDd hc0
    have a2 := mul_le_mul a1 (hη01 ((a : ℝ) / (Y : ℝ))).2 (hη01 _).1
      (by rw [mul_one]; exact hc0)
    have a3 := mul_le_mul a2 (hη01 ((b : ℝ) / (Y : ℝ))).2 (hη01 _).1
      (by rw [mul_one, mul_one]; exact hc0)
    simpa only [mul_one] using a3
  have hHm := L3_core (ψ := ψ) hH hY hL hA₀ hψ01 (detv / (d : ℤ)) a b
  have hR : (if detv / (d : ℤ) = (H : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) ≤
      (if j₁ / (d : ℤ) = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by
    apply L3_ite_le
    intro ht
    have hH0 : (H : ℤ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hdd : (d : ℤ) * (detv / (d : ℤ)) = detv := Int.mul_ediv_cancel' hdvd
    rw [ht, hdet] at hdd
    have hj : j₁ = (d : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      have h0 : (H : ℤ) * (j₁ - (d : ℤ) * ((a : ℤ) - (b : ℤ))) = 0 := by
        linear_combination hdd
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hH0
      · linarith
    rw [hj, Int.mul_ediv_cancel_left _ hd0]
  have hcast : (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) =
      Complex.ofReal ((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef0]
  calc _ ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if detv / (d : ℤ) = (H : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
          16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        mul_le_mul hcoef1 hHm (norm_nonneg _) hc0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hR]) hc0

-- Summing the kernel bound over the window |m| ≤ 5Y, using (10 Y + 1) / Y ≤ 11.
theorem L3_sum_aux {Y J k : ℕ} {L A₀ V : ℝ} (hY : 1 ≤ Y) (hL : 0 ≤ L) (hV : 0 < V)
    (b a : ℕ) :
    ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ)) ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) := by
  have hJV : 0 < ((J + 1 : ℝ) ^ k) * V := by positivity
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hY1' : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hLp : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL _
  have hcard : ((Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ))).card : ℝ) = 10 * (Y : ℝ) + 1 := by
    rw [Int.card_Icc]
    have h : (5 * (Y : ℤ) + 1 - -(5 * (Y : ℤ))).toNat = 10 * Y + 1 := by omega
    rw [h]; norm_num
  have hind : (∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0)) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hg : (10 * (Y : ℝ) + 1) * (16 * L ^ (3 * A₀) / (Y : ℝ)) ≤ 176 * L ^ (3 * A₀) := by
    rw [mul_div_assoc', div_le_iff₀ hYpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hY1') hLp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    div_eq_mul_one_div (1 + 176 * L ^ (3 * A₀)), mul_comm (1 + 176 * L ^ (3 * A₀))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

-- Minor-arc kernel at t = -H*m: exact arc split plus the major-arc volume bound,
-- and vanishing outside the psi-support.
theorem L3a_Hmin_bound {H Y : ℕ} {L A₀ : ℝ} {ψ : ℝ → ℝ} (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hL : 1 ≤ L) (hA₀ : 0 < A₀)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (m : ℤ) (a b : ℕ) :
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
    ‖H_min (-((H : ℤ) * m)) a b‖ ≤
        (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ) ∧
      (5 * (Y : ℤ) ≤ |m| → H_min (-((H : ℤ) * m)) a b = 0) := by
  intro M_arc m_arc H_min
  have hH0 : (H : ℤ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hdvd : (H : ℤ) ∣ -((H : ℤ) * m) := ⟨-m, by ring⟩
  refine ⟨?_, ?_⟩
  · refine le_trans (L3_core (ψ := ψ) hH hY hL hA₀ hψ01 (-((H : ℤ) * m)) a b)
      (add_le_add (L3_ite_le _ _ ?_) le_rfl)
    intro h1
    have h3 : (H : ℤ) * (-m) = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by rw [← h1]; ring
    have h4 := mul_left_cancel₀ hH0 h3
    linarith
  · intro h5
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have harg : (((-((H : ℤ) * m)) : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ)) = -((m : ℝ) / (Y : ℝ)) := by
      push_cast
      field_simp
    have hψz : ψ ((((-((H : ℤ) * m)) : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) = 0 := by
      apply hψ0
      rw [harg, abs_neg, abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
      have h6 : ((5 * (Y : ℤ) : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    show (if (H : ℤ) ∣ -((H : ℤ) * m) then _ else _) = 0
    rw [ite_eq_left hdvd, hψz]
    simp


open Classical in
theorem L3b_KT_le_kb {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hA₀ : 0 < A₀) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k → 0 < V →
    ∀ α : ℕ, ∀ u ∈ S_fiber α, ∀ u' ∈ S_fiber α,
      ‖K_T u u'‖ ≤ kb (tupleOf H α u u').1 (tupleOf H α u u').2.1 (tupleOf H α u u').2.2.1 := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hV α u hu u' hu'
  have hL1 : (1 : ℝ) ≤ L := (one_lt_log_of_four_le hH).le
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hfib : ∀ w ∈ S_fiber α, (H : ℤ) ∣ (w.1.2 : ℤ) - (α : ℤ) * (w.1.1 : ℤ) := by
    intro w hw
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hw
    obtain ⟨v, ⟨_, hv1, _⟩, c, _, rfl⟩ := hw
    exact hv1
  have e1 : (H : ℤ) * (((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) / (H : ℤ)) =
      (u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ) := Int.mul_ediv_cancel' (hfib u hu)
  have e2 : (H : ℤ) * (((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) / (H : ℤ)) =
      (u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ) := Int.mul_ediv_cancel' (hfib u' hu')
  have hdet : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
      -((H : ℤ) * ((((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) / (H : ℤ)) * (u'.1.1 : ℤ) -
        (u.1.1 : ℤ) * (((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) / (H : ℤ)))) := by
    linear_combination (u'.1.1 : ℤ) * e1 - (u.1.1 : ℤ) * e2
  show ‖K_T u u'‖ ≤ kb (u.2 / Nat.gcd u.2 u'.2) (u'.2 / Nat.gcd u.2 u'.2)
    (((((u.1.2 : ℤ) - (α : ℤ) * (u.1.1 : ℤ)) / (H : ℤ)) * (u'.1.1 : ℤ) -
        (u.1.1 : ℤ) * (((u'.1.2 : ℤ) - (α : ℤ) * (u'.1.1 : ℤ)) / (H : ℤ))) /
      ((Nat.gcd u.2 u'.2 : ℕ) : ℤ))
  simp only [K_T]
  split_ifs with hc
  · obtain ⟨_, _, hDd, _, hddvd⟩ := hc
    exact L3_kernel_aux (by omega) hY1 hL1 hA₀ hV hDd (le_trans hD1 hDd) hη01 hψ01 _ _
      hdet hddvd
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> norm_num)
      (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL0 _)) hYpos.le))

open Classical in
theorem L3c_sum_kb {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hA₀ : 0 < A₀) (hH : 4 ≤ H) (hY1 : 1 ≤ Y) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    0 < V → ∀ b a : ℕ,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m ≤
        (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hV b a
  have hL0 : (0 : ℝ) ≤ L := (one_lt_log_of_four_le hH).le.trans' zero_le_one
  exact L3_sum_aux hY1 hL0 hV b a

/-! ### Region L4 -/

-- Abstract form of the reindexing: per base point, bound the row by the injective image of
-- the tuple map, then swap the base-point sums inside the tuple sums.
open Classical in
theorem L4_abstract {H : ℕ}
    (S : ℕ → Finset ((ℕ × ℕ) × ℕ)) (BD : Finset (ℕ × ℕ)) (Cs : Finset ℕ)
    (Bs : ℕ → Finset ℕ) (AY : Finset ℕ) (Im Ij : Finset ℤ)
    (kb : ℕ → ℕ → ℤ → ℝ) (P : ℕ → ℕ → ℤ → ℤ → ℕ × (ℕ × ℕ) → Prop)
    (Nc : ℕ → ℕ → ℤ → ℤ → ℕ)
    (K : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ → ℂ)
    (tup : ℕ → (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ → ℕ × ℕ × ℤ × ℤ)
    (w : ℕ → (ℕ × ℕ) × ℕ → ℝ)
    (hS : ∀ α ∈ Finset.range H, ∀ u ∈ S α, u.1 ∈ BD ∧ u.2 ∈ Cs)
    (hw1 : ∀ α u, w α u ≤ 1)
    (hkb : ∀ b a m, 0 ≤ kb b a m)
    (hK : ∀ α ∈ Finset.range H, ∀ u ∈ S α, ∀ u' ∈ S α,
      ‖K u u'‖ ≤ kb (tup α u u').1 (tup α u u').2.1 (tup α u u').2.2.1)
    (hinj : ∀ α ∈ Finset.range H, ∀ u ∈ S α, ∀ u₁ ∈ S α, ∀ u₂ ∈ S α,
      K u u₁ ≠ 0 → K u u₂ ≠ 0 → tup α u u₁ = tup α u u₂ → u₁ = u₂)
    (hprops : ∀ α ∈ Finset.range H, ∀ u ∈ S α, w α u ≠ 0 → ∀ u' ∈ S α, K u u' ≠ 0 →
      (tup α u u').1 ∈ Bs u.2 ∧ (tup α u u').2.1 ∈ AY ∧ (tup α u u').2.2.1 ∈ Im ∧
      (tup α u u').2.2.2 ∈ Ij ∧
      P u.2 (tup α u u').2.1 (((u.2 / (tup α u u').1 : ℕ) : ℤ) * (tup α u u').2.2.1)
        (tup α u u').2.2.2 (α, u.1))
    (hNc : ∀ c a j₁ j₀, ∀ T : Finset (ℕ × (ℕ × ℕ)), T ⊆ Finset.range H ×ˢ BD →
      (∀ t ∈ T, P c a j₁ j₀ t) → T.card ≤ Nc c a j₁ j₀) :
    ∑ α ∈ Finset.range H, ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖ ≤
      ∑ c ∈ Cs, ∑ b ∈ Bs c, ∑ a ∈ AY, ∑ m ∈ Im, ∑ j₀ ∈ Ij,
        kb b a m * (Nc c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (ℕ × ℕ) × ℕ → ℝ, F = fun α u =>
      ∑ b ∈ Bs u.2, ∑ a ∈ AY, ∑ m ∈ Im, ∑ j₀ ∈ Ij,
        kb b a m * (if P u.2 a (((u.2 / b : ℕ) : ℤ) * m) j₀ (α, u.1) then (1 : ℝ) else 0) :=
    ⟨_, rfl⟩
  have hF0 : ∀ α u, 0 ≤ F α u := by
    intro α u
    rw [hF]
    apply Finset.sum_nonneg; intro b _
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro m _
    apply Finset.sum_nonneg; intro j₀ _
    apply mul_nonneg (hkb b a m)
    split_ifs <;> norm_num
  -- one base point
  have hA : ∀ α ∈ Finset.range H, ∀ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖ ≤ F α u := by
    intro α hα u hu
    by_cases hw : w α u = 0
    · rw [hw, zero_mul]; exact hF0 α u
    have hsum0 : 0 ≤ ∑ u' ∈ S α, ‖K u u'‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc w α u * ∑ u' ∈ S α, ‖K u u'‖ ≤ ∑ u' ∈ S α, ‖K u u'‖ :=
          mul_le_of_le_one_left hsum0 (hw1 α u)
      _ = ∑ u' ∈ (S α).filter (fun u' => K u u' ≠ 0), ‖K u u'‖ := by
          refine (Finset.sum_filter_of_ne ?_).symm
          intro u' _ h h'
          exact h (by rw [h', norm_zero])
      _ ≤ ∑ u' ∈ (S α).filter (fun u' => K u u' ≠ 0),
            kb (tup α u u').1 (tup α u u').2.1 (tup α u u').2.2.1 := by
          apply Finset.sum_le_sum
          intro u' hu'
          exact hK α hα u hu u' (Finset.mem_filter.mp hu').1
      _ = ∑ t ∈ ((S α).filter (fun u' => K u u' ≠ 0)).image (tup α u),
            kb t.1 t.2.1 t.2.2.1 := by
          rw [Finset.sum_image]
          intro u₁ hu₁ u₂ hu₂ h
          rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
          exact hinj α hα u hu u₁ hu₁.1 u₂ hu₂.1 hu₁.2 hu₂.2 h
      _ = ∑ t ∈ ((S α).filter (fun u' => K u u' ≠ 0)).image (tup α u),
            kb t.1 t.2.1 t.2.2.1 *
              (if P u.2 t.2.1 (((u.2 / t.1 : ℕ) : ℤ) * t.2.2.1) t.2.2.2 (α, u.1)
                then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_filter] at hu'
          have hP := (hprops α hα u hu hw u' hu'.1 hu'.2).2.2.2.2
          simp only [hP, ↓reduceIte, mul_one]
      _ ≤ ∑ t ∈ Bs u.2 ×ˢ (AY ×ˢ (Im ×ˢ Ij)),
            kb t.1 t.2.1 t.2.2.1 *
              (if P u.2 t.2.1 (((u.2 / t.1 : ℕ) : ℤ) * t.2.2.1) t.2.2.2 (α, u.1)
                then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp ht
            rw [Finset.mem_filter] at hu'
            obtain ⟨h1, h2, h3, h4, -⟩ := hprops α hα u hu hw u' hu'.1 hu'.2
            simp only [Finset.mem_product]
            exact ⟨h1, h2, h3, h4⟩
          · intro t _ _
            apply mul_nonneg (hkb _ _ _)
            split_ifs <;> norm_num
      _ = F α u := by
          rw [hF]
          simp only [Finset.sum_product]
  -- all base points
  calc ∑ α ∈ Finset.range H, ∑ u ∈ S α, w α u * ∑ u' ∈ S α, ‖K u u'‖
      ≤ ∑ α ∈ Finset.range H, ∑ u ∈ S α, F α u := by
        apply Finset.sum_le_sum; intro α hα
        apply Finset.sum_le_sum; intro u hu
        exact hA α hα u hu
    _ ≤ ∑ α ∈ Finset.range H, ∑ u ∈ BD ×ˢ Cs, F α u := by
        apply Finset.sum_le_sum; intro α hα
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          obtain ⟨h1, h2⟩ := hS α hα u hu
          exact Finset.mem_product.mpr ⟨h1, h2⟩
        · intro u _ _; exact hF0 α u
    _ = ∑ t ∈ Finset.range H ×ˢ BD, ∑ c ∈ Cs, F t.1 (t.2, c) := by
        simp only [Finset.sum_product]
    _ = ∑ c ∈ Cs, ∑ b ∈ Bs c, ∑ a ∈ AY, ∑ m ∈ Im, ∑ j₀ ∈ Ij,
          kb b a m * ∑ t ∈ Finset.range H ×ˢ BD,
            (if P c a (((c / b : ℕ) : ℤ) * m) j₀ t then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        simp only [hF, Prod.mk.eta]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₀ _
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro c _
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro m _
        apply Finset.sum_le_sum; intro j₀ _
        apply mul_le_mul_of_nonneg_left _ (hkb b a m)
        rw [Finset.sum_boole]
        exact_mod_cast hNc c a _ j₀ _ (Finset.filter_subset _ _)
          (fun t ht => (Finset.mem_filter.mp ht).2)

-- Reindex the bad-row mass by (c, b, a, m, j0) and count base points (alpha, x, y).

open Classical in
theorem L4_reindex {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hA₀ : 0 < A₀) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k → 0 < V →
    ∀ w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ, (∀ α u, 0 ≤ w α u) → (∀ α u, w α u ≤ 1) →
      (∀ α u, w α u ≠ 0 →
        (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1)) →
      κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤ RS := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS _NBc
    hJp hV w _hw0 hw1 hwp
  have h2c := L2c_tuple_props (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hk hY1 hD1 hM1 hψ0 hJp
  have h2d := L2d_tuple_inj (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hk hY1 hD1 hM1 hJp
  have h3b := L3b_KT_le_kb (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hk hA₀ hY1 hD1 hM1
    hη01 hψ0 hψ01 hJp hV
  have hmem : ∀ α : ℕ, ∀ u ∈ S_fiber α,
      u.1 ∈ B_D ∧ inFiber α u.1 ∧ u.2 ∣ u.1.1 ∧ u.2 ∈ C_set := by
    intro α u hu
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Nat.mem_divisors] at hu
    obtain ⟨v, ⟨hvB, hvF⟩, c, ⟨⟨hcv, hv0⟩, hc8, hcP⟩, rfl⟩ := hu
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hcv)) hv0
      · exact h
    refine ⟨hvB, hvF, hcv, ?_⟩
    simp only [C_set, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hc1, hc8⟩, hcP⟩
  have hκ : 0 ≤ κ_J := by
    simp only [κ_J]
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hV.le _)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  show κ_J * _ ≤ κ_J * _
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine L4_abstract S_fiber B_D C_set Bset A_Y (Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)))
    (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) kb
    (fun c a j₁ j₀ t => inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)
    Ncount K_T (tupleOf H) w ?_ hw1 ?_ ?_ ?_ ?_ ?_
  · intro α _ u hu
    exact ⟨(hmem α u hu).1, (hmem α u hu).2.2.2⟩
  · intro b a m
    simp only [kb]
    apply mul_nonneg
    · apply div_nonneg zero_le_one
      exact mul_nonneg (pow_nonneg (by positivity) _) hV.le
    · apply add_nonneg
      · split_ifs <;> norm_num
      · exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)) (Nat.cast_nonneg _)
  · intro α _ u hu u' hu'
    exact h3b α u hu u' hu'
  · intro α _ u hu u₁ hu₁ u₂ hu₂ h1 h2 he
    exact h2d α u hu u₁ hu₁ u₂ hu₂ h1 h2 he
  · intro α _ u hu hw u' hu' hK
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h2c α u hu u' hu' hK
    obtain ⟨_, hF, hdvd, _⟩ := hmem α u hu
    exact ⟨h1, h2, h3, h4, hF, hdvd, (hwp α u hw).2.2, h5, h6, h7, h8, h9⟩
  · intro c a j₁ j₀ T hT hP
    exact Finset.card_le_card (fun t ht => Finset.mem_filter.mpr ⟨hT ht, hP t ht⟩)


/-! ### Region L5 -/

-- Naturals in an open real interval (a, b): at most b - a + 1 of them.
open Classical in
theorem L5h_card_Ioo (s : Finset ℕ) (a b : ℝ) (hab : a ≤ b) :
    ((s.filter (fun i : ℕ => a < (i : ℝ) ∧ (i : ℝ) < b)).card : ℝ) ≤ b - a + 1 := by
  set t := s.filter (fun i : ℕ => a < (i : ℝ) ∧ (i : ℝ) < b) with ht
  have hsub : t.image (fun i : ℕ => (i : ℤ)) ⊆ Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    rw [ht, Finset.mem_filter] at hi
    obtain ⟨_, h1, h2⟩ := hi
    have k1 : ⌊a⌋ < (i : ℤ) := Int.floor_lt.2 (by exact_mod_cast h1)
    have k2 : (i : ℤ) < ⌈b⌉ := Int.lt_ceil.2 (by exact_mod_cast h2)
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hcard : t.card ≤ (⌈b⌉ - 1 - ⌊a⌋).toNat := by
    have h1 : t.card = (t.image (fun i : ℕ => (i : ℤ))).card :=
      (Finset.card_image_of_injective _ Nat.cast_injective).symm
    have h2 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h2
    have h3 : ⌈b⌉ - 1 + 1 - (⌊a⌋ + 1) = ⌈b⌉ - 1 - ⌊a⌋ := by ring
    rw [h3] at h2
    omega
  have hc1 := Int.ceil_lt_add_one b
  have hc2 := Int.sub_one_lt_floor a
  rcases le_or_gt 0 (⌈b⌉ - 1 - ⌊a⌋) with hm | hm
  · have e : (((⌈b⌉ - 1 - ⌊a⌋).toNat : ℕ) : ℝ) = ((⌈b⌉ - 1 - ⌊a⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
    calc (t.card : ℝ) ≤ (((⌈b⌉ - 1 - ⌊a⌋).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ((⌈b⌉ - 1 - ⌊a⌋ : ℤ) : ℝ) := e
      _ ≤ b - a + 1 := by push_cast; linarith
  · have e : (⌈b⌉ - 1 - ⌊a⌋).toNat = 0 := Int.toNat_eq_zero.2 hm.le
    rw [e] at hcard
    have e2 : t.card = 0 := Nat.le_zero.mp hcard
    rw [e2]
    push_cast
    linarith

-- An open interval (c - w, c + w) meets at most 2 G w + 2 of the closed cells [i/G, (i+1)/G].
open Classical in
theorem L5h_cells_interval (G : ℕ) (hG : 1 ≤ G) (c w : ℝ) (hw : 0 ≤ w) :
    (((Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        c - w < r ∧ r < c + w)).card : ℝ) ≤ 2 * G * w + 2 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hsub : (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧
        r ≤ ((i : ℝ) + 1) / G ∧ c - w < r ∧ r < c + w) ⊆
      (Finset.range G).filter (fun i : ℕ => (G : ℝ) * (c - w) - 1 < (i : ℝ) ∧
        (i : ℝ) < (G : ℝ) * (c + w)) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hiG, r, hr1, hr2, hr3, hr4⟩ := hi
    refine ⟨hiG, ?_, ?_⟩
    · have e1 : r * G ≤ (i : ℝ) + 1 := (le_div_iff₀ hGpos).1 hr2
      have e2 : (G : ℝ) * (c - w) < G * r := mul_lt_mul_of_pos_left hr3 hGpos
      linarith
    · have e1 : (i : ℝ) ≤ r * G := (div_le_iff₀ hGpos).1 hr1
      have e2 : (G : ℝ) * r < G * (c + w) := mul_lt_mul_of_pos_left hr4 hGpos
      linarith
  have hGw : 0 ≤ (G : ℝ) * w := mul_nonneg hGpos.le hw
  have h1 := L5h_card_Ioo (Finset.range G) ((G : ℝ) * (c - w) - 1) ((G : ℝ) * (c + w))
    (by nlinarith)
  calc _ ≤ (((Finset.range G).filter (fun i : ℕ => (G : ℝ) * (c - w) - 1 < (i : ℝ) ∧
        (i : ℝ) < (G : ℝ) * (c + w))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := h1
    _ = 2 * G * w + 2 := by ring

-- Core cell count: at most 6 G δ + 4 |N| + 2 cells contain r with dist(N r, Z) < δ.
open Classical in
theorem L5h_cell_core (N : ℤ) (hN : N ≠ 0) (δ : ℝ) (hδ : 0 < δ) (G : ℕ) (hG : 1 ≤ G) :
    (((Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < δ)).card : ℝ) ≤
      6 * G * δ + 4 * |(N : ℝ)| + 2 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hn1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h2
  have hnpos : (0 : ℝ) < |(N : ℝ)| := by linarith
  set n : ℝ := |(N : ℝ)| with hn
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · calc _ ≤ ((Finset.range G).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = G := by simp
      _ ≤ 6 * G * δ + 4 * n + 2 := by nlinarith
  set w : ℝ := δ / n with hwdef
  have hw : 0 ≤ w := div_nonneg hδ.le hnpos.le
  set A : ℤ → Finset ℕ := fun k => (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ,
      (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
      (k : ℝ) / N - w < r ∧ r < (k : ℝ) / N + w) with hA
  have hsub : (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧
      r ≤ ((i : ℝ) + 1) / G ∧ |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < δ) ⊆
      (Finset.Icc (-|N|) |N|).biUnion A := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiG, r, hr1, hr2, hd⟩ := hi
    have hiG' : i < G := Finset.mem_range.1 hiG
    have hr0 : 0 ≤ r := le_trans (div_nonneg (Nat.cast_nonneg _) hGpos.le) hr1
    have hr1' : r ≤ 1 := by
      refine le_trans hr2 ?_
      rw [div_le_one hGpos]
      have : i + 1 ≤ G := hiG'
      exact_mod_cast this
    set k : ℤ := round ((N : ℝ) * r) with hk
    have hd' : |(N : ℝ) * r - k| < δ := hd
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_Icc, ← abs_le]
      have e1 : |(N : ℝ) * r| ≤ n := by
        rw [abs_mul, abs_of_nonneg hr0]
        nlinarith
      have e2 : |(k : ℝ)| ≤ |(N : ℝ) * r| + |(N : ℝ) * r - k| := by
        have := abs_sub_abs_le_abs_sub ((k : ℝ)) ((N : ℝ) * r)
        rw [abs_sub_comm ((k : ℝ)) ((N : ℝ) * r)] at this
        linarith
      have e3 : ((|k| : ℤ) : ℝ) < ((|N| + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have e4 : |k| < |N| + 1 := by exact_mod_cast e3
      omega
    · rw [hA, Finset.mem_filter]
      refine ⟨hiG, r, hr1, hr2, ?_⟩
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      have e1 : (N : ℝ) * r - k = (N : ℝ) * (r - (k : ℝ) / N) := by
        field_simp
      have e2 : |r - (k : ℝ) / N| < w := by
        rw [e1, abs_mul] at hd'
        rw [hwdef, lt_div_iff₀ hnpos]
        linarith
      rw [abs_lt] at e2
      constructor <;> linarith
  have hAk : ∀ k ∈ Finset.Icc (-|N|) |N|, ((A k).card : ℝ) ≤ 2 * G * w + 2 := by
    intro k _
    exact L5h_cells_interval G hG _ w hw
  have hcI : ((Finset.Icc (-|N|) |N|).card : ℝ) = 2 * n + 1 := by
    rw [Int.card_Icc]
    have e : |N| + 1 - -|N| = 2 * |N| + 1 := by ring
    rw [e]
    have hnn : (0 : ℤ) ≤ 2 * |N| + 1 := by positivity
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    push_cast
    ring
  have hq : (G : ℝ) * w ≤ G * δ := by
    apply mul_le_mul_of_nonneg_left _ hGpos.le
    exact div_le_self hδ.le hn1
  have hnq : n * ((G : ℝ) * w) = G * δ := by
    rw [hwdef]
    field_simp
  calc _ ≤ (((Finset.Icc (-|N|) |N|).biUnion A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Icc (-|N|) |N|, ((A k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (-|N|) |N|, (2 * G * w + 2) := Finset.sum_le_sum hAk
    _ = (2 * n + 1) * (2 * G * w + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcI]
    _ = 4 * (n * ((G : ℝ) * w)) + 2 * ((G : ℝ) * w) + 4 * n + 2 := by ring
    _ ≤ 6 * G * δ + 4 * n + 2 := by rw [hnq]; linarith

-- Cells of width 1/G meeting the set of r in [0,1) with distance(N r, Z) at most δ.
open Classical in
theorem L5a_cells_near_int (N : ℤ) (hN : N ≠ 0) (δ : ℝ) (hδ : 0 ≤ δ) (G : ℕ) (hG : 1 ≤ G) :
    (((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ)).card : ℝ) ≤
      10 * (G : ℝ) * δ + 6 * (|N| : ℝ) + 9 := by
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hεpos : (0 : ℝ) < 1 / (6 * (G : ℝ)) := by positivity
  have hδ'pos : (0 : ℝ) < 3 * δ / 2 + 1 / (6 * (G : ℝ)) := by linarith
  have hsub : (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ) ⊆
      (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < 3 * δ / 2 + 1 / (6 * (G : ℝ))) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hi, r, h1, h2, -, -, h5⟩ := hi
    refine ⟨hi, r, h1, h2, ?_⟩
    linarith
  have hcore := L5h_cell_core N hN (3 * δ / 2 + 1 / (6 * (G : ℝ))) hδ'pos G hG
  have hcard : (((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ)).card : ℝ) ≤
      (((Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < 3 * δ / 2 + 1 / (6 * (G : ℝ)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul : 6 * (G : ℝ) * (3 * δ / 2 + 1 / (6 * (G : ℝ))) = 9 * (G : ℝ) * δ + 1 := by
    field_simp
    ring
  have hGδ : 0 ≤ (G : ℝ) * δ := mul_nonneg hGpos.le hδ
  have habs : |(N : ℝ)| = (|N| : ℝ) := rfl
  have habs0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  rw [← habs]
  linarith

-- Three-spaced sets: 7 times the sum of 2^j is at most 2^m when all elements are at most m - 3.
theorem L5h_spaced_sum (S : Finset ℕ) :
    ∀ m : ℕ, (∀ a ∈ S, ∀ b ∈ S, a < b → a + 3 ≤ b) → (∀ a ∈ S, a + 3 ≤ m) →
      7 * ∑ j ∈ S, 2 ^ j ≤ 2 ^ m := by
  induction S using Finset.induction_on_max with
  | empty => intro m _ _; simp
  | insert a s ha ih =>
    intro m hsp hm
    have hs_sp : ∀ x ∈ s, ∀ y ∈ s, x < y → x + 3 ≤ y := fun x hx y hy hxy =>
      hsp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hs_a : ∀ x ∈ s, x + 3 ≤ a := fun x hx =>
      hsp x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (ha x hx)
    have h1 := ih a hs_sp hs_a
    have hanot : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert hanot]
    have h2 : 2 ^ (a + 3) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by norm_num) (hm a (Finset.mem_insert_self a s))
    have h3 : 2 ^ (a + 3) = 8 * 2 ^ a := by ring
    omega

-- A product of factors each bounded by an exponential.
theorem L5h_isProd_le {L ε : ℝ} (U : Finset ℕ) (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j ∈ U, (f j : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))))
    (hn : n = ∏ j ∈ U, f j) :
    (n : ℝ) ≤ Real.exp (∑ j ∈ U, 2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) := by
  rw [hn, Nat.cast_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) hf

-- A finite set of positive integers bounded by X has at most X elements.
theorem L5h_card_le_of_le {S : Finset ℕ} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ X) : (S.card : ℝ) ≤ X := by
  have hsub : S ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : (S.card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
  exact h2.trans (Nat.floor_le hX)

-- Sum of reciprocals of products of one factor from each class.
theorem L5h_sum_inv_prod_le (H : ℕ) (U : Finset ℕ) (Q : ℕ → ℕ → Prop) (R : ℕ → Prop)
    {instR : DecidablePred R} {instQ : ∀ j, DecidablePred (Q j)}
    (hR : ∀ n, R n → ∃ f : ℕ → ℕ, (∀ j ∈ U, Q j (f j)) ∧ n = ∏ j ∈ U, f j) :
    ∑ n ∈ (Finset.Icc 1 H).filter R, (1 : ℝ) / (n : ℝ) ≤
      ∏ j ∈ U, ∑ p ∈ (Finset.Icc 1 H).filter (Q j), (1 : ℝ) / (p : ℝ) := by
  set P : ℕ → Finset ℕ := fun j => (Finset.Icc 1 H).filter (Q j) with hP
  rw [Finset.prod_sum U P (fun j p => (1 : ℝ) / (p : ℝ))]
  set g : ((j : ℕ) → j ∈ U → ℕ) → ℕ := fun F => ∏ x ∈ U.attach, F x.1 x.2 with hg
  have hsub : (Finset.Icc 1 H).filter R ⊆ (U.pi P).image g := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnH⟩, hRn⟩ := hn
    obtain ⟨f, hf, rfl⟩ := hR _ hRn
    rw [Finset.mem_image]
    refine ⟨fun j _ => f j, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro j hj
      have hdvd : f j ∣ ∏ i ∈ U, f i := Finset.dvd_prod_of_mem f hj
      have hpos : 0 < f j := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hle : f j ≤ ∏ i ∈ U, f i := Nat.le_of_dvd (by omega) hdvd
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos, by omega⟩, hf j hj⟩
    · simp only [hg]
      exact Finset.prod_attach U f
  calc ∑ n ∈ (Finset.Icc 1 H).filter R, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ (U.pi P).image g, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ F ∈ U.pi P, (1 : ℝ) / (g F : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ F ∈ U.pi P, ∏ x ∈ U.attach, (1 : ℝ) / (F x.1 x.2 : ℝ) := by
          apply Finset.sum_congr rfl
          intro F _
          simp only [hg, Nat.cast_prod, one_div, Finset.prod_inv_distrib]

-- Divisors of c = prod_j prod_{p in S j} p that are products of one factor per class.
theorem L5h_card_divisors_active (Q : ℕ → ℕ → Prop) (Jp : Finset ℕ) (S : ℕ → Finset ℕ)
    (m : ℕ) (hQp : ∀ j p, Q j p → p.Prime)
    (hdisj : ∀ j₁ j₂ p, Q j₁ p → Q j₂ p → j₁ = j₂)
    (hS : ∀ j ∈ Jp, ∀ p ∈ S j, Q j p) (hScard : ∀ j ∈ Jp, (S j).card ≤ m) (c : ℕ)
    (hc : c = ∏ j ∈ Jp, ∏ p ∈ S j, p) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b ∣ c ∧ ∃ f : ℕ → ℕ, (∀ j ∈ Jp, Q j (f j)) ∧ b = ∏ j ∈ Jp, f j) :
    T.card ≤ m ^ Jp.card := by
  have hsub : T ⊆ (Jp.pi S).image (fun F => ∏ x ∈ Jp.attach, F x.1 x.2) := by
    intro b hb
    obtain ⟨hbc, f, hf, rfl⟩ := hT b hb
    rw [Finset.mem_image]
    refine ⟨fun j _ => f j, ?_, Finset.prod_attach Jp f⟩
    rw [Finset.mem_pi]
    intro j hj
    have hp : (f j).Prime := hQp j (f j) (hf j hj)
    have hdvd : f j ∣ c := (Finset.dvd_prod_of_mem f hj).trans hbc
    rw [hc] at hdvd
    obtain ⟨j', hj', hdvd'⟩ := prime_dvd_finset_prod hp hdvd
    obtain ⟨p, hpS, hdvd''⟩ := prime_dvd_finset_prod hp hdvd'
    have hpQ := hS j' hj' p hpS
    have hpp : p.Prime := hQp j' p hpQ
    have heq : f j = p := (Nat.prime_dvd_prime_iff_eq hp hpp).1 hdvd''
    have hfj := hf j hj
    rw [heq] at hfj
    have hjj : j = j' := hdisj j j' p hfj hpQ
    rw [heq, hjj]
    exact hpS
  calc T.card ≤ ((Jp.pi S).image (fun F => ∏ x ∈ Jp.attach, F x.1 x.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Jp.pi S).card := Finset.card_image_le
    _ = ∏ j ∈ Jp, (S j).card := Finset.card_pi Jp S
    _ ≤ ∏ _j ∈ Jp, m := Finset.prod_le_prod hScard
    _ = m ^ Jp.card := Finset.prod_const m

-- Markov over cells.
theorem L5h_markov {ι κ : Type*} [DecidableEq ι] (Bad : Finset ι) (T : Finset κ) (w : κ → ℝ)
    (hw : ∀ t ∈ T, 0 ≤ w t) (Cnt : κ → Finset ι) (θ : ℝ)
    (h : ∀ i ∈ Bad, θ ≤ ∑ t ∈ T, if i ∈ Cnt t then w t else 0) :
    θ * (Bad.card : ℝ) ≤ ∑ t ∈ T, w t * ((Cnt t).card : ℝ) := by
  calc θ * (Bad.card : ℝ) = ∑ _i ∈ Bad, θ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Bad, ∑ t ∈ T, (if i ∈ Cnt t then w t else 0) := Finset.sum_le_sum h
    _ = ∑ t ∈ T, ∑ i ∈ Bad, (if i ∈ Cnt t then w t else 0) := Finset.sum_comm
    _ ≤ ∑ t ∈ T, w t * ((Cnt t).card : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hw t ht)
      exact_mod_cast Finset.card_le_card (fun i hi => (Finset.mem_filter.1 hi).2)

-- At most (J+1)^k active divisors of c.
open Classical in
theorem L5h_Bset_card {H k J D Y : ℕ} {ε : ℝ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hJp_card : Jp.card = k) (c : ℕ) :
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
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    isProdCard (J + 1) c →
    ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
      ((J : ℝ) + 1) ^ k := by
  intro L inInt P_j isActiveProd isProdCard A_Y hc
  obtain ⟨S, hS, hcS⟩ := hc
  have h := L5h_card_divisors_active inInt Jp S (J + 1)
    (fun j p hp => hp.1)
    (fun j₁ j₂ p h1 h2 => by
      by_contra hne
      exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩)
    (fun j hj p hp => (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 (hS j hj)).1 hp)).2)
    (fun j hj => le_of_eq (Finset.mem_powersetCard.1 (hS j hj)).2)
    c hcS (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D))
    (fun b hb => by
      have hb' := Finset.mem_filter.1 hb
      exact ⟨Nat.dvd_of_mem_divisors hb'.1, (Finset.mem_filter.1 hb'.2.1).2⟩)
  rw [hJp_card] at h
  exact_mod_cast h

open Classical in
theorem L5b_dioph_cells {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
    ∀ c ∈ C_set,
      (((Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
              (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)))).card : ℝ) ≤
        (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2)) +
          21 * ((J : ℝ) + 1) ^ k * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hY c hc
  have hJcard : Jp.card = k := (Finset.mem_powersetCard.1 hJp).2
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hYpos : (0 : ℝ) < (Y : ℝ) := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
    linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have hBcard : ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
      ((J : ℝ) + 1) ^ k :=
    L5h_Bset_card (J := J) (D := D) (Y := Y) (ε := ε) hH hJcard c (Finset.mem_filter.1 hc).2
  have hδ0 : (0 : ℝ) ≤ (Y : ℝ) ^ (-(7 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hnY : ((⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 5) :=
    Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  have hlogY : Real.log (Y : ℝ) ≤ 2 * L ^ (1 / 2 - ε / 8) := (Real.log_le_iff_le_exp hYpos).2 hY
  have hLL : L ^ (1 / 2 - ε / 8) ≤ L ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hL12 : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  set n : ℕ := ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ with hn
  have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * L ^ ((1 : ℝ) / 2)) := by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hY5 : (Y : ℝ) ^ ((1 : ℝ) / 5) = Real.exp (Real.log (Y : ℝ) * (1 / 5)) :=
      Real.rpow_def_of_pos hYpos _
    calc (n : ℝ) ^ 2 ≤ ((Y : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ h0 hnY 2
      _ = Real.exp (Real.log (Y : ℝ) * (1 / 5) + Real.log (Y : ℝ) * (1 / 5)) := by
          rw [hY5, sq, ← Real.exp_add]
      _ ≤ Real.exp (2 * L ^ ((1 : ℝ) / 2)) := Real.exp_le_exp.2 (by linarith)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; norm_num
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hδn : (Y : ℝ) ^ (-(7 : ℝ) / 10) * (n : ℝ) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc (Y : ℝ) ^ (-(7 : ℝ) / 10) * (n : ℝ)
        ≤ (Y : ℝ) ^ (-(7 : ℝ) / 10) * (Y : ℝ) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hnY hδ0
      _ = (Y : ℝ) ^ (-(7 : ℝ) / 10 + (1 : ℝ) / 5) := by rw [Real.rpow_add hYpos]
      _ = (Y : ℝ) ^ (-(1 : ℝ) / 2) := by norm_num
  let Cl : ℕ → ℕ → Finset ℕ := fun b l => (Finset.range G).filter (fun i : ℕ =>
    ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
      |(((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r -
        (round ((((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r) : ℝ)| ≤
          (Y : ℝ) ^ (-(7 : ℝ) / 10))
  have hsub : (Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 n,
              (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r))) ⊆
      (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).biUnion
        (fun b => (Finset.Icc 1 n).biUnion (fun l => Cl b l)) := by
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hnot⟩ := Finset.mem_filter.1 hi
    push Not at hnot
    obtain ⟨b, hb, l, hl, hle⟩ := hnot
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_biUnion.2 ⟨l, hl, ?_⟩⟩
    refine Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', ?_⟩
    have e : (((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r = (l : ℝ) * ((c / b : ℕ) : ℝ) * r := by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [e]
    exact hle
  have hcl : ∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∀ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) ≤
        10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) + 12 * (D : ℝ) * (n : ℝ) + 9 := by
    intro b hb l hl
    have hb' := Finset.mem_filter.1 hb
    have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
    have hln : l ≤ n := (Finset.mem_Icc.1 hl).2
    have hcb : c / b < 2 * D := hb'.2.2.2
    have hcbD : D ≤ c / b := hb'.2.2.1
    have hN0 : ((l : ℤ) * ((c / b : ℕ) : ℤ)) ≠ 0 := by
      have h1 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl1
      have h2 : (0 : ℤ) < ((c / b : ℕ) : ℤ) := by
        have : 0 < c / b := lt_of_lt_of_le hD1 hcbD
        exact_mod_cast this
      positivity
    have h5 : ((Cl b l).card : ℝ) ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) +
        6 * |((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ)| + 9 :=
      L5a_cells_near_int ((l : ℤ) * ((c / b : ℕ) : ℤ)) hN0 _ hδ0 G hG1
    have habs : |((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ)| ≤ 2 * (D : ℝ) * (n : ℝ) := by
      have e : ((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ) = (l : ℝ) * ((c / b : ℕ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      have h1 : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
      have h2 : ((c / b : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
        have : c / b ≤ 2 * D := hcb.le
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ ((c / b : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      rw [e, abs_of_nonneg (mul_nonneg h4 h3)]
      nlinarith
    linarith
  have hsum_b : ∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) ≤
        10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
          21 * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) := by
    intro b hb
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ)
        ≤ ∑ _l ∈ Finset.Icc 1 n,
            (10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) + 12 * (D : ℝ) * (n : ℝ) + 9) :=
          Finset.sum_le_sum (hcl b hb)
      _ = (n : ℝ) * (10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) + 12 * (D : ℝ) * (n : ℝ) + 9) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 10 * (G : ℝ) * ((Y : ℝ) ^ (-(7 : ℝ) / 10) * (n : ℝ)) + 12 * (D : ℝ) * (n : ℝ) ^ 2 +
            9 * (n : ℝ) := by ring
      _ ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) := by
          have e1 := mul_le_mul_of_nonneg_left hδn hG0
          have e2 := mul_le_mul_of_nonneg_left hn2 (by linarith : (0 : ℝ) ≤ (D : ℝ))
          have hE : 0 ≤ Real.exp (2 * L ^ ((1 : ℝ) / 2)) := (Real.exp_pos _).le
          have e3 : Real.exp (2 * L ^ ((1 : ℝ) / 2)) ≤ (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) := by
            nlinarith
          nlinarith
  have hpos : 0 ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      21 * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) := by positivity
  calc _ ≤ (((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).biUnion
        (fun b => (Finset.Icc 1 n).biUnion (fun l => Cl b l))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          (((Finset.Icc 1 n).biUnion (fun l => Cl b l)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2))) := Finset.sum_le_sum hsum_b
    _ = ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) *
          (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((J : ℝ) + 1) ^ k * (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_right hBcard hpos
    _ = _ := by ring

-- Combinatorial core of the collision count: Markov over cells plus the cell count.
open Classical in
theorem L5h_coll_core (G : ℕ) (hG : 1 ≤ G) (Dsub Zs Ts : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ t ∈ Ts, 0 ≤ w t) (hwsum : ∑ t ∈ Ts, w t ≤ 1)
    (δ θ M : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hT1 : ∀ t ∈ Ts, 1 ≤ t)
    (hN : ∀ d₁ ∈ Dsub, ∀ d₂ ∈ Dsub, ∀ Z₁ ∈ Zs, ∀ Z₂ ∈ Zs, ∀ t ∈ Ts,
      |(((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)) * (t : ℝ)| ≤ M)
    (bad : ℝ → ℕ → Prop) {instB : ∀ r, DecidablePred (bad r)}
    (hbadT : ∀ r t, bad r t → ∃ d₁ ∈ Dsub, ∃ d₂ ∈ Dsub, ∃ Z₁ ∈ Zs, ∃ Z₂ ∈ Zs,
      d₁ * Z₁ ≠ d₂ * Z₂ ∧
      |((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (t : ℝ) * r) -
        (round ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (t : ℝ) * r) : ℝ)| < δ)
    (Bad : Finset ℕ)
    (hbad : ∀ i ∈ Bad, i < G ∧ ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      0 ≤ r ∧ r < 1 ∧ θ < ∑ t ∈ Ts.filter (bad r), w t) :
    θ * (Bad.card : ℝ) ≤
      (Dsub.card : ℝ) ^ 2 * (Zs.card : ℝ) ^ 2 * (10 * (G : ℝ) * δ + 6 * M + 9) := by
  set Qb : ℝ := 10 * (G : ℝ) * δ + 6 * M + 9 with hQb_def
  have hQb : 0 ≤ Qb := by positivity
  set Q4 := ((Dsub ×ˢ Dsub) ×ˢ (Zs ×ˢ Zs)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 * q.2.1 ≠ q.1.2 * q.2.2) with hQ4
  let Nq : (ℕ × ℕ) × (ℕ × ℕ) → ℕ → ℤ := fun q t =>
    (((q.1.1 * q.2.1 : ℕ) : ℤ) - ((q.1.2 * q.2.2 : ℕ) : ℤ)) * (t : ℤ)
  let Cells : ℤ → Finset ℕ := fun N => (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ)
  let Cnt : ℕ → Finset ℕ := fun t => Q4.biUnion (fun q => Cells (Nq q t))
  have hmark : θ * (Bad.card : ℝ) ≤ ∑ t ∈ Ts, w t * ((Cnt t).card : ℝ) := by
    apply L5h_markov Bad Ts w hw Cnt θ
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hlt⟩ := hbad i hi
    refine le_trans hlt.le ?_
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      obtain ⟨d₁, hd₁, d₂, hd₂, Z₁, hZ₁, Z₂, hZ₂, hne, hdist⟩ := hbadT r t ht.2
      refine Finset.mem_biUnion.2 ⟨((d₁, d₂), (Z₁, Z₂)), ?_, ?_⟩
      · rw [hQ4, Finset.mem_filter]
        exact ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hd₁, hd₂⟩,
          Finset.mem_product.2 ⟨hZ₁, hZ₂⟩⟩, hne⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hiG, r, hr1, hr2, hr0, hr1', ?_⟩
        have e : ((Nq ((d₁, d₂), (Z₁, Z₂)) t : ℤ) : ℝ) * r =
            ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (t : ℝ) * r) := by
          simp only [Nq]
          push_cast
          ring
        rw [e]
        exact hdist.le
    · intro t ht _
      exact hw t (Finset.mem_filter.1 ht).1
  have hcnt : ∀ t ∈ Ts, ((Cnt t).card : ℝ) ≤ (Q4.card : ℝ) * Qb := by
    intro t ht
    calc ((Cnt t).card : ℝ) ≤ ∑ q ∈ Q4, ((Cells (Nq q t)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q4, Qb := by
          apply Finset.sum_le_sum
          intro q hq
          rw [hQ4, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
            Finset.mem_product] at hq
          obtain ⟨⟨⟨hd₁, hd₂⟩, hZ₁, hZ₂⟩, hne⟩ := hq
          have ht1 := hT1 t ht
          have hN0 : Nq q t ≠ 0 := by
            simp only [Nq]
            apply mul_ne_zero
            · intro h
              apply hne
              have h' := sub_eq_zero.1 h
              exact_mod_cast h'
            · have : t ≠ 0 := by omega
              exact_mod_cast this
          have h5 : ((Cells (Nq q t)).card : ℝ) ≤
              10 * (G : ℝ) * δ + 6 * |((Nq q t : ℤ) : ℝ)| + 9 :=
            L5a_cells_near_int (Nq q t) hN0 δ hδ G hG
          have hNM : |((Nq q t : ℤ) : ℝ)| ≤ M := by
            have := hN q.1.1 hd₁ q.1.2 hd₂ q.2.1 hZ₁ q.2.2 hZ₂ t ht
            simp only [Nq]
            push_cast at this ⊢
            exact this
          linarith
      _ = (Q4.card : ℝ) * Qb := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQ4card : (Q4.card : ℝ) ≤ (Dsub.card : ℝ) ^ 2 * (Zs.card : ℝ) ^ 2 := by
    have h1 : Q4.card ≤ ((Dsub ×ˢ Dsub) ×ˢ (Zs ×ˢ Zs)).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_product, Finset.card_product] at h1
    have h2 : (Q4.card : ℝ) ≤ ((Dsub.card * Dsub.card * (Zs.card * Zs.card) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    nlinarith
  calc θ * (Bad.card : ℝ) ≤ ∑ t ∈ Ts, w t * ((Cnt t).card : ℝ) := hmark
    _ ≤ ∑ t ∈ Ts, w t * ((Q4.card : ℝ) * Qb) :=
        Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hcnt t ht) (hw t ht))
    _ = (∑ t ∈ Ts, w t) * ((Q4.card : ℝ) * Qb) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((Q4.card : ℝ) * Qb) :=
        mul_le_mul_of_nonneg_right hwsum (mul_nonneg (Nat.cast_nonneg _) hQb)
    _ ≤ (Dsub.card : ℝ) ^ 2 * (Zs.card : ℝ) ^ 2 * Qb := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hQ4card hQb

open Classical in
theorem L5c_collision_cells {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    ∀ c ∈ C_set, ∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
      let i_star := I.max' hI
      let lam_star := (2 : ℝ) ^ i_star * L ^ (ε / 8)
      let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
      let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
      let V_out := ∏ j ∈ Jp \ I, V_j j
      let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
        (fun b => c / b)
      let badT := fun (r : ℝ) (Tf : ℕ) =>
        ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
          d₁ * Z₁ ≠ d₂ * Z₂ ∧
          distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
            100 * Real.exp (-lam_star)
      (((Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          Real.exp (-lam_star / 4) <
            ∑ Tf ∈ T_set.filter (badT r), (1 : ℝ) / ((Tf : ℝ) * V_out))).card : ℝ) ≤
        (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(5 / 28) * L ^ (ε / 8))) +
          21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2)) := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hsp hVj c hc I hIJ hI i_star lam_star Z_set T_set V_out D_sub badT
  have hJsub : Jp ⊆ Finset.range B := (Finset.mem_powersetCard.1 hJp).1
  have hJcard : Jp.card = k := (Finset.mem_powersetCard.1 hJp).2
  have hIsub : I ⊆ Jp := Finset.mem_powerset.1 hIJ
  have hi_mem : i_star ∈ I := Finset.max'_mem I hI
  have hiB : i_star < B := Finset.mem_range.1 (hJsub (hIsub hi_mem))
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLe1 : (1 : ℝ) ≤ L ^ (ε / 8) := Real.one_le_rpow hL1.le (by linarith)
  have hLe0 : (0 : ℝ) ≤ L ^ (ε / 8) := by linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by linarith
  have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg h12 hlogL0) hlog2.le)
    have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := (le_div_iff₀ hlog2).mp hB
    calc (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
      _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
  have hK : (2 : ℝ) ^ B * L ^ (ε / 8) ≤ L ^ ((1 : ℝ) / 2) := by
    calc (2 : ℝ) ^ B * L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) :=
          mul_le_mul_of_nonneg_right h2B hLe0
      _ = L ^ (1 / 2 - ε / 4 + ε / 8) := by rw [← Real.rpow_add hLpos]
      _ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hK0 : 0 ≤ (2 : ℝ) ^ B * L ^ (ε / 8) := by positivity
  have hlam : lam_star = (2 : ℝ) ^ i_star * L ^ (ε / 8) := rfl
  have hlam1 : L ^ (ε / 8) ≤ lam_star := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i_star := one_le_pow₀ (by norm_num)
    rw [hlam]
    exact le_mul_of_one_le_left hLe0 h1
  have hlam0 : 0 ≤ lam_star := by linarith
  have hlam2 : 2 * lam_star ≤ (2 : ℝ) ^ B * L ^ (ε / 8) := by
    have h1 : (2 : ℝ) * 2 ^ i_star ≤ 2 ^ B := by
      calc (2 : ℝ) * 2 ^ i_star = 2 ^ (i_star + 1) := by ring
        _ ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hiB
    rw [hlam]
    have := mul_le_mul_of_nonneg_right h1 hLe0
    linarith
  set E1 : ℝ := ∑ j ∈ I.erase i_star, 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) with hE1
  set E2 : ℝ := ∑ j ∈ Jp \ I, 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) with hE2
  have hE1nn : 0 ≤ E1 := Finset.sum_nonneg (fun j _ => by positivity)
  have hE2nn : 0 ≤ E2 := Finset.sum_nonneg (fun j _ => by positivity)
  have hsp7 : 7 * ∑ j ∈ I.erase i_star, 2 ^ j ≤ 2 ^ i_star := by
    apply L5h_spaced_sum (I.erase i_star) i_star
    · intro a ha b hb hab
      exact hsp a (hIsub (Finset.mem_of_mem_erase ha)) b (hIsub (Finset.mem_of_mem_erase hb)) hab
    · intro a ha
      have haI := Finset.mem_of_mem_erase ha
      have hne := Finset.ne_of_mem_erase ha
      have hle : a ≤ i_star := Finset.le_max' I a haI
      exact hsp a (hIsub haI) i_star (hIsub hi_mem) (lt_of_le_of_ne hle hne)
  have hE1lam : 7 * E1 ≤ 2 * lam_star := by
    have h7 : (7 : ℝ) * ∑ j ∈ I.erase i_star, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i_star := by
      exact_mod_cast hsp7
    have e : E1 = 2 * L ^ (ε / 8) * ∑ j ∈ I.erase i_star, (2 : ℝ) ^ j := by
      rw [hE1, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, hlam]
    have := mul_le_mul_of_nonneg_left h7 hLe0
    linarith
  have hE2K : E2 ≤ 2 * ((2 : ℝ) ^ B * L ^ (ε / 8)) := by
    have hsub : Jp \ I ⊆ Finset.range B := fun j hj => hJsub (Finset.mem_sdiff.1 hj).1
    have h1 : ∑ j ∈ Jp \ I, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range B, (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ j ∈ Finset.range B, (2 : ℝ) ^ j ≤ 2 ^ B := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    have e : E2 = 2 * L ^ (ε / 8) * ∑ j ∈ Jp \ I, (2 : ℝ) ^ j := by
      rw [hE2, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hLe0
    linarith
  have hZb : ∀ Z ∈ Z_set, 1 ≤ Z ∧ (Z : ℝ) ≤ Real.exp E1 := by
    intro Z hZ
    obtain ⟨hZI, f, hf, hZeq⟩ := Finset.mem_filter.1 hZ
    exact ⟨(Finset.mem_Icc.1 hZI).1,
      L5h_isProd_le (I.erase i_star) Z f (fun j hj => (hf j hj).2.2.2) hZeq⟩
  have hTb : ∀ T ∈ T_set, 1 ≤ T ∧ (T : ℝ) ≤ Real.exp E2 := by
    intro T hT
    obtain ⟨hTI, f, hf, hTeq⟩ := Finset.mem_filter.1 hT
    exact ⟨(Finset.mem_Icc.1 hTI).1,
      L5h_isProd_le (Jp \ I) T f (fun j hj => (hf j hj).2.2.2) hTeq⟩
  have hZcard : (Z_set.card : ℝ) ≤ Real.exp E1 := L5h_card_le_of_le (Real.exp_pos _).le hZb
  have hDsub : ∀ d ∈ D_sub, d < 2 * D := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_filter.1 hb).2.2.2
  have hDcard : (D_sub.card : ℝ) ≤ ((J : ℝ) + 1) ^ k := by
    have h1 : D_sub.card ≤
        (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card :=
      Finset.card_image_le
    have h2 : ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
        ((J : ℝ) + 1) ^ k :=
      L5h_Bset_card (J := J) (D := D) (Y := Y) (ε := ε) hH hJcard c (Finset.mem_filter.1 hc).2
    calc (D_sub.card : ℝ) ≤
        ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := h2
  have hVout : 0 < V_out := by
    apply Finset.prod_pos
    intro j hj
    have := hVj j (Finset.mem_sdiff.1 hj).1
    linarith
  have hwsum : ∑ Tf ∈ T_set, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ 1 := by
    have h1 : ∑ Tf ∈ T_set, (1 : ℝ) / (Tf : ℝ) ≤ V_out :=
      L5h_sum_inv_prod_le H (Jp \ I) inInt (isProdOn (Jp \ I)) (fun n hn => hn)
    have e : ∑ Tf ∈ T_set, (1 : ℝ) / ((Tf : ℝ) * V_out) =
        (∑ Tf ∈ T_set, (1 : ℝ) / (Tf : ℝ)) / V_out := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro Tf _
      rw [div_div]
    rw [e, div_le_one hVout]
    exact h1
  have hNb : ∀ d₁ ∈ D_sub, ∀ d₂ ∈ D_sub, ∀ Z₁ ∈ Z_set, ∀ Z₂ ∈ Z_set, ∀ t ∈ T_set,
      |(((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)) * (t : ℝ)| ≤
        2 * (D : ℝ) * Real.exp E1 * Real.exp E2 := by
    intro d₁ hd₁ d₂ hd₂ Z₁ hZ₁ Z₂ hZ₂ t ht
    have hd₁' : (d₁ : ℝ) ≤ 2 * (D : ℝ) := by
      have := (hDsub d₁ hd₁).le
      exact_mod_cast this
    have hd₂' : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by
      have := (hDsub d₂ hd₂).le
      exact_mod_cast this
    have hZ₁' := (hZb Z₁ hZ₁).2
    have hZ₂' := (hZb Z₂ hZ₂).2
    have ht' := (hTb t ht).2
    have hx₁ : ((d₁ * Z₁ : ℕ) : ℝ) ≤ 2 * (D : ℝ) * Real.exp E1 := by
      push_cast
      exact mul_le_mul hd₁' hZ₁' (Nat.cast_nonneg _) (by positivity)
    have hx₂ : ((d₂ * Z₂ : ℕ) : ℝ) ≤ 2 * (D : ℝ) * Real.exp E1 := by
      push_cast
      exact mul_le_mul hd₂' hZ₂' (Nat.cast_nonneg _) (by positivity)
    have h0₁ : (0 : ℝ) ≤ ((d₁ * Z₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0₂ : (0 : ℝ) ≤ ((d₂ * Z₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)| ≤ 2 * (D : ℝ) * Real.exp E1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul habs ht' (Nat.cast_nonneg _) (by positivity)
  have key : ∀ Bad : Finset ℕ, (∀ i ∈ Bad, i < G ∧ ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧
      r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        Real.exp (-lam_star / 4) <
          ∑ Tf ∈ T_set.filter (badT r), (1 : ℝ) / ((Tf : ℝ) * V_out)) →
      (Bad.card : ℝ) ≤
        (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(5 / 28) * L ^ (ε / 8))) +
          21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2)) := by
    intro Bad hbad
    have hcore := L5h_coll_core G hG1 D_sub Z_set T_set
      (fun Tf => (1 : ℝ) / ((Tf : ℝ) * V_out)) (fun t _ => by positivity) hwsum
      (100 * Real.exp (-lam_star)) (Real.exp (-lam_star / 4))
      (2 * (D : ℝ) * Real.exp E1 * Real.exp E2) (by positivity) (by positivity)
      (fun t ht => (hTb t ht).1) hNb badT (fun r t h => h) Bad hbad
    set a : ℝ := ((J : ℝ) + 1) ^ k with ha
    have ha1 : 1 ≤ a := one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    have hDc0 : (0 : ℝ) ≤ D_sub.card := Nat.cast_nonneg _
    have hZc0 : (0 : ℝ) ≤ Z_set.card := Nat.cast_nonneg _
    have hDc2 : (D_sub.card : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hDc0 hDcard 2
    have hZc2 : (Z_set.card : ℝ) ^ 2 ≤ Real.exp E1 ^ 2 := pow_le_pow_left₀ hZc0 hZcard 2
    set Qb : ℝ := 10 * (G : ℝ) * (100 * Real.exp (-lam_star)) +
      6 * (2 * (D : ℝ) * Real.exp E1 * Real.exp E2) + 9 with hQb
    have hQb0 : 0 ≤ Qb := by positivity
    have h1 : Real.exp (-lam_star / 4) * (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb := by
      calc Real.exp (-lam_star / 4) * (Bad.card : ℝ)
          ≤ (D_sub.card : ℝ) ^ 2 * (Z_set.card : ℝ) ^ 2 * Qb := hcore
        _ ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb := by
          apply mul_le_mul_of_nonneg_right _ hQb0
          exact mul_le_mul hDc2 hZc2 (by positivity) (by positivity)
    have h2 : (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) := by
      have e : Real.exp (-lam_star / 4) * Real.exp (lam_star / 4) = 1 := by
        rw [← Real.exp_add]
        rw [show -lam_star / 4 + lam_star / 4 = 0 by ring, Real.exp_zero]
      calc (Bad.card : ℝ) = Real.exp (-lam_star / 4) * (Bad.card : ℝ) * Real.exp (lam_star / 4) := by
            rw [mul_comm (Real.exp (-lam_star / 4)), mul_assoc, e, mul_one]
        _ ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hx1 : Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4) ≤
        Real.exp (-(5 / 28) * L ^ (ε / 8)) := by
      have e : Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + -lam_star + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hx2 : Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) * Real.exp (lam_star / 4) ≤
        Real.exp (3 * L ^ ((1 : ℝ) / 2)) := by
      have e : Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + (E1 + E2) + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hx3 : Real.exp E1 ^ 2 * Real.exp (lam_star / 4) ≤ Real.exp (3 * L ^ ((1 : ℝ) / 2)) := by
      have e : Real.exp E1 ^ 2 * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hfin : Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) ≤
        1000 * (G : ℝ) * Real.exp (-(5 / 28) * L ^ (ε / 8)) +
          21 * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2)) := by
      have e : Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) =
          1000 * (G : ℝ) * (Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4)) +
          12 * (D : ℝ) * (Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) *
            Real.exp (lam_star / 4)) +
          9 * (Real.exp E1 ^ 2 * Real.exp (lam_star / 4)) := by
        rw [hQb]
        ring
      rw [e]
      have e3 : 0 ≤ Real.exp (3 * L ^ ((1 : ℝ) / 2)) := (Real.exp_pos _).le
      have f1 := mul_le_mul_of_nonneg_left hx1 hG0
      have f2 := mul_le_mul_of_nonneg_left hx2 hD0
      have f3 : Real.exp (3 * L ^ ((1 : ℝ) / 2)) ≤ (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2)) :=
        le_mul_of_one_le_left e3 hD1r
      linarith
    have ha2 : (0 : ℝ) ≤ a ^ 2 := by positivity
    calc (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) := h2
      _ = a ^ 2 * (Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4)) := by ring
      _ ≤ a ^ 2 * (1000 * (G : ℝ) * Real.exp (-(5 / 28) * L ^ (ε / 8)) +
          21 * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hfin ha2
      _ = _ := by
          rw [ha, ← pow_mul, mul_comm k 2]
          ring
  apply key
  intro i hi
  obtain ⟨hiG, hrest⟩ := Finset.mem_filter.1 hi
  exact ⟨Finset.mem_range.1 hiG, hrest⟩

open Classical in
theorem L5_bad_cells {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    2 * L ^ (1 / 2 - ε / 8) ≤ L →
    (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
    ∀ c ∈ C_set, (NBc c : ℝ) ≤ NBmaxB H k J Y D G ε := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hsp hVj hLL hY c hc
  have hJcard : Jp.card = k := (Finset.mem_powersetCard.1 hJp).2
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL12 : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hLpos.le _
  set DS := (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r))) with hDS
  have hb : (DS.card : ℝ) ≤ (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2)) +
      21 * ((J : ℝ) + 1) ^ k * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) :=
    L5b_dioph_cells (A₀ := A₀) (η := η) (ψ := ψ) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂)
      (N₁ := N₁) (N₂ := N₂) (Jp := Jp) hH hε0 hε1 hk hY1 hD1 hG1 hJp hY c hc
  set CS : Finset ℕ → Finset ℕ := fun I => (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ (∀ hI : I.Nonempty,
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
          ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤
            Real.exp (-lam_star / 4))) with hCS
  have hcI : ∀ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤
      (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(5 / 28) * L ^ (ε / 8))) +
        21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2)) := by
    intro I hIJ
    by_cases hI : I.Nonempty
    · have h5 := L5c_collision_cells (A₀ := A₀) (η := η) (ψ := ψ) (M := M) (N₀ := N₀)
        (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y) (Jp := Jp)
        hH hε0 hε1 hk hY1 hD1 hG1 hJp hsp hVj c hc I hIJ hI
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) h5
      intro i hi
      obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hnot⟩ := Finset.mem_filter.1 hi
      obtain ⟨hI', hlt⟩ := not_forall.1 hnot
      exact Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', not_le.1 hlt⟩
    · have hempty : CS I = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _ hex
        obtain ⟨r, _, _, _, _, hnot⟩ := hex
        exact hnot (fun hI' => absurd hI' hI)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsub : (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r) ⊆ DS ∪ Jp.powerset.biUnion CS := by
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hng⟩ := Finset.mem_filter.1 hi
    rcases not_and_or.1 hng with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', h1⟩)
    · obtain ⟨I, hI2⟩ := not_forall.1 h2
      obtain ⟨hIJ, hI3⟩ := not_imp.1 hI2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨I, hIJ, Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', hI3⟩⟩)
  have hNB : (NBc c : ℝ) ≤ (DS.card : ℝ) + ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) := by
    have h1 : NBc c ≤ (DS ∪ Jp.powerset.biUnion CS).card := Finset.card_le_card hsub
    have h2 := Finset.card_union_le DS (Jp.powerset.biUnion CS)
    have h3 : (Jp.powerset.biUnion CS).card ≤ ∑ I ∈ Jp.powerset, (CS I).card :=
      Finset.card_biUnion_le
    have h4 : NBc c ≤ DS.card + ∑ I ∈ Jp.powerset, (CS I).card := by omega
    exact_mod_cast h4
  have hsumC : ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤ (2 : ℝ) ^ k *
      ((G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(5 / 28) * L ^ (ε / 8))) +
        21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2))) := by
    calc ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤ ∑ _I ∈ Jp.powerset,
          ((G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(5 / 28) * L ^ (ε / 8))) +
            21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2))) :=
          Finset.sum_le_sum hcI
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powerset, hJcard, nsmul_eq_mul]
          push_cast
          ring
  show (NBc c : ℝ) ≤ (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) *
        Real.exp (-(5 / 28) * L ^ (ε / 8))) +
    100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) *
      Real.exp (10 * L ^ ((1 : ℝ) / 2))
  have ha1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow : ((J : ℝ) + 1) ^ (2 * k) = ((J : ℝ) + 1) ^ k * ((J : ℝ) + 1) ^ k := by
    rw [← pow_add, two_mul]
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have he2 : Real.exp (2 * L ^ ((1 : ℝ) / 2)) ≤ Real.exp (10 * L ^ ((1 : ℝ) / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp (3 * L ^ ((1 : ℝ) / 2)) ≤ Real.exp (10 * L ^ ((1 : ℝ) / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have he10 : 0 ≤ Real.exp (10 * L ^ ((1 : ℝ) / 2)) := (Real.exp_pos _).le
  set a : ℝ := ((J : ℝ) + 1) ^ k with ha
  set e10 : ℝ := Real.exp (10 * L ^ ((1 : ℝ) / 2)) with he10d
  have f1 : a * (D : ℝ) * Real.exp (2 * L ^ ((1 : ℝ) / 2)) ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 := by
    have g1 : a ≤ (2 : ℝ) ^ k * (a * a) := by
      have : a ≤ a * a := le_mul_of_one_le_left (by linarith) ha1
      have : a * a ≤ (2 : ℝ) ^ k * (a * a) := le_mul_of_one_le_left (by positivity) h2k
      linarith
    have g2 : a * (D : ℝ) ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) := mul_le_mul_of_nonneg_right g1 hD0
    exact mul_le_mul g2 he2 (Real.exp_pos _).le (by positivity)
  have f2 : (2 : ℝ) ^ k * (a * a) * (D : ℝ) * Real.exp (3 * L ^ ((1 : ℝ) / 2)) ≤
      (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 :=
    mul_le_mul_of_nonneg_left he3 (by positivity)
  have f3 : 0 ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 := by positivity
  rw [hpow] at hsumC ⊢
  linarith

/-! ### Region L6 -/

-- Self-contained helpers (solver 1): the j0 window lemma for a cell of width 1/G.
namespace S1PrepJ0

/-- Over a cell `[i/G, (i+1)/G]` with `|j1| ≤ G`, the integers `j0` for which
`j0 + j1 * r` lands in `[1/16, 16]` for some `r` in the cell lie in a window
`[lo, lo + 17]` of at most 18 integers. -/
theorem s1_j0_window (G : ℕ) (hG : 1 ≤ G) (j1 : ℤ) (hj1 : |j1| ≤ (G : ℤ)) (i : ℕ) :
    ∃ lo : ℤ, ∀ j0 : ℤ,
      (∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        1 / 16 ≤ (j0 : ℝ) + (j1 : ℝ) * r ∧ (j0 : ℝ) + (j1 : ℝ) * r ≤ 16) →
      lo ≤ j0 ∧ j0 ≤ lo + 17 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  set x : ℝ := -((j1 : ℝ) * ((i : ℝ) / G)) with hx
  refine ⟨⌈x - 15 / 16⌉, ?_⟩
  intro j0 ⟨r, hr1, hr2, hlo, hhi⟩
  have hj1R : |(j1 : ℝ)| ≤ (G : ℝ) := by exact_mod_cast hj1
  have hj1a : -(G : ℝ) ≤ (j1 : ℝ) := (abs_le.mp hj1R).1
  have hj1b : (j1 : ℝ) ≤ (G : ℝ) := (abs_le.mp hj1R).2
  set d : ℝ := r - (i : ℝ) / G with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hGd : (G : ℝ) * d ≤ 1 := by
    have h1 : r * G ≤ (i : ℝ) + 1 := (le_div_iff₀ hGpos).mp hr2
    have h2 : (i : ℝ) / G * G = i := div_mul_cancel₀ _ hGpos.ne'
    rw [hd]; nlinarith
  have hu : (j1 : ℝ) * d ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hj1b hd0]
  have hl : -1 ≤ (j1 : ℝ) * d := by nlinarith [mul_le_mul_of_nonneg_right hj1a hd0]
  have hsplit : (j1 : ℝ) * r = -x + (j1 : ℝ) * d := by rw [hx, hd]; ring
  have hj0lo : x - 15 / 16 ≤ (j0 : ℝ) := by rw [hsplit] at hlo; linarith
  have hj0hi : (j0 : ℝ) ≤ x + 17 := by rw [hsplit] at hhi; linarith
  constructor
  · exact Int.ceil_le.mpr hj0lo
  · have hc : x - 15 / 16 ≤ ((⌈x - 15 / 16⌉ : ℤ) : ℝ) := Int.le_ceil _
    have hlt : (j0 : ℝ) < ((⌈x - 15 / 16⌉ + 18 : ℤ) : ℝ) := by
      push_cast; linarith
    have := (Int.cast_lt (R := ℝ)).mp hlt
    omega

/-- Cardinality form: any finset of integers `j0` satisfying the cell condition
has at most 18 elements. -/
theorem s1_j0_card_le (G : ℕ) (hG : 1 ≤ G) (j1 : ℤ) (hj1 : |j1| ≤ (G : ℤ)) (i : ℕ)
    (S : Finset ℤ)
    (hS : ∀ j0 ∈ S, ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        1 / 16 ≤ (j0 : ℝ) + (j1 : ℝ) * r ∧ (j0 : ℝ) + (j1 : ℝ) * r ≤ 16) :
    S.card ≤ 18 := by
  obtain ⟨lo, hlo⟩ := s1_j0_window G hG j1 hj1 i
  have hsub : S ⊆ Finset.Icc lo (lo + 17) := by
    intro j0 hj0
    exact Finset.mem_Icc.mpr (hlo j0 (hS j0 hj0))
  calc S.card ≤ (Finset.Icc lo (lo + 17)).card := Finset.card_le_card hsub
    _ = 18 := by rw [Int.card_Icc]; omega

end S1PrepJ0

-- For |j1| ≤ G a cell of width 1/G meets the window j0 + j1 r ∈ [1/16, 16] for at most 18 values j0.
open Classical in
theorem L6_j0_count (s : Finset ℤ) (j₁ : ℤ) (G i : ℕ) (hG : 1 ≤ G) (hj₁ : |j₁| ≤ (G : ℤ)) :
    (s.filter (fun j₀ : ℤ => ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r ∧ (j₀ : ℝ) + (j₁ : ℝ) * r ≤ 16)).card ≤ 18 := by
  classical
  apply S1PrepJ0.s1_j0_card_le G hG j₁ hj₁ i
  intro j0 hj0
  rw [Finset.mem_filter] at hj0
  exact hj0.2


/-! ### Region L7 -/

theorem L7_card_le_of_abs {β : Type*} {s t : Finset β} {X m e : ℝ} (hX : 0 < X)
    (h : |(t.card : ℝ) / X - m| ≤ e) (hst : s ⊆ t) : (s.card : ℝ) ≤ X * (m + e) := by
  have h1 : (t.card : ℝ) / X ≤ m + e := by linarith [le_abs_self ((t.card : ℝ) / X - m)]
  have h2 : (t.card : ℝ) ≤ X * (m + e) := by
    rw [div_le_iff₀ hX] at h1; linarith
  have h3 : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  linarith

theorem L7_prod_inv_succ_le (S : ℕ) (hS : Squarefree S) :
    ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 / (S : ℝ) := by
  have hprod : ∏ p ∈ S.primeFactors, p = S := Nat.prod_primeFactors_of_squarefree hS
  calc ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
      ≤ ∏ p ∈ S.primeFactors, (1 : ℝ) / (p : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          exact one_div_le_one_div_of_le hp0 (by linarith)
    _ = 1 / (S : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, hprod]

-- Per-cell count from Conjectures.Goldbach.ChowlaHadicFiberEquidistribution
-- (A = D*Y*M, B0 = N0, S = c*a, a-range [1,16], b-range [1,2], c-range [i/G, (i+1)/G],
-- 90/π² ≤ 10 and ∏_{p ∣ S} 1/(p+1) ≤ 1/S).
theorem L7a_cell_count :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧ ∃ H₇ : ℕ, 4 ≤ H₇ ∧
      ∀ H : ℕ, H₇ ≤ H → Even H → CellProp H c₀ C_F := by
  obtain ⟨c₀, C, hc₀, hC, H₀, hH₀, hF⟩ := Conjectures.Goldbach.ChowlaHadicFiberEquidistribution
  refine ⟨c₀, C, hc₀, hC, H₀, hH₀, ?_⟩
  intro H hH hEven D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH
    hline hG hi
  have hH4 : 4 ≤ H := le_trans hH₀ hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hHrp : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos hHpos _
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hHrp hM
  have hN₀pos : (0 : ℝ) < N₀ := lt_of_lt_of_le hHrp hN₀
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hA : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (D : ℝ) * Y * M := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Y := by nlinarith
    have : (M : ℝ) ≤ (D : ℝ) * Y * M := by nlinarith
    linarith
  have hc1 : 0 < c := Nat.pos_of_ne_zero hcsq.ne_zero
  have ha1 : 0 < a := Nat.pos_of_ne_zero hasq.ne_zero
  have hS1 : 1 ≤ c * a := Nat.mul_pos hc1 ha1
  have hSsq : Squarefree (c * a) := (Nat.squarefree_mul hca).mpr ⟨hcsq, hasq⟩
  have hSH : Nat.Coprime (c * a) H := Nat.Coprime.mul_left hcH haH
  let ap : ℕ → ℤ := fun p => if p ∣ c then 1 else j₀
  let bp : ℕ → ℤ := fun p => if p ∣ c then 0 else j₁
  have hlineF : ∀ p ∈ (c * a).primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p) := by
    intro p hp ⟨h1, h2⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpc : p ∣ c
    · simp only [ap, hpc, ite_true] at h1
      have : p ∣ 1 := by exact_mod_cast h1
      exact hpp.not_dvd_one this
    · simp only [ap, bp, hpc, ite_false] at h1 h2
      have hpa : p ∣ a :=
        ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
      exact hline p (Nat.mem_primeFactors.mpr ⟨hpp, hpa, hasq.ne_zero⟩) ⟨h1, h2⟩
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hc₁ : (0 : ℝ) ≤ (i : ℝ) / G := by positivity
  have hc₁₂ : (i : ℝ) / G ≤ ((i : ℝ) + 1) / G :=
    div_le_div_of_nonneg_right (by linarith) hGpos.le
  have hc₂ : ((i : ℝ) + 1) / G ≤ 1 := by
    rw [div_le_one hGpos]
    have : i + 1 ≤ G := hi
    exact_mod_cast this
  have h := hF H hH hEven ((D : ℝ) * Y * M) (N₀ : ℝ) hA hN₀ hHDYMN (c * a) hS1 hSsq hSH hcaH
    ap bp hlineF 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) le_rfl (by norm_num) le_rfl
    le_rfl (by norm_num) le_rfl hc₁ hc₁₂ hc₂
  have hAB : (0 : ℝ) < (D : ℝ) * Y * M * N₀ := by positivity
  refine (L7_card_le_of_abs hAB h ?_).trans ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨htH, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd, hgcd, hcx, hax, hr1, hr2⟩ := ht
    have hM1 : 0 < M := Nat.cast_pos.mp hMpos
    have hDYM : 0 < D * Y * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
    have hxpos : 0 < t.2.1 := lt_of_lt_of_le hDYM hx1
    have hxr : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hxpos
    refine ⟨⟨htH, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rw [Nat.ceil_le]
      have : ((D * Y * M : ℕ) : ℝ) ≤ t.2.1 := by exact_mod_cast hx1
      push_cast at this; linarith
    · apply Nat.le_floor
      have : (t.2.1 : ℝ) ≤ ((16 * D * Y * M : ℕ) : ℝ) := by exact_mod_cast hx2
      push_cast at this; linarith
    · rw [Nat.ceil_le]
      have : (N₀ : ℝ) ≤ t.2.2 := by exact_mod_cast hy1
      linarith
    · apply Nat.le_floor
      have : (t.2.2 : ℝ) ≤ ((2 * N₀ : ℕ) : ℝ) := by exact_mod_cast hy2
      push_cast at this; linarith
    · set z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) with hz
      have : NeZero t.2.1 := ⟨hxpos.ne'⟩
      have hyz : (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z := by
        rw [hz, Int.mul_ediv_cancel' hdvd]; ring
      have hcop : Nat.Coprime t.2.1 z.natAbs := by
        rw [Int.gcd_eq_natAbs] at hgcd
        simpa using hgcd
      have hunit : IsUnit ((z : ZMod t.2.1)) := by
        have hic : IsCoprime (t.2.1 : ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
        obtain ⟨u, v, huv⟩ := hic
        apply IsUnit.of_mul_eq_one (v : ZMod t.2.1)
        have := congrArg (fun w : ℤ => (w : ZMod t.2.1)) huv
        push_cast at this
        rw [ZMod.natCast_self, mul_zero, zero_add] at this
        rw [mul_comm]; exact this
      refine ⟨z, hyz, hcop, ((z : ZMod t.2.1)⁻¹).val, ZMod.val_lt _, ?_, ?_, ?_, ?_⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit, sub_self]
      · exact (le_div_iff₀ hxr).mp hr1
      · exact (div_le_iff₀ hxr).mp hr2
      · intro p hp
        by_cases hpc : p ∣ c
        · simp only [ap, bp, hpc, ite_true]
          have : (p : ℤ) ∣ (t.2.1 : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpc hcx)
          simpa using this
        · simp only [ap, bp, hpc, ite_false]
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpa : p ∣ a :=
            ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
          exact dvd_trans (Int.natCast_dvd_natCast.mpr hpa) hax
  · refine mul_le_mul_of_nonneg_left ?_ hAB.le
    refine add_le_add ?_ le_rfl
    have hP := L7_prod_inv_succ_le (c * a) hSsq
    have hP0 : 0 ≤ ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have hcG : ((i : ℝ) + 1) / G - i / G = 1 / G := by field_simp; ring
    rw [hcG]
    have hca_r : ((c * a : ℕ) : ℝ) = (c : ℝ) * a := by push_cast; ring
    rw [hca_r] at hP
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
    have har : (0 : ℝ) < a := by exact_mod_cast ha1
    have hpi0 : 0 < Real.pi ^ 2 := by positivity
    have h6 : 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) ≤ 10 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi0]
      nlinarith [Real.pi_gt_three]
    calc 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) * (1 / (G : ℝ)) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
        ≤ 10 * (1 / (G : ℝ)) * (1 / ((c : ℝ) * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hP hP0 (by positivity)
      _ = 10 / ((G : ℝ) * c * a) := by field_simp


theorem L7_CF_nonneg {H : ℕ} {c₀ C_F : ℝ} (hH : 1 ≤ H) (hcell : CellProp H c₀ C_F) :
    0 ≤ C_F := by
  by_contra hneg0
  have hneg : C_F < 0 := not_le.mp hneg0
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHc : 0 < (H : ℝ) ^ (-c₀) := Real.rpow_pos_of_pos hHpos _
  set δ : ℝ := -C_F * (H : ℝ) ^ (-c₀) with hδ
  have hδpos : 0 < δ := by rw [hδ]; nlinarith
  set G : ℕ := ⌈10 / δ⌉₊ + 1 with hG
  have hG1 : 1 ≤ G := by omega
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
  have hGr : 10 / δ < (G : ℝ) := by
    have := Nat.le_ceil (10 / δ)
    rw [hG]; push_cast; linarith
  have hHrp : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (H : ℝ) := by
    calc (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (H : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = H := Real.rpow_one _
  have h1 := hcell 1 1 H H 1 1 G 0 0 0 le_rfl le_rfl hHrp hHrp (by push_cast; nlinarith)
    squarefree_one squarefree_one (Nat.coprime_one_left 1) (Nat.coprime_one_left H)
    (Nat.coprime_one_left H) (by push_cast; exact Real.one_le_rpow hH1 (by norm_num)) (by simp)
    hG1 (by omega)
  have h10 : 10 / (G : ℝ) < δ := by
    rw [div_lt_iff₀ hGpos]; rw [div_lt_iff₀ hδpos] at hGr; linarith
  have hneg3 : 10 / (G : ℝ) + C_F * (H : ℝ) ^ (-c₀) < 0 := by rw [hδ] at h10; linarith
  have hHH : (0 : ℝ) < (H : ℝ) * H := by positivity
  have hm := mul_neg_of_pos_of_neg hHH hneg3
  push_cast at h1
  simp only [one_mul, mul_one, one_pow] at h1
  have hc0 := le_trans (Nat.cast_nonneg _) h1
  linarith

theorem L7_card_le_of_cover {β : Type*} (s : Finset β) (I : Finset ℕ) (f : β → ℕ) (b : ℝ)
    (hf : ∀ x ∈ s, f x ∈ I) (hb : ∀ i ∈ I, ((s.filter (fun x => f x = i)).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ I.card * b := by
  rw [Finset.card_eq_sum_card_fiberwise hf]
  push_cast
  calc ∑ i ∈ I, ((s.filter (fun x => f x = i)).card : ℝ) ≤ ∑ _i ∈ I, b := Finset.sum_le_sum hb
    _ = I.card * b := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
theorem L7b_j0_sum {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ} {c₀ C_F : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) (hcell : CellProp H c₀ C_F)
    (hM_lo : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ)) (hN₀_lo : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ))
    (hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (hS : ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000)) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    2 * L ^ (1 / 2 - ε / 8) ≤ L →
    ∀ c ∈ C_set, ∀ a ∈ A_Y, ∀ j₁ : ℤ, |j₁| ≤ (G : ℤ) →
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ) ≤
        18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
  intro L B zE J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hL2 c hc a ha j₁ hj₁
  have hJp_card : Jp.card = k := (Finset.mem_powersetCard.mp hJp).2
  obtain ⟨hcIcc, hcprod⟩ := Finset.mem_filter.mp hc
  obtain ⟨haIcc, haprod⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcIcc
  obtain ⟨haY, ha4⟩ := Finset.mem_Icc.mp haIcc
  obtain ⟨hsq_c, hcop_cH, -, -, -⟩ :=
    prodCard_props (m := J + 1) (c := c) (ε := ε) hH hk hJp_card hcprod
  obtain ⟨hsq_a, hcop_aH, -, -, -⟩ := activeProd_props (a := a) hH hε0 hε1 hk hJp haprod
  have hca_nat : c * a ≤ 32 * D * Y ^ 2 := by
    calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
      _ = 32 * D * Y ^ 2 := by ring
  have hca_le : ((c * a : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) :=
    le_trans (by exact_mod_cast hca_nat) hS
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hHDYMN : (H : ℝ) ≤ (D : ℝ) * Y * M * N₀ := by
    have h0 : (0 : ℝ) ≤ (Y : ℝ) * M * N₀ := by positivity
    nlinarith
  have hCF : 0 ≤ C_F := L7_CF_nonneg (by omega) hcell
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
  have hM1 : 0 < M := by
    have : (0 : ℝ) < M :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _) hM_lo
    exact_mod_cast this
  set Bd : ℝ := (D : ℝ) * Y * M * N₀ *
    (10 / ((G : ℝ) * c * a) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) with hBd
  have hBd0 : 0 ≤ Bd :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hCF (by positivity)) (by positivity)))
  let badI : Finset ℕ := (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)
  have hNB : NBc c = badI.card := rfl
  let win : ℕ → ℤ → Prop := fun i j₀ => ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧
    r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r ∧ (j₀ : ℝ) + (j₁ : ℝ) * r ≤ 16
  have key : ∀ j₀ : ℤ,
      (Ncount c a j₁ j₀ : ℝ) ≤ ((badI.filter (fun i => win i j₀)).card : ℝ) * Bd := by
    intro j₀
    by_cases hcond : Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁))
    · refine L7_card_le_of_cover _ _
        (fun t : ℕ × (ℕ × ℕ) => ⌊r_fib t.1 t.2 * (G : ℝ)⌋₊) Bd ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨htmem, -, -, hgood, -, -, -, hw1, hw2⟩ := ht
        have htB := (Finset.mem_product.mp htmem).2
        have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp htB).1).1
        have hxpos : 0 < t.2.1 := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1) hx
        have hxr : (0 : ℝ) < t.2.1 := by exact_mod_cast hxpos
        have : NeZero t.2.1 := ⟨hxpos.ne'⟩
        have hr0 : 0 ≤ r_fib t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr1 : r_fib t.1 t.2 < 1 := by
          show ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ)) < 1
          rw [div_lt_one hxr]
          exact_mod_cast ZMod.val_lt _
        set r := r_fib t.1 t.2 with hr
        have hrG0 : 0 ≤ r * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (⌊r * G⌋₊ : ℝ) ≤ r * G := Nat.floor_le hrG0
        have hfl2 : r * G < ⌊r * G⌋₊ + 1 := Nat.lt_floor_add_one _
        have hiG : ⌊r * G⌋₊ < G := by
          have h' : r * G < G := by nlinarith
          exact (Nat.floor_lt hrG0).mpr h'
        have hlo : (⌊r * G⌋₊ : ℝ) / G ≤ r := by rw [div_le_iff₀ hGpos]; linarith
        have hhi : r ≤ ((⌊r * G⌋₊ : ℝ) + 1) / G := by rw [le_div_iff₀ hGpos]; linarith
        show ⌊r * (G : ℝ)⌋₊ ∈ badI.filter (fun i => win i j₀)
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hiG, r, hlo, hhi, hr0, hr1, hgood⟩, r, hlo, hhi, hw1, hw2⟩
      · intro i hi
        have hiG : i < G :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        refine le_trans ?_ (hcell D Y M N₀ c a G i j₁ j₀ hD1 hY1 hM_lo hN₀_lo hHDYMN hsq_c hsq_a
          (Nat.Coprime.symm hcond.1) hcop_cH hcop_aH hca_le hcond.2 hG1 hiG)
        refine Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨ht1, hti⟩ := ht
        rw [Finset.mem_filter] at ht1
        obtain ⟨htmem, hfib, hcx, -, -, -, hax, -, -⟩ := ht1
        obtain ⟨hf1, hf2⟩ := hfib
        have hr0 : 0 ≤ r_fib t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrG0 : 0 ≤ r_fib t.1 t.2 * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (⌊r_fib t.1 t.2 * G⌋₊ : ℝ) ≤ r_fib t.1 t.2 * G := Nat.floor_le hrG0
        have hfl2 : r_fib t.1 t.2 * G < ⌊r_fib t.1 t.2 * G⌋₊ + 1 := Nat.lt_floor_add_one _
        have hti' : ⌊r_fib t.1 t.2 * (G : ℝ)⌋₊ = i := hti
        rw [hti'] at hfl1 hfl2
        rw [Finset.mem_filter]
        refine ⟨htmem, hf1, hf2, hcx, hax, ?_, ?_⟩
        · show (i : ℝ) / G ≤ r_fib t.1 t.2
          rw [div_le_iff₀ hGpos]; linarith
        · show r_fib t.1 t.2 ≤ ((i : ℝ) + 1) / G
          rw [le_div_iff₀ hGpos]; linarith
    · have h0 : Ncount c a j₁ j₀ = 0 := by
        show (((Finset.range H) ×ˢ B_D).filter _).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t - ⟨-, -, -, h1, h2, -⟩
        exact hcond ⟨h1, h2⟩
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hBd0
  have hswap : ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (badI.filter (fun i => win i j₀)).card =
      ∑ i ∈ badI, ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win i j₀)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ)
      ≤ ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          ((badI.filter (fun i => win i j₀)).card : ℝ) * Bd :=
        Finset.sum_le_sum (fun j₀ _ => key j₀)
    _ = (∑ i ∈ badI, (((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter
          (fun j₀ => win i j₀)).card : ℝ)) * Bd := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast hswap
    _ ≤ (∑ _i ∈ badI, (18 : ℝ)) * Bd := by
        refine mul_le_mul_of_nonneg_right ?_ hBd0
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h6 : ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win i j₀)).card ≤ 18 :=
          L6_j0_count (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) j₁ G i hG1 hj₁
        exact_mod_cast h6
    _ = 18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hNB, hBd]; ring

/-! ### Region L8 -/


open Classical in
theorem L8a_card_facts {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    2 * L ^ (1 / 2 - ε / 8) ≤ L →
      0 < V ∧
      (∀ c ∈ C_set, (Bset c).card ≤ (J + 1) ^ k) ∧
      ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ) ≤ V ∧
      κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 ∧
      (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) ∧
      (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) ∧
      (∀ c ∈ C_set, Squarefree c ∧ Nat.Coprime c H ∧ 1 ≤ c ∧ c ≤ 8 * D * Y) ∧
      (∀ a ∈ A_Y, Squarefree a ∧ Nat.Coprime a H ∧ Y ≤ a ∧ a ≤ 4 * Y) := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hVj hL2
  obtain ⟨_hJp_sub, hJp_card⟩ := Finset.mem_powersetCard.mp hJp
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have h4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hVpos : 0 < V := Finset.prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hVj j hj)
  have hact : ∀ a, isActiveProd a →
      Squarefree a ∧ Nat.Coprime a H ∧ (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp (L ^ (ε / 8)) < (a : ℝ) ∧ (a : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) :=
    fun a ha => activeProd_props hH hε0 hε1 hk hJp ha
  have hexpL : Real.exp (2 * L ^ (1 / 2 - ε / 8)) ≤ (H : ℝ) := by
    calc Real.exp (2 * L ^ (1 / 2 - ε / 8)) ≤ Real.exp L := Real.exp_le_exp.mpr hL2
      _ = (H : ℝ) := Real.exp_log hHpos
  have hBcard : ∀ c ∈ C_set, (Bset c).card ≤ (J + 1) ^ k := by
    intro c hc
    obtain ⟨_hcI, S, hS, hc_eq⟩ := Finset.mem_filter.mp hc
    have hsub : Bset c ⊆
        (Jp.pi S).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2) := by
      intro b hb
      obtain ⟨hbdiv, hbA, _, _⟩ := Finset.mem_filter.mp hb
      have hbc : b ∣ c := (Nat.mem_divisors.mp hbdiv).1
      obtain ⟨_, f, hf, hb_eq⟩ := Finset.mem_filter.mp hbA
      refine Finset.mem_image.mpr ⟨fun j _ => f j, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro j hj
        have hfj := hf j hj
        have hdvd : f j ∣ c := by
          have h1 : f j ∣ ∏ i ∈ Jp, f i := Finset.dvd_prod_of_mem f hj
          rw [← hb_eq] at h1
          exact h1.trans hbc
        rw [hc_eq] at hdvd
        obtain ⟨j', hj', hdvd'⟩ := prime_dvd_finset_prod hfj.1 hdvd
        obtain ⟨p, hp, hdvdp⟩ := prime_dvd_finset_prod hfj.1 hdvd'
        have hpS := (Finset.mem_powersetCard.mp (hS j' hj')).1 hp
        have hpP := (Finset.mem_filter.mp hpS).2
        have hfp : f j = p := (Nat.prime_dvd_prime_iff_eq hfj.1 hpP.1).mp hdvdp
        by_cases hjj : j = j'
        · subst hjj
          rw [hfp]
          exact hp
        · exfalso
          rw [hfp] at hfj
          exact inInt_disjoint hH hjj ⟨hfj.2.2.1, hfj.2.2.2⟩ ⟨hpP.2.2.1, hpP.2.2.2⟩
      · show ∏ j ∈ Jp.attach, f j.1 = b
        rw [Finset.prod_attach Jp f]
        exact hb_eq.symm
    calc (Bset c).card
        ≤ ((Jp.pi S).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (Jp.pi S).card := Finset.card_image_le
      _ = ∏ j ∈ Jp, (S j).card := Finset.card_pi _ _
      _ = ∏ _j ∈ Jp, (J + 1) :=
          Finset.prod_congr rfl fun j hj => (Finset.mem_powersetCard.mp (hS j hj)).2
      _ = (J + 1) ^ k := by rw [Finset.prod_const, hJp_card]
  have hAsum : ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ) ≤ V := by
    have hsub : A_Y ⊆
        (Jp.pi P_j).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2) := by
      intro a ha
      obtain ⟨_, f, hf, ha_eq⟩ := Finset.mem_filter.mp ha
      have hpr := hact a ⟨f, hf, ha_eq⟩
      have ha_pos : 0 < a := Nat.pos_of_ne_zero hpr.1.ne_zero
      refine Finset.mem_image.mpr ⟨fun j _ => f j, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hf j hj).1.one_lt.le, ?_⟩, hf j hj⟩
        have hdvd : f j ∣ a := by
          have h1 : f j ∣ ∏ i ∈ Jp, f i := Finset.dvd_prod_of_mem f hj
          rw [← ha_eq] at h1
          exact h1
        have hle : f j ≤ a := Nat.le_of_dvd ha_pos hdvd
        have hle' : (f j : ℝ) ≤ (H : ℝ) :=
          le_trans (by exact_mod_cast hle) (hpr.2.2.2.2.trans hexpL)
        exact_mod_cast hle'
      · show ∏ j ∈ Jp.attach, f j.1 = a
        rw [Finset.prod_attach Jp f]
        exact ha_eq.symm
    calc ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Jp.pi P_j).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2),
            (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ g ∈ Jp.pi P_j, (1 : ℝ) / ((∏ j ∈ Jp.attach, g j.1 j.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ g ∈ Jp.pi P_j, ∏ j ∈ Jp.attach, (1 : ℝ) / ((g j.1 j.2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Nat.cast_prod]
          simp only [one_div]
          rw [Finset.prod_inv_distrib]
      _ = ∏ j ∈ Jp, ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ) :=
          (Finset.prod_sum Jp P_j (fun _ p => (1 : ℝ) / (p : ℝ))).symm
  have hκ : κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 := by
    have h := prodCard_sum_inv_le (H := H) (k := k) (m := J + 1) (N := 8 * D * Y) (ε := ε)
      hH hJp_card
    have h' : ((Nat.factorial (J + 1) : ℝ) ^ k) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤
        V ^ (J + 1) := h
    have hVp : 0 < V ^ (J + 1) := pow_pos hVpos _
    calc κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)
        = (((Nat.factorial (J + 1) : ℝ) ^ k) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) / V ^ (J + 1) := by
          simp only [κ_J]
          ring
      _ ≤ V ^ (J + 1) / V ^ (J + 1) := by gcongr
      _ = 1 := div_self hVp.ne'
  have hCcard : (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) := by
    have h : C_set.card ≤ 8 * D * Y := by
      calc C_set.card ≤ (Finset.Icc 1 (8 * D * Y)).card := Finset.card_filter_le _ _
        _ = 8 * D * Y := by rw [Nat.card_Icc]; omega
    exact_mod_cast h
  have hAcard : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) := by
    have h : A_Y.card ≤ 4 * Y := by
      calc A_Y.card ≤ (Finset.Icc Y (4 * Y)).card := Finset.card_filter_le _ _
        _ = 4 * Y + 1 - Y := Nat.card_Icc _ _
        _ ≤ 4 * Y := by omega
    exact_mod_cast h
  have hCprops : ∀ c ∈ C_set, Squarefree c ∧ Nat.Coprime c H ∧ 1 ≤ c ∧ c ≤ 8 * D * Y := by
    intro c hc
    obtain ⟨hcI, hcP⟩ := Finset.mem_filter.mp hc
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hcI
    obtain ⟨hsq, hcop, _⟩ := prodCard_props (H := H) (k := k) (m := J + 1) (c := c) (ε := ε)
      hH hk hJp_card hcP
    exact ⟨hsq, hcop, h1, h2⟩
  have hAprops : ∀ a ∈ A_Y, Squarefree a ∧ Nat.Coprime a H ∧ Y ≤ a ∧ a ≤ 4 * Y := by
    intro a ha
    obtain ⟨haI, haP⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hsq, hcop, _⟩ := hact a haP
    exact ⟨hsq, hcop, h1, h2⟩
  exact ⟨hVpos, hBcard, hAsum, hκ, hCcard, hAcard, hCprops, hAprops⟩

theorem L8_aux_sum (C : Finset ℕ) (Bs : ℕ → Finset ℕ) (A : Finset ℕ)
    (inner : ℕ → ℕ → ℕ → ℝ) (κ Kb NB X G V P Q D Y CF Z Hc : ℝ)
    (hκ0 : 0 ≤ κ) (hKb0 : 0 ≤ Kb) (hNB0 : 0 ≤ NB) (hX0 : 0 ≤ X) (hG0 : 0 < G) (hV0 : 0 < V)
    (hQ0 : 0 ≤ Q) (hD0 : 0 ≤ D) (hY0 : 0 ≤ Y) (hE0 : 0 ≤ CF * Z * Hc)
    (hCpos : ∀ c ∈ C, (0 : ℝ) < (c : ℝ)) (hApos : ∀ a ∈ A, (0 : ℝ) < (a : ℝ))
    (hinner : ∀ c ∈ C, ∀ b ∈ Bs c, ∀ a ∈ A,
      inner c b a ≤ Kb * 18 * NB * X * (10 / (G * (c : ℝ) * (a : ℝ)) + CF * Z * Hc))
    (hBs : ∀ c ∈ C, ((Bs c).card : ℝ) ≤ Q)
    (hAsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ V)
    (hκsum : κ * ∑ c ∈ C, (1 : ℝ) / (c : ℝ) ≤ 1)
    (hCc : (C.card : ℝ) ≤ 8 * D * Y) (hAc : (A.card : ℝ) ≤ 4 * Y)
    (hKbQ : Kb * Q = P / V) :
    κ * ∑ c ∈ C, ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a ≤
      X * (180 * P * (NB / G) + κ * (32 * D * Y ^ 2) * P / V * 18 * NB * CF * Z * Hc) := by
  have hW0 : 0 ≤ Kb * 18 * NB * X := by positivity
  have hWE : 0 ≤ Kb * 18 * NB * X * (CF * Z * Hc) := mul_nonneg hW0 hE0
  have hcb : ∀ c ∈ C, ∀ b ∈ Bs c, ∑ a ∈ A, inner c b a ≤
      Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
        4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)) := by
    intro c hc b hb
    have hc0 := hCpos c hc
    have hc1 : 0 ≤ Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) := by positivity
    calc ∑ a ∈ A, inner c b a
        ≤ ∑ a ∈ A, (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * (1 / (a : ℝ)) +
            Kb * 18 * NB * X * (CF * Z * Hc)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          refine (hinner c hc b hb a ha).trans (le_of_eq ?_)
          ring
      _ = Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) +
            (A.card : ℝ) * (Kb * 18 * NB * X * (CF * Z * Hc)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)) := by
          gcongr
  have hc_sum : ∀ c ∈ C, ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a ≤
      Q * (Kb * 18 * NB * X * 10 / G * V) * (1 / (c : ℝ)) +
        Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by
    intro c hc
    have hc0 := hCpos c hc
    have hT0 : 0 ≤ Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
        4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)) := by positivity
    calc ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a
        ≤ ∑ b ∈ Bs c, (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) :=
          Finset.sum_le_sum fun b hb => hcb c hc b hb
      _ = ((Bs c).card : ℝ) * (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) :=
          mul_le_mul_of_nonneg_right (hBs c hc) hT0
      _ = Q * (Kb * 18 * NB * X * 10 / G * V) * (1 / (c : ℝ)) +
            Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by ring
  have hQ1 : 0 ≤ Q * (Kb * 18 * NB * X * 10 / G * V) := by positivity
  have hQ2 : 0 ≤ Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by positivity
  have hKbQV : Kb * Q * V = P := by
    rw [hKbQ]
    field_simp
  calc κ * ∑ c ∈ C, ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a
      ≤ κ * ∑ c ∈ C, (Q * (Kb * 18 * NB * X * 10 / G * V) * (1 / (c : ℝ)) +
          Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc_sum) hκ0
    _ = Q * (Kb * 18 * NB * X * 10 / G * V) * (κ * ∑ c ∈ C, (1 : ℝ) / (c : ℝ)) +
          κ * (C.card : ℝ) * (Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Q * (Kb * 18 * NB * X * 10 / G * V) * 1 +
          κ * (8 * D * Y) * (Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)))) := by
        gcongr
    _ = (Kb * Q * V) * (180 * NB * X / G) +
          κ * (32 * D * Y ^ 2) * (Kb * Q) * (18 * NB * X * (CF * Z * Hc)) := by
        ring
    _ = P * (180 * NB * X / G) +
          κ * (32 * D * Y ^ 2) * (P / V) * (18 * NB * X * (CF * Z * Hc)) := by
        rw [hKbQV, hKbQ]
    _ = X * (180 * P * (NB / G) + κ * (32 * D * Y ^ 2) * P / V * 18 * NB * CF * Z * Hc) := by
        ring

open Classical in
theorem L8_sum {H k : ℕ} {ε A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ} {c₀ C_F : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hA₀ : 0 < A₀)
    (hc₀ : 0 < c₀) (hC_F : 0 < C_F) (hcell : CellProp H c₀ C_F)
    (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hG1 : 1 ≤ G)
    (hM_lo : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ)) (hN₀_lo : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ))
    (hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) :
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
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    Jp ∈ (Finset.range B).powersetCard k →
    (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    2 * L ^ (1 / 2 - ε / 8) ≤ L →
    (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
    ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) →
    ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) →
      RS ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * PhiB H k J Y D G ε A₀ c₀ C_F V κ_J := by
  intro L B z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hsp hVj hL2 hYexp hG hS
  have h8a := L8a_card_facts (H := H) (k := k) (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH hε0 hε1 hk hY1 hD1 hJp hVj hL2
  have hVpos : 0 < V := h8a.1
  have hBcard : ∀ c ∈ C_set, (Bset c).card ≤ (J + 1) ^ k := h8a.2.1
  have hAsum : ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ) ≤ V := h8a.2.2.1
  have hκsum : κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 := h8a.2.2.2.1
  have hCcard : (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) := h8a.2.2.2.2.1
  have hAcard : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) := h8a.2.2.2.2.2.1
  have hCprops : ∀ c ∈ C_set, Squarefree c ∧ Nat.Coprime c H ∧ 1 ≤ c ∧ c ≤ 8 * D * Y :=
    h8a.2.2.2.2.2.2.1
  have hAprops : ∀ a ∈ A_Y, Squarefree a ∧ Nat.Coprime a H ∧ Y ≤ a ∧ a ≤ 4 * Y :=
    h8a.2.2.2.2.2.2.2
  have h3 : ∀ b a : ℕ, ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) :=
    L3c_sum_kb (H := H) (k := k) (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ)
      (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
      (D := D) (G := G) hA₀ hH hY1 hVpos
  have h5 : ∀ c ∈ C_set, (NBc c : ℝ) ≤ NBmaxB H k J Y D G ε :=
    L5_bad_cells (H := H) (k := k) (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ)
      (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
      (D := D) (G := G) hH hε0 hε1 hk hY1 hD1 hG1 hJp hsp hVj hL2 hYexp
  have h7 : ∀ c ∈ C_set, ∀ a ∈ A_Y, ∀ j₁ : ℤ, |j₁| ≤ (G : ℤ) →
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ) ≤
        18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
            C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) :=
    L7b_j0_sum (H := H) (k := k) (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ)
      (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
      (D := D) (G := G) hH hε0 hε1 hk hY1 hD1 hG1 hcell hM_lo hN₀_lo hHYMN hS hJp hL2
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLA : (0 : ℝ) ≤ L ^ (3 * A₀) := Real.rpow_nonneg hLpos.le _
  have hNB0 : 0 ≤ NBmaxB H k J Y D G ε := by
    unfold NBmaxB
    positivity
  have hX0 : (0 : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hG0 : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hκ0 : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hQ0 : (0 : ℝ) < ((J + 1 : ℝ) ^ k) := by positivity
  have hKb0 : 0 ≤ (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) := by positivity
  have hKbQ : (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * ((J + 1 : ℝ) ^ k) =
      (1 + 176 * L ^ (3 * A₀)) / V := by
    field_simp
  have hGn : 10 * D * Y ≤ G := by exact_mod_cast hG
  have hHc0 : (0 : ℝ) ≤ (H : ℝ) ^ (-c₀) := by positivity
  have hE0 : 0 ≤ C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := by positivity
  have hCpos : ∀ c ∈ C_set, (0 : ℝ) < (c : ℝ) := by
    intro c hc
    have h1 := (hCprops c hc).2.2.1
    exact_mod_cast h1
  have hApos : ∀ a ∈ A_Y, (0 : ℝ) < (a : ℝ) := by
    intro a ha
    have h1 := (hAprops a ha).2.2.1
    have h2 : 1 ≤ a := le_trans hY1 h1
    exact_mod_cast h2
  have hBs : ∀ c ∈ C_set, ((Bset c).card : ℝ) ≤ ((J + 1 : ℝ) ^ k) := by
    intro c hc
    have h1 := hBcard c hc
    exact_mod_cast h1
  have hinner : ∀ c ∈ C_set, ∀ b ∈ Bset c, ∀ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NBmaxB H k J Y D G ε *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by
    intro c hc b hb a ha
    have hc8 := (hCprops c hc).2.2.2
    have ha4 := (hAprops a ha).2.2.2
    have hc0 := hCpos c hc
    have ha0 := hApos a ha
    have hlt2D : c / b < 2 * D := (Finset.mem_filter.mp hb).2.2.2
    have hca : ((c * a : ℕ) : ℝ) ^ 5 ≤ (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 := by
      have h1 : c * a ≤ 32 * D * Y ^ 2 := by
        calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
          _ = 32 * D * Y ^ 2 := by ring
      have h2 : ((c * a : ℕ) : ℝ) ≤ 32 * (D : ℝ) * (Y : ℝ) ^ 2 := by exact_mod_cast h1
      exact pow_le_pow_left₀ (by positivity) h2 5
    have hb1 : (0 : ℝ) ≤ 10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
        C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) := by positivity
    have hb2 : 10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) ≤
        10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := by
      have h1 := mul_le_mul_of_nonneg_left hca hC_F.le
      have h2 := mul_le_mul_of_nonneg_right h1 hHc0
      linarith
    have hb3 : (0 : ℝ) ≤ 10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
        C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := le_trans hb1 hb2
    have hNBX : (0 : ℝ) ≤ 18 * NBmaxB H k J Y D G ε * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hNB0) hX0
    calc ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
          ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
        = ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
              (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            (18 * NBmaxB H k J Y D G ε * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hkb0 : 0 ≤ kb b a m := by
            show 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
              ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
            have hif : (0 : ℝ) ≤ (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hkb0
          have hm' := Finset.mem_Icc.mp hm
          have hmabs : |m| ≤ 5 * (Y : ℤ) := abs_le.mpr ⟨hm'.1, hm'.2⟩
          have hd : ((c / b : ℕ) : ℤ) ≤ 2 * (D : ℤ) := by exact_mod_cast hlt2D.le
          have hj1 : |((c / b : ℕ) : ℤ) * m| ≤ (G : ℤ) := by
            rw [abs_mul, Nat.abs_cast]
            calc ((c / b : ℕ) : ℤ) * |m| ≤ (2 * (D : ℤ)) * (5 * (Y : ℤ)) :=
                  mul_le_mul hd hmabs (abs_nonneg _) (by positivity)
              _ = ((10 * D * Y : ℕ) : ℤ) := by push_cast; ring
              _ ≤ (G : ℤ) := by exact_mod_cast hGn
          refine (h7 c hc a ha _ hj1).trans ?_
          have hNBc := h5 c hc
          calc 18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))
              ≤ 18 * NBmaxB H k J Y D G ε * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
                refine mul_le_mul_of_nonneg_right ?_ hb1
                refine mul_le_mul_of_nonneg_right ?_ hX0
                linarith
            _ ≤ 18 * NBmaxB H k J Y D G ε * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                  C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) :=
                mul_le_mul_of_nonneg_left hb2 hNBX
      _ = (∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m) *
            (18 * NBmaxB H k J Y D G ε * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          rw [Finset.sum_mul]
      _ ≤ (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) *
            (18 * NBmaxB H k J Y D G ε * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) :=
          mul_le_mul_of_nonneg_right (h3 b a) (mul_nonneg hNBX hb3)
      _ = (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NBmaxB H k J Y D G ε *
            ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
            (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
              C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by ring
  have key := L8_aux_sum C_set Bset A_Y
    (fun c b a => ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ))
    κ_J ((1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V)) (NBmaxB H k J Y D G ε)
    ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) (G : ℝ) V (1 + 176 * L ^ (3 * A₀))
    ((J + 1 : ℝ) ^ k) (D : ℝ) (Y : ℝ) C_F ((32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5) ((H : ℝ) ^ (-c₀))
    hκ0 hKb0 hNB0 hX0 hG0 hVpos hQ0.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE0
    hCpos hApos hinner hBs hAsum hκsum hCcard hAcard hKbQ
  exact key

/-! ### Region L9 -/

theorem L9_of_eventually {P : ℝ → Prop} (h : ∀ᶠ L in Filter.atTop, P L) :
    ∃ H₉ : ℕ, 4 ≤ H₉ ∧ ∀ H : ℕ, H₉ ≤ H → P (Real.log (H : ℝ)) := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 4 ⌈Real.exp L₀⌉₊, le_max_left _ _, fun H hH => hL₀ _ ?_⟩
  have h1 : Real.exp L₀ ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hH)
  have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1
  exact (Real.le_log_iff_exp_le hHpos).2 h1

theorem L9_ev_small (C p a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in Filter.atTop, C * (L ^ p * Real.exp (-b * L ^ a)) ≤ 1 / 2 := by
  have h1 : Filter.Tendsto (fun L : ℝ => L ^ a) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop ha
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / a) b hb).comp h1).const_mul C
  rw [mul_zero] at h2
  have h4 := (tendsto_order.1 h2).2 (1 / 2) (by norm_num)
  filter_upwards [h4, Filter.eventually_gt_atTop 0] with L hL hL0
  have hL' : C * ((L ^ a) ^ (p / a) * Real.exp (-b * L ^ a)) < 1 / 2 := hL
  rw [← Real.rpow_mul hL0.le, mul_div_cancel₀ _ ha.ne'] at hL'
  exact hL'.le

theorem L9_phi_alg {P Q G X W κ V S Hm Hc E1 E2 CF e18 eK eS : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hHc1 : 1 ≤ Hc) (hHcG : Hc ≤ G) (hG2 : G ≤ Hc + 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1030 * Q * E1) (hX2 : X ≤ 1030 * Q)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 100 * Q * e18) (he18 : 1 ≤ e18) (he18E : e18 ≤ Hc * E2)
    (hHm : Hm * (Hc * Hc) = 1) (hκ : 0 ≤ κ) (hV : 0 < V) (hκV : κ / V ≤ eK)
    (hS0 : 0 ≤ S) (hS : S ≤ eS) (hCF : 0 ≤ CF) (hE2 : 0 ≤ E2)
    (hprod : eK * eS ^ 6 * e18 ≤ Hc * E2) :
    180 * P * ((G * X + W) / G) + κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm ≤
      P * Q * (185400 * E1 + (18000 + 38880 * CF) * E2) := by
  have hHc0 : 0 < Hc := by linarith
  have hG0 : 0 < G := by linarith
  have hHcc : 0 < Hc * Hc := mul_pos hHc0 hHc0
  have hHm' : Hm = 1 / (Hc * Hc) := by
    rw [eq_div_iff hHcc.ne']; exact hHm
  have hHm0 : 0 ≤ Hm := by rw [hHm']; positivity
  have he180 : 0 ≤ e18 := by linarith
  -- first term
  have h1 : (G * X + W) / G ≤ 1030 * Q * E1 + 100 * Q * E2 := by
    have hWG : W / G ≤ 100 * Q * E2 := by
      rw [div_le_iff₀ hG0]
      calc W ≤ 100 * Q * e18 := hW1
        _ ≤ 100 * Q * (Hc * E2) := by gcongr
        _ ≤ 100 * Q * (G * E2) := by gcongr
        _ = 100 * Q * E2 * G := by ring
    have hsplit : (G * X + W) / G = X + W / G := by
      rw [add_div, mul_div_cancel_left₀ _ hG0.ne']
    rw [hsplit]; linarith
  -- NB * Hm
  have h2 : (G * X + W) * Hm ≤ 2160 * Q * e18 / Hc := by
    have hGX : G * X ≤ (Hc + 1) * (1030 * Q) := mul_le_mul hG2 hX2 hX0 (by linarith)
    have ha : Q ≤ Q * Hc := le_mul_of_one_le_right hQ hHc1
    have hb : Q * Hc ≤ Q * Hc * e18 := le_mul_of_one_le_right (mul_nonneg hQ hHc0.le) he18
    have hc : Q * e18 ≤ Q * e18 * Hc := le_mul_of_one_le_right (mul_nonneg hQ he180) hHc1
    have hNB' : G * X + W ≤ 2160 * Q * e18 * Hc := by nlinarith
    rw [hHm', mul_one_div, div_le_div_iff₀ hHcc hHc0]
    calc (G * X + W) * Hc ≤ (2160 * Q * e18 * Hc) * Hc := mul_le_mul_of_nonneg_right hNB' hHc0.le
      _ = 2160 * Q * e18 * (Hc * Hc) := by ring
  -- second term
  have h3 : κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm ≤ 38880 * CF * P * Q * E2 := by
    have hrw : κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm =
        18 * CF * P * (κ / V) * S ^ 6 * ((G * X + W) * Hm) := by ring
    have hS6 : S ^ 6 ≤ eS ^ 6 := pow_le_pow_left₀ hS0 hS 6
    have heK0 : 0 ≤ eK := le_trans (div_nonneg hκ hV.le) hκV
    have hNBH0 : 0 ≤ (G * X + W) * Hm := by positivity
    rw [hrw]
    calc 18 * CF * P * (κ / V) * S ^ 6 * ((G * X + W) * Hm)
        ≤ 18 * CF * P * eK * eS ^ 6 * (2160 * Q * e18 / Hc) := by gcongr
      _ = 38880 * CF * P * Q * (eK * eS ^ 6 * e18) / Hc := by ring
      _ ≤ 38880 * CF * P * Q * (Hc * E2) / Hc := by gcongr 38880 * CF * P * Q * ?_ / Hc
      _ = 38880 * CF * P * Q * E2 := by field_simp
  calc 180 * P * ((G * X + W) / G) + κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm
      ≤ 180 * P * (1030 * Q * E1 + 100 * Q * E2) + 38880 * CF * P * Q * E2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
    _ = P * Q * (185400 * E1 + (18000 + 38880 * CF) * E2) := by ring

-- Choice of H₀: all numeric side conditions and the final smallness of PhiB.
set_option maxHeartbeats 1000000 in
theorem L9_choose {ε A₀ C_β E c₀ C_F : ℝ} {k : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA₀ : 0 < A₀)
    (hk : 1 ≤ k) (hCβ : 0 < C_β) (hE : 0 < E) (hc₀ : 0 < c₀) (hC_F : 0 < C_F) :
    ∃ H₉ : ℕ, 4 ≤ H₉ ∧ ∀ H : ℕ, H₉ ≤ H →
      let L := Real.log (H : ℝ)
      let J := ⌊L ^ (ε / 16)⌋₊
      40 ≤ L ^ (ε / 8) ∧ 2 * L ^ (1 / 2 - ε / 8) ≤ L ∧
      2 * L * Real.exp (-(L ^ (ε / 8))) ≤ 1 / 120 ∧
      ∀ Y D : ℕ, 1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
        (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) → 1 ≤ D → D ≤ (4 * Y) ^ (2 * J) →
        ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) ∧
        ((10 * D * Y : ℕ) : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) ∧
        ∀ (G : ℕ) (V κ : ℝ), (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) → (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 →
          ((1 : ℝ) / 30) ^ k ≤ V → 0 ≤ κ →
          κ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1)) →
          2 * (L ^ C_β) ^ 2 * PhiB H k J Y D G ε A₀ c₀ C_F V κ ≤ 1 / L ^ E := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 17 * (k : ℝ) + 96 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 2 * C_β + 3 * A₀ + 2 * (k : ℝ) + E := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀def⟩ : ∃ R₀ : ℝ, R₀ = 130000 + 22 / c₀ + 4 * K / c₀ := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 2 * 177 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * 185400 :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ,
      C₂ = 2 * 177 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * (18000 + 38880 * C_F) := ⟨_, rfl⟩
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      1 ≤ L ∧ 40 ≤ L ^ (ε / 8) ∧ R₀ ≤ L ^ ((1 : ℝ) / 2) ∧
      480 * (L ^ (1 : ℝ) * Real.exp (-1 * L ^ (ε / 8))) ≤ 1 / 2 ∧
      C₁ * (L ^ p * Real.exp (-(5 / 28) * L ^ (ε / 8))) ≤ 1 / 2 ∧
      C₂ * (L ^ p * Real.exp (-(c₀ / 4) * L ^ (1 : ℝ))) ≤ 1 / 2 := by
    have e1 := Filter.eventually_ge_atTop (1 : ℝ)
    have e2 := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 8)).eventually_ge_atTop 40
    have e3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop R₀
    have e4 := L9_ev_small 480 1 (ε / 8) 1 (by positivity) one_pos
    have e5 := L9_ev_small C₁ p (ε / 8) (5 / 28) (by positivity) (by norm_num)
    have e6 := L9_ev_small C₂ p 1 (c₀ / 4) one_pos (by positivity)
    filter_upwards [e1, e2, e3, e4, e5, e6] with L h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨H₉, hH₉4, hall⟩ := L9_of_eventually hev
  refine ⟨H₉, hH₉4, fun H hH => ?_⟩
  obtain ⟨hL1, hT40, hR, hexpT, hmain, herr⟩ := hall H hH
  clear hall hev
  rw [Real.rpow_one, neg_one_mul] at hexpT
  rw [Real.rpow_one] at herr
  have hH4 : 4 ≤ H := hH₉4.trans hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 (by omega)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  dsimp only
  unfold PhiB NBmaxB
  set L := Real.log (H : ℝ) with hLdef
  set J := ⌊L ^ (ε / 16)⌋₊ with hJdef
  set T := L ^ (ε / 8) with hTdef
  set r := L ^ ((1 : ℝ) / 2) with hrdef
  have hL0 : 0 < L := by linarith
  have hJ16 : (J : ℝ) ≤ L ^ (ε / 16) := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  clear_value L J T r
  have hrr : r * r = L := by
    rw [hrdef, ← Real.rpow_add hL0]; norm_num
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hR0 : 0 ≤ 22 / c₀ := by positivity
  have hR1 : 0 ≤ 4 * K / c₀ := by positivity
  have hr130 : 130000 ≤ r := by linarith
  have hr22 : 22 / c₀ ≤ r := by linarith
  have hr4K : 4 * K / c₀ ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hs_le : L ^ (1 / 2 - ε / 8) ≤ r := by
    rw [hrdef]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hs0 : 0 ≤ L ^ (1 / 2 - ε / 8) := Real.rpow_nonneg hL0.le _
  have hT0 : 0 ≤ T := by linarith
  have hTr : T ≤ r := by
    rw [hrdef, hTdef]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hr1 : r ≤ r * r := le_mul_of_one_le_right hr0 (by linarith)
  have h2r : 2 * r ≤ r * r := mul_le_mul_of_nonneg_right (by linarith) hr0
  refine ⟨hT40, ?_, ?_, ?_⟩
  · linarith
  · linarith
  intro Y D hY1 hYlo hYhi hD1 hDhi
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.2 hY1
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJr : (J : ℝ) ≤ r := by
    rw [hrdef]; exact hJ16.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hJs : (J : ℝ) * L ^ (1 / 2 - ε / 8) ≤ r := by
    calc (J : ℝ) * L ^ (1 / 2 - ε / 8) ≤ L ^ (ε / 16) * L ^ (1 / 2 - ε / 8) :=
          mul_le_mul_of_nonneg_right hJ16 hs0
      _ = L ^ (ε / 16 + (1 / 2 - ε / 8)) := (Real.rpow_add hL0 _ _).symm
      _ ≤ r := by rw [hrdef]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hJsq : (J : ℝ) * J ≤ r := by
    calc (J : ℝ) * J ≤ L ^ (ε / 16) * L ^ (ε / 16) :=
          mul_le_mul hJ16 hJ16 hJ0 (Real.rpow_nonneg hL0.le _)
      _ = L ^ (ε / 16 + ε / 16) := (Real.rpow_add hL0 _ _).symm
      _ ≤ r := by rw [hrdef]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2); nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).2 hexp2
  have hlogY : Real.log Y ≤ 2 * L ^ (1 / 2 - ε / 8) := (Real.log_le_iff_le_exp hYpos).2 hYhi
  have hlogD : Real.log D ≤ 8 * r := by
    have h1 : (D : ℝ) ≤ (4 * (Y : ℝ)) ^ (2 * J) := by exact_mod_cast hDhi
    have h2 : Real.log D ≤ Real.log ((4 * (Y : ℝ)) ^ (2 * J)) := Real.log_le_log hDpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at h2
    push_cast at h2
    have ha : (J : ℝ) * Real.log 4 ≤ (J : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 hJ0
    have hb : (J : ℝ) * Real.log Y ≤ (J : ℝ) * (2 * L ^ (1 / 2 - ε / 8)) :=
      mul_le_mul_of_nonneg_left hlogY hJ0
    linarith
  have hDexp : (D : ℝ) ≤ Real.exp (8 * r) := (Real.log_le_iff_le_exp hDpos).1 hlogD
  have hYexp : (Y : ℝ) ≤ Real.exp (2 * r) := hYhi.trans (Real.exp_le_exp.2 (by linarith))
  have hexpr : (32 : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hexpr10 : (10 : ℝ) ≤ Real.exp r := by linarith
  have hS : (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp (13 * r) := by
    calc (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) ^ 2 := by
          gcongr
      _ = Real.exp (13 * r) := by
          rw [show (13 : ℝ) * r = r + 8 * r + (2 * r + 2 * r) by ring, Real.exp_add,
            Real.exp_add, Real.exp_add]; ring
  have h10 : (10 : ℝ) * D * Y ≤ Real.exp (11 * r) := by
    calc (10 : ℝ) * D * Y ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) := by gcongr
      _ = Real.exp (11 * r) := by
          rw [show (11 : ℝ) * r = r + 8 * r + 2 * r by ring, Real.exp_add, Real.exp_add]
  have hHrpow : ∀ x : ℝ, (H : ℝ) ^ x = Real.exp (L * x) := by
    intro x; rw [hLdef]; exact Real.rpow_def_of_pos hHpos x
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [hHrpow]
    refine hS.trans (Real.exp_le_exp.2 ?_)
    have h13 : 130000 * r ≤ r * r := mul_le_mul_of_nonneg_right hr130 hr0
    rw [← hrr]
    linarith
  · push_cast
    rw [hHrpow]
    refine h10.trans (Real.exp_le_exp.2 ?_)
    have h22 : 22 ≤ c₀ * r := by rwa [div_le_iff₀ hc₀, mul_comm] at hr22
    have h22' : 22 * r ≤ c₀ * r * r := mul_le_mul_of_nonneg_right h22 hr0
    rw [← hrr]
    linarith
  intro G V κ hGlo hGhi hV hκ0 hκ
  set Hc := (H : ℝ) ^ (c₀ / 2) with hHcdef
  have hHc1 : 1 ≤ Hc := by rw [hHcdef]; exact Real.one_le_rpow hH1 (by linarith)
  clear_value Hc
  have hHm : (H : ℝ) ^ (-c₀) * (Hc * Hc) = 1 := by
    rw [hHcdef, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos,
      show -c₀ + (c₀ / 2 + c₀ / 2) = 0 by ring, Real.rpow_zero]
  set E1 := Real.exp (-(5 / 28) * T) with hE1def
  set E2 := Real.exp (-(c₀ / 4) * L) with hE2def
  have hE1pos : 0 < E1 := by rw [hE1def]; exact Real.exp_pos _
  have hE2pos : 0 < E2 := by rw [hE2def]; exact Real.exp_pos _
  clear_value E1 E2
  have hE1le : E1 ≤ 1 := by
    rw [hE1def]; exact Real.exp_le_one_iff.2 (by linarith)
  have hKr : K * r ≤ c₀ * L / 4 := by
    have h4K : 4 * K ≤ r * c₀ := (div_le_iff₀ hc₀).1 hr4K
    have h4K' : 4 * K * r ≤ r * c₀ * r := mul_le_mul_of_nonneg_right h4K hr0
    rw [← hrr]; linarith
  have hKexp : Real.exp (K * r) ≤ Hc * E2 := by
    rw [hHcdef, hHrpow, hE2def, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hinvV : 1 / V ≤ (30 : ℝ) ^ k := by
    rw [div_le_iff₀ hVpos]
    calc (1 : ℝ) = 30 ^ k * (1 / 30) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 30 ^ k * V := by gcongr
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h30 : (30 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc (30 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
  have hfac : (Nat.factorial (J + 1) : ℝ) ≤ Real.exp (J : ℝ) ^ (J + 1) := by
    calc (Nat.factorial (J + 1) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le_pow (J + 1)
      _ = ((J : ℝ) + 1) ^ (J + 1) := by push_cast; ring
      _ ≤ Real.exp (J : ℝ) ^ (J + 1) := by
          gcongr; linarith [Real.add_one_le_exp (J : ℝ)]
  have hκV : κ / V ≤ Real.exp (17 * (k : ℝ) * r) := by
    have hinvV0 : 0 ≤ 1 / V := (one_div_pos.2 hVpos).le
    calc κ / V = κ * (1 / V) := by ring
      _ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k / V ^ (J + 1)) * (1 / V) :=
          mul_le_mul_of_nonneg_right hκ hinvV0
      _ = (Nat.factorial (J + 1) : ℝ) ^ k * (1 / V) ^ (J + 1 + 1) := by
          rw [one_div_pow, mul_one_div, mul_one_div, div_div, ← pow_succ]
      _ ≤ (Real.exp (J : ℝ) ^ (J + 1)) ^ k * ((30 : ℝ) ^ k) ^ (J + 1 + 1) := by gcongr
      _ ≤ (Real.exp (J : ℝ) ^ (J + 1)) ^ k * (Real.exp 5 ^ k) ^ (J + 1 + 1) := by gcongr
      _ = Real.exp ((k : ℝ) * ((J : ℝ) * ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2))) := by
          rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ Real.exp (17 * (k : ℝ) * r) := by
          apply Real.exp_le_exp.2
          have hq : (J : ℝ) * ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2) ≤ 17 * r := by linarith
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left hq hk0
          linarith
  have hP0 : 0 ≤ 1 + 176 * L ^ (3 * A₀) := by positivity
  have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by linarith)
  have hP177 : 1 + 176 * L ^ (3 * A₀) ≤ 177 * L ^ (3 * A₀) := by linarith
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
  have hQ0 : 0 ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) := by positivity
  have hJk : ((J : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) := by
    have h1 : ((J : ℝ) + 1) ^ k ≤ ((J : ℝ) + 1) ^ (2 * k) := pow_le_pow_right₀ hJ1 (by omega)
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 : ((J : ℝ) + 1) ^ (2 * k) ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hYhalf : (Y : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 * E1 := by
    have hlogY_lo : T - 2 ≤ Real.log Y := by
      rw [Real.le_log_iff_exp_le hYpos]
      calc Real.exp (T - 2) = Real.exp T / Real.exp 2 := Real.exp_sub T 2
        _ ≤ Real.exp T / 4 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hexp2
        _ ≤ Y := hYlo
    rw [Real.rpow_def_of_pos hYpos, hE1def]
    calc Real.exp (Real.log Y * (-(1 : ℝ) / 2)) ≤ Real.exp (1 + (-(5 / 28) * T)) := by
          apply Real.exp_le_exp.2; linarith
      _ = Real.exp 1 * Real.exp (-(5 / 28) * T) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(5 / 28) * T) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith [Real.exp_one_lt_d9]
  have hX0 : 0 ≤ 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 := by positivity
  have hX1 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 ≤
      1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * E1 := by
    have h1 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) ≤
        10 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * (3 * E1) := by gcongr
    linarith
  have hX2 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 ≤
      1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) := by
    have h1 : 1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * E1 ≤
        1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * 1 := by gcongr
    linarith
  have hW0 : 0 ≤ 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * r) := by
    positivity
  have hW1 : 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * r) ≤
      100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * Real.exp (18 * r) := by
    have h1 : (D : ℝ) * Real.exp (10 * r) ≤ Real.exp (18 * r) := by
      calc (D : ℝ) * Real.exp (10 * r) ≤ Real.exp (8 * r) * Real.exp (10 * r) := by gcongr
        _ = Real.exp (18 * r) := by rw [← Real.exp_add]; ring_nf
    calc 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * r) =
          100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * ((D : ℝ) * Real.exp (10 * r)) := by
          ring
      _ ≤ 100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * Real.exp (18 * r) := by gcongr
  have he18 : 1 ≤ Real.exp (18 * r) := Real.one_le_exp (by positivity)
  have hK18 : 18 * r ≤ K * r := by
    have h18 : (18 : ℝ) ≤ K := by
      rw [hKdef]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
    exact mul_le_mul_of_nonneg_right h18 hr0
  have he18E : Real.exp (18 * r) ≤ Hc * E2 := (Real.exp_le_exp.2 hK18).trans hKexp
  have hprod : Real.exp (17 * (k : ℝ) * r) * Real.exp (13 * r) ^ 6 * Real.exp (18 * r) ≤
      Hc * E2 := by
    have h1 : Real.exp (17 * (k : ℝ) * r) * Real.exp (13 * r) ^ 6 * Real.exp (18 * r) =
        Real.exp (K * r) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hKdef]; congr 1; push_cast; ring
    rw [h1]; exact hKexp
  have hPhi := L9_phi_alg (P := 1 + 176 * L ^ (3 * A₀))
    (Q := (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) (G := (G : ℝ)) (κ := κ) (V := V)
    (S := 32 * (D : ℝ) * (Y : ℝ) ^ 2) (Hm := (H : ℝ) ^ (-c₀)) (Hc := Hc) (E1 := E1) (E2 := E2)
    (CF := C_F) (e18 := Real.exp (18 * r)) (eK := Real.exp (17 * (k : ℝ) * r))
    (eS := Real.exp (13 * r)) hP0 hQ0 hHc1 hGlo hGhi hX0 hX1 hX2 hW0 hW1 he18 he18E hHm hκ0
    hVpos hκV (by positivity) hS hC_F.le hE2pos.le hprod
  have hLE : 0 < L ^ E := Real.rpow_pos_of_pos hL0 E
  rw [le_div_iff₀ hLE]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhi (by positivity))
    hLE.le) ?_
  have hJ1L : (J : ℝ) + 1 ≤ 2 * L := by linarith
  have hLp : L ^ p = (L ^ C_β) ^ 2 * L ^ (3 * A₀) * L ^ (2 * k) * L ^ E := by
    rw [hpdef, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0,
      show 2 * C_β = C_β + C_β by ring, Real.rpow_add hL0,
      show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    ring
  calc 2 * (L ^ C_β) ^ 2 * ((1 + 176 * L ^ (3 * A₀)) * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) *
        (185400 * E1 + (18000 + 38880 * C_F) * E2)) * L ^ E
      ≤ 2 * (L ^ C_β) ^ 2 * ((177 * L ^ (3 * A₀)) * ((2 : ℝ) ^ k * (2 * L) ^ (2 * k)) *
        (185400 * E1 + (18000 + 38880 * C_F) * E2)) * L ^ E := by gcongr
    _ = C₁ * (L ^ p * E1) + C₂ * (L ^ p * E2) := by rw [hC₁def, hC₂def, hLp]; ring
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hmain herr
    _ = 1 := by norm_num

end ChowlaBSR

/-! ### Region Main -/


theorem Conjectures.Goldbach.ChowlaHadicBadStateRemoval :
(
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
) := by
  classical
  intro ε hε0 hε1 A₀ hA₀ k hk C_β E hCβ hE η hη_sm hη_supp hη01 ψ hψ_sm hψ1 hψ0 hψ_even hψ01
  obtain ⟨c₀, C_F, hc₀, hC_F, H₇, hH₇, hcell⟩ := ChowlaBSR.L7a_cell_count
  obtain ⟨H₉, hH₉, hnum⟩ :=
    ChowlaBSR.L9_choose (C_β := C_β) (E := E) hε0 hε1 hA₀ hk hCβ hE hc₀ hC_F
  refine ⟨1, one_pos, max H₇ H₉, le_trans hH₉ (le_max_right _ _), ?_⟩
  intro H hH hHeven L B z J inInt P_j V_j Jp hJp hsp V isActiveProd isProdCard
    M N₀ M₁ M₂ N₁ N₂ Y D hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hY_lo hY_hi hHYMN
    hAY_ne hD1 hD_lo hD_hi β hβ A_Y I_M I_N M_arc m_arc H_min κ_J B_D inFiber S_fiber r_fib
    distInt isProdOn goodState K_T K_A f_D pairT pairA
  have hH7 : H₇ ≤ H := le_trans (le_max_left _ _) hH
  have hH9 : H₉ ≤ H := le_trans (le_max_right _ _) hH
  have hH4 : 4 ≤ H := le_trans hH₉ hH9
  obtain ⟨hT40, hExpH, hHsub, hYD⟩ := hnum H hH9
  obtain ⟨hS32, hG10, hfinal⟩ := hYD Y D hY1 hY_lo hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _hV_hi⟩ := ChowlaBSR.Vj_bounds (k := k) hH4 hε0 hε1 hJp hT40 hExpH hHsub
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := ChowlaBSR.one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈(H : ℝ) ^ (c₀ / 2)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < (H : ℝ) ^ (c₀ / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hG_lo : (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hF : 0 ≤ L ^ C_β := Real.rpow_nonneg hLpos.le _
  -- bad-point weight
  let w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ := fun α u =>
    if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1) then 1 else 0
  have hw0 : ∀ α u, 0 ≤ w α u := by
    intro α u
    show 0 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hw1 : ∀ α u, w α u ≤ 1 := by
    intro α u
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hwsupp : ∀ α u, w α u ≠ 0 →
      (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1) := by
    intro α u h
    by_contra hc
    apply h
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]
  have hwf : ∀ α u, f_D u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) → 1 ≤ w α u := by
    intro α u hf hg
    have hc : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N := by
      by_contra hc
      apply hf
      show (if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        ((ArithmeticFunction.moebius (u.1.1 / u.2) : ℝ) : ℂ) * β u.1.2 else 0) = 0
      rw [ite_eq_right hc]
    show 1 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    rw [ite_eq_left ⟨hc, hg⟩]
  -- L1: reduction to bad rows
  have hf : ∀ u, ‖f_D u‖ ≤ L ^ C_β := fun u => ChowlaBSR.L1b_fD_norm hF hβ u
  have hHsym : ∀ t a b, H_min (-t) b a = star (H_min t a b) := fun t a b =>
    ChowlaBSR.H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b
  have hK : ∀ u u', ‖K_T u' u‖ = ‖K_T u u'‖ := by
    intro u u'
    have h' : K_T u' u = star (K_T u u') :=
      ChowlaBSR.L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := V) (η := η)
        (A_Y := A_Y) hD1 hHsym u u'
    rw [h', norm_star]
  have h1 := ChowlaBSR.L1_reduction (Finset.range H) S_fiber κ_J (L ^ C_β) hκ_nn hF f_D K_T K_A
    (fun α u => goodState u.2 (r_fib α u.1)) w hf hK
    (fun α u u' h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (fun α u u' h => ite_eq_right h) hw0 hwf
  -- L4: reindexing
  have h4 := ChowlaBSR.L4_reindex (H := H) (k := k) (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 hJp hVpos w hw0 hw1 hwsupp
  -- L8: summation
  have h8 := ChowlaBSR.L8_sum (H := H) (k := k) (ε := ε) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hε0 hε1 hk hA₀ hc₀ hC_F (hcell H hH7 hHeven) hY1 hD1 hG1
    hM_lo hN₀_lo hHYMN hJp hsp hVj' hExpH hY_hi hG10' hS32
  -- L9: final smallness
  have h9 := hfinal G V κ_J hG_lo hG_hi hV_lo hκ_nn le_rfl
  have hX : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hP : κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        ChowlaBSR.PhiB H k J Y D G ε A₀ c₀ C_F V κ_J := le_trans h4 h8
  calc ‖pairT - pairA‖
      ≤ 2 * (L ^ C_β) ^ 2 * (κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) := h1
    _ ≤ 2 * (L ^ C_β) ^ 2 * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          ChowlaBSR.PhiB H k J Y D G ε A₀ c₀ C_F V κ_J) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C_β) ^ 2 * ChowlaBSR.PhiB H k J Y D G ε A₀ c₀ C_F V κ_J) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hX
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring
