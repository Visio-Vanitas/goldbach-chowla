import Mathlib
import GoldbachChowlaUpstream.ChowlaRelativeUnlinkedOperatorNorm

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

abbrev Point := ℤ × ℤ

def det (w z : Point) : ℤ := w.1 * z.2 - w.2 * z.1

def coord (w z : Point) : ℤ := det z (wstar w)

def tau (r : ℝ) (w : Point) : ℝ := (w.1 : ℝ) + r * (w.2 : ℝ)

def line (p : ℕ) (w : Point) : Option (ZMod p) :=
  if (w.1 : ZMod p) = 0 then none else some ((w.2 : ZMod p) * (w.1 : ZMod p)⁻¹)

theorem primitive_reduction {p : ℕ} [Fact p.Prime] {w : Point}
    (hw : Int.gcd w.1 w.2 = 1) : (w.1 : ZMod p) = 0 → (w.2 : ZMod p) ≠ 0 := by
  intro hx hy
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (COORDS_det_wstar w hw)
  push_cast at h
  simp [hx, hy] at h

theorem line_eq_iff {p : ℕ} [Fact p.Prime] {w z : Point}
    (hw : Int.gcd w.1 w.2 = 1) (hz : Int.gcd z.1 z.2 = 1) :
    line p w = line p z ↔ (p : ℤ) ∣ det w z := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [det, Int.cast_sub, Int.cast_mul]
  by_cases hx : (w.1 : ZMod p) = 0 <;> by_cases hx' : (z.1 : ZMod p) = 0
  · simp [line, hx, hx']
  · simp [line, hx, hx', primitive_reduction hw hx]
  · simp [line, hx, hx', primitive_reduction hz hx']
  · simp only [line, ite_eq_right hx, ite_eq_right hx', Option.some.injEq, ← div_eq_mul_inv,
      div_eq_div_iff hx hx', sub_eq_zero]
    constructor <;> intro h <;> linear_combination -h

theorem tau_decomp {r : ℝ} {w z : Point} (hw : Int.gcd w.1 w.2 = 1) :
    tau r z = (coord w z : ℝ) * tau r w + (det w z : ℝ) * tau r (wstar w) := by
  obtain ⟨hx, hy⟩ := COORDS_decomp w z (COORDS_det_wstar w hw)
  change z.1 = coord w z * w.1 + det w z * (wstar w).1 at hx
  change z.2 = coord w z * w.2 + det w z * (wstar w).2 at hy
  have hx' := congrArg (fun n : ℤ => (n : ℝ)) hx
  have hy' := congrArg (fun n : ℤ => (n : ℝ)) hy
  push_cast at hx' hy'
  unfold tau
  linear_combination hx' + r * hy'

theorem tau_ratio {s r : ℝ} {w z : Point} (hw : Int.gcd w.1 w.2 = 1)
    (hs : 0 < s) (hwpos : 1 ≤ s * tau r w) (hwle : s * tau r w ≤ 16)
    (hzpos : 1 ≤ s * tau r z) (hzle : s * tau r z ≤ 16) :
    (coord w z : ℝ) + (det w z : ℝ) * rrel r w ∈ Set.Icc (1 / 16 : ℝ) 16 := by
  have hw0 : 0 < tau r w := pos_of_mul_pos_right (by linarith : 0 < s * tau r w) hs.le
  have hρ : rrel r w = tau r (wstar w) / tau r w := by
    simp [rrel, tau, wstar]
  have he : (coord w z : ℝ) + (det w z : ℝ) * rrel r w = (s * tau r z) / (s * tau r w) := by
    rw [hρ, tau_decomp (w := w) (z := z) hw]
    field_simp
  rw [he]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem det_in_basis {w : Point} (hw : Int.gcd w.1 w.2 = 1) (x y : Point) :
    det x y = coord w x * det w y - det w x * coord w y := by
  unfold coord det
  linear_combination -(x.1 * y.2 - x.2 * y.1) * COORDS_det_wstar w hw

theorem coord_injective {w : Point} (hw : Int.gcd w.1 w.2 = 1) {x y : Point}
    (hh : coord w x = coord w y) (hj : det w x = det w y) : x = y := by
  obtain ⟨hx, hx'⟩ := COORDS_decomp w x (COORDS_det_wstar w hw)
  obtain ⟨hy, hy'⟩ := COORDS_decomp w y (COORDS_det_wstar w hw)
  unfold coord det at hh
  unfold det at hj
  exact Prod.ext (by rw [hx, hh, hj, ← hy]) (by rw [hx', hh, hj, ← hy'])

theorem raw_coord_dvd {p c : ℕ} [Fact p.Prime] {w x y : Point} {U₁ U₂ : ℕ}
    (hw : Int.gcd w.1 w.2 = 1) (hc : ¬ p ∣ c)
    (hx : det w x = (p : ℤ) * U₁ - c) (hy : det w y = (p : ℤ) * U₂ - c)
    (hxy : (p : ℤ) ∣ det x y) : (p : ℤ) ∣ coord w x - coord w y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy ⊢
  rw [det_in_basis hw, hx, hy] at hxy
  push_cast at hxy ⊢
  simp only [ZMod.natCast_self, zero_mul, zero_sub] at hxy
  have hc' : (c : ZMod p) ≠ 0 := by
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hc
  have he : ((coord w x : ZMod p) - (coord w y : ZMod p)) * (c : ZMod p) = 0 := by
    linear_combination -hxy
  exact (mul_eq_zero.mp he).resolve_right hc'

theorem raw_phase_distance {p c U₁ U₂ : ℕ} {h₁ h₂ : ℤ} {ρ : ℝ}
    (hp : 0 < p) (hh : (p : ℤ) ∣ h₁ - h₂)
    (hx : (h₁ : ℝ) + ((p : ℝ) * U₁ - c) * ρ ∈ Set.Icc (1 / 16 : ℝ) 16)
    (hy : (h₂ : ℝ) + ((p : ℝ) * U₂ - c) * ρ ∈ Set.Icc (1 / 16 : ℝ) 16) :
    distInt (((U₁ : ℝ) - U₂) * ρ) < 16 / p := by
  obtain ⟨q, hq⟩ := hh
  have hq' : (h₁ : ℝ) - h₂ = (p : ℝ) * q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine lt_of_le_of_lt (round_le (((U₁ : ℝ) - U₂) * ρ) (-q)) ?_
  rw [Int.cast_neg, lt_div_iff₀ hp', ← abs_of_pos hp', ← abs_mul, abs_lt]
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  constructor <;> nlinarith

theorem raw_unique_product {p c d₁ d₂ Z₁ Z₂ Tf : ℕ} [Fact p.Prime]
    {w x y : Point} {s r lam : ℝ} (hs : 0 < s)
    (hw : Int.gcd w.1 w.2 = 1) (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16)
    (hxs : s * tau r x ∈ Set.Icc (1 : ℝ) 16) (hys : s * tau r y ∈ Set.Icc (1 : ℝ) 16)
    (hc : ¬ p ∣ c) (hp : Real.exp lam < p)
    (hx : det w x = (p : ℤ) * (d₁ * Z₁ * Tf : ℕ) - c)
    (hy : det w y = (p : ℤ) * (d₂ * Z₂ * Tf : ℕ) - c)
    (hxy : (p : ℤ) ∣ det x y)
    (hsep : d₁ * Z₁ ≠ d₂ * Z₂ →
      100 * Real.exp (-lam) ≤ distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) *
        (Tf : ℝ) * rrel r w)) : d₁ * Z₁ = d₂ * Z₂ := by
  have pp : Nat.Prime p := Fact.out
  have h₁ := tau_ratio hw hs hws.1 hws.2 hxs.1 hxs.2
  have h₂ := tau_ratio hw hs hws.1 hws.2 hys.1 hys.2
  rw [hx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h₁
  rw [hy, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h₂
  have hd := raw_phase_distance pp.pos (raw_coord_dvd hw hc hx hy hxy) h₁ h₂
  by_contra hn
  have h := hsep hn
  have he : (((d₁ * Z₁ * Tf : ℕ) : ℝ) - ((d₂ * Z₂ * Tf : ℕ) : ℝ)) * rrel r w =
      ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) : ℝ) * (Tf : ℝ) * rrel r w := by
    push_cast
    ring
  rw [he] at hd
  have hbound : 16 / (p : ℝ) ≤ 100 * Real.exp (-lam) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    calc 16 / (p : ℝ) ≤ 16 / Real.exp lam :=
           div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hp.le
      _ ≤ 100 / Real.exp lam := div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  exact (not_lt_of_ge h) (hd.trans_le hbound)

theorem horizontal_box_card {p A B : ℕ} (hp : 0 < p) (S : Finset Point)
    (hbox : ∀ w ∈ S, |w.1| ≤ (A : ℤ) ∧ |w.2| ≤ (B : ℤ))
    (hslope : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → (x.1 : ZMod p) = (y.1 : ZMod p)) :
    (S.card : ℝ) ≤ (2 * (A : ℝ) / p + 1) * (2 * (B : ℝ) + 1) := by
  let f (w : Point) : Point := ((w.1 + A) / p, w.2)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hinj : Set.InjOn f (S : Set Point) := by
    intro x hx y hy he
    obtain ⟨hq, hb⟩ := Prod.mk.inj he
    have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hslope x hx y hy hb)
    have hemod : Int.emod (x.1 + A) p = Int.emod (y.1 + A) p := hmod.add_right (A : ℤ)
    have heq : x.1 + A = y.1 + A := by
      calc x.1 + A = Int.emod (x.1 + A) p + p * ((x.1 + A) / (p : ℤ)) :=
               (Int.emod_add_mul_ediv _ _).symm
        _ = Int.emod (y.1 + A) p + p * ((y.1 + A) / (p : ℤ)) := by rw [hemod, hq]
        _ = y.1 + A := Int.emod_add_mul_ediv _ _
    exact Prod.ext (by omega) hb
  let rect := Finset.Icc (0 : ℤ) ((2 * A / p : ℕ) : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) B
  have hm : Set.MapsTo f (S : Set Point) (rect : Set Point) := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := hbox w hw
    rw [abs_le] at h₁ h₂
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by omega)
      hp'.le, ?_⟩, Finset.mem_Icc.mpr h₂⟩
    change (w.1 + A) / (p : ℤ) ≤ ((2 * A / p : ℕ) : ℤ)
    rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
    exact Int.ediv_le_ediv hp' (by omega)
  have hcard := Finset.card_le_card_of_injOn f hm hinj
  dsimp only [rect] at hcard
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have ha : (((2 * A / p : ℕ) : ℤ) + 1 - 0).toNat = 2 * A / p + 1 := by
    generalize 2 * A / p = n
    omega
  have hb : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [ha, hb] at hcard
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hquot : ((2 * A / p : ℕ) : ℝ) ≤ 2 * (A : ℝ) / p := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast Nat.div_mul_le_self (2 * A) p
  calc (S.card : ℝ) ≤ (((2 * A / p : ℕ) : ℝ) + 1) * (2 * (B : ℝ) + 1) := by
         exact_mod_cast hcard
    _ ≤ _ := by gcongr

theorem line_box_card {p A B : ℕ} [Fact p.Prime] (S : Finset Point)
    (hbox : ∀ w ∈ S, |w.1| ≤ (A : ℤ) ∧ |w.2| ≤ (B : ℤ))
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 4 * ((A : ℝ) * B) / p + 2 * A + 2 * B + 1 := by
  classical
  have pp : Nat.Prime p := Fact.out
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast pp.one_le
  have hnum (a b : ℕ) :
      (2 * (a : ℝ) / p + 1) * (2 * (b : ℝ) + 1) ≤
        4 * ((a : ℝ) * b) / p + 2 * a + 2 * b + 1 := by
    have hq : 2 * (a : ℝ) / p ≤ 2 * a := div_le_self (by positivity) hp
    linarith only [show (2 * (a : ℝ) / p + 1) * (2 * (b : ℝ) + 1) =
      4 * ((a : ℝ) * b) / p + 2 * a / p + 2 * b + 1 by ring, hq]
  by_cases hall : ∀ z ∈ S, (z.2 : ZMod p) = 0
  · let T := S.image Prod.swap
    have ht : ∀ w ∈ T, |w.1| ≤ (B : ℤ) ∧ |w.2| ≤ (A : ℤ) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (hbox z hz).symm
    have hl : ∀ x ∈ T, ∀ y ∈ T, x.2 = y.2 → (x.1 : ZMod p) = (y.1 : ZMod p) := by
      intro x hx y hy _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (hall z hz).trans (hall v hv).symm
    have htcard : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    have h := (horizontal_box_card pp.pos T ht hl).trans (hnum B A)
    rw [htcard] at h
    convert h using 1
    ring
  · push Not at hall
    obtain ⟨z, hz, hz₂⟩ := hall
    apply le_trans (horizontal_box_card pp.pos S hbox ?_) (hnum A B)
    intro x hx y hy he
    have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline x hx z hz)
    have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline y hy z hz)
    simp only [det, Int.cast_sub, Int.cast_mul, he] at h₁ h₂
    have hm : ((x.1 : ZMod p) - (y.1 : ZMod p)) * (z.2 : ZMod p) = 0 := by
      linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hz₂)

theorem wgood_line_card {H M N₀ Y D d p : ℕ} [Fact p.Prime] {s t₀ r : ℝ} {v : Point}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1) (hpd : ¬ p ∣ d)
    (S : Finset Point) (hS : S ⊆ Wgood H M N₀ Y D d s t₀ r v)
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 10 ^ 13 * ((Y : ℝ) / p + (Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  classical
  obtain hEmpty | ⟨zs, hzs⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hdio, hinj, hregion, hdet⟩ := Wgood_coords hY hD hDd hs hr hv (hS hzs)
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_box Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap zs d
  have hfi : Set.InjOn f (S : Set Point) :=
    (LATOP_unimod_injective hmat).comp_injOn (hinj.mono hS)
  have hbox : ∀ z ∈ S.image f, |z.1| ≤ (A : ℤ) ∧ |z.2| ≤ (B : ℤ) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion w (hS hw)
    exact hrect _ _ h₁ h₂ h₃
  have hfl : ∀ x ∈ S.image f, ∀ y ∈ S.image f, (p : ℤ) ∣ det x y := by
    intro x hx y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hfdet (u t : Point) : det (f₀ u) (f₀ t) = det u t := by
      unfold f₀ det
      dsimp only
      linear_combination (u.1 * t.2 - u.2 * t.1) * hmat
    have hdw := (COORDS_mem (hS hw)).2.2.2.2.2.2.2.1
    have hdz := (COORDS_mem (hS hz)).2.2.2.2.2.2.2.1
    have hdvd : (d : ℤ) ∣ det w z := dvd_det_of_primitive hv hdw hdz
    have heq : det (f w) (f z) * (d : ℤ) = - det w z := by
      change det (f₀ _) (f₀ _) * _ = _
      rw [hfdet, ← show (- det w z) / (d : ℤ) = det (kap zs d w) (kap zs d z) from
        hdet w (hS hw) z (hS hz)]
      exact Int.ediv_mul_cancel (dvd_neg.mpr hdvd)
    have hmod := congrArg (fun n : ℤ => (n : ZMod p)) heq
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline w hw z hz)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, hzero, neg_zero] at hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hmod).resolve_right (fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)))
  have h := line_box_card (S.image f) hbox hfl
  rw [Finset.card_image_of_injOn hfi] at h
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have h₁ : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have h₂ : 1 ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  have h₃ : (A : ℝ) * B / p ≤ 10 ^ 12 * (Y : ℝ) / p :=
    div_le_div_of_nonneg_right hAB (Nat.cast_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 10 ^ 12)
  have h₅ : 0 ≤ (Y : ℝ) / p := by positivity
  simp only [div_eq_mul_inv, mul_assoc] at h h₃ h₅ ⊢
  linarith only [h, hA, hB, h₃, h₄, h₅, h₂]

structure ScaleConditions (ε : ℝ) (H k : ℕ) (Jp : Finset ℕ)
    (M N₀ Y D : ℕ) (s t r : ℝ) : Prop where
  evenH : Even H
  intervals : Jp ∈ (Finset.range (BB ε H)).powersetCard k
  spaced : ∀ i ∈ Jp, ∀ j ∈ Jp, i < j → i + 3 ≤ j
  mLow : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ M
  nLow : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ N₀
  mn : M * N₀ < H
  yOne : 1 ≤ Y
  yLow : Real.exp (LL H ^ (ε / 8)) / 4 ≤ Y
  yHigh : (Y : ℝ) ≤ Real.exp (2 * LL H ^ (1 / 2 - ε / 8))
  hLow : (H : ℝ) ≤ (Y : ℝ) * M * N₀
  active : (AY ε H Jp Y).Nonempty
  dOne : 1 ≤ D
  dLow : Real.exp ((JJ ε H : ℝ) * LL H ^ (ε / 8)) / 2 ≤ D
  dHigh : D ≤ (4 * Y) ^ (2 * JJ ε H)
  sRange : s ∈ Set.Icc (1 : ℝ) 16
  tRange : t ∈ Set.Icc (1 : ℝ) 2
  rRange : r ∈ Set.Icc (0 : ℝ) 1

def unlinkKernel (ε A : ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) (η ψ : ℝ → ℝ)
    (u u' : Point × ℕ) : ℂ :=
  if Nat.Coprime u.2 u'.2 then
    ((η (u'.2 / (Y : ℝ)) * η (u.2 / (Y : ℝ)) *
      Real.sqrt (mwt ε H Jp u'.2 * mwt ε H Jp u.2)) : ℂ) *
      Hrel ψ (LL H ^ A) Y ((-det u.1 u'.1) / (d : ℤ)) u'.2 u.2
  else 0

theorem absorb_unlinked {L Y C ε E : ℝ}
    (hL : 1 ≤ L) (hC : 0 < C) (hCL : 18 * C ≤ L) (hε : 0 < ε)
    (hY : 1 ≤ Y) (hYlo : L ^ (10 * (E + 2)) ≤ Y)
    (hYhi : Y ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8))) :
    C * (L ^ (-(E + 2)) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1) ≤ L ^ (-E) / 3 := by
  have hLpos : 0 < L := by linarith
  have hdec := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo
    (by norm_num : -(1 : ℝ) / 10 ≤ 0)
  rw [← Real.rpow_mul hLpos.le, show 10 * (E + 2) * (-(1 : ℝ) / 10) = -(E + 2) by ring] at hdec
  have hlog := Real.log_le_log (by linarith : 0 < Y) hYhi
  rw [Real.log_exp] at hlog
  have hpow : L ^ (1 / 2 - ε / 8) ≤ L := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith : 1 / 2 - ε / 8 ≤ 1))
  have hlog' : Real.log Y + 1 ≤ 3 * L := by linarith
  have heq : L ^ (-(E + 2)) * L ^ 2 = L ^ (-E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
    congr 1
    push_cast
    ring
  calc C * (L ^ (-(E + 2)) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1)
         ≤ C * (L ^ (-(E + 2)) + L ^ (-(E + 2))) * (3 * L) := by
             gcongr
             linarith [Real.log_nonneg hY]
    _ = 18 * C * (L ^ (-(E + 2)) * L / 3) := by ring
    _ ≤ L * (L ^ (-(E + 2)) * L / 3) := by gcongr
    _ = L ^ (-E) / 3 := by rw [← heq]; ring

theorem unlinked_block_contraction {ε E : ℝ} {k : ℕ} (hε : 0 < ε) (hε' : ε < 1)
    (hE : 0 < E) (hk : 1 ≤ k) (η ψ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη₀ : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη₁ : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₁ : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψe : ∀ u, ψ (-u) = ψ u) (hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ {H : ℕ}, H₀ ≤ H → ∀ {Jp M N₀ Y D s t r},
      ScaleConditions ε H k Jp M N₀ Y D s t r →
      ∀ {d}, IsProdCard ε H Jp (JJ ε H) d → D ≤ d → d < 2 * D →
      ∀ {v : Point}, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood H M N₀ Y D d s t r v ×ˢ Ad ε H Jp Y d)
          (unlinkKernel ε (E + 2) H Jp Y d η ψ) (LL H ^ (-E) / 3) := by
  have hop := ChowlaRUON.bridge.mp Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm
  obtain ⟨C, hC, N, hN, h⟩ := hop ε hε hε' (E + 2) (by linarith) k hk η hη hη₀ hη₁
    ψ hψ hψ₁ hψ₀ hψe hψb
  obtain ⟨N₁, _, h₁⟩ := params_exist hε hε' (by linarith : 0 < 10 * (E + 2))
  have hL : Filter.Tendsto LL Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.mp (hL.eventually_ge_atTop (18 * C))
  refine ⟨max N (max N₁ N₂), hN.trans (le_max_left _ _), ?_⟩
  intro H hH Jp M N₀ Y D s t r hsc d hd hDd hdD v hv
  have hn : N ≤ H := (le_max_left _ _).trans hH
  have hn' := (le_max_right N (max N₁ N₂)).trans hH
  have hpar := h₁ H ((le_max_left _ _).trans hn')
  have hsmall : LL H ^ (10 * (E + 2)) ≤ (Y : ℝ) := by
    linarith [hpar.2.2.2.1, hpar.2.2.2.2, hsc.yLow]
  refine OpBound.mono (N := C * (LL H ^ (-(E + 2)) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
    (Real.log (Y : ℝ) + 1)) ?_
    (absorb_unlinked (VJ_one_lt_log_of_four_le (hN.trans hn)).le hC
      (h₂ H ((le_max_right _ _).trans hn')) hε (by exact_mod_cast hsc.yOne) hsmall hsc.yHigh)
  intro x y
  simpa only [unlinkKernel, det, Finset.sum_filter, mul_ite, mul_zero, mul_assoc] using
    h H hn hsc.evenH Jp hsc.intervals hsc.spaced M N₀ Y D hsc.mLow hsc.nLow hsc.mn
      hsc.yOne hsc.yLow hsc.yHigh hsc.hLow hsc.active hsc.dOne hsc.dLow hsc.dHigh
      s hsc.sRange t hsc.tRange r hsc.rRange d hd hDd hdD v hv x y

section LineAverages

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

def atom (α : Type*) [Fintype α] : ℝ := (Fintype.card α : ℝ)⁻¹

def hit (x y : α) : ℝ := if x = y then 1 else 0

def compatible (x : Option α) (u : α) : ℝ :=
  match x with
  | none => 1
  | some v => hit v u

/-- At an inactive vertex the empty label represents the constant function. A stored line
represents its centered indicator, scaled by the number of projective lines. -/
def lineBasis : Option α → Option α → α → ℝ
  | none, none, _ => 1
  | none, some l, u => (Fintype.card α : ℝ) * hit l u - 1
  | some v, none, u => (Fintype.card α : ℝ) * hit v u
  | some _, some _, _ => 0

def lineStep : Option α → Option α → Option α → Option α → ℝ
  | none, z, none, t => if z = t then 1 else 0
  | none, none, some _, none => atom α
  | none, some l, some v, none => hit l v - atom α
  | some _, none, none, none => 1
  | some v, none, none, some l => hit v l - atom α
  | some v, none, some u, none => hit v u
  | _, _, _, _ => 0

omit [DecidableEq α] in
theorem atom_mul_card : atom α * (Fintype.card α : ℝ) = 1 := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact inv_mul_cancel₀ h

omit [Fintype α] [Nonempty α] in
theorem hit_mul (x y u : α) : hit x y * hit y u = hit x u * hit y u := by
  by_cases h : y = u
  · subst u
    rfl
  · simp [hit, h]

omit [Nonempty α] in
theorem sum_hit_left (u : α) : ∑ v : α, hit v u = 1 := by
  simp [hit]

omit [Nonempty α] in
theorem sum_hit_right (u : α) : ∑ v : α, hit u v = 1 := by
  simp [hit]

omit [Nonempty α] in
theorem centered_sum (u : α) : ∑ v : α, ((Fintype.card α : ℝ) * hit v u - 1) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hit_left]
  simp

theorem line_step_basis (x z y : Option α) (u : α) :
    ∑ t : Option α, lineStep x z y t * lineBasis y t u =
      lineBasis x z u * compatible y u := by
  have hn := atom_mul_card (α := α)
  cases x <;> cases z <;> cases y
  · simp [lineStep, lineBasis, compatible]
  · simp [lineStep, lineBasis, compatible, Fintype.sum_option, ← mul_assoc, hn]
  · rename_i l
    simp [lineStep, lineBasis, compatible]
  · rename_i l v
    simp only [Fintype.sum_option, lineStep, lineBasis, compatible, zero_mul,
      Finset.sum_const_zero, add_zero]
    linear_combination (Fintype.card α : ℝ) * hit_mul l v u - hit v u * hn
  · rename_i v
    simp only [Fintype.sum_option, lineStep, lineBasis, compatible, mul_one, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [hit, ite_mul]
  · rename_i v v'
    simp only [Fintype.sum_option, lineStep, lineBasis, compatible, zero_mul,
      Finset.sum_const_zero, add_zero]
    linear_combination (Fintype.card α : ℝ) * hit_mul v v' u
  · simp [lineStep, lineBasis, compatible]
  · simp [lineStep, lineBasis, compatible]

theorem line_basis_mean (x z : Option α) :
    atom α * ∑ u : α, lineBasis x z u = (if z = none then 1 else 0) := by
  cases x <;> cases z <;>
    simp [lineBasis, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hit_right, atom_mul_card]

def propagate {β σ 𝕜 : Type*} [Fintype σ] [AddCommMonoid 𝕜] [Mul 𝕜]
    (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜) : List β → β → σ → 𝕜
  | [], _, z => b z
  | y :: ys, x, z => ∑ t, K x z y t * propagate K b ys y t

theorem line_propagate (xs : List (Option α)) (x z : Option α) :
    propagate lineStep (fun t => if t = none then 1 else 0) xs x z =
      atom α * ∑ u : α, lineBasis x z u * (xs.map (fun y => compatible y u)).prod := by
  induction xs generalizing x z with
  | nil => simpa [propagate] using (line_basis_mean x z).symm
  | cons y ys ih =>
    simp only [propagate, List.map_cons, List.prod_cons]
    simp_rw [ih]
    calc ∑ t : Option α, lineStep x z y t *
           (atom α * ∑ u : α, lineBasis y t u * (ys.map (fun v => compatible v u)).prod) =
           atom α * ∑ t : Option α, ∑ u : α,
             lineStep x z y t * lineBasis y t u * (ys.map (fun v => compatible v u)).prod := by
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro t _
             rw [mul_left_comm, Finset.mul_sum]
             congr 1
             apply Finset.sum_congr rfl
             intro u _
             ring
      _ = atom α * ∑ u : α, lineBasis x z u *
            (compatible y u * (ys.map (fun v => compatible v u)).prod) := by
             rw [Finset.sum_comm]
             congr 1
             apply Finset.sum_congr rfl
             intro u _
             rw [← Finset.sum_mul, line_step_basis, mul_assoc]

def activeWeight (x : Option α) : ℝ := if x.isSome then atom α else 1

theorem line_path_average (x : Option α) (xs : List (Option α)) :
    activeWeight x * propagate lineStep (fun t => if t = none then 1 else 0) xs x none =
      atom α * ∑ u : α, ((x :: xs).map (fun y => compatible y u)).prod := by
  rw [line_propagate]
  simp only [List.map_cons, List.prod_cons]
  cases x with
  | none => simp [activeWeight, lineBasis, compatible]
  | some v =>
    apply congrArg (atom α * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change atom α * ((Fintype.card α : ℝ) * hit v u * _) = hit v u * _
    rw [← mul_assoc, ← mul_assoc, atom_mul_card, one_mul]

theorem average_eq_indicator (xs : List (Option α)) :
    (atom α * ∑ u : α, (xs.map (fun x => compatible x u)).prod) =
      if ∀ x : α, some x ∈ xs → ∀ y, some y ∈ xs → x = y then
        if ∃ x : α, some x ∈ xs then atom α else 1
      else 0 := by
  classical
  have hprod (u : α) : (xs.map (fun x => compatible x u)).prod =
      if ∀ v : α, some v ∈ xs → v = u then 1 else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      cases x with
      | none => simp [compatible]
      | some v =>
        have h : (∀ w : α, some w ∈ some v :: xs → w = u) ↔
            v = u ∧ ∀ w : α, some w ∈ xs → w = u := by
          constructor
          · intro h
            exact ⟨h v List.mem_cons_self, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩
          · rintro ⟨hv, h⟩ w hw
            obtain he | ht := List.mem_cons.mp hw
            · exact (Option.some.inj he).trans hv
            · exact h w ht
        simp only [h]
        by_cases hv : v = u <;> simp [compatible, hit, hv]
  rw [Finset.sum_congr rfl (fun u _ => hprod u)]
  by_cases hnon : ∃ x : α, some x ∈ xs
  · obtain ⟨x, hx⟩ := hnon
    by_cases hsame : ∀ v : α, some v ∈ xs → v = x
    · have hg : ∀ v : α, some v ∈ xs → ∀ w, some w ∈ xs → v = w :=
        fun v hv w hw => (hsame v hv).trans (hsame w hw).symm
      rw [ite_eq_left hg]
      rw [ite_eq_left (show ∃ v : α, some v ∈ xs from ⟨x, hx⟩)]
      have heq (u : α) : (∀ v : α, some v ∈ xs → v = u) ↔ u = x := by
        constructor
        · intro h
          exact (h x hx).symm
        · rintro rfl
          exact hsame
      simp [heq]
    · have hg : ¬ ∀ v : α, some v ∈ xs → ∀ w, some w ∈ xs → v = w :=
        fun h => hsame (fun v hv => h v hv x hx)
      have hn (u : α) : ¬ ∀ v : α, some v ∈ xs → v = u :=
        fun h => hsame (fun v hv => (h v hv).trans (h x hx).symm)
      rw [ite_eq_right hg]
      simp [hn]
  · have hn (v : α) : some v ∉ xs := fun hv => hnon ⟨v, hv⟩
    have hg : ∀ v : α, some v ∈ xs → ∀ w, some w ∈ xs → v = w :=
      fun v hv => (hn v hv).elim
    rw [ite_eq_left hg, ite_eq_right hnon]
    simp [hn, atom_mul_card]

end LineAverages

theorem propagate_product {ι : Type*} [Fintype ι] [DecidableEq ι] {β σ : ι → Type*}
    [∀ i, Fintype (σ i)] {𝕜 : Type*} [CommSemiring 𝕜]
    (K : (i : ι) → β i → σ i → β i → σ i → 𝕜) (b : (i : ι) → σ i → 𝕜)
    (xs : List ((i : ι) → β i)) (x : (i : ι) → β i) (z : (i : ι) → σ i) :
    propagate (fun x z y t => ∏ i, K i (x i) (z i) (y i) (t i))
      (fun t => ∏ i, b i (t i)) xs x z =
        ∏ i, propagate (K i) (b i) (xs.map (fun y => y i)) (x i) (z i) := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, propagate]
    simp_rw [ih, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : ι) (t : σ i) => K i (x i) (z i) (y i) t *
      propagate (K i) (b i) (ys.map (fun v => v i)) (y i) t)).symm

theorem prime_line_mass (p : ℕ) [Fact p.Prime] :
    atom (Option (ZMod p)) = 1 / ((p : ℝ) + 1) := by
  simp [atom, Fintype.card_option, ZMod.card, one_div]

def primeFlags {ι : Type*} (P : ι → ℕ) (w : Point) (c : ℕ) :
    (i : ι) → Option (Option (ZMod (P i))) := fun i =>
  if P i ∣ c then some (line (P i) w) else none

theorem prime_line_average {n p : ℕ} [Fact p.Prime] (w : Fin n → Point) (c : Fin n → ℕ)
    (hw : ∀ j, Int.gcd (w j).1 (w j).2 = 1) :
    let xs := List.ofFn (fun j => if p ∣ c j then some (line p (w j)) else none)
    atom (Option (ZMod p)) * ∑ u : Option (ZMod p), (xs.map (fun x => compatible x u)).prod =
      if ∀ j k, p ∣ c j → p ∣ c k → (p : ℤ) ∣ det (w j) (w k) then
        if ∃ j, p ∣ c j then 1 / ((p : ℝ) + 1) else 1
      else 0 := by
  classical
  intro xs
  have hmem (v : Option (ZMod p)) : some v ∈ xs ↔ ∃ j, p ∣ c j ∧ line p (w j) = v := by
    rw [show xs = List.ofFn (fun j => if p ∣ c j then some (line p (w j)) else none) from rfl,
      List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : p ∣ c j
      · exact ⟨j, h, Option.some.inj (by simpa only [ite_eq_left h] using hj)⟩
      · simp [h] at hj
    · rintro ⟨j, h, rfl⟩
      exact ⟨j, ite_eq_left h⟩
  have hsame : (∀ x, some x ∈ xs → ∀ y, some y ∈ xs → x = y) ↔
      ∀ j k, p ∣ c j → p ∣ c k → (p : ℤ) ∣ det (w j) (w k) := by
    constructor
    · intro h j k hj hk
      exact (line_eq_iff (hw j) (hw k)).mp
        (h _ ((hmem _).mpr ⟨j, hj, rfl⟩) _ ((hmem _).mpr ⟨k, hk, rfl⟩))
    · intro h x hx y hy
      obtain ⟨j, hj, rfl⟩ := (hmem x).mp hx
      obtain ⟨k, hk, rfl⟩ := (hmem y).mp hy
      exact (line_eq_iff (hw j) (hw k)).mpr (h j k hj hk)
  have hlive : (∃ x, some x ∈ xs) ↔ ∃ j, p ∣ c j := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨j, hj, _⟩ := (hmem x).mp hx
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, (hmem _).mpr ⟨j, hj, rfl⟩⟩
  rw [average_eq_indicator xs]
  simp only [hsame, hlive, prime_line_mass]

theorem determinant_path_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, Fact (P i).Prime] {n : ℕ} (w : Fin (n + 1) → Point) (c : Fin (n + 1) → ℕ)
    (hw : ∀ j, Int.gcd (w j).1 (w j).2 = 1) :
    let flags := fun j => primeFlags P (w j) (c j)
    (∏ i, activeWeight (flags 0 i)) *
      propagate (fun x z y t => ∏ i, lineStep (x i) (z i) (y i) (t i))
        (fun t => ∏ i, if t i = none then (1 : ℝ) else 0)
        (List.ofFn (fun j : Fin n => flags j.succ)) (flags 0) (fun _ => none) =
      if ∀ i j k, P i ∣ c j → P i ∣ c k → (P i : ℤ) ∣ det (w j) (w k) then
        ∏ i, if ∃ j, P i ∣ c j then (1 : ℝ) / ((P i : ℝ) + 1) else 1
      else 0 := by
  classical
  intro flags
  rw [propagate_product (fun _ => lineStep) (fun _ t => if t = none then 1 else 0),
    ← Finset.prod_mul_distrib]
  have hlocal (i : ι) :
      activeWeight (flags 0 i) *
        propagate lineStep (fun t => if t = none then 1 else 0)
          ((List.ofFn fun j : Fin n => flags j.succ).map (fun y => y i)) (flags 0 i) none =
        if ∀ j k, P i ∣ c j → P i ∣ c k → (P i : ℤ) ∣ det (w j) (w k) then
          if ∃ j, P i ∣ c j then (1 : ℝ) / ((P i : ℝ) + 1) else 1
        else 0 := by
    rw [line_path_average, List.map_ofFn]
    have hxs : flags 0 i :: List.ofFn (fun j : Fin n => flags j.succ i) =
        List.ofFn (fun j : Fin (n + 1) => flags j i) :=
          (List.ofFn_succ (f := fun j : Fin (n + 1) => flags j i)).symm
    simp only [Function.comp_def]
    rw [hxs]
    exact prime_line_average (p := P i) w c hw
  simp_rw [hlocal]
  by_cases h : ∀ i j k, P i ∣ c j → P i ∣ c k → (P i : ℤ) ∣ det (w j) (w k)
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def members (ε : ℝ) (H c j : ℕ) := c.primeFactors.filter (inIntP ε H j)

theorem prodcard_members {ε : ℝ} {H c m : ℕ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard ε H Jp m c) :
    Squarefree c ∧ (∀ j ∈ Jp, members ε H c j ∈ (Pj ε H j).powersetCard m) ∧
      c = ∏ j ∈ Jp, ∏ p ∈ members ε H c j, p := by
  classical
  obtain ⟨S, hS, hprod⟩ := hc
  have hm {j p : ℕ} (hj : j ∈ Jp) (hp : p ∈ S j) : inIntP ε H j p :=
    (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2
  have hdis : Set.PairwiseDisjoint (Jp : Set ℕ) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact ADPARAMS_inInt_disjoint hH hij (hm hi hpi).2.2 (hm hj hpj).2.2
  have he : c = ∏ p ∈ Jp.biUnion S, p := by rw [hprod, Finset.prod_biUnion hdis]
  have hpr : ∀ p ∈ Jp.biUnion S, p.Prime := by
    intro p hp
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hp
    exact (hm hj h).1
  obtain ⟨hsq, hpf, _⟩ := ADPARAMS_sqfree_prod (Jp.biUnion S) id hpr (Set.injOn_id _)
  simp only [id_eq, Finset.image_id, ← he] at hsq hpf
  have hs (j : ℕ) (hj : j ∈ Jp) : members ε H c j = S j := by
    ext p
    rw [members, Finset.mem_filter, hpf, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i, hi, hpi⟩, hp⟩
      have hij : i = j := by
        by_contra hne
        exact ADPARAMS_inInt_disjoint hH hne (hm hi hpi).2.2 hp.2.2
      simpa only [← hij] using hpi
    · intro hp
      exact ⟨⟨j, hj, hp⟩, hm hj hp⟩
  refine ⟨hsq, fun j hj => hs j hj ▸ hS j hj, ?_⟩
  exact hprod.trans (Finset.prod_congr rfl fun j hj => by rw [hs j hj])

theorem active_divisor_count {ε : ℝ} {H c m Y k : ℕ} {Jp : Finset ℕ}
    (hH : 4 ≤ H) (hslots : Jp.card = k) (hc : IsProdCard ε H Jp m c) :
    ((AY ε H Jp Y).filter (fun b => b ∣ c)).card ≤ m ^ k := by
  classical
  obtain ⟨hsq, hmem, _⟩ := prodcard_members hH hc
  let B := (AY ε H Jp Y).filter (fun b => b ∣ c)
  let f (b : ℕ) : ℕ → ℕ := if hb : IsActiveProd ε H Jp b then hb.choose else fun _ => 1
  have hf (b : ℕ) (hb : b ∈ B) :
      (∀ j ∈ Jp, inIntP ε H j (f b j)) ∧ b = ∏ j ∈ Jp, f b j := by
    have ha : IsActiveProd ε H Jp b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    simpa only [f, dite_eq_left ha] using ha.choose_spec
  let g (b : ℕ) (j : ℕ) (_ : j ∈ Jp) := f b j
  have hmap : Set.MapsTo g (B : Set ℕ) (Jp.pi (fun j => members ε H c j) : Set _) := by
    intro b hb
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (hf b hb).1 j hj
    have hbc : b ∣ c := (Finset.mem_filter.mp hb).2
    have hp : f b j ∣ b := by
      calc f b j ∣ ∏ j ∈ Jp, f b j := Finset.dvd_prod_of_mem (f b) hj
        _ = b := (hf b hb).2.symm
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1, hp.trans hbc, hsq.ne_zero⟩, h⟩
  have hi : Set.InjOn g (B : Set ℕ) := by
    intro b hb b' hb' he
    exact ((hf b hb).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (hf b' hb').2.symm
  have h := Finset.card_le_card_of_injOn g hmap hi
  rw [Finset.card_pi] at h
  calc B.card ≤ ∏ j ∈ Jp, (members ε H c j).card := h
    _ = ∏ _j ∈ Jp, m := Finset.prod_congr rfl fun j hj =>
      (Finset.mem_powersetCard.mp (hmem j hj)).2
    _ = m ^ k := by rw [Finset.prod_const, hslots]

def nu (ε : ℝ) (H j p : ℕ) : ℝ := (1 / ((p : ℝ) + 1)) / Vj ε H j

theorem birth_mass_le_one (ε : ℝ) (H j : ℕ) : ∑ p ∈ Pj ε H j, nu ε H j p ≤ 1 := by
  have hV : 0 ≤ Vj ε H j := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ p ∈ Pj ε H j, nu ε H j p ≤ ∑ p ∈ Pj ε H j, (1 / (p : ℝ)) / Vj ε H j := by
         refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ hV
         have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
         exact one_div_le_one_div_of_le (by exact_mod_cast hpr.pos) (by linarith)
    _ = Vj ε H j / Vj ε H j := (Finset.sum_div ..).symm
    _ ≤ 1 := by by_cases h : Vj ε H j = 0 <;> simp [h]

theorem birth_atom_bound {ε : ℝ} {H j p : ℕ} (hv : 1 / 30 ≤ Vj ε H j)
    (hp : p ∈ Pj ε H j) : nu ε H j p ≤ 30 * Real.exp (-(2 ^ j * LL H ^ (ε / 8))) := by
  have he := (Finset.mem_filter.mp hp).2.2.2.1
  have hepos : 0 < Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) := Real.exp_pos _
  have hvpos : 0 < Vj ε H j := by linarith
  unfold nu
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hvpos]
  calc 1 / ((p : ℝ) + 1) ≤ 1 / Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) :=
          one_div_le_one_div_of_le hepos (by linarith)
    _ ≤ 30 / Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) * Vj ε H j := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hepos]
          linarith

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

open MeasureTheory in
def majorKernel (ψ : ℝ → ℝ) (P : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  (ψ ((u : ℝ) / Y) : ℂ) * ∫ θ in Marc P Y, eZ θ (u - (b : ℤ) + a)

def rawKernel (ψ : ℝ → ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  if u = (b : ℤ) - a then (ψ ((u : ℝ) / Y) : ℂ) else 0

theorem kernel_split (ψ : ℝ → ℝ) (P : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    Hrel ψ P Y u a b = rawKernel ψ Y u a b - majorKernel ψ P Y u a b := by
  have hsub : Marc P Y ⊆ Set.Icc (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  rw [Hrel_eq, marc, MeasureTheory.setIntegral_sdiff (DIRICHLET_Marc_measurable _ _)
    (PARSEVAL_A_integrable _) hsub, PARSEVAL_A_orth, majorKernel, rawKernel, mul_sub]
  have he : u - (b : ℤ) + a = 0 ↔ u = (b : ℤ) - a := by omega
  by_cases h : u = (b : ℤ) - a <;> simp [he, h]

theorem major_kernel_bound {ψ : ℝ → ℝ} (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {P : ℝ} (hP : 1 ≤ P) {Y : ℕ} (hY : 1 ≤ Y) (u : ℤ) (a b : ℕ) :
    ‖majorKernel ψ P Y u a b‖ ≤ 16 * P ^ 3 / Y := by
  have hp : 0 ≤ P := by linarith
  have hy : 0 < (Y : ℝ) := by exact_mod_cast hY
  let V := (⌊P⌋₊ : ℝ) * (3 * (⌊P⌋₊ : ℝ) + 1) * (2 * (2 * P / Y))
  have hv : 0 ≤ V := by dsimp only [V]; positivity
  have hvol : MeasureTheory.volume (Marc P Y) ≤ ENNReal.ofReal V :=
    (major_arc_measurable_and_vol ⌊P⌋₊ (2 * P / Y) (by positivity)).2.2
  let : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Marc P Y)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact hvol.trans_lt ENNReal.ofReal_lt_top
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (Marc P Y)) (C := (1 : ℝ))
    (MeasureTheory.ae_of_all _ fun θ => (FOURIER_OP_norm_eZ θ (u - (b : ℤ) + a)).le)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at hnorm
  have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hv] at hv'
  have hsize : V ≤ 16 * P ^ 3 / Y := by
    have hf := Nat.floor_le hp
    have h₁ : 3 * (⌊P⌋₊ : ℝ) + 1 ≤ 4 * P := by linarith
    calc V ≤ P * (4 * P) * (2 * (2 * P / Y)) := by dsimp [V]; gcongr
      _ = _ := by ring
  rw [majorKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ _).1]
  calc ψ ((u : ℝ) / Y) * _ ≤ 1 * V :=
         mul_le_mul (hψ _).2 (hnorm.trans hv') (norm_nonneg _) zero_le_one
    _ ≤ _ := by simpa only [one_mul] using hsize

theorem det_fiber_card {r s : ℝ} {w : Point} {j : ℤ} (hs : 0 < s)
    (hw : Int.gcd w.1 w.2 = 1) (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16)
    (S : Finset Point) (hS : ∀ z ∈ S, s * tau r z ∈ Set.Icc (1 : ℝ) 16 ∧ det w z = j) :
    S.card ≤ 33 := by
  classical
  obtain he | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · simp [he]
  let f (z : Point) := coord w z - coord w x
  have hmap : Set.MapsTo f (S : Set Point) (Finset.Icc (-16 : ℤ) 16 : Set ℤ) := by
    intro z hz
    obtain ⟨h₁, he₁⟩ := hS z hz
    obtain ⟨h₂, he₂⟩ := hS x hx
    have ht₁ := tau_ratio hw hs hws.1 hws.2 h₁.1 h₁.2
    have ht₂ := tau_ratio hw hs hws.1 hws.2 h₂.1 h₂.2
    rw [he₁] at ht₁
    rw [he₂] at ht₂
    apply Finset.mem_Icc.mpr
    dsimp only [f]
    constructor
    · exact_mod_cast (show -(16 : ℝ) ≤ (coord w z : ℝ) - coord w x by linarith [ht₁.1, ht₂.2])
    · exact_mod_cast (show (coord w z : ℝ) - coord w x ≤ 16 by linarith [ht₁.2, ht₂.1])
  have hinj : Set.InjOn f (S : Set Point) := by
    intro z hz y hy he
    exact coord_injective hw (sub_left_inj.mp he) ((hS z hz).2.trans (hS y hy).2.symm)
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans (by norm_num [Int.card_Icc])

theorem raw_target_fiber_card {p c Tf : ℕ} [Fact p.Prime]
    {w : Point} {s r lam : ℝ} (hs : 0 < s) (hw : Int.gcd w.1 w.2 = 1)
    (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16) (hpc : ¬ p ∣ c)
    (hp : Real.exp lam < p) (hp16 : 16 ≤ p) (S : Finset (Point × ℕ))
    (d Z : Point × ℕ → ℕ)
    (ht : ∀ u ∈ S, s * tau r u.1 ∈ Set.Icc (1 : ℝ) 16 ∧
      u.2 = p * (d u * Z u * Tf) ∧ det w u.1 = (u.2 : ℤ) - c)
    (hline : ∀ u ∈ S, ∀ v ∈ S, (p : ℤ) ∣ det u.1 v.1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, d u * Z u ≠ d v * Z v →
      100 * Real.exp (-lam) ≤ distInt ((((d u * Z u : ℕ) : ℤ) - ((d v * Z v : ℕ) : ℤ)) *
        (Tf : ℝ) * rrel r w)) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨h₁, hc₁, hj₁⟩ := ht u hu
  obtain ⟨h₂, hc₂, hj₂⟩ := ht v hv
  have hr₁ : det w u.1 = (p : ℤ) * (d u * Z u * Tf : ℕ) - c := by rw [hj₁, hc₁, Nat.cast_mul]
  have hr₂ : det w v.1 = (p : ℤ) * (d v * Z v * Tf : ℕ) - c := by rw [hj₂, hc₂, Nat.cast_mul]
  have he := raw_unique_product hs hw hws h₁ h₂ hpc hp hr₁ hr₂ (hline u hu v hv) (hsep u hu v hv)
  have hc : u.2 = v.2 := by rw [hc₁, hc₂, he]
  have hj : det w u.1 = det w v.1 := by rw [hj₁, hj₂, hc]
  have hd := raw_coord_dvd hw hpc hr₁ hr₂ (hline u hu v hv)
  have hx := tau_ratio hw hs hws.1 hws.2 h₁.1 h₁.2
  have hy := tau_ratio hw hs hws.1 hws.2 h₂.1 h₂.2
  rw [hj] at hx
  have habs : |coord w u.1 - coord w v.1| < 16 := by
    rw [abs_lt]
    constructor
    · exact_mod_cast (show -(16 : ℝ) < (coord w u.1 : ℝ) - coord w v.1 by linarith [hx.1, hy.2])
    · exact_mod_cast (show (coord w u.1 : ℝ) - coord w v.1 < 16 by linarith [hx.2, hy.1])
  have hdiff := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg p)]
    exact habs.trans_le (by exact_mod_cast hp16))
  exact Prod.ext (coord_injective hw (sub_eq_zero.mp hdiff) hj) hc

section LineWeights

variable {α : Type*} [Fintype α] [DecidableEq α]

def lineMass (x z : Option α) : ℝ := if x.isSome || z.isSome then atom α else 1

theorem line_balance (x z y t : Option α) :
    lineMass x z * lineStep x z y t = lineMass y t * lineStep y t x z := by
  cases x <;> cases z <;> cases y <;> cases t <;>
    simp [lineMass, lineStep, hit, eq_comm]

theorem centered_abs_sum (v : α) :
    ∑ l : α, |hit v l - atom α| ≤ 2 := by
  let : Nonempty α := ⟨v⟩
  have ha : 0 ≤ atom α := by unfold atom; positivity
  calc ∑ l : α, |hit v l - atom α| ≤ ∑ l : α, (hit v l + atom α) := by
         refine Finset.sum_le_sum fun l _ => ?_
         have hh : 0 ≤ hit v l := by unfold hit; split <;> norm_num
         simpa only [abs_of_nonneg hh, abs_of_nonneg ha] using abs_sub (hit v l) (atom α)
    _ = 2 := by
         rw [Finset.sum_add_distrib, sum_hit_right, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
           mul_comm, atom_mul_card]
         norm_num

theorem centered_abs_le (v l : α) :
    |hit v l - atom α| ≤ 1 := by
  let : Nonempty α := ⟨v⟩
  have hpos : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ atom α := by unfold atom; positivity
  have ha' : atom α ≤ 1 := by
    unfold atom
    exact inv_le_one_of_one_le₀ hpos
  have hh : 0 ≤ hit v l ∧ hit v l ≤ 1 := by unfold hit; split <;> norm_num
  rw [abs_le]
  constructor <;> linarith [hh.1, hh.2]

end LineWeights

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
      obtain ⟨_, hmem, he⟩ := prodcard_members (ε := ε) (Jp := Jp) hH (Finset.mem_filter.mp hc).2
      refine ⟨Finset.mem_pi.mpr hmem, he.trans ?_⟩
      exact (Finset.prod_attach Jp (fun j => ∏ p ∈ members ε H c j, p)).symm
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
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]

open Classical in
theorem initial_mass_le_one {H k m N : ℕ} {ε : ℝ} {Jp : Finset ℕ}
    (hH : 4 ≤ H) (hk : Jp.card = k) (hv : 0 < VV ε H Jp) :
    ∑ c ∈ (Finset.Icc 1 N).filter (IsProdCard ε H Jp m),
      ((m.factorial : ℝ) ^ k / (VV ε H Jp) ^ m) *
        ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
  classical
  have h := prodCard_sum_inv_le (H := H) (ε := ε) (m := m) (N := N) hH hk
  change (m.factorial : ℝ) ^ k *
    ∑ c ∈ (Finset.Icc 1 N).filter (IsProdCard ε H Jp m), (1 : ℝ) / c ≤ (VV ε H Jp) ^ m at h
  have hpoint {c : ℕ} (hc : IsProdCard ε H Jp m c) :
      ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ (1 : ℝ) / c := by
    have hs := (prodcard_members hH hc).1
    calc ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
           ≤ ∏ p ∈ c.primeFactors, (1 : ℝ) / p := by
             refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
             exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
               (by linarith)
      _ = (1 : ℝ) / c := by
        simp only [one_div, Finset.prod_inv_distrib]
        apply congrArg (fun x : ℝ => x⁻¹)
        exact (Nat.cast_prod (R := ℝ) id c.primeFactors).symm.trans
          (congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hs))
  rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_one (pow_pos hv _)]
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ hc => hpoint (Finset.mem_filter.mp hc).2) (by positivity)).trans h

abbrev Vertex := Point × ℕ

def pathPrimes {n : ℕ} (γ : Fin n → Vertex) : Finset ℕ :=
  Finset.univ.biUnion (fun j => (γ j).2.primeFactors)

def agreeLines {n : ℕ} (γ : Fin n → Vertex) : Prop :=
  ∀ p ∈ pathPrimes γ, ∀ j k, p ∣ (γ j).2 → p ∣ (γ k).2 → (p : ℤ) ∣ det (γ j).1 (γ k).1

def liftDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, Fact (P i).Prime] {n : ℕ} (γ : Fin (n + 1) → Vertex) : ℝ :=
  let flags := fun j => primeFlags P (γ j).1 (γ j).2
  (∏ i, activeWeight (flags 0 i)) *
    propagate (fun x z y t => ∏ i, lineStep (x i) (z i) (y i) (t i))
      (fun t => ∏ i, if t i = none then (1 : ℝ) else 0)
      (List.ofFn (fun j : Fin n => flags j.succ)) (flags 0) (fun _ => none)

open Classical in
/-- Averaging over one line per prime enforces all determinant conditions on its active
vertices, including vertices belonging to different active runs. -/
theorem path_density_eq_frozen {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, Fact (P i).Prime] (hi : Function.Injective P) {n : ℕ} (γ : Fin (n + 1) → Vertex)
    (hw : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1) (hc : ∀ j, (γ j).2 ≠ 0)
    (hcover : ∀ p ∈ pathPrimes γ, ∃ i, P i = p) :
    liftDensity P γ = if agreeLines γ then
      ∏ p ∈ pathPrimes γ, (1 : ℝ) / ((p : ℝ) + 1) else 0 := by
  classical
  unfold liftDensity
  rw [determinant_path_transfer P (fun j => (γ j).1) (fun j => (γ j).2) hw]
  let T := Finset.univ.filter (fun i => ∃ j, P i ∣ (γ j).2)
  have hmem (i : ι) (j : Fin (n + 1)) (h : P i ∣ (γ j).2) : P i ∈ pathPrimes γ :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Nat.mem_primeFactors.mpr
      ⟨Fact.out, h, hc j⟩⟩
  have himg : T.image P = pathPrimes γ := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      exact hmem i j hj
    · intro hp
      obtain ⟨i, rfl⟩ := hcover p hp
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j, Nat.dvd_of_mem_primeFactors hj⟩, rfl⟩
  have he : (∀ i j k, P i ∣ (γ j).2 → P i ∣ (γ k).2 → (P i : ℤ) ∣ det (γ j).1 (γ k).1) ↔
      agreeLines γ := by
    constructor
    · intro h p hp j k hj hk
      obtain ⟨i, rfl⟩ := hcover p hp
      exact h i j k hj hk
    · intro h i j k hj hk
      exact h (P i) (hmem i j hj) j k hj hk
  by_cases h : agreeLines γ
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, ← himg, Finset.prod_image hi.injOn]
    exact (Finset.prod_filter ..).symm
  · rw [ite_eq_right (fun hg => h (he.mp hg)), ite_eq_right h]

section PathSums

variable {β σ 𝕜 : Type*} [CommSemiring 𝕜]

def edgeProduct (E : β → β → 𝕜) (x : β) : List β → 𝕜
  | [] => 1
  | y :: ys => E x y * edgeProduct E y ys

theorem edgeProduct_fin {n : ℕ} (E : β → β → 𝕜) (γ : Fin (n + 1) → β) :
    edgeProduct E (γ 0) (List.ofFn fun j : Fin n => γ j.succ) =
      ∏ j : Fin n, E (γ j.castSucc) (γ j.succ) := by
  induction n with
  | zero => simp [edgeProduct, List.ofFn_zero]
  | succ m ih =>
    rw [List.ofFn_succ, edgeProduct, Fin.prod_univ_succ]
    exact congrArg (E (γ 0) (γ 1) * ·) (ih (fun j => γ j.succ))

variable [Fintype σ]

theorem propagate_scalar (E : β → β → 𝕜) (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜)
    (xs : List β) (x : β) (z : σ) :
    propagate (fun x z y t => E x y * K x z y t) b xs x z =
      edgeProduct E x xs * propagate K b xs x z := by
  induction xs generalizing x z with
  | nil => simp [propagate, edgeProduct]
  | cons y ys ih =>
    simp only [propagate, edgeProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih]
    ring

theorem propagate_hom {𝕜' : Type*} [CommSemiring 𝕜'] (φ : 𝕜 →+* 𝕜')
    (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜) (xs : List β) (x : β) (z : σ) :
    φ (propagate K b xs x z) =
      propagate (fun x z y t => φ (K x z y t)) (fun t => φ (b t)) xs x z := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih => simp only [propagate, map_sum, map_mul, ih]

theorem propagate_map {δ : Type*} (g : β → δ) (K : δ → σ → δ → σ → 𝕜) (b : σ → 𝕜)
    (xs : List β) (x : β) (z : σ) :
    propagate K b (xs.map g) (g x) z =
      propagate (fun x z y t => K (g x) z (g y) t) b xs x z := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, propagate, ih]

def kernelIter [Fintype β] (K : β → σ → β → σ → 𝕜) (b : β → σ → 𝕜) : ℕ → β → σ → 𝕜
  | 0, x, z => b x z
  | n + 1, x, z => ∑ y, ∑ t, K x z y t * kernelIter K b n y t

theorem sum_cons {δ : Type*} [Fintype δ] {n : ℕ} (f : (Fin (n + 1) → δ) → 𝕜) :
    ∑ γ, f γ = ∑ x, ∑ ys : Fin n → δ, f (Fin.cons x ys) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => δ)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_continuations [Fintype β] (K : β → σ → β → σ → 𝕜) (b : β → σ → 𝕜)
    (n : ℕ) (x : β) (z : σ) :
    ∑ ys : Fin n → β, propagate K (b (Fin.cons (α := fun _ : Fin (n + 1) => β) x ys (Fin.last n)))
        (List.ofFn ys) x z =
      kernelIter K b n x z := by
  induction n generalizing x z with
  | zero => simp [kernelIter, propagate, List.ofFn_zero, Fin.last_zero]
  | succ n ih =>
    rw [sum_cons]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last, propagate, kernelIter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← ih]

end PathSums

structure MomentParams where
  ε : ℝ
  A : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  H : ℕ
  Jp : Finset ℕ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  s : ℝ
  t : ℝ
  r : ℝ

namespace MomentParams

open Classical

variable (P : MomentParams)

def R : ℕ := 2 ^ ⌊(1 / 2 - P.ε / 16) * Real.log (LL P.H) / Real.log 2⌋₊
def κ : ℝ := ((JJ P.ε P.H + 1).factorial : ℝ) ^ P.k / VV P.ε P.H P.Jp ^ (JJ P.ε P.H + 1)
def level : ℝ := LL P.H ^ P.A
def active : Finset ℕ := AY P.ε P.H P.Jp P.Y
def cset : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (IsProdCard P.ε P.H P.Jp (JJ P.ε P.H + 1))
def divisors (c : ℕ) := c.divisors.filter (fun b => b ∈ P.active ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)
def cofactors (c : ℕ) := (P.divisors c).image (fun b => c / b)
def productsOn (I : Finset ℕ) := (Finset.Icc 1 P.H).filter (IsActiveProd P.ε P.H I)
def logScale (i : ℕ) := (2 : ℝ) ^ i * LL P.H ^ (P.ε / 8)

def exceptional (c : ℕ) (r : ℝ) (I : Finset ℕ) (i T : ℕ) : Prop :=
  ∃ d₁ ∈ P.cofactors c, ∃ d₂ ∈ P.cofactors c,
    ∃ Z₁ ∈ P.productsOn (I.erase i), ∃ Z₂ ∈ P.productsOn (I.erase i),
      d₁ * Z₁ ≠ d₂ * Z₂ ∧
      distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (T : ℝ) * r) <
        100 * Real.exp (-P.logScale i)

def good (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ P.divisors c, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I ∈ P.Jp.powerset, ∀ hI : I.Nonempty,
    let i := I.max' hI
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional c r I i),
      (1 : ℝ) / ((T : ℝ) * VV P.ε P.H (P.Jp \ I)) ≤ Real.exp (-(P.logScale i) / 4))

def wbox : Finset Point :=
  let W := Wbd P.D P.Y
  (Finset.Icc (-W) W ×ˢ Finset.Icc (-W) W).filter
    (fun w => Int.gcd w.1 w.2 = 1 ∧ 1 ≤ P.s * tau P.r w ∧ P.s * tau P.r w ≤ 16 ∧
      1 ≤ P.t * tau P.r w - (P.H / (((P.D * P.Y * P.M : ℕ) : ℝ) * P.N₀ * P.s)) * w.2 ∧
      P.t * tau P.r w - (P.H / (((P.D * P.Y * P.M : ℕ) : ℝ) * P.N₀ * P.s)) * w.2 ≤ 2)

def states := (P.wbox ×ˢ P.cset).filter (fun u => P.good u.2 (rrel P.r u.1))
def primes := P.states.biUnion (fun u => u.2.primeFactors)

def allowed (u v : Vertex) : Prop :=
  let d := Nat.gcd u.2 v.2
  u.2 / d ∈ P.active ∧ v.2 / d ∈ P.active ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ det u.1 v.1

def edge (u v : Vertex) : ℂ :=
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  let a := v.2 / d
  (((1 : ℝ) / (((JJ P.ε P.H + 1 : ℝ) ^ P.k) * VV P.ε P.H P.Jp) * (P.D / (d : ℝ)) *
    P.η (a / (P.Y : ℝ)) * P.η (b / (P.Y : ℝ))) : ℂ) *
    Hrel P.ψ P.level P.Y ((-det u.1 v.1) / (d : ℤ)) a b

def closedWalk {n : ℕ} (γ : Fin (n + 1) → Vertex) : Prop :=
  (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧ ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)

def moment (n : ℕ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter (fun γ =>
    (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
    (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ),
      (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ)

local instance primeFact (q : P.primes) : Fact q.val.Prime := by
  obtain ⟨u, _, h⟩ := Finset.mem_biUnion.mp q.property
  exact ⟨Nat.prime_of_mem_primeFactors h⟩

def density {n : ℕ} (γ : Fin (n + 1) → Vertex) := liftDensity (fun i : P.primes => i.val) γ

theorem state_props {u : Vertex} (hu : u ∈ P.states) :
    Int.gcd u.1.1 u.1.2 = 1 ∧ u.2 ≠ 0 ∧ u.1 ∈ P.wbox ∧ u.2 ∈ P.cset ∧ P.good u.2 (rrel P.r u.1) := by
  obtain ⟨hbox, hg⟩ := Finset.mem_filter.mp hu
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hbox
  have hprim := (Finset.mem_filter.mp hw).2.1
  have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  exact ⟨hprim, by omega, hw, hc, hg⟩

theorem moment_transfer (n : ℕ) :
    P.moment n =
      ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter P.closedWalk,
        (P.κ : ℂ) * (P.density γ : ℂ) *
          ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) := by
  classical
  unfold moment
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hv (j) := P.state_props (Fintype.mem_piFinset.mp hγ j)
  have hcov (p : ℕ) (hp : p ∈ pathPrimes γ) : ∃ q : P.primes, q.val = p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨⟨p, Finset.mem_biUnion.mpr ⟨γ j, Fintype.mem_piFinset.mp hγ j, hj⟩⟩, rfl⟩
  rw [density, path_density_eq_frozen _ Subtype.val_injective γ (fun j => (hv j).1)
    (fun j => (hv j).2.1) hcov]
  by_cases hc : P.closedWalk γ
  · obtain ⟨h₀, hn, he⟩ := hc
    by_cases ha : agreeLines γ <;> simp [closedWalk, h₀, hn, he, ha, Complex.ofReal_prod]
  · have h : ¬ ((γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
        (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ) :=
      fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right h, ite_eq_right hc]

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

section WalkOperators

variable {β σ : Type*} {𝕜 : Type*} [CommSemiring 𝕜]

theorem sum_subtype_paths [DecidableEq β] {n : ℕ} (S : Finset β) (f : (Fin n → β) → 𝕜) :
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin n => S), f γ =
      ∑ γ : Fin n → S, f (fun j => (γ j).1) := by
  classical
  symm
  refine Finset.sum_bij' (fun (γ : Fin n → S) _ j => (γ j).1)
    (fun γ h j => ⟨γ j, Fintype.mem_piFinset.mp h j⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun γ _ => Fintype.mem_piFinset.mpr fun j => (γ j).2
  · exact fun _ _ => Finset.mem_univ _
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

variable [Fintype σ]

theorem propagate_boundary_scalar (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜)
    (a : 𝕜) (xs : List β) (x : β) (z : σ) :
    propagate K (fun t => a * b t) xs x z = a * propagate K b xs x z := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih =>
    simp only [propagate, ih]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_walk_operator [Fintype β] (K : β → σ → β → σ → 𝕜)
    (a : β → 𝕜) (b : β → σ → 𝕜) (n : ℕ) (z : σ) :
    ∑ γ : Fin (n + 1) → β, a (γ 0) * propagate K (b (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) z =
        ∑ x, a x * kernelIter K b n x z := by
  rw [sum_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_continuations]

theorem restrict_kernelIter [Fintype β] (K : β → σ → β → σ → 𝕜) (size : σ → ℕ) (k : ℕ)
    (hK : ∀ u z v t, K u z v t ≠ 0 → size t ≤ size z + k)
    (b : β → σ → 𝕜) (m n : ℕ) (u : β) (z : σ) (hn : size z + k * n ≤ m) :
    kernelIter K b n u z = kernelIter
      (fun u z v t => if size z ≤ m ∧ size t ≤ m then K u z v t else 0) b n u z := by
  induction n generalizing u z with
  | zero => rfl
  | succ n ih =>
    simp only [kernelIter]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.mul_succ] at hn
    by_cases h : K u z v t = 0
    · simp [h]
    · have ht := hK u z v t h
      rw [ite_eq_left (show size z ≤ m ∧ size t ≤ m by constructor <;> omega),
        ih v t (by omega)]

end WalkOperators

namespace MomentParams

open Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Memory := (q : P.primes) → Option (Option (ZMod q.val))

def vacuum : P.Memory := fun _ => none

def flag (u : Vertex) := primeFlags (fun q : P.primes => q.val) u.1 u.2

def lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℝ :=
  ∏ q, lineStep (P.flag u q) (z q) (P.flag v q) (t q)

def initialWeight (u : Vertex) : ℝ := ∏ q, activeWeight (P.flag u q)

def endWeight (t : P.Memory) : ℝ := ∏ q, if t q = none then 1 else 0

def projectedEdge (u v : Vertex) := if P.allowed u v then P.edge u v else 0

def positionIndicator (u : Vertex) : ℂ := if u.1 = (1, 0) then 1 else 0

def transfer (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℂ :=
  P.projectedEdge u v * (P.lineTransition u z v t : ℂ)

def startWeight (u : Vertex) : ℂ := (P.κ : ℂ) * (P.initialWeight u : ℂ) * positionIndicator u

def finishWeight (u : Vertex) (t : P.Memory) : ℂ := positionIndicator u * (P.endWeight t : ℂ)

theorem endWeight_indicator (t : P.Memory) : P.endWeight t = if t = P.vacuum then 1 else 0 := by
  unfold endWeight
  rw [Fintype.prod_ite_zero]
  by_cases he : t = P.vacuum
  · subst t
    simp [vacuum]
  · have hn : ¬∀ q, t q = none := fun h => he (funext h)
    rw [ite_eq_right hn, ite_eq_right he]

theorem transfer_on_path {n : ℕ} (γ : Fin (n + 1) → Vertex) :
    P.startWeight (γ 0) * propagate P.transfer (P.finishWeight (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) P.vacuum =
      if P.closedWalk γ then (P.κ : ℂ) * (P.density γ : ℂ) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
  let xs := List.ofFn (fun j : Fin n => γ j.succ)
  have hL : P.density γ = P.initialWeight (γ 0) *
      propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum := by
    unfold density liftDensity
    change _ * propagate _ _ _ _ _ = _ * _
    congr 1
    have he : List.ofFn (fun j : Fin n => P.flag (γ j.succ)) = xs.map P.flag := by
      rw [List.map_ofFn]
      rfl
    change propagate _ _ (List.ofFn fun j : Fin n => P.flag (γ j.succ)) (P.flag (γ 0)) P.vacuum = _
    rw [he]
    exact propagate_map P.flag _ _ xs (γ 0) P.vacuum
  have he : (∏ j : Fin n, P.projectedEdge (γ j.castSucc) (γ j.succ)) =
      if ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) then
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
        by_cases h : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)
        · rw [ite_eq_left h]
          exact Finset.prod_congr rfl fun j _ => ite_eq_left (h j)
        · rw [ite_eq_right h]
          obtain ⟨j, hj⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  change P.startWeight (γ 0) * propagate
    (fun u z v t => P.projectedEdge u v * (P.lineTransition u z v t : ℂ))
    (fun t => positionIndicator (γ (Fin.last n)) * (P.endWeight t : ℂ))
    (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum = _
  rw [propagate_boundary_scalar, propagate_scalar, edgeProduct_fin, he]
  have hcast := propagate_hom Complex.ofRealHom P.lineTransition P.endWeight xs (γ 0) P.vacuum
  change ((propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum : ℝ) : ℂ) =
    propagate (fun u z v t => (P.lineTransition u z v t : ℂ)) (fun t => (P.endWeight t : ℂ))
      (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum at hcast
  rw [← hcast, hL]
  simp only [startWeight, closedWalk, positionIndicator, Complex.ofReal_mul]
  by_cases h₀ : (γ 0).1 = (1, 0) <;> by_cases hn : (γ (Fin.last n)).1 = (1, 0) <;>
    by_cases ha : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) <;>
    simp [h₀, hn, ha]
  ring

theorem matrix_moment (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
        (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.moment_transfer, Finset.sum_filter]
  simp_rw [← P.transfer_on_path]
  rw [sum_subtype_paths]
  let K := fun (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) => P.transfer u.val z v.val t
  let b := fun (u : P.states) t => P.finishWeight u.val t
  let a := fun (u : P.states) => P.startWeight u.val
  convert (sum_walk_operator K a b n P.vacuum) using 1
  apply Finset.sum_congr rfl
  intro γ _
  apply congrArg (P.startWeight (γ 0).val * ·)
  have he : List.ofFn (fun j : Fin n => (γ j.succ).val) =
      (List.ofFn (fun j : Fin n => γ j.succ)).map Subtype.val := by
    rw [List.map_ofFn]
    rfl
  rw [he]
  exact propagate_map Subtype.val P.transfer _ _ _ _

theorem active_card {H k a : ℕ} {ε : ℝ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hJ : Jp.card = k) (ha : IsActiveProd ε H Jp a) : a.primeFactors.card = k := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro i hi j hj h
    by_contra hne
    have hpi := (hf i hi).2.2
    rw [h] at hpi
    exact ADPARAMS_inInt_disjoint hH hne hpi (hf j hj).2.2
  rw [(ADPARAMS_sqfree_prod _ _ (fun j hj => (hf j hj).1) hinj).2.1,
    Finset.card_image_of_injOn hinj, hJ]

def support (z : P.Memory) := Finset.univ.filter (fun q => z q ≠ none)

theorem support_vacuum : P.support P.vacuum = ∅ := by simp [support, vacuum]

theorem support_step {u v : Vertex} {z t : P.Memory} (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (h : P.transfer u z v t ≠ 0) : (P.support t).card ≤ (P.support z).card + P.k := by
  classical
  have hloc : P.lineTransition u z v t ≠ 0 := by
    intro he
    apply h
    simp [transfer, he]
  have hA : P.allowed u v := by
    by_contra h'
    apply h
    simp [transfer, projectedEdge, h']
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  have hbc : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := hA.1
  have hbn : b ≠ 0 := fun he => (P.state_props hu).2.1 (by simpa [he] using hbc.symm)
  have hcard : b.primeFactors.card = P.k :=
    active_card hH hJ (Finset.mem_filter.mp hb).2
  have hm : Set.MapsTo (fun q : P.primes => q.val)
      (P.support t \ P.support z : Finset _) (b.primeFactors : Set ℕ) := by
    intro q hq
    obtain ⟨ht, hz⟩ := Finset.mem_sdiff.mp hq
    have ht' : t q ≠ none := (Finset.mem_filter.mp ht).2
    have hz' : z q = none := by simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] using hz
    have hq' := Finset.prod_ne_zero_iff.mp hloc q (Finset.mem_univ _)
    change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ht'
    rw [hz', hl] at hq'
    by_cases huq : q.val ∣ u.2 <;> by_cases hvq : q.val ∣ v.2
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · have hd : ¬ q.val ∣ d := fun hh => hvq (hh.trans (Nat.gcd_dvd_right _ _))
      have hup : q.val ∣ b * d := hbc ▸ huq
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hup).resolve_right hd, hbn⟩
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
  have hh := Finset.card_le_card_of_injOn _ hm Subtype.val_injective.injOn
  rw [hcard] at hh
  calc (P.support t).card ≤ ((P.support t \ P.support z) ∪ P.support z).card := by
         apply Finset.card_le_card
         intro q hq
         by_cases hq' : q ∈ P.support z
         · exact Finset.mem_union_right _ hq'
         · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hq'⟩)
    _ ≤ _ := by have := Finset.card_union_le (P.support t \ P.support z) (P.support z); omega

def restricted (m : ℕ) (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) : ℂ :=
  if (P.support z).card ≤ m ∧ (P.support t).card ≤ m then P.transfer u.val z v.val t else 0

theorem restrict_iter (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (m n : ℕ) (u : P.states)
    (z : P.Memory) (b : P.states → P.Memory → ℂ) (hn : (P.support z).card + P.k * n ≤ m) :
    kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t) b n u z =
      kernelIter (P.restricted m) b n u z := by
  exact restrict_kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
    (fun z => (P.support z).card) P.k (fun u _ _ _ he => P.support_step hH hJ u.property he)
    b m n u z hn

/-- Each step can add at most one inactive label per selected prime interval. This makes
the support cutoff exact for a walk of the specified length. -/
theorem bounded_matrix_moment (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (P.restricted (P.k * n)) (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.matrix_moment]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.restrict_iter hH hJ (P.k * n) n x P.vacuum _ (by simp [P.support_vacuum])]

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

section WeightedMatrices

variable {ι : Type*} [Fintype ι]

def energy (μ : ι → ℝ) (x : ι → ℂ) : ℝ := ∑ i, μ i * ‖x i‖ ^ 2

def length₂ (μ : ι → ℝ) (x : ι → ℂ) : ℝ := Real.sqrt (energy μ x)

def pairing (μ : ι → ℝ) (x y : ι → ℂ) : ℂ :=
  ∑ i, (μ i : ℂ) * (star (x i) * y i)

def matVec (K : ι → ι → ℂ) (y : ι → ℂ) (i : ι) : ℂ := ∑ j, K i j * y j

def weightedBound (μ : ι → ℝ) (K : ι → ι → ℂ) (B : ℝ) : Prop :=
  ∀ x y, ‖pairing μ x (matVec K y)‖ ≤ B * length₂ μ x * length₂ μ y

theorem weighted_cs (μ a b : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∑ i, μ i * a i * b i ≤
      Real.sqrt (∑ i, μ i * (a i) ^ 2) * Real.sqrt (∑ i, μ i * (b i) ^ 2) := by
  have he (i : ι) : μ i * a i * b i = (Real.sqrt (μ i) * a i) * (Real.sqrt (μ i) * b i) := by
    linear_combination -(a i * b i) * Real.sq_sqrt (hμ i)
  simp_rw [he]
  simpa only [mul_pow, Real.sq_sqrt (hμ _)] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => Real.sqrt (μ i) * a i) (fun i => Real.sqrt (μ i) * b i)

theorem pairing_le (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (x y : ι → ℂ) :
    ‖pairing μ x y‖ ≤ length₂ μ x * length₂ μ y := by
  calc ‖pairing μ x y‖ ≤ ∑ i, ‖(μ i : ℂ) * (star (x i) * y i)‖ := norm_sum_le _ _
    _ = ∑ i, μ i * ‖x i‖ * ‖y i‖ := by
      exact Finset.sum_congr rfl fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), norm_mul, norm_star,
          mul_assoc]
    _ ≤ _ := weighted_cs μ (fun i => ‖x i‖) (fun i => ‖y i‖) hμ

theorem pairing_self_norm (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (x : ι → ℂ) :
    ‖pairing μ x x‖ = length₂ μ x ^ 2 := by
  have hs (i : ι) : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hn : 0 ≤ energy μ x := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)
  have he : pairing μ x x = (energy μ x : ℂ) := by
    simp only [pairing, energy, hs, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, length₂, Real.sq_sqrt hn]

theorem apply_weighted_bound {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {K : ι → ι → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : weightedBound μ K B) (y : ι → ℂ) :
    length₂ μ (matVec K y) ≤ B * length₂ μ y := by
  have he := h (matVec K y) y
  rw [pairing_self_norm μ hμ, sq] at he
  by_cases hz : length₂ μ (matVec K y) = 0
  · rw [hz]
    exact mul_nonneg hB (Real.sqrt_nonneg _)
  · have hpos : 0 < length₂ μ (matVec K y) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hpos
    linarith only [he, show B * length₂ μ (matVec K y) * length₂ μ y =
      length₂ μ (matVec K y) * (B * length₂ μ y) by ring]

theorem pairing_iterate_bound {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {K : ι → ι → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : weightedBound μ K B) (b : ι → ℂ) (n : ℕ) :
    ‖pairing μ b ((matVec K)^[n] b)‖ ≤ B ^ n * energy μ b := by
  have hn : length₂ μ ((matVec K)^[n] b) ≤ B ^ n * length₂ μ b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      rw [mul_assoc]
      exact (apply_weighted_bound hμ hB h _).trans (mul_le_mul_of_nonneg_left ih hB)
  calc ‖pairing μ b ((matVec K)^[n] b)‖ ≤ length₂ μ b * length₂ μ ((matVec K)^[n] b) :=
          pairing_le μ hμ _ _
    _ ≤ length₂ μ b * (B ^ n * length₂ μ b) := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = B ^ n * energy μ b := by
      rw [show length₂ μ b * (B ^ n * length₂ μ b) = B ^ n * length₂ μ b ^ 2 by ring,
        length₂, Real.sq_sqrt (show 0 ≤ energy μ b from Finset.sum_nonneg (fun i _ => mul_nonneg (hμ i) (sq_nonneg _)))]

theorem weighted_schur {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, ‖K i j‖ ≤ R) (hc : ∀ j, ∑ i, μ i * ‖K i j‖ ≤ C * μ j) :
    weightedBound μ K (Real.sqrt R * Real.sqrt C) := by
  intro x y
  let W (ij : ι × ι) := μ ij.1 * ‖K ij.1 ij.2‖
  have hw (ij) : 0 ≤ W ij := mul_nonneg (hμ _) (norm_nonneg _)
  have hf : ‖pairing μ x (matVec K y)‖ ≤ ∑ ij, W ij * ‖x ij.1‖ * ‖y ij.2‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    calc ‖(μ i : ℂ) * (star (x i) * matVec K y i)‖ =
            μ i * ‖x i‖ * ‖matVec K y i‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), norm_mul,
                norm_star, mul_assoc]
      _ ≤ μ i * ‖x i‖ * ∑ j, ‖K i j * y j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _)
            (mul_nonneg (hμ _) (norm_nonneg _))
      _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by dsimp only [W]; rw [norm_mul]; ring
  have h₁ : ∑ ij, W ij * ‖x ij.1‖ ^ 2 ≤ R * energy μ x := by
    rw [Fintype.sum_prod_type, energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j, W (i, j) * ‖x i‖ ^ 2 = (∑ j, ‖K i j‖) * (μ i * ‖x i‖ ^ 2) := by
           rw [Finset.sum_mul]
           exact Finset.sum_congr rfl fun j _ => by dsimp only [W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr i) (mul_nonneg (hμ i) (sq_nonneg _))
  have h₂ : ∑ ij, W ij * ‖y ij.2‖ ^ 2 ≤ C * energy μ y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, W (i, j) * ‖y j‖ ^ 2 = (∑ i, μ i * ‖K i j‖) * ‖y j‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (C * μ j) * ‖y j‖ ^ 2 := mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
      _ = _ := mul_assoc _ _ _
  refine (hf.trans (weighted_cs W (fun ij => ‖x ij.1‖) (fun ij => ‖y ij.2‖) hw)).trans ?_
  calc Real.sqrt _ * Real.sqrt _ ≤ Real.sqrt (R * energy μ x) * Real.sqrt (C * energy μ y) :=
         mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hR, Real.sqrt_mul hC]; unfold length₂; ring

end WeightedMatrices

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

theorem kernelIter_eq_matVec {β σ : Type*} [Fintype β] [Fintype σ]
    (K : β → σ → β → σ → ℂ) (b : β → σ → ℂ) (n : ℕ) (u : β) (z : σ) :
    kernelIter K b n u z =
      (matVec (fun (x y : β × σ) => K x.1 x.2 y.1 y.2))^[n]
        (fun x => b x.1 x.2) (u, z) := by
  induction n generalizing u z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [matVec, Fintype.sum_prod_type, kernelIter, ih]

namespace MomentParams

open Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Space := ↥P.states × P.Memory

def weight (x : P.Space) : ℝ := P.κ * ∏ q, lineMass (P.flag x.1.val q) (x.2 q)

def boundary (x : P.Space) : ℂ := P.finishWeight x.1.val x.2

def matrix (m : ℕ) (x y : P.Space) : ℂ := P.restricted m x.1 x.2 y.1 y.2

theorem weight_nonneg (x : P.Space) : 0 ≤ P.weight x := by
  have hv : 0 ≤ VV P.ε P.H P.Jp := Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  apply mul_nonneg
  · dsimp only [κ]
    positivity
  · exact Finset.prod_nonneg (fun _ _ => by unfold lineMass atom; split <;> positivity)

theorem vacuum_weight (u : P.states) :
    P.weight (u, P.vacuum) = P.κ * P.initialWeight u.val := by
  unfold weight initialWeight
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  simp [lineMass, vacuum, activeWeight]

theorem boundary_eq (u : P.states) (z : P.Memory) :
    P.boundary (u, z) = if u.val.1 = (1, 0) ∧ z = P.vacuum then 1 else 0 := by
  simp only [boundary, finishWeight, positionIndicator, endWeight_indicator]
  split_ifs <;> simp_all

theorem initialWeight_eq (u : P.states) :
    P.initialWeight u.val = ∏ p ∈ u.val.2.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
  let T := Finset.univ.filter (fun q : P.primes => q.val ∣ u.val.2)
  have he : T.image Subtype.val = u.val.2.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, (P.state_props u.property).2.1⟩
    · intro hp
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨u.val, u.property, hp⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  rw [← he, Finset.prod_image Subtype.val_injective.injOn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : q.val ∣ u.val.2 <;> simp [flag, primeFlags, h, activeWeight, prime_line_mass]

theorem boundary_energy (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hv : 0 < VV P.ε P.H P.Jp) :
    energy P.weight P.boundary ≤ 1 := by
  let T := Finset.univ.filter (fun u : P.states => u.val.1 = (1, 0))
  let g := fun c : ℕ => P.κ * ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
  have hroot : energy P.weight P.boundary = ∑ u ∈ T, g u.val.2 := by
    unfold energy
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single P.vacuum]
    · rw [P.vacuum_weight, P.initialWeight_eq, P.boundary_eq]
      change P.κ * _ * _ = if u.val.1 = (1, 0) then P.κ * _ else 0
      by_cases h : u.val.1 = (1, 0) <;> simp [h]
    · intro z _ hz
      rw [P.boundary_eq, ite_eq_right (fun hh => hz hh.2)]
      simp
    · simp
  have hinj : Set.InjOn (fun u : P.states => u.val.2) (T : Set _) := by
    intro u hu v hv he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) he
  have hsub : T.image (fun u : P.states => u.val.2) ⊆ P.cset := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact (P.state_props u.property).2.2.2.1
  have hgn (c : ℕ) : 0 ≤ g c := by
    unfold g κ
    positivity
  rw [hroot, ← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hgn c)).trans
    (initial_mass_le_one hH hJ hv)

theorem moment_pairing (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = pairing P.weight P.boundary ((matVec (P.matrix (P.k * n)))^[n] P.boundary) := by
  rw [P.bounded_matrix_moment hH hJ, pairing, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single P.vacuum]
  · rw [P.vacuum_weight, P.boundary_eq, kernelIter_eq_matVec]
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * _ = _
    let v := (matVec (P.matrix (P.k * n)))^[n] P.boundary (u, P.vacuum)
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * v =
      ((P.κ * P.initialWeight u.val : ℝ) : ℂ) *
        (star (if u.val.1 = (1, 0) ∧ P.vacuum = P.vacuum then (1 : ℂ) else 0) * v)
    by_cases h : u.val.1 = (1, 0) <;> simp [positionIndicator, h]
  · intro z _ hz
    simp [P.boundary_eq, hz]
  · simp

theorem moment_bound_of_contraction (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.ε P.H P.Jp) (E : ℝ) (n : ℕ)
    (h : weightedBound P.weight (P.matrix (P.k * n)) (LL P.H ^ (-E))) :
    ‖P.moment n‖ ≤ LL P.H ^ (-(n : ℝ) * E) := by
  have hL := (VJ_one_lt_log_of_four_le hH).le
  have hpos : 0 < LL P.H := lt_of_lt_of_le zero_lt_one hL
  rw [P.moment_pairing hH hJ]
  have hB := (pairing_iterate_bound (P.weight_nonneg) (Real.rpow_pos_of_pos hpos _).le h P.boundary n).trans
    (mul_le_mul_of_nonneg_left (P.boundary_energy hH hJ hv) (pow_nonneg (Real.rpow_pos_of_pos hpos _).le n))
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, show -E * (n : ℝ) = -(n : ℝ) * E by ring] at hB
  exact hB

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

def factors (ε : ℝ) (H : ℕ) (I : Finset ℕ) (a : ℕ) : ℕ → ℕ :=
  if h : IsActiveProd ε H I a then h.choose else fun _ => 1

theorem factors_spec {ε : ℝ} {H a : ℕ} {I : Finset ℕ} (h : IsActiveProd ε H I a) :
    (∀ i ∈ I, inIntP ε H i (factors ε H I a i)) ∧ a = ∏ i ∈ I, factors ε H I a i := by
  simpa only [factors, dite_eq_left h] using h.choose_spec

theorem factor_dvd {ε : ℝ} {H a i : ℕ} {I : Finset ℕ} (ha : IsActiveProd ε H I a)
    (hi : i ∈ I) : factors ε H I a i ∣ a := by
  calc factors ε H I a i ∣ ∏ j ∈ I, factors ε H I a j := Finset.dvd_prod_of_mem _ hi
    _ = a := (factors_spec ha).2.symm

theorem factors_inj {ε : ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd ε H I a) :
    Set.InjOn (factors ε H I a) (I : Set ℕ) := by
  intro i hi j hj hh
  by_contra hne
  have h := ((factors_spec ha).1 i hi).2.2
  rw [hh] at h
  exact ADPARAMS_inInt_disjoint hH hne h ((factors_spec ha).1 j hj).2.2

theorem factors_image {ε : ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd ε H I a) :
    a.primeFactors = I.image (factors ε H I a) := by
  calc a.primeFactors = (∏ j ∈ I, factors ε H I a j).primeFactors := congrArg Nat.primeFactors (factors_spec ha).2
    _ = _ := (ADPARAMS_sqfree_prod _ _ (fun i hi => ((factors_spec ha).1 i hi).1) (factors_inj hH ha)).2.1

theorem prodcard_quotient {H c b m : ℕ} {ε : ℝ} {I : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard ε H I (m + 1) c) (hb : IsActiveProd ε H I b) (hbc : b ∣ c) :
    IsProdCard ε H I m (c / b) ∧ Nat.Coprime b (c / b) := by
  obtain ⟨hsq, hmem, hprod⟩ := prodcard_members hH hc
  let f := factors ε H I b
  have hf := factors_spec hb
  let S := members ε H c
  have hfm (i : ℕ) (hi : i ∈ I) : f i ∈ S i := by
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hf.1 i hi).1, (factor_dvd hb hi).trans hbc, hsq.ne_zero⟩, hf.1 i hi⟩
  have he : b * (∏ i ∈ I, ∏ p ∈ (S i).erase (f i), p) = c := by
    conv_lhs => lhs; rw [hf.2]
    rw [← Finset.prod_mul_distrib, hprod]
    exact Finset.prod_congr rfl (fun i hi => Finset.mul_prod_erase (S i) id (hfm i hi))
  have hbpos : 0 < b := by
    calc 0 < ∏ i ∈ I, f i := Finset.prod_pos (fun i hi => (hf.1 i hi).1.pos)
      _ = b := hf.2.symm
  have hmul := Nat.mul_div_cancel' hbc
  refine ⟨⟨fun i => (S i).erase (f i), fun i hi => ?_, ?_⟩, ?_⟩
  · obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp (hmem i hi)
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs, ?_⟩
    rw [Finset.card_erase_of_mem (hfm i hi), show (S i).card = m + 1 from hcard]
    omega
  · apply Nat.eq_of_mul_eq_mul_left hbpos
    exact hmul.trans he.symm
  · rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1

namespace MomentParams

variable (P : MomentParams)

theorem product_mass (I : Finset ℕ) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / T ≤ VV P.ε P.H I := by
  let f := factors P.ε P.H I
  let F (T : ℕ) (j : ℕ) (_ : j ∈ I) := f T j
  let S := I.pi (fun j => Pj P.ε P.H j)
  let w := fun g : (j : ℕ) → j ∈ I → ℕ => ∏ j : I, (1 : ℝ) / g j.val j.property
  have hm {T} (h : T ∈ P.productsOn I) : IsActiveProd P.ε P.H I T := (Finset.mem_filter.mp h).2
  have hi : Set.InjOn F (P.productsOn I : Set ℕ) := by
    intro T h U h' he
    exact ((factors_spec (hm h)).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (factors_spec (hm h')).2.symm
  have hsub : (P.productsOn I).image F ⊆ S := by
    intro g hg
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hTlo, hThi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hT).1
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (factors_spec (hm hT)).1 j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.one_le,
      (Nat.le_of_dvd (by omega) (factor_dvd (hm hT) hj)).trans hThi⟩, h⟩
  calc ∑ T ∈ P.productsOn I, (1 : ℝ) / T = ∑ T ∈ P.productsOn I, w (F T) := by
         refine Finset.sum_congr rfl fun T hT => ?_
         simp only [w, F, f, one_div, Finset.prod_inv_distrib]
         apply congrArg (fun x : ℝ => x⁻¹)
         have hf : T = ∏ j : I, factors P.ε P.H I T j.val := by
           rw [Finset.prod_coe_sort I (factors P.ε P.H I T)]
           exact (factors_spec (hm hT)).2
         exact_mod_cast hf
    _ = ∑ g ∈ (P.productsOn I).image F, w g := (Finset.sum_image hi).symm
    _ ≤ ∑ g ∈ S, w g := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)
    _ = VV P.ε P.H I := by
      unfold S w VV Vj
      rw [Finset.prod_sum]
      apply Finset.sum_congr rfl
      intro g _
      rfl

theorem normalized_product_mass (I : Finset ℕ) (hv : 0 < VV P.ε P.H I) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / ((T : ℝ) * VV P.ε P.H I) ≤ 1 := by
  simp only [div_mul_eq_div_div, ← Finset.sum_div]
  exact (div_le_one hv).mpr (P.product_mass I)

theorem admissible_divisor {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v) :
    let d := u.2.gcd v.2
    u.2 / d ∈ P.divisors u.2 ∧ d ∈ P.cofactors u.2 := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have hd : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hb : b ∣ u.2 := Nat.div_dvd_of_dvd hd
  have h := (P.state_props hu).2.1
  have he : u.2 / b = d := Nat.div_div_self hd h
  have hh : b ∈ P.divisors u.2 := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hb, h⟩, ha.1, he ▸ ha.2.2.1, he ▸ ha.2.2.2.1⟩
  exact ⟨hh, Finset.mem_image.mpr ⟨b, hh, he⟩⟩

theorem allowed_symm {u v : Vertex} (ha : P.allowed u v) : P.allowed v u := by
  unfold allowed at ha ⊢
  rw [Nat.gcd_comm]
  refine ⟨ha.2.1, ha.1, ha.2.2.1, ha.2.2.2.1, ?_⟩
  rw [show det v.1 u.1 = -det u.1 v.1 by unfold det; ring]
  exact dvd_neg.mpr ha.2.2.2.2

theorem state_good_block {u : Vertex} (hu : u ∈ P.states) {b : ℕ} (hb : b ∈ P.divisors u.2)
    {v : Point} (hdv : ((u.2 / b : ℕ) : ℤ) ∣ det u.1 v) :
    u.1 ∈ Wgood P.H P.M P.N₀ P.Y P.D (u.2 / b) P.s P.t P.r v := by
  obtain ⟨_, _, hw, _, hgood⟩ := P.state_props hu
  obtain ⟨hbox, hu', h₁, h₂, h₃, h₄⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hbox, hu', h₁, h₂, h₃, h₄, hdv, hgood.1 b hb⟩

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

section LocalRows

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

def lineRow (x z y : Option α) : ℝ := ∑ t, |lineStep x z y t|

omit [DecidableEq α] [Nonempty α] in
theorem atom_nonneg : 0 ≤ atom α := by unfold atom; positivity

omit [DecidableEq α] in
theorem atom_le_one : atom α ≤ 1 := by
  unfold atom
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)

omit [Nonempty α] in
theorem lineRow_nonneg (x z y : Option α) : 0 ≤ lineRow x z y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [Nonempty α] in
theorem lineRow_absent (z : Option α) : lineRow none z none = 1 := by
  classical
  simp [lineRow, lineStep, apply_ite abs]

omit [Nonempty α] in
theorem lineRow_birth (v : α) : lineRow none none (some v) = atom α := by
  rw [lineRow, Fintype.sum_option]
  simp [lineStep, abs_of_nonneg (atom_nonneg (α := α))]

omit [Nonempty α] in
theorem lineRow_return (v l : α) :
    lineRow none (some l) (some v) = |hit l v - atom α| := by
  rw [lineRow, Fintype.sum_option]
  simp [lineStep]

omit [Nonempty α] in
theorem lineRow_run (v v' : α) (z : Option α) : lineRow (some v) z (some v') ≤ 1 := by
  cases z <;> rw [lineRow, Fintype.sum_option] <;>
    simp [lineStep, hit, apply_ite abs]
  split <;> norm_num

omit [Nonempty α] in
theorem lineRow_leave (v : α) (z : Option α) : lineRow (some v) z none ≤ 3 := by
  cases z with
  | none =>
    rw [lineRow, Fintype.sum_option]
    simp only [lineStep, abs_one]
    linarith only [centered_abs_sum v]
  | some l =>
    rw [lineRow, Fintype.sum_option]
    simp [lineStep]

omit [Nonempty α] in
theorem lineRow_bounded (x z y : Option α) :
    lineRow x z y ≤
      (if x.isSome ∧ y = none then 3 else 1) *
      (if x = none ∧ y.isSome ∧ z = none then atom α else 1) := by
  cases x with
  | none =>
    cases y with
    | none => simp [lineRow_absent]
    | some v =>
      cases z with
      | none => simp [lineRow_birth]
      | some l => simpa [lineRow_return] using (centered_abs_le l v)
  | some v =>
    cases y with
    | none => simpa using lineRow_leave v z
    | some v' => simpa using lineRow_run v v' z

end LocalRows

namespace MomentParams

open Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def exits (u v : Vertex) := Finset.univ.filter (fun q : P.primes => q.val ∣ u.2 ∧ ¬q.val ∣ v.2)

def births (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q = none)

def returns (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q ≠ none)

theorem sum_lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| = ∏ q, lineRow (P.flag u q) (z q) (P.flag v q) := by
  unfold lineTransition lineRow
  simp_rw [Finset.abs_prod]
  exact (Fintype.prod_sum (fun (q : P.primes) (t : Option (Option (ZMod q.val))) =>
    |lineStep (P.flag u q) (z q) (P.flag v q) t|)).symm

theorem lineRow_bound (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| ≤ (3 : ℝ) ^ (P.exits u v).card *
      ∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1) := by
  rw [P.sum_lineTransition]
  refine (Finset.prod_le_prod₀ (fun q _ => lineRow_nonneg _ _ _) (fun q _ => lineRow_bounded (P.flag u q) (z q) (P.flag v q))).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · rw [← Finset.prod_const, exits, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv])
  · rw [births, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv, prime_line_mass])

theorem exits_card_le {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) : (P.exits u v).card ≤ P.k := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have he : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := ha.1
  have hbn : b ≠ 0 := fun h => (P.state_props hu).2.1 (by simpa [h] using he.symm)
  have hcard := active_card hH hJ (Finset.mem_filter.mp hb).2
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q : P.primes => q.val) _ Subtype.val_injective.injOn
  intro q hq
  obtain ⟨hp, hn⟩ := (Finset.mem_filter.mp hq).2
  have hd : ¬q.val ∣ d := fun hh => hn (hh.trans (Nat.gcd_dvd_right _ _))
  have hh : q.val ∣ b * d := he ▸ hp
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hh).resolve_right hd, hbn⟩

theorem positive_return_of_change {u v : Vertex} {z t : P.Memory}
    (hz : z ≠ t) (h : P.lineTransition u z v t ≠ 0) :
    (P.returns u z v).Nonempty ∨ (P.returns v t u).Nonempty := by
  have hne : ∃ q, z q ≠ t q := by
    by_contra! hg
    exact hz (funext hg)
  obtain ⟨q, hq⟩ := hne
  have hq' := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
  change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2
  · cases h₁ : z q <;> cases h₂ : t q <;> simp [flag, primeFlags, hu, hv, h₁, h₂, lineStep] at hq hq'
  · right
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, ?_⟩⟩
    intro ht
    cases h₁ : z q <;> simp [flag, primeFlags, hu, hv, h₁, ht, lineStep] at hq hq'
  · left
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, ?_⟩⟩
    intro hz'
    cases h₁ : t q <;> simp [flag, primeFlags, hu, hv, h₁, hz', lineStep] at hq hq'
  · simp [flag, primeFlags, hu, hv, lineStep, hq] at hq'

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def divisor (u v : Vertex) := u.2.gcd v.2
def incoming (u v : Vertex) := v.2 / divisor u v
def departing (u v : Vertex) := u.2 / divisor u v

def atPrime (z : P.Memory) (p : ℕ) : Option (Option (ZMod p)) :=
  if h : p ∈ P.primes then z ⟨p, h⟩ else none

def incomingFactor (u v : Vertex) : ℕ → ℕ := factors P.ε P.H P.Jp (incoming u v)

def returnIndices (u : Vertex) (z : P.Memory) (v : Vertex) : Finset ℕ :=
  P.Jp.filter (fun i => P.atPrime z (P.incomingFactor u v i) ≠ none)

def partialProduct (u v : Vertex) (I : Finset ℕ) := ∏ i ∈ I, P.incomingFactor u v i

theorem allowed_arithmetic {u v : Vertex} (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    IsActiveProd P.ε P.H P.Jp (incoming u v) ∧
      IsProdCard P.ε P.H P.Jp (JJ P.ε P.H) (divisor u v) ∧
      Nat.Coprime (incoming u v) u.2 ∧
      v.2 = incoming u v * divisor u v ∧ u.2 = departing u v * divisor u v := by
  let d := divisor u v
  let a := incoming u v
  let b := departing u v
  have hd₁ : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ v.2 := Nat.gcd_dvd_right _ _
  have hb : b ∈ P.active := ha.1
  have ha' : a ∈ P.active := ha.2.1
  have hac := (Finset.mem_filter.mp ha').2
  have hbmul : b * d = u.2 := Nat.div_mul_cancel hd₁
  have hamul : a * d = v.2 := Nat.div_mul_cancel hd₂
  have hp := (P.state_props hv).2.1
  have hpos : 0 < u.2.gcd v.2 := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props hu).2.1)
  have hcop : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hpos).symm
  have h := prodcard_quotient hH (Finset.mem_filter.mp (P.state_props hv).2.2.2.1).2 hac
    (Nat.div_dvd_of_dvd hd₂)
  change IsProdCard P.ε P.H P.Jp (JJ P.ε P.H) (v.2 / a) ∧ Nat.Coprime a (v.2 / a) at h
  rw [show v.2 / a = d from Nat.div_div_self hd₂ hp] at h
  refine ⟨hac, h.1, ?_, hamul.symm, hbmul.symm⟩
  rw [← hbmul]
  exact Nat.coprime_mul_iff_right.mpr ⟨hcop, h.2⟩

theorem partial_mem {u v : Vertex} (ha : P.allowed u v) (hYH : 4 * P.Y ≤ P.H)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) : P.partialProduct u v I ∈ P.productsOn I := by
  let a := incoming u v
  have ha' : a ∈ P.active := ha.2.1
  obtain ⟨hIcc, h⟩ := Finset.mem_filter.mp ha'
  have hf := (factors_spec h).1
  have he := (factors_spec h).2
  have hd : P.partialProduct u v I ∣ a := by
    calc P.partialProduct u v I ∣ ∏ i ∈ P.Jp, P.incomingFactor u v i :=
           Finset.prod_dvd_prod_of_subset _ _ _ hI
      _ = a := he.symm
  have hap : 0 < a := by
    calc 0 < ∏ j ∈ P.Jp, P.incomingFactor u v j := Finset.prod_pos (fun j hj => (hf j hj).1.pos)
      _ = a := he.symm
  have hTpos : 0 < P.partialProduct u v I :=
    Finset.prod_pos (fun i hi => (hf i (hI hi)).1.pos)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hTpos, (Nat.le_of_dvd hap hd).trans
    ((Finset.mem_Icc.mp hIcc).2.trans hYH)⟩, P.incomingFactor u v, fun i hi => hf i (hI hi), rfl⟩

theorem split_product {u v : Vertex} (ha : P.allowed u v) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) {i : ℕ} (hi : i ∈ I) :
    v.2 = P.incomingFactor u v i * (divisor u v * P.partialProduct u v (I.erase i) *
      P.partialProduct u v (P.Jp \ I)) := by
  have h : IsActiveProd P.ε P.H P.Jp (incoming u v) := (Finset.mem_filter.mp ha.2.1).2
  have he := (factors_spec h).2
  have hd : incoming u v * divisor u v = v.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← hd]
  conv_lhs => lhs; rw [he]
  change (∏ j ∈ P.Jp, P.incomingFactor u v j) * _ = _
  rw [← Finset.prod_sdiff hI, ← Finset.mul_prod_erase I (P.incomingFactor u v) hi]
  unfold partialProduct
  ring

def rawDet (u v : Vertex) := det u.1 v.1 = (v.2 : ℤ) - u.2

theorem good_return_fiber {u : Vertex} {z : P.Memory} (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (hs : 0 < P.s) {I : Finset ℕ} {i p T : ℕ} [Fact p.Prime]
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (hp : 16 ≤ p) (hbad : ¬P.exceptional u.2 (rrel P.r u.1) I i T)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧
      P.incomingFactor u v i = p ∧ P.partialProduct u v (P.Jp \ I) = T ∧
      P.atPrime z p = some (line p v.1)) : S.card ≤ 1 := by
  obtain he | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have h₀ := hS v₀ hv₀
  have ha₀ := P.allowed_arithmetic hH hu h₀.1 h₀.2.1
  have hact := (factors_spec ha₀.1).1 i (hI hi)
  have hpd := factor_dvd ha₀.1 (hI hi)
  change inIntP P.ε P.H i (P.incomingFactor u v₀ i) at hact
  change P.incomingFactor u v₀ i ∣ incoming u v₀ at hpd
  rw [h₀.2.2.2.1] at hact hpd
  have hpc : ¬p ∣ u.2 := fun h => hact.1.not_dvd_one (ha₀.2.2.1 ▸ Nat.dvd_gcd hpd h)
  have hbox {u : Vertex} (hu : u ∈ P.states) : P.s * tau P.r u.1 ∈ Set.Icc (1 : ℝ) 16 :=
    ⟨(Finset.mem_filter.mp (P.state_props hu).2.2.1).2.2.1,
      (Finset.mem_filter.mp (P.state_props hu).2.2.1).2.2.2.1⟩
  apply raw_target_fiber_card (p := p) (c := u.2) (Tf := T) hs (P.state_props hu).1 (hbox hu)
    hpc hact.2.2.1 hp S (divisor u) (fun v => P.partialProduct u v (I.erase i))
  · intro v hv
    obtain ⟨hvs, ha, hr, hf, ht, _⟩ := hS v hv
    have hh := P.split_product ha hI hi
    rw [hf, ht] at hh
    exact ⟨hbox hvs, hh, hr⟩
  · intro v hv v' hv'
    have hv'₁ := hS v hv
    have hv'₂ := hS v' hv'
    apply (line_eq_iff (P.state_props hv'₁.1).1 (P.state_props hv'₂.1).1).mp
    exact Option.some.inj (hv'₁.2.2.2.2.2.symm.trans hv'₂.2.2.2.2.2)
  · intro v hv v' hv' hn
    apply le_of_not_gt
    intro he
    have h₁ := (hS v hv).2.1
    have h₂ := (hS v' hv').2.1
    exact hbad ⟨_, (P.admissible_divisor hu h₁).2, _, (P.admissible_divisor hu h₂).2,
      _, P.partial_mem h₁ hYH ((Finset.erase_subset _ _).trans hI),
      _, P.partial_mem h₂ hYH ((Finset.erase_subset _ _).trans hI), hn, he⟩

theorem births_mass_le {u v : Vertex} (z : P.Memory) (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    (∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1)) ≤
      1 / (P.partialProduct u v (P.Jp \ P.returnIndices u z v) : ℝ) := by
  let I := P.Jp \ P.returnIndices u z v
  let f := P.incomingFactor u v
  let a := incoming u v
  have hh := P.allowed_arithmetic hH hu hv ha
  have hf := factors_spec hh.1
  have he : (P.births u z v).image Subtype.val = I.image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨huq, hvq, hz⟩ := (Finset.mem_filter.mp hq).2
      have hpd : ¬q.val ∣ divisor u v := fun hm => huq (hm.trans (Nat.gcd_dvd_left _ _))
      rw [hh.2.2.2.1] at hvq
      have hqa : q.val ∣ a := ((P.primeFact q).out.dvd_mul.mp hvq).resolve_right hpd
      have han : a ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [show incoming u v = 0 from h] using hh.2.2.2.1)
      have hmem := Nat.mem_primeFactors.mpr ⟨(P.primeFact q).out, hqa, han⟩
      rw [factors_image hH hh.1] at hmem
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      change f i = q.val at he
      refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, ?_⟩, he⟩
      intro h
      have hn := (Finset.mem_filter.mp h).2
      change P.atPrime z (f i) ≠ none at hn
      rw [he, atPrime, dite_eq_left q.property] at hn
      exact hn hz
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_sdiff.mp hi).1
      have hfd : f i ∣ a := factor_dvd hh.1 hj
      have hpf := (hf.1 i hj).1
      have hfv : f i ∣ v.2 := hh.2.2.2.1 ▸ hfd.trans (dvd_mul_right _ _)
      have hfu : ¬f i ∣ u.2 := fun h => hpf.not_dvd_one (hh.2.2.1 ▸ Nat.dvd_gcd hfd h)
      have hq : f i ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv,
        Nat.mem_primeFactors.mpr ⟨hpf, hfv, (P.state_props hv).2.1⟩⟩
      have hnone : P.atPrime z (f i) = none := by
        by_contra hn
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hj, hn⟩)
      rw [atPrime, dite_eq_left hq] at hnone
      exact Finset.mem_image.mpr ⟨⟨_, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu, hfv, hnone⟩, rfl⟩
  let g := fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)
  change (∏ q ∈ P.births u z v, g q.val) ≤ _
  have hfI : Set.InjOn f (I : Set ℕ) := (factors_inj hH hh.1).mono (Finset.sdiff_subset : I ⊆ P.Jp)
  rw [← Finset.prod_image (f := g) Subtype.val_injective.injOn, he, Finset.prod_image hfI]
  calc ∏ i ∈ I, g (f i) ≤ ∏ i ∈ I, (1 : ℝ) / (f i : ℝ) := by
         apply Finset.prod_le_prod₀ (fun _ _ => by unfold g; positivity)
         intro i hi
         exact one_div_le_one_div_of_le (by exact_mod_cast (hf.1 i (Finset.mem_sdiff.mp hi).1).1.pos)
           (by linarith)
    _ = _ := by simp only [partialProduct, Nat.cast_prod, one_div, Finset.prod_inv_distrib]; rfl

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

def primeMass (c : ℕ) : ℝ := ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)

theorem primeMass_pos (c : ℕ) : 0 < primeMass c := Finset.prod_pos (fun _ _ => by positivity)

theorem primeMass_mul {a d : ℕ} (h : Nat.Coprime a d) : primeMass (a * d) = primeMass a * primeMass d := by
  simp only [primeMass, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

theorem mwt_eq_primeMass (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) :
    mwt ε H Jp a = primeMass a / VV ε H Jp := by
  simp only [mwt, primeMass, div_eq_mul_inv, one_mul, Finset.prod_inv_distrib, mul_inv_rev]

theorem det_flip (u v : Point) : det v u = -det u v := by unfold det; ring

theorem det_dvd_symm {u v : Point} {d : ℤ} (h : d ∣ det u v) : d ∣ det v u := by
  rw [det_flip]
  exact dvd_neg.mpr h

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def coherent (u : Vertex) (z : P.Memory) : Prop := ∀ q : P.primes, q.val ∣ u.2 → z q = none

def memoryMass (z : P.Memory) := ∏ q : P.primes, if z q = none then (1 : ℝ) else atom (Option (ZMod q.val))

theorem coherent_weight (u : P.states) (z : P.Memory) (h : P.coherent u.val z) :
    P.weight (u, z) = P.κ * P.memoryMass z * primeMass u.val.2 := by
  rw [← show P.initialWeight u.val = primeMass u.val.2 from P.initialWeight_eq u, mul_assoc]
  apply congrArg (P.κ * ·)
  unfold memoryMass initialWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hu : q.val ∣ u.val.2
  · simp [flag, primeFlags, hu, h q hu, lineMass, activeWeight]
  · cases hq : z q <;> simp [flag, primeFlags, hu, hq, lineMass, activeWeight]

theorem diagonal_incoherent {u v : Vertex} {z : P.Memory}
    (h : ¬P.coherent u z ∨ ¬P.coherent v z) : P.lineTransition u z v z = 0 := by
  have he : ∃ q : P.primes, (q.val ∣ u.2 ∨ q.val ∣ v.2) ∧ z q ≠ none := by
    rcases h with h | h <;> unfold coherent at h <;> push Not at h
    · obtain ⟨q, h₁, h₂⟩ := h
      exact ⟨q, Or.inl h₁, h₂⟩
    · obtain ⟨q, h₁, h₂⟩ := h
      exact ⟨q, Or.inr h₁, h₂⟩
  obtain ⟨q, hd, hz⟩ := he
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hz
  apply Finset.prod_eq_zero (i := q) (Finset.mem_univ _)
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;>
    simp_all [flag, primeFlags, lineStep]

theorem diagonal_transition {u v : Vertex} {z : P.Memory} (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v)
    (hz : P.coherent u z) (ht : P.coherent v z) :
    P.lineTransition u z v z = primeMass (incoming u v) := by
  have har := P.allowed_arithmetic hH hu hv ha
  let d := divisor u v
  let a := incoming u v
  have hm : v.2 = a * d := har.2.2.2.1
  have had := har.2.2.1
  have han : a ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [h] using hm)
  have eq_local (q : P.primes) :
      lineStep (P.flag u q) (z q) (P.flag v q) (z q) = if q.val ∣ a then atom (Option (ZMod q.val)) else 1 := by
    have hp := (P.primeFact q).out
    by_cases haq : q.val ∣ a
    · have hvq : q.val ∣ v.2 := hm ▸ haq.trans (dvd_mul_right _ _)
      have huq : ¬q.val ∣ u.2 := fun hh => hp.not_dvd_one (had ▸ Nat.dvd_gcd haq hh)
      simp [flag, primeFlags, huq, hvq, ht q hvq, lineStep, haq]
    · by_cases huq : q.val ∣ u.2 <;> by_cases hvq : q.val ∣ v.2
      · have hdq : q.val ∣ d := Nat.dvd_gcd huq hvq
        have hdet : (q.val : ℤ) ∣ det u.1 v.1 := (show (q.val : ℤ) ∣ (d : ℤ) by exact_mod_cast hdq).trans ha.2.2.2.2
        have hline := (line_eq_iff (P.state_props hu).1 (P.state_props hv).1).mpr hdet
        simp [flag, primeFlags, huq, hvq, hz q huq, lineStep, hline, hit, haq]
      · simp [flag, primeFlags, huq, hvq, hz q huq, lineStep, haq]
      · rw [hm] at hvq
        exact False.elim (huq (((hp.dvd_mul.mp hvq).resolve_left haq).trans (Nat.gcd_dvd_left _ _)))
      · simp [flag, primeFlags, huq, hvq, lineStep, haq]
  let Q := Finset.univ.filter (fun q : P.primes => q.val ∣ a)
  have himg : Q.image Subtype.val = a.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, han⟩
    · intro hp
      have hdv : p ∣ v.2 := hm ▸ (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right _ _)
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hdv, (P.state_props hv).2.1⟩⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  change _ = primeMass a
  rw [lineTransition, primeMass, ← himg, Finset.prod_image Subtype.val_injective.injOn, Finset.prod_filter]
  exact Finset.prod_congr rfl (fun q _ => (eq_local q).trans (by rw [prime_line_mass]))

def residueClass (d : ℕ) (u : Point) := P.wbox.filter (fun v => (d : ℤ) ∣ det v u)

theorem residueClass_eq {u v : Point} (hu : u ∈ P.wbox) (hv : v ∈ P.wbox) {d : ℕ} :
    P.residueClass d u = P.residueClass d v ↔ (d : ℤ) ∣ det u v := by
  have hu' := (Finset.mem_filter.mp hu).2.1
  have hv' := (Finset.mem_filter.mp hv).2.1
  constructor
  · intro h
    have hs : u ∈ P.residueClass d u := Finset.mem_filter.mpr ⟨hu, by simp [det, mul_comm]⟩
    rw [h] at hs
    exact (Finset.mem_filter.mp hs).2
  · intro h
    ext x
    simp only [residueClass, Finset.mem_filter]
    exact and_congr_right (fun _ => ⟨fun hx => dvd_det_of_primitive hu' hx (det_dvd_symm h),
      fun hx => dvd_det_of_primitive hv' hx h⟩)

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem wgood_full_card {H M N₀ Y D d : ℕ} {s t r : ℝ} {v : Point}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1) (S : Finset Point)
    (hS : S ⊆ Wgood H M N₀ Y D d s t r v) : (S.card : ℝ) ≤ 10 ^ 13 * (Y : ℝ) := by
  obtain he | ⟨z₀, hz₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨hdio, hinj, hregion, _⟩ := Wgood_coords hY hD hDd hs hr hv (hS hz₀)
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_box Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap z₀ d
  have hi : Set.InjOn f (S : Set Point) := (LATOP_unimod_injective hmat).comp_injOn (hinj.mono hS)
  have hm : Set.MapsTo f (S : Set Point)
      ((Finset.Icc (-(A : ℤ)) A ×ˢ Finset.Icc (-(B : ℤ)) B : Finset Point) : Set Point) := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion z (hS hz)
    have hboxed := hrect _ _ h₁ h₂ h₃
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hboxed.1),
      Finset.mem_Icc.mpr (abs_le.mp hboxed.2)⟩
  have hc := Finset.card_le_card_of_injOn f hm hi
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hc
  have hend (n : ℕ) : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [hend, hend] at hc
  have hc' : (S.card : ℝ) ≤ (2 * (A : ℝ) + 1) * (2 * (B : ℝ) + 1) := by exact_mod_cast hc
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have ha' : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hb' : (Y : ℝ) ^ ((4 : ℝ) / 5) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (4 : ℝ) / 5 ≤ 1)
  nlinarith only [hc', hA, hB, hAB, ha', hb', hy]

theorem sum_by_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (g : α → ℝ) (w : β → ℝ) (hm : ∀ u ∈ S, f u ∈ T)
    (hf : ∀ t ∈ T, ∑ u ∈ S.filter (fun u => f u = t), g u ≤ w t) :
    ∑ u ∈ S, g u ≤ ∑ t ∈ T, w t := by
  rw [← Finset.sum_fiberwise_of_maps_to hm g]
  exact Finset.sum_le_sum hf

namespace MomentParams

variable (P : MomentParams)

def stored (z : P.Memory) := (P.support z).image Subtype.val

theorem stored_card (z : P.Memory) : (P.stored z).card = (P.support z).card :=
  Finset.card_image_of_injOn Subtype.val_injective.injOn

theorem stored_iff (z : P.Memory) (p : ℕ) : p ∈ P.stored z ↔ P.atPrime z p ≠ none := by
  by_cases h : p ∈ P.primes
  · simp only [atPrime, dite_eq_left h, stored, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.mp hq).2
    · intro hh
      exact ⟨⟨p, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · simp only [atPrime, dite_eq_right h, ne_self_iff_false, iff_false, stored, Finset.mem_image]
    rintro ⟨q, _, rfl⟩
    exact h q.property

theorem cofactors_card {u : Vertex} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hu : u ∈ P.states) : (P.cofactors u.2).card ≤ (JJ P.ε P.H + 1) ^ P.k := by
  have h₁ : P.divisors u.2 ⊆ P.active.filter (fun b => b ∣ u.2) := by
    intro b hb
    have h := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨h.2.1, (Nat.mem_divisors.mp h.1).1⟩
  exact Finset.card_image_le.trans ((Finset.card_le_card h₁).trans
    (active_divisor_count hH hJ (Finset.mem_filter.mp (P.state_props hu).2.2.2.1).2))

def candidateProducts (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :=
  ((P.cofactors u.2) ×ˢ I.pi (fun _ => P.stored z)).image
    (fun dg => dg.1 * T * ∏ i : I, dg.2 i.val i.property)

theorem candidateProducts_card (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :
    (P.candidateProducts u z I T).card ≤ (P.cofactors u.2).card * (P.support z).card ^ I.card := by
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_pi, Finset.prod_const, P.stored_card]

theorem candidate_mem {u v : Vertex} (hu : u ∈ P.states) (z : P.Memory)
    (ha : P.allowed u v) :
    let I := P.returnIndices u z v
    let T := P.partialProduct u v (P.Jp \ I)
    v.2 ∈ P.candidateProducts u z I T := by
  intro I T
  let f := P.incomingFactor u v
  let g (j : ℕ) (_ : j ∈ I) := f j
  have hI : I ⊆ P.Jp := Finset.filter_subset _ _
  have hm : g ∈ I.pi (fun _ => P.stored z) := Finset.mem_pi.mpr
    (fun j hj => (P.stored_iff z _).mpr (Finset.mem_filter.mp hj).2)
  refine Finset.mem_image.mpr ⟨(divisor u v, g), Finset.mem_product.mpr
    ⟨(P.admissible_divisor hu ha).2, hm⟩, ?_⟩
  have he : incoming u v = ∏ i ∈ P.Jp, f i := (factors_spec (Finset.mem_filter.mp ha.2.1).2).2
  have hd : incoming u v * divisor u v = v.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← hd, he, ← Finset.prod_sdiff hI]
  change divisor u v * T * (∏ i : I, f i.val) = _
  rw [Finset.prod_coe_sort I f]
  change divisor u v * (∏ i ∈ P.Jp \ I, f i) * _ = _
  ring

theorem raw_fixed_product {u : Vertex} {c : ℕ} (hu : u ∈ P.states) (hs : 0 < P.s)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ rawDet u v) :
    S.card ≤ 33 := by
  have hbox {v : Vertex} (hv : v ∈ P.states) : P.s * tau P.r v.1 ∈ Set.Icc (1 : ℝ) 16 :=
    ⟨(Finset.mem_filter.mp (P.state_props hv).2.2.1).2.2.1,
      (Finset.mem_filter.mp (P.state_props hv).2.2.1).2.2.2.1⟩
  have hi : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  rw [← Finset.card_image_of_injOn hi]
  apply det_fiber_card (j := (c : ℤ) - u.2) hs (P.state_props hu).1 (hbox hu)
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hvs, hc, hr⟩ := hS v hv
  exact ⟨hbox hvs, hc ▸ hr⟩

theorem fixed_product_in_block {u : Vertex} {c : ℕ} (_hu : u ∈ P.states)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v) :
    S.image Prod.fst ⊆ Wgood P.H P.M P.N₀ P.Y P.D (u.2.gcd c) P.s P.t P.r u.1 := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hvs, hc, ha⟩ := hS v hv
  have hh := (P.admissible_divisor hvs (P.allowed_symm ha)).1
  have hd := Nat.gcd_dvd_left v.2 u.2
  have he := Nat.div_div_self hd (P.state_props hvs).2.1
  have hdet := (P.allowed_symm ha).2.2.2.2
  have h := P.state_good_block hvs hh (v := u.1) (by rw [he]; exact hdet)
  change v.1 ∈ Wgood P.H P.M P.N₀ P.Y P.D (v.2 / (v.2 / v.2.gcd u.2)) P.s P.t P.r u.1 at h
  rw [he, hc, Nat.gcd_comm c u.2] at h
  exact h

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

def cohort (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :=
  P.states.filter (fun v => P.allowed u v ∧ P.returnIndices u z v = I ∧
    P.partialProduct u v (P.Jp \ I) = T)

def matchesLine (u : Vertex) (z : P.Memory) (v : Vertex) (i : ℕ) : Prop :=
  let p := P.incomingFactor u v i
  P.atPrime z p = some (line p v.1)

theorem cohort_maps {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    {v : Vertex} (hv : v ∈ P.cohort u z I T) : v.2 ∈ P.candidateProducts u z I T := by
  obtain ⟨_, ha, hi, ht⟩ := Finset.mem_filter.mp hv
  have h := P.candidate_mem hu z ha
  simpa only [hi, ht] using h

theorem raw_cohort_card {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hs : 0 < P.s) (S : Finset Vertex) (hS : S ⊆ P.cohort u z I T) (hraw : ∀ v ∈ S, rawDet u v) :
    S.card ≤ 33 * (P.cofactors u.2).card * (P.support z).card ^ I.card := by
  let C := P.candidateProducts u z I T
  have hm (v : Vertex) (hv : v ∈ S) : v.2 ∈ C := P.cohort_maps hu z I T (hS hv)
  have he := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
  calc S.card = ∑ c ∈ C, (S.filter (fun v => v.2 = c)).card := he.symm
    _ ≤ ∑ _c ∈ C, 33 := by
         refine Finset.sum_le_sum fun c _ => P.raw_fixed_product (c := c) hu hs _ (fun v hv => ?_)
         obtain ⟨hvs, hvc⟩ := Finset.mem_filter.mp hv
         exact ⟨(Finset.mem_filter.mp (hS hvs)).1, hvc, hraw v hvs⟩
    _ ≤ _ := by
         simp only [Finset.sum_const, smul_eq_mul]
         have hh := P.candidateProducts_card u z I T
         dsimp only [C]
         exact (Nat.mul_le_mul_right 33 hh).trans_eq (by ring)

/-- For a fixed fresh product outside the exceptional set, a matching returning line
determines the target. We sum over the possible stored primes. -/
theorem raw_good_cohort_card {u : Vertex} (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (z : P.Memory) {I : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    (hI : I ⊆ P.Jp) (T : ℕ) (hs : 0 < P.s) (hp : 16 ≤ Real.exp (P.logScale i))
    (hg : ¬P.exceptional u.2 (rrel P.r u.1) I i T)
    (S : Finset Vertex) (hS : S ⊆ P.cohort u z I T)
    (hraw : ∀ v ∈ S, rawDet u v) (hmatch : ∀ v ∈ S, P.matchesLine u z v i) :
    S.card ≤ (P.support z).card := by
  let f := fun v => P.incomingFactor u v i
  have hm (v : Vertex) (hv : v ∈ S) : f v ∈ P.stored z := by
    apply (P.stored_iff z _).mpr
    rw [show P.atPrime z (f v) = some (line (f v) v.1) from hmatch v hv]
    exact Option.some_ne_none _
  have he := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
  rw [← P.stored_card, ← he, Finset.card_eq_sum_ones (P.stored z)]
  refine Finset.sum_le_sum fun p hp' => ?_
  by_cases hf : (S.filter (fun v => f v = p)).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hf
    obtain ⟨hs₀, hp₀⟩ := Finset.mem_filter.mp hv₀
    have ha := (Finset.mem_filter.mp (hS hs₀)).2.1
    have hmem := (factors_spec (Finset.mem_filter.mp ha.2.1).2).1 i (hI hi)
    change inIntP P.ε P.H i (f v₀) at hmem
    rw [hp₀] at hmem
    let : Fact p.Prime := ⟨hmem.1⟩
    have hp16 : 16 ≤ p := by exact_mod_cast hp.trans hmem.2.2.1.le
    apply P.good_return_fiber hH hYH hu hs hi hI hp16 hg
    intro v hv
    obtain ⟨hvs, heq⟩ := Finset.mem_filter.mp hv
    obtain ⟨hs', ha', _, ht⟩ := Finset.mem_filter.mp (hS hvs)
    have hh := hmatch v hvs
    change P.atPrime z (f v) = some (line (f v) v.1) at hh
    rw [heq] at hh
    exact ⟨hs', ha', hraw v hvs, heq, ht, hh⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hf]

theorem major_fixed_count {u : Vertex} (hu : u ∈ P.states) (sc : ScaleConditions P.ε P.H P.k P.Jp
    P.M P.N₀ P.Y P.D P.s P.t P.r) (c : ℕ) (S : Finset Vertex)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v) :
    (S.card : ℝ) ≤ 10 ^ 13 * (P.Y : ℝ) := by
  obtain he | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have hi : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  have hd := (hS v hv).2.2.2.2.1
  rw [(hS v hv).2.1] at hd
  rw [← Finset.card_image_of_injOn hi]
  exact wgood_full_card sc.yOne sc.dOne hd sc.sRange sc.rRange (P.state_props hu).1 _
    (P.fixed_product_in_block hu S hS)

theorem major_fixed_return_count {u : Vertex} (hu : u ∈ P.states) (sc : ScaleConditions P.ε P.H P.k P.Jp
    P.M P.N₀ P.Y P.D P.s P.t P.r) (z : P.Memory) (i : ℕ) (hi : i ∈ P.Jp) (c : ℕ)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v ∧ P.matchesLine u z v i)
    (hH : 4 ≤ P.H) :
    (S.card : ℝ) ≤ 10 ^ 13 * ((P.Y : ℝ) * Real.exp (-(P.logScale i)) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  obtain he | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hvs, hc, ha, hline⟩ := hS v₀ hv₀
  let p := P.incomingFactor u v₀ i
  have hh := P.allowed_arithmetic hH hu hvs ha
  have hp := (factors_spec hh.1).1 i hi
  let : Fact p.Prime := ⟨hp.1⟩
  have hpc : ¬p ∣ u.2 := fun h => hp.1.not_dvd_one (hh.2.2.1 ▸ Nat.dvd_gcd (factor_dvd hh.1 hi) h)
  have hpd : ¬p ∣ u.2.gcd c := fun h => hpc (h.trans (Nat.gcd_dvd_left _ _))
  have hi' : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  have hdd : P.D ≤ u.2.gcd c := hc ▸ ha.2.2.1
  have hmatch (v : Vertex) (hv : v ∈ S) : P.atPrime z p = some (line p v.1) := by
    have he : P.incomingFactor u v i = p := by
      have h := (hS v hv).2.1.trans hc.symm
      simp only [incomingFactor, incoming, divisor, h, p]
    have hl := (hS v hv).2.2.2
    unfold matchesLine at hl
    rw [he] at hl
    exact hl
  have hpair : ∀ w ∈ S.image Prod.fst, ∀ w' ∈ S.image Prod.fst, (p : ℤ) ∣ det w w' := by
    intro w hw w' hw'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hw'
    apply (line_eq_iff (P.state_props (hS v hv).1).1 (P.state_props (hS v' hv').1).1).mp
    exact Option.some.inj ((hmatch v hv).symm.trans (hmatch v' hv'))
  rw [← Finset.card_image_of_injOn hi']
  refine (wgood_line_card sc.yOne sc.dOne hdd sc.sRange sc.rRange (P.state_props hu).1 hpd _
    (P.fixed_product_in_block hu S (fun v hv => ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.1⟩)) hpair).trans ?_
  have hn : (p : ℝ)⁻¹ ≤ Real.exp (-P.logScale i) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hp.2.2.1.le
  rw [div_eq_mul_inv]
  gcongr

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem incoming_prime {u v : Vertex} (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) {p : ℕ} (hp : p.Prime)
    (hpu : ¬p ∣ u.2) (hpv : p ∣ v.2) : ∃ i ∈ P.Jp, P.incomingFactor u v i = p := by
  have hh := P.allowed_arithmetic hH hu hv ha
  have hn : incoming u v ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [h] using hh.2.2.2.1)
  have hd : ¬p ∣ divisor u v := fun h => hpu (h.trans (Nat.gcd_dvd_left _ _))
  rw [hh.2.2.2.1] at hpv
  have hm := Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hpv).resolve_right hd, hn⟩
  rw [factors_image hH hh.1] at hm
  exact Finset.mem_image.mp hm

theorem return_index_exists {u v : Vertex} (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) (z : P.Memory) (h : (P.returns u z v).Nonempty) :
    (P.returnIndices u z v).Nonempty := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨hpu, hpv, hm⟩ := (Finset.mem_filter.mp hq).2
  obtain ⟨i, hi, he⟩ := P.incoming_prime hH hu hv ha (P.primeFact q).out hpu hpv
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
  rw [he, atPrime, dite_eq_left q.property]
  exact hm

theorem lineRow_offline {u v : Vertex} {z : P.Memory} {q : P.primes}
    (hpu : ¬q.val ∣ u.2) (hpv : q.val ∣ v.2) {l : Option (ZMod q.val)}
    (hz : z q = some l) (hline : l ≠ line q.val v.1) :
    ∑ t, |P.lineTransition u z v t| ≤ (3 : ℝ) ^ (P.exits u v).card *
      (∏ p ∈ P.births u z v, (1 : ℝ) / ((p.val : ℝ) + 1)) * atom (Option (ZMod q.val)) := by
  let C (p : P.primes) : ℝ := (if p.val ∣ u.2 ∧ ¬p.val ∣ v.2 then 3 else 1) *
    (if ¬p.val ∣ u.2 ∧ p.val ∣ v.2 ∧ z p = none then atom (Option (ZMod p.val)) else 1)
  let E (p : P.primes) : ℝ := if p = q then atom (Option (ZMod q.val)) else 1
  have hl (p : P.primes) : lineRow (P.flag u p) (z p) (P.flag v p) ≤ C p * E p := by
    by_cases he : p = q
    · subst p
      simp [C, E, flag, primeFlags, hpu, hpv, hz, lineRow_return, hit, hline,
        abs_of_nonneg (atom_nonneg (α := Option (ZMod q.val)))]
    · have hh := lineRow_bounded (P.flag u p) (z p) (P.flag v p)
      by_cases hu : p.val ∣ u.2 <;> by_cases hv : p.val ∣ v.2 <;>
        simpa [C, E, he, flag, primeFlags, hu, hv] using hh
  have he : ∏ p, E p = atom (Option (ZMod q.val)) := by simp [E]
  have hc : ∏ p, C p = (3 : ℝ) ^ (P.exits u v).card *
      ∏ p ∈ P.births u z v, (1 : ℝ) / ((p.val : ℝ) + 1) := by
    unfold C
    rw [Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · rw [← Finset.prod_const, exits, Finset.prod_filter]
    · simp only [births, Finset.prod_filter, prime_line_mass]
  rw [P.sum_lineTransition, ← hc, ← he, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => lineRow_nonneg _ _ _) (fun p _ => hl p)

theorem basic_row_weight {u v : Vertex} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) (z : P.Memory) :
    ∑ t, |P.lineTransition u z v t| ≤
      (3 : ℝ) ^ P.k / (P.partialProduct u v (P.Jp \ P.returnIndices u z v) : ℝ) := by
  have hn : 0 ≤ ∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1) := Finset.prod_nonneg (fun _ _ => by positivity)
  refine (P.lineRow_bound u z v).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (P.exits_card_le hu ha hH hJ))
    (P.births_mass_le z hH hu hv ha) hn (by positivity)

theorem offline_row_weight {u v : Vertex} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) (z : P.Memory) {i : ℕ}
    (hi : i ∈ P.returnIndices u z v) (hoff : ¬P.matchesLine u z v i) :
    ∑ t, |P.lineTransition u z v t| ≤
      (3 : ℝ) ^ P.k / (P.partialProduct u v (P.Jp \ P.returnIndices u z v) : ℝ) *
        Real.exp (-P.logScale i) := by
  let p := P.incomingFactor u v i
  obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hi
  have har := P.allowed_arithmetic hH hu hv ha
  have hmem := (factors_spec har.1).1 i hj
  have hdiv : p ∣ incoming u v := factor_dvd har.1 hj
  have hpc : ¬p ∣ u.2 := fun h => hmem.1.not_dvd_one (har.2.2.1 ▸ Nat.dvd_gcd hdiv h)
  have hpv : p ∣ v.2 := har.2.2.2.1 ▸ hdiv.trans (dvd_mul_right _ _)
  have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv, Nat.mem_primeFactors.mpr
    ⟨hmem.1, hpv, (P.state_props hv).2.1⟩⟩
  let q : P.primes := ⟨p, hq⟩
  have hval : P.atPrime z p = z q := dite_eq_left hq
  change P.atPrime z p ≠ none at hn
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hn
  have hzl : z q = some l := hval.symm.trans hl
  have hne : l ≠ line q.val v.1 := fun he => hoff (hl.trans (congrArg some he))
  have hpnum : (1 : ℝ) / (p + 1) ≤ Real.exp (-P.logScale i) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (hmem.2.2.1.le.trans (by simp [p, incomingFactor]))
  refine (P.lineRow_offline hpc hpv hzl hne).trans ?_
  rw [@prime_line_mass q.val (P.primeFact q)]
  apply mul_le_mul _ hpnum (by positivity)
    (by positivity)
  rw [div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (P.exits_card_le hu ha hH hJ))
    (P.births_mass_le z hH hu hv ha) (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem sum_const_card_bound {α : Type*} (S : Finset α) (f : α → ℝ) {C N : ℝ}
    (hC : 0 ≤ C) (hN : (S.card : ℝ) ≤ N) (hf : ∀ u ∈ S, f u ≤ C) :
    ∑ u ∈ S, f u ≤ N * C := by
  calc ∑ u ∈ S, f u ≤ ∑ _u ∈ S, C := Finset.sum_le_sum hf
    _ = (S.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hC

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def rowMass (u : Vertex) (z : P.Memory) (v : Vertex) := ∑ t, |P.lineTransition u z v t|

def rawTargets (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :=
  (P.cohort u z I T).filter (rawDet u)

def candidateBound (u : Vertex) (z : P.Memory) (I : Finset ℕ) : ℝ :=
  (P.cofactors u.2).card * ((P.support z).card : ℝ) ^ I.card

theorem cohort_weight {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ) {v : Vertex}
    (hv : v ∈ P.cohort u z I T) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) :
    P.rowMass u z v ≤ 3 ^ P.k / (T : ℝ) := by
  obtain ⟨hvs, ha, hi, ht⟩ := Finset.mem_filter.mp hv
  simpa only [rowMass, hi, ht] using P.basic_row_weight hH hJ hu hvs ha z

theorem cohort_off_weight {u : Vertex} (z : P.Memory) {I : Finset ℕ} (T : ℕ) {v : Vertex}
    (hv : v ∈ P.cohort u z I T) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    {i : ℕ} (hi : i ∈ I) (hoff : ¬P.matchesLine u z v i) :
    P.rowMass u z v ≤ 3 ^ P.k / (T : ℝ) * Real.exp (-P.logScale i) := by
  obtain ⟨hvs, ha, hI, ht⟩ := Finset.mem_filter.mp hv
  simpa only [rowMass, hI, ht] using P.offline_row_weight hH hJ hu hvs ha z (hI ▸ hi) hoff

theorem raw_cohort_crude {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) (hs : 0 < P.s) :
    ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      33 * P.candidateBound u z I * (3 ^ P.k / (T : ℝ)) := by
  have hcard := P.raw_cohort_card hu z I T hs (P.rawTargets u z I T) (Finset.filter_subset _ _)
    (fun _ hv => (Finset.mem_filter.mp hv).2)
  apply sum_const_card_bound _ _ (by positivity) _
    (fun v hv => P.cohort_weight z I T (Finset.mem_filter.mp hv).1 hH hJ hu)
  unfold candidateBound
  exact_mod_cast (show (P.rawTargets u z I T).card ≤ 33 * ((P.cofactors u.2).card * (P.support z).card ^ I.card) by simpa only [Nat.mul_assoc] using hcard)

theorem raw_cohort_good {u : Vertex} (z : P.Memory) {I : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    (hI : I ⊆ P.Jp) (T : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (hs : 0 < P.s) (hp : 16 ≤ Real.exp (P.logScale i))
    (hg : ¬P.exceptional u.2 (rrel P.r u.1) I i T) :
    ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      ((P.support z).card + 33 * P.candidateBound u z I * Real.exp (-P.logScale i)) *
        (3 ^ P.k / (T : ℝ)) := by
  let S := P.rawTargets u z I T
  let A := S.filter (fun v => P.matchesLine u z v i)
  let B := S.filter (fun v => ¬P.matchesLine u z v i)
  have hsub : S ⊆ P.cohort u z I T := Finset.filter_subset _ _
  have hr (v) (hv : v ∈ S) := (Finset.mem_filter.mp hv).2
  have ha := P.raw_good_cohort_card hH hYH hu z hi hI T hs hp hg A
    ((Finset.filter_subset _ _).trans hsub) (fun v hv => hr v (Finset.mem_filter.mp hv).1)
    (fun _ hv => (Finset.mem_filter.mp hv).2)
  have hb := P.raw_cohort_card hu z I T hs B ((Finset.filter_subset _ _).trans hsub)
    (fun v hv => hr v (Finset.mem_filter.mp hv).1)
  have hb' : (B.card : ℝ) ≤ 33 * P.candidateBound u z I := by
    unfold candidateBound
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hb)
  have h₁ := sum_const_card_bound A (P.rowMass u z) (by positivity : 0 ≤ 3 ^ P.k / (T : ℝ))
    (show (A.card : ℝ) ≤ (P.support z).card by exact_mod_cast ha)
    (fun _ hv => P.cohort_weight z I T (hsub (Finset.mem_filter.mp hv).1) hH hJ hu)
  have h₂ := sum_const_card_bound B (P.rowMass u z)
    (by positivity : 0 ≤ 3 ^ P.k / (T : ℝ) * Real.exp (-P.logScale i)) hb'
    (fun _ hv => P.cohort_off_weight z T (hsub (Finset.mem_filter.mp hv).1) hH hJ hu hi (Finset.mem_filter.mp hv).2)
  have hsum : (∑ v ∈ A, P.rowMass u z v) + (∑ v ∈ B, P.rowMass u z v) =
      ∑ v ∈ S, P.rowMass u z v := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hsum]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem major_cohort_crude {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ) (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (sc : ScaleConditions P.ε P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r) :
    ∑ v ∈ P.cohort u z I T, P.rowMass u z v ≤
      P.candidateBound u z I * (10 ^ 13 * (P.Y : ℝ) * (3 ^ P.k / (T : ℝ))) := by
  let S := P.cohort u z I T
  let C := P.candidateProducts u z I T
  let U := 10 ^ 13 * (P.Y : ℝ) * (3 ^ P.k / (T : ℝ))
  have hcard : (C.card : ℝ) ≤ P.candidateBound u z I := by
    dsimp only [C, candidateBound]
    exact_mod_cast P.candidateProducts_card u z I T
  refine (sum_by_fibers S C Prod.snd (P.rowMass u z) (fun _ => U) (fun _ hv => P.cohort_maps hu z I T hv) ?_).trans ?_
  · intro c _
    let F := S.filter (fun v => v.2 = c)
    have hf (v) (hv : v ∈ F) : v ∈ P.states ∧ v.2 = c ∧ P.allowed u v := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
      exact ⟨(Finset.mem_filter.mp h₁).1, h₂, (Finset.mem_filter.mp h₁).2.1⟩
    exact sum_const_card_bound F _ (by positivity) (P.major_fixed_count hu sc c F hf)
      (fun _ hv => P.cohort_weight z I T (Finset.mem_filter.mp hv).1 hH (Finset.mem_powersetCard.mp sc.intervals).2 hu)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by unfold U; positivity)

theorem major_cohort_return {u : Vertex} (z : P.Memory) {I : Finset ℕ} {i : ℕ}
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (T : ℕ) (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (sc : ScaleConditions P.ε P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r) :
    ∑ v ∈ P.cohort u z I T, P.rowMass u z v ≤ P.candidateBound u z I *
      (10 ^ 13 * (2 * (P.Y : ℝ) * Real.exp (-P.logScale i) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) *
        (3 ^ P.k / (T : ℝ))) := by
  let S := P.cohort u z I T
  let C := P.candidateProducts u z I T
  let W := 3 ^ P.k / (T : ℝ)
  let e := Real.exp (-P.logScale i)
  let U := 10 ^ 13 * (2 * (P.Y : ℝ) * e + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) * W
  have hcard : (C.card : ℝ) ≤ P.candidateBound u z I := by
    dsimp only [C, candidateBound]
    exact_mod_cast P.candidateProducts_card u z I T
  have hJ := (Finset.mem_powersetCard.mp sc.intervals).2
  refine (sum_by_fibers S C Prod.snd (P.rowMass u z) (fun _ => U) (fun _ hv => P.cohort_maps hu z I T hv) ?_).trans ?_
  · intro c _
    let F := S.filter (fun v => v.2 = c)
    let A := F.filter (fun v => P.matchesLine u z v i)
    let B := F.filter (fun v => ¬P.matchesLine u z v i)
    have hf (v) (hv : v ∈ F) : v ∈ P.states ∧ v.2 = c ∧ P.allowed u v := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
      exact ⟨(Finset.mem_filter.mp h₁).1, h₂, (Finset.mem_filter.mp h₁).2.1⟩
    have ha := P.major_fixed_return_count hu sc z i (hI hi) c A (fun v hv => by
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hv
      exact ⟨(hf v hm).1, (hf v hm).2.1, (hf v hm).2.2, he⟩) hH
    have hb := P.major_fixed_count hu sc c B (fun v hv => hf v (Finset.mem_filter.mp hv).1)
    have h₁ := sum_const_card_bound A _ (by unfold W; positivity : 0 ≤ W) ha
      (fun v hv => P.cohort_weight z I T (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 hH hJ hu)
    have h₂ := sum_const_card_bound B _ (by unfold W e; positivity : 0 ≤ W * e) hb
      (fun v hv => P.cohort_off_weight z T (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 hH hJ hu hi (Finset.mem_filter.mp hv).2)
    have hsum : (∑ v ∈ A, P.rowMass u z v) + (∑ v ∈ B, P.rowMass u z v) =
        ∑ v ∈ F, P.rowMass u z v := Finset.sum_filter_add_sum_filter_not _ _ _
    change (∑ v ∈ F, P.rowMass u z v) ≤ U
    rw [← hsum]
    exact (add_le_add h₁ h₂).trans_eq (by unfold U e; ring)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by unfold U W e; positivity)

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

section MatrixOps

variable {ι : Type*} [Fintype ι]

theorem bound_sum {μ : ι → ℝ} {K K' : ι → ι → ℂ} {B B' : ℝ}
    (h : weightedBound μ K B) (h' : weightedBound μ K' B') :
    weightedBound μ (fun u v => K u v + K' u v) (B + B') := by
  intro x y
  have he : pairing μ x (matVec (fun u v => K u v + K' u v) y) =
      pairing μ x (matVec K y) + pairing μ x (matVec K' y) := by
    simp only [pairing, matVec, add_mul, Finset.sum_add_distrib, mul_add]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (h x y) (h' x y)).trans_eq (by ring))

theorem bound_neg {μ : ι → ℝ} {K : ι → ι → ℂ} {B : ℝ} (h : weightedBound μ K B) :
    weightedBound μ (fun u v => -K u v) B := by
  intro x y
  have he : pairing μ x (matVec (fun u v => -K u v) y) = -pairing μ x (matVec K y) := by
    simp only [pairing, matVec, neg_mul, mul_neg, Finset.sum_neg_distrib]
  simpa only [he, norm_neg] using h x y

theorem pairing_double_sum (μ : ι → ℝ) (x y : ι → ℂ) (K : ι → ι → ℂ) :
    pairing μ x (matVec K y) =
      ∑ u, ∑ v, (μ u : ℂ) * (star (x u) * K u v * y v) := by
  unfold pairing matVec
  simp only [Finset.mul_sum, mul_assoc]

theorem bound_transpose {μ : ι → ℝ} {K T : ι → ι → ℂ} {B : ℝ}
    (h : weightedBound μ K B) (hT : ∀ u v, (μ u : ℂ) * T u v = (μ v : ℂ) * star (K v u)) :
    weightedBound μ T B := by
  intro x y
  have he : pairing μ x (matVec T y) = star (pairing μ y (matVec K x)) := by
    rw [pairing_double_sum, pairing_double_sum, star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply]
    have he := hT v u
    simp only [Complex.star_def] at he
    linear_combination (starRingEnd ℂ) (x v) * y u * he
  rw [he, norm_star]
  exact (h y x).trans_eq (by ring)

theorem symmetric_schur {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ)
    (hK : ∀ i j, μ i * ‖K i j‖ = μ j * ‖K j i‖)
    (q : ι → ι → Prop) [DecidableRel q] {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, (if q i j then ‖K i j‖ else 0) ≤ R)
    (hc : ∀ j, ∑ i, (if q i j then ‖K j i‖ else 0) ≤ C) :
    weightedBound μ (fun i j => if q i j then K i j else 0) (Real.sqrt R * Real.sqrt C) := by
  apply weighted_schur hμ _ hR hC
  · intro i
    simpa only [apply_ite norm, norm_zero] using hr i
  · intro j
    calc ∑ i, μ i * ‖(if q i j then K i j else 0)‖ =
           (∑ i, if q i j then ‖K j i‖ else 0) * μ j := by
             rw [Finset.sum_mul]
             refine Finset.sum_congr rfl fun i _ => ?_
             by_cases h : q i j <;> simp [h, hK, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc j) (hμ j)

theorem bound_from_blocks {β : Type*} {μ : ι → ℝ} (blocks : Finset β) (K : ι → ι → ℂ)
    {B N : ℝ} (hB : 0 ≤ B) (hN : 0 < N) (x y : ι → ℂ)
    (vals : β → ℂ) (X Y : β → ℝ) (hx : ∀ b ∈ blocks, 0 ≤ X b) (hy : ∀ b ∈ blocks, 0 ≤ Y b)
    (hs : pairing μ x (matVec K y) = (∑ b ∈ blocks, vals b) / (N : ℂ))
    (hv : ∀ b ∈ blocks, ‖vals b‖ ≤ B * Real.sqrt (X b) * Real.sqrt (Y b))
    (hX : ∑ b ∈ blocks, X b ≤ N * energy μ x) (hY : ∑ b ∈ blocks, Y b ≤ N * energy μ y) :
    ‖pairing μ x (matVec K y)‖ ≤ B * length₂ μ x * length₂ μ y := by
  rw [hs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN, div_le_iff₀ hN]
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt blocks (fun b => Real.sqrt (X b)) (fun b => Real.sqrt (Y b))
  have hex (Z : β → ℝ) (hZ : ∀ b ∈ blocks, 0 ≤ Z b) :
      (∑ b ∈ blocks, Real.sqrt (Z b) ^ 2) = ∑ b ∈ blocks, Z b :=
    Finset.sum_congr rfl fun b hb => Real.sq_sqrt (hZ b hb)
  rw [hex X hx, hex Y hy] at h₁
  calc ‖∑ b ∈ blocks, vals b‖ ≤ ∑ b ∈ blocks, ‖vals b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ blocks, B * Real.sqrt (X b) * Real.sqrt (Y b) := Finset.sum_le_sum hv
    _ = B * ∑ b ∈ blocks, Real.sqrt (X b) * Real.sqrt (Y b) := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ B * (Real.sqrt (N * energy μ x) * Real.sqrt (N * energy μ y)) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hB
    _ = _ := by
      rw [Real.sqrt_mul hN.le, Real.sqrt_mul hN.le]
      unfold length₂
      linear_combination B * Real.sqrt (energy μ x) * Real.sqrt (energy μ y) * Real.sq_sqrt hN.le

end MatrixOps

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem op_subset {ι : Type*} {K : ι → ι → ℂ} {S T : Finset ι} {B : ℝ}
    (h : OpBound T K B) (hs : S ⊆ T) : OpBound S K B := by
  intro x y
  let mask := fun (f : ι → ℂ) i => if i ∈ S then f i else 0
  have sums (f : ι → ℂ) : ∑ i ∈ T, ‖mask f i‖ ^ 2 = ∑ i ∈ S, ‖f i‖ ^ 2 := by
    rw [← Finset.sum_subset hs (f := fun i => ‖mask f i‖ ^ 2) (fun i _ hn => by simp [mask, hn])]
    exact Finset.sum_congr rfl (fun i hi => by simp [mask, hi])
  have hxy := h (mask x) (mask y)
  rw [sums, sums] at hxy
  refine le_trans (le_of_eq ?_) hxy
  congr 1
  rw [← Finset.sum_subset hs (f := fun i => ∑ j ∈ T, star (mask x i) * mask y j * K i j)
    (fun i _ hn => by simp [mask, hn])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset hs (f := fun j => star (mask x i) * mask y j * K i j)
    (fun j _ hn => by simp [mask, hn])]
  exact Finset.sum_congr rfl (fun j hj => by simp [mask, hi, hj])

section Cover

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

def allBlocks (slots : ι → Finset β) : Finset β := Finset.univ.biUnion slots

def blockSet (slots : ι → Finset β) (j : β) : Finset ι := Finset.univ.filter (fun i => j ∈ slots i)

theorem mem_blockSet (slots : ι → Finset β) (j : β) (x : ι) : x ∈ blockSet slots j ↔ j ∈ slots x :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem cover_total (slots : ι → Finset β) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {N : ℕ}
    (hdeg : ∀ i, (slots i).card ≤ N) :
    ∑ j ∈ allBlocks slots, ∑ i ∈ blockSet slots j, g i ≤ N * ∑ i, g i := by
  simp only [blockSet, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : slots i ⊆ allBlocks slots := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have he : ∑ j ∈ allBlocks slots, (if j ∈ slots i then g i else 0) = (slots i).card * g i := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
      Finset.sum_const, nsmul_eq_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i) (hg i)

theorem cover_bound (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (slots : ι → Finset β)
    (K : ι → ι → ℂ) (L : β → ι → ι → ℂ) {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ i, (slots i).card ≤ N)
    (hop : ∀ j ∈ allBlocks slots, OpBound (blockSet slots j) (L j) B)
    (heq : ∀ u v, (N : ℂ) * (μ u : ℂ) * K u v = ∑ j ∈ allBlocks slots,
      if j ∈ slots u ∧ j ∈ slots v then
        (Real.sqrt (μ u) : ℂ) * (Real.sqrt (μ v) : ℂ) * L j u v else 0) :
    weightedBound μ K B := by
  intro x y
  let F (x : ι → ℂ) (i : ι) := (Real.sqrt (μ i) : ℂ) * x i
  let A (x : ι → ℂ) (j : β) := ∑ i ∈ blockSet slots j, ‖F x i‖ ^ 2
  let V (j : β) := ∑ u ∈ blockSet slots j, ∑ v ∈ blockSet slots j, star (F x u) * F y v * L j u v
  have hpt (f : ι → ℂ) (i : ι) : ‖F f i‖ ^ 2 = μ i * ‖f i‖ ^ 2 := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hμ i)]
  have hA (f : ι → ℂ) : ∑ j ∈ allBlocks slots, A f j ≤ (N : ℝ) * energy μ f := by
    unfold A
    simp only [hpt]
    exact cover_total slots _ (fun i => mul_nonneg (hμ i) (sq_nonneg _)) hdeg
  apply bound_from_blocks (allBlocks slots) K hB (by exact_mod_cast hN : (0 : ℝ) < N) x y V (A x) (A y)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _ (fun j hj => hop j hj (F x) (F y)) (hA x) (hA y)
  rw [Complex.ofReal_natCast, eq_div_iff (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0), pairing_double_sum, Finset.sum_mul]
  unfold V blockSet
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm (s := allBlocks slots)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have swap (j : β) (f : ι → ℂ) :
      (if j ∈ slots u then ∑ v, f v else 0) = ∑ v, if j ∈ slots u then f v else 0 := by
    by_cases h : j ∈ slots u <;> simp [h]
  simp_rw [swap]
  rw [Finset.sum_comm (s := allBlocks slots)]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc (μ u : ℂ) * (star (x u) * K u v * y v) * N =
          (star (x u) * y v) * ((N : ℂ) * (μ u : ℂ) * K u v) := by ring
    _ = _ := by
      rw [heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hu : j ∈ slots u <;> by_cases hv : j ∈ slots v <;>
        simp [hu, hv, F]
      ring

end Cover

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

theorem eventual_exp_power (s α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Filter.Tendsto (fun x : ℝ => x ^ s * Real.exp (-γ * x ^ α)) Filter.atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / α) γ hγ).comp (tendsto_rpow_atTop hα)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  change (x ^ α) ^ (s / α) * _ = x ^ s * _
  rw [← Real.rpow_mul hx, show α * (s / α) = s by field_simp]

theorem eventually_drop_exponential {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (s E : ℝ) (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ s * Real.exp (-γ * x ^ α) ≤ x ^ (-E) := by
  have ht := (tendsto_const_nhds (x := C)).mul (eventual_exp_power (s + E) α γ hα hγ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_gt_atTop (0 : ℝ)] with x h hx
  change C * (x ^ (s + E) * Real.exp (-γ * x ^ α)) < 1 at h
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx E)
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  rw [Real.rpow_add hx] at h
  linarith only [h, show C * x ^ s * Real.exp (-γ * x ^ α) * x ^ E =
    C * (x ^ s * x ^ E * Real.exp (-γ * x ^ α)) by ring]

theorem exists_interval_count {ε E : ℝ} (hε : 0 < ε) : ∃ k : ℕ, 1 ≤ k ∧ E + 4 ≤ ε / 32 * k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((E + 4) / (ε / 32))
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  have hh := (div_lt_iff₀ (by linarith : 0 < ε / 32)).mp hk
  push_cast
  nlinarith

theorem slot_lower {ε : ℝ} {H : ℕ} (hH : 4 ≤ H) (k : ℕ) :
    LL H ^ (ε / 16 * k) ≤ ((JJ ε H : ℝ) + 1) ^ k := by
  have hL : 0 ≤ LL H := zero_le_one.trans (VJ_one_lt_log_of_four_le hH).le
  rw [Real.rpow_mul hL, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hL _) (Nat.lt_floor_add_one _).le k

namespace MomentParams

variable (P : MomentParams)

theorem R_le_sqrt (hH : 4 ≤ P.H) (hε : 0 < P.ε) (hε' : P.ε < 1) :
    (P.R : ℝ) ≤ Real.sqrt (LL P.H) := by
  let L := LL P.H
  let t := (1 / 2 - P.ε / 16) * Real.log L / Real.log 2
  have hL : 1 ≤ L := (VJ_one_lt_log_of_four_le hH).le
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL)) hl2.le
  change ((2 ^ ⌊t⌋₊ : ℕ) : ℝ) ≤ Real.sqrt L
  push_cast
  calc (2 : ℝ) ^ ⌊t⌋₊ = (2 : ℝ) ^ (⌊t⌋₊ : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ t := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
    _ = L ^ (1 / 2 - P.ε / 16) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hp]
      congr 1
      dsimp only [t]
      field_simp
    _ ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

theorem support_budget_le (hH : 4 ≤ P.H) (hε : 0 < P.ε) (hε' : P.ε < 1)
    (hL : (2 * (P.k : ℝ)) ^ 2 ≤ LL P.H) :
    (P.k * (2 * P.R) : ℕ) ≤ (LL P.H : ℝ) := by
  have hh := Real.sqrt_le_sqrt hL
  rw [Real.sqrt_sq (by positivity)] at hh
  have hp : 0 ≤ LL P.H := zero_le_one.trans (VJ_one_lt_log_of_four_le hH).le
  push_cast
  calc (P.k : ℝ) * (2 * P.R) ≤ (2 * P.k) * Real.sqrt (LL P.H) := by
         rw [show (P.k : ℝ) * (2 * P.R) = (2 * P.k) * P.R by ring]
         exact mul_le_mul_of_nonneg_left (P.R_le_sqrt hH hε hε') (by positivity)
    _ ≤ Real.sqrt (LL P.H) * Real.sqrt (LL P.H) :=
         mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hp

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem change_sign_div {a b : ℤ} (h : b ∣ a) : (-a) / b = -(a / b) := by
  obtain ⟨v, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  · rw [show -(b * v) = b * (-v) by ring, Int.mul_ediv_cancel_left _ hb, Int.mul_ediv_cancel_left _ hb]

theorem raw_symmetry {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    rawKernel ψ Y (-u) b a = star (rawKernel ψ Y u a b) := by
  have he : -u = (a : ℤ) - b ↔ u = (b : ℤ) - a := by omega
  by_cases h : u = (b : ℤ) - a
  · rw [rawKernel, rawKernel, ite_eq_left (he.mpr h), ite_eq_left h, Int.cast_neg, neg_div, hψ]
    exact (Complex.conj_ofReal _).symm
  · rw [rawKernel, rawKernel, ite_eq_right (he.not.mpr h), ite_eq_right h, star_zero]

open MeasureTheory in
theorem major_symmetry {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Q : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    majorKernel ψ Q Y (-u) b a = star (majorKernel ψ Q Y u a b) := by
  rw [majorKernel, majorKernel, star_mul', Complex.star_def, Complex.conj_ofReal,
    Int.cast_neg, neg_div, hψ, ← integral_conj]
  congr 1
  apply integral_congr_ae (ae_of_all _ (fun θ => ?_))
  unfold eZ
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
  simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  congr 1
  push_cast
  ring

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def prefactor (u v : Vertex) : ℝ :=
  let d := u.2.gcd v.2
  1 / (((JJ P.ε P.H + 1 : ℝ) ^ P.k) * VV P.ε P.H P.Jp) * ((P.D : ℝ) / d) *
    P.η ((v.2 / d : ℕ) / (P.Y : ℝ)) * P.η ((u.2 / d : ℕ) / (P.Y : ℝ))

def frequency (u v : Vertex) : ℤ := -det u.1 v.1 / ((u.2.gcd v.2 : ℕ) : ℤ)

def kernelMatrix (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x y : P.Space) : ℂ :=
  let u := x.1.val
  let v := y.1.val
  let d := u.2.gcd v.2
  if (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧ P.allowed u v then
    (P.prefactor u v : ℂ) * K (frequency u v) (v.2 / d) (u.2 / d) *
      (P.lineTransition u x.2 v y.2 : ℂ)
  else 0

theorem matrix_as_kernel (m : ℕ) (x y : P.Space) :
    P.matrix m x y = P.kernelMatrix (Hrel P.ψ P.level P.Y) m x y := by
  by_cases h : (P.support x.2).card ≤ m <;> by_cases h' : (P.support y.2).card ≤ m <;>
    by_cases ha : P.allowed x.1.val y.1.val <;>
    simp [matrix, restricted, transfer, projectedEdge, kernelMatrix, edge, prefactor, frequency, h, h', ha]

theorem matrix_as_split (m : ℕ) (x y : P.Space) :
    P.matrix m x y = P.kernelMatrix (rawKernel P.ψ P.Y) m x y -
      P.kernelMatrix (majorKernel P.ψ P.level P.Y) m x y := by
  rw [P.matrix_as_kernel]
  by_cases h : (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧ P.allowed x.1.val y.1.val <;>
    simp [kernelMatrix, h, kernel_split, mul_sub, sub_mul]

theorem weight_transition (x y : P.Space) :
    P.weight x * P.lineTransition x.1.val x.2 y.1.val y.2 =
      P.weight y * P.lineTransition y.1.val y.2 x.1.val x.2 := by
  unfold weight lineTransition
  simp only [mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (P.κ * ·) (Finset.prod_congr rfl fun q _ => line_balance _ _ _ _)

theorem kernel_balance {K : ℤ → ℕ → ℕ → ℂ} (hK : ∀ u a b, K (-u) b a = star (K u a b))
    (m : ℕ) (x y : P.Space) :
    P.weight x * ‖P.kernelMatrix K m x y‖ = P.weight y * ‖P.kernelMatrix K m y x‖ := by
  have hs : P.allowed y.1.val x.1.val ↔ P.allowed x.1.val y.1.val := ⟨P.allowed_symm, P.allowed_symm⟩
  by_cases ha : P.allowed x.1.val y.1.val
  · have ht : frequency y.1.val x.1.val = -frequency x.1.val y.1.val := by
      unfold frequency
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2, show det y.1.val.1 x.1.val.1 = -det x.1.val.1 y.1.val.1 by unfold det; ring,
        neg_neg, change_sign_div ha.2.2.2.2, neg_neg]
    have he : P.prefactor y.1.val x.1.val = P.prefactor x.1.val y.1.val := by
      unfold prefactor
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2]
      ring
    have hflow := congrArg abs (P.weight_transition x y)
    rw [abs_mul, abs_mul, abs_of_nonneg (P.weight_nonneg x), abs_of_nonneg (P.weight_nonneg y)] at hflow
    by_cases hx : (P.support x.2).card ≤ m <;> by_cases hy : (P.support y.2).card ≤ m
    all_goals simp [kernelMatrix, hs.mpr ha, ha, hx, hy, he, ht, Nat.gcd_comm y.1.val.2 x.1.val.2, hK]
    linear_combination |P.prefactor x.1.val y.1.val| *
      ‖K (frequency x.1.val y.1.val) (y.1.val.2 / x.1.val.2.gcd y.1.val.2) (x.1.val.2 / x.1.val.2.gcd y.1.val.2)‖ * hflow
  · simp [kernelMatrix, ha, hs.not.mpr ha]

theorem raw_hit_iff {u v : Vertex} (ha : P.allowed u v) (hD : 1 ≤ P.D) :
    frequency u v = ((u.2 / u.2.gcd v.2 : ℕ) : ℤ) - (v.2 / u.2.gcd v.2 : ℕ) ↔
      det u.1 v.1 = (v.2 : ℤ) - u.2 := by
  let d := u.2.gcd v.2
  have hd : 0 < d := lt_of_lt_of_le hD ha.2.2.1
  have hz : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdiv : frequency u v * (d : ℤ) = -det u.1 v.1 := Int.ediv_mul_cancel (dvd_neg.mpr ha.2.2.2.2)
  have h₁ : ((u.2 / d : ℕ) : ℤ) * (d : ℤ) = u.2 := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 v.2)
  have h₂ : ((v.2 / d : ℕ) : ℤ) * (d : ℤ) = v.2 := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 v.2)
  change frequency u v = ((u.2 / d : ℕ) : ℤ) - (v.2 / d : ℕ) ↔ _
  rw [← mul_left_inj' hz, sub_mul, hdiv, h₁, h₂]
  omega

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open Classical

theorem schur_offdiag {ι β : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (K : ι → ι → ℂ) (label : ι → β) (q : ι → ι → Prop) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ i j, μ i * ‖K i j‖ = μ j * ‖K j i‖)
    (hcover : ∀ i j, label i ≠ label j → K i j ≠ 0 → q i j ∨ q j i)
    (hreturn : ∀ i, ∑ j, (if q i j then ‖K i j‖ else 0) ≤ R)
    (hall : ∀ i, ∑ j, ‖K i j‖ ≤ C) :
    weightedBound μ (fun i j => if label i = label j then 0 else K i j)
      (2 * (Real.sqrt R * Real.sqrt C)) := by
  let A := fun i j => label i ≠ label j ∧ q i j
  let B := fun i j => label i ≠ label j ∧ ¬q i j ∧ q j i
  have hA : weightedBound μ (fun i j => if A i j then K i j else 0) (Real.sqrt R * Real.sqrt C) := by
    apply symmetric_schur hμ K hK A hR hC
    · intro i
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hreturn i)
      by_cases he : label i = label j <;> by_cases h : q i j <;> simp [A, he, h]
    · intro j
      exact (Finset.sum_le_sum (fun i _ => by split <;> simp)).trans (hall j)
  have hB : weightedBound μ (fun i j => if B i j then K i j else 0) (Real.sqrt C * Real.sqrt R) := by
    apply symmetric_schur hμ K hK B hC hR
    · intro i
      exact (Finset.sum_le_sum (fun j _ => by split <;> simp)).trans (hall i)
    · intro j
      refine (Finset.sum_le_sum (fun i _ => ?_)).trans (hreturn j)
      by_cases h : B i j
      · rw [ite_eq_left h, ite_eq_left h.2.2]
      · rw [ite_eq_right h]
        split <;> simp
  have he (i j : ι) : (if label i = label j then 0 else K i j) =
      (if A i j then K i j else 0) + (if B i j then K i j else 0) := by
    by_cases e : label i = label j
    · simp [A, B, e]
    · by_cases k : K i j = 0
      · simp [k]
      · obtain h | h := hcover i j e k
        · simp [A, B, h, e]
        · by_cases h' : q i j <;> simp [A, B, h, h', e]
  simp only [he, show 2 * (Real.sqrt R * Real.sqrt C) = Real.sqrt R * Real.sqrt C + Real.sqrt C * Real.sqrt R by ring]
  exact bound_sum hA hB

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Block := ℕ × Finset Point × P.Memory

def blockIndex (d : ℕ) (x : P.Space) : P.Block := (d, P.residueClass d x.1.val.1, x.2)

def slots (m : ℕ) (x : P.Space) : Finset P.Block :=
  if (P.support x.2).card ≤ m ∧ P.coherent x.1.val x.2 then
    (P.cofactors x.1.val.2).image (fun d => P.blockIndex d x)
  else ∅

theorem mem_slot {m : ℕ} {x : P.Space} {j : P.Block} :
    j ∈ P.slots m x ↔ (P.support x.2).card ≤ m ∧ P.coherent x.1.val x.2 ∧
      j.1 ∈ P.cofactors x.1.val.2 ∧ P.residueClass j.1 x.1.val.1 = j.2.1 ∧ x.2 = j.2.2 := by
  obtain ⟨d, G, z⟩ := j
  by_cases h : (P.support x.2).card ≤ m ∧ P.coherent x.1.val x.2
  · rw [slots, ite_eq_left h, Finset.mem_image]
    constructor
    · rintro ⟨d', hd, he⟩
      obtain ⟨rfl, h'⟩ := Prod.mk.inj he
      exact ⟨h.1, h.2, hd, (Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
    · rintro ⟨_, _, hd, he, hz⟩
      exact ⟨d, hd, Prod.ext rfl (Prod.ext he hz)⟩
  · simp [slots, h]
    tauto

theorem block_degree (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) :
    (P.slots m x).card ≤ (JJ P.ε P.H + 1) ^ P.k := by
  unfold slots
  split
  · exact Finset.card_image_le.trans (P.cofactors_card hH hJ x.1.property)
  · simp

def blockCoords (d : ℕ) (x : P.Space) : Point × ℕ := (x.1.val.1, x.1.val.2 / d)

def blockKernel (j : P.Block) (x y : P.Space) : ℂ :=
  (((P.D : ℝ) / j.1 : ℝ) : ℂ) *
    unlinkKernel P.ε P.A P.H P.Jp P.Y j.1 P.η P.ψ (P.blockCoords j.1 x) (P.blockCoords j.1 y)

theorem in_block_facts {m : ℕ} {x : P.Space} {j : P.Block} (h : j ∈ P.slots m x)
    (hH : 4 ≤ P.H) :
    let d := j.1
    let c := x.1.val.2
    let b := c / d
    d ∣ c ∧ b ∈ P.divisors c ∧ b ∈ Ad P.ε P.H P.Jp P.Y d ∧ IsProdCard P.ε P.H P.Jp (JJ P.ε P.H) d ∧
      P.D ≤ d ∧ d < 2 * P.D ∧ P.residueClass d x.1.val.1 = j.2.1 ∧ x.2 = j.2.2 := by
  let d := j.1
  let c := x.1.val.2
  have hj := (P.mem_slot (m := m) (x := x) (j := j)).mp h
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hj.2.2.1
  have h₁ := Finset.mem_filter.mp hb
  have hdiv : b ∣ c := (Nat.mem_divisors.mp h₁.1).1
  have hn := (P.state_props x.1.property).2.1
  change c / b = d at he
  have hh : c / d = b := by rw [← he]; exact Nat.div_div_self hdiv hn
  have hp := prodcard_quotient hH (Finset.mem_filter.mp (P.state_props x.1.property).2.2.2.1).2
    (Finset.mem_filter.mp h₁.2.1).2 hdiv
  change IsProdCard P.ε P.H P.Jp (JJ P.ε P.H) (c / b) ∧ Nat.Coprime b (c / b) at hp
  rw [he] at hp
  change d ∣ c ∧ c / d ∈ P.divisors c ∧ c / d ∈ Ad P.ε P.H P.Jp P.Y d ∧ _
  rw [hh]
  exact ⟨by rw [← he]; exact Nat.div_dvd_of_dvd hdiv, hb, Finset.mem_filter.mpr ⟨h₁.2.1, hp.2⟩, hp.1,
    h₁.2.2.1.trans_eq he, he.symm.trans_lt h₁.2.2.2, hj.2.2.2⟩

theorem norm_real_factor {ι : Type*} (S : Finset ι) {K : ι → ι → ℂ} {B c : ℝ}
    (h : OpBound S K B) (hc : |c| ≤ 1) :
    OpBound S (fun u v => (c : ℂ) * K u v) B := by
  intro x y
  have he : ∑ u ∈ S, ∑ v ∈ S, star (x u) * y v * ((c : ℂ) * K u v) =
      (c : ℂ) * ∑ u ∈ S, ∑ v ∈ S, star (x u) * y v * K u v := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ((one_mul _).le.trans (h x y))

set_option maxHeartbeats 1800000 in
theorem assembled_block_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ d, IsProdCard P.ε P.H P.Jp (JJ P.ε P.H) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood P.H P.M P.N₀ P.Y P.D d P.s P.t P.r v ×ˢ Ad P.ε P.H P.Jp P.Y d)
          (unlinkKernel P.ε P.A P.H P.Jp P.Y d P.η P.ψ) B) (j : P.Block) :
    OpBound (blockSet (P.slots m) j) (P.blockKernel j) B := by
  let S := blockSet (P.slots m) j
  obtain he | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
  · exact OpBound.of_empty he _ B
  let : Nonempty P.Space := ⟨x₀⟩
  let d := j.1
  let v := x₀.1.val.1
  have h₀ := P.in_block_facts (m := m) (x := x₀) (j := j) ((mem_blockSet (P.slots m) j x₀).mp hx₀) hH
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (hD.trans h₀.2.2.2.2.1 : 1 ≤ d)
  have hD' : (P.D : ℝ) ≤ d := by exact_mod_cast h₀.2.2.2.2.1
  have hdsize : |(P.D : ℝ) / d| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hpos]
    exact hD'
  apply norm_real_factor S _ hdsize
  let K := unlinkKernel P.ε P.A P.H P.Jp P.Y d P.η P.ψ
  have hi : Set.InjOn (P.blockCoords d) (S : Set P.Space) := by
    intro x hx y hy he
    have hx' := P.in_block_facts (m := m) (x := x) (j := j) ((mem_blockSet (P.slots m) j x).mp hx) hH
    have hy' := P.in_block_facts (m := m) (x := y) (j := j) ((mem_blockSet (P.slots m) j y).mp hy) hH
    have ht : x.1.val.2 = y.1.val.2 := by
      calc x.1.val.2 = x.1.val.2 / d * d := (Nat.div_mul_cancel hx'.1).symm
        _ = y.1.val.2 / d * d := congrArg (· * d) (congrArg Prod.snd he)
        _ = y.1.val.2 := Nat.div_mul_cancel hy'.1
    have hw : x.1.val.1 = y.1.val.1 := congrArg (a₁ := P.blockCoords d x) (a₂ := P.blockCoords d y) Prod.fst he
    exact Prod.ext (Subtype.ext (Prod.ext hw ht))
      (hx'.2.2.2.2.2.2.2.trans hy'.2.2.2.2.2.2.2.symm)
  apply LATOP_opBound_of_injOn S (P.blockCoords d) hi _ K (fun _ _ _ _ => rfl) B
  apply op_subset (h d h₀.2.2.2.1 h₀.2.2.2.2.1 h₀.2.2.2.2.2.1 v (P.state_props x₀.1.property).1)
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  have hh := P.in_block_facts (m := m) (x := x) (j := j) ((mem_blockSet (P.slots m) j x).mp hx) hH
  have hclasses := hh.2.2.2.2.2.2.1.trans h₀.2.2.2.2.2.2.1.symm
  have hdet := (P.residueClass_eq (P.state_props x.1.property).2.2.1
    (P.state_props x₀.1.property).2.2.1).mp hclasses
  have he : x.1.val.2 / (x.1.val.2 / d) = d := Nat.div_div_self hh.1 (P.state_props x.1.property).2.1
  exact Finset.mem_product.mpr ⟨by
    have hw := P.state_good_block x.1.property hh.2.1 (v := v) (by rw [he]; exact hdet)
    rwa [he] at hw, hh.2.2.1⟩

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem symmetrize_mass {S a b V : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : 0 ≤ V) :
    Real.sqrt (S * b) * Real.sqrt (S * a) * Real.sqrt ((a / V) * (b / V)) =
      S * b * a / V := by
  calc Real.sqrt (S * b) * Real.sqrt (S * a) * Real.sqrt ((a / V) * (b / V)) =
          (Real.sqrt S) ^ 2 * (Real.sqrt a) ^ 2 * (Real.sqrt b) ^ 2 * (Real.sqrt V⁻¹) ^ 2 := by
             rw [Real.sqrt_mul hS, Real.sqrt_mul hS, Real.sqrt_mul (div_nonneg ha hV)]
             simp only [div_eq_mul_inv, Real.sqrt_mul ha, Real.sqrt_mul hb]
             ring
    _ = _ := by rw [Real.sq_sqrt hS, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (inv_nonneg.mpr hV), div_eq_mul_inv]; ring

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem block_edge {m : ℕ} {x y : P.Space} {j : P.Block} (hH : 4 ≤ P.H)
    (hx : j ∈ P.slots m x) (hy : j ∈ P.slots m y)
    (hcop : Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1)) :
    P.allowed x.1.val y.1.val ∧ j = P.blockIndex (divisor x.1.val y.1.val) x := by
  have hx' := P.in_block_facts (m := m) (x := x) (j := j) hx hH
  have hy' := P.in_block_facts (m := m) (x := y) (j := j) hy hH
  have hd : divisor x.1.val y.1.val = j.1 := by
    unfold divisor
    calc x.1.val.2.gcd y.1.val.2 =
            (x.1.val.2 / j.1 * j.1).gcd (y.1.val.2 / j.1 * j.1) := by
              rw [Nat.div_mul_cancel hx'.1, Nat.div_mul_cancel hy'.1]
      _ = j.1 := by rw [Nat.gcd_mul_right, hcop.gcd_eq_one]; simp
  have hf := (P.mem_slot (m := m) (x := x) (j := j)).mp hx
  have hg := (P.mem_slot (m := m) (x := y) (j := j)).mp hy
  have hdet := (P.residueClass_eq (P.state_props x.1.property).2.2.1 (P.state_props y.1.property).2.2.1).mp
    (hf.2.2.2.1.trans hg.2.2.2.1.symm)
  refine ⟨?_, ?_⟩
  · change x.1.val.2 / divisor x.1.val y.1.val ∈ P.active ∧ _ / divisor x.1.val y.1.val ∈ P.active ∧ _
    have he := hd
    change x.1.val.2.gcd y.1.val.2 = j.1 at he
    simp only [hd, he]
    exact ⟨(Finset.mem_filter.mp hx'.2.2.1).1, (Finset.mem_filter.mp hy'.2.2.1).1,
      hx'.2.2.2.2.1, hx'.2.2.2.2.2.1, hdet⟩
  · rw [hd]
    exact Prod.ext rfl (Prod.ext hf.2.2.2.1.symm hf.2.2.2.2.symm)

set_option maxHeartbeats 1800000 in
theorem common_slot {m : ℕ} {x y : P.Space} (hxy : x.2 = y.2) (hx : (P.support x.2).card ≤ m)
    (hx' : P.coherent x.1.val x.2) (hy' : P.coherent y.1.val y.2) (ha : P.allowed x.1.val y.1.val) :
    let j := P.blockIndex (divisor x.1.val y.1.val) x
    j ∈ P.slots m x ∧ j ∈ P.slots m y := by
  let d := divisor x.1.val y.1.val
  have hc := P.admissible_divisor x.1.property ha
  have hc' := P.admissible_divisor y.1.property (P.allowed_symm ha)
  have hh := (P.residueClass_eq (P.state_props x.1.property).2.2.1
    (P.state_props y.1.property).2.2.1).mpr ha.2.2.2.2
  exact ⟨(P.mem_slot (m := m) (x := x) (j := P.blockIndex d x)).mpr ⟨hx, hx', hc.2, rfl, rfl⟩,
    (P.mem_slot (m := m) (x := y) (j := P.blockIndex d x)).mpr ⟨hxy ▸ hx, hy', by change d ∈ P.cofactors y.1.val.2; simpa [d, divisor, Nat.gcd_comm] using hc'.2, hh.symm, hxy.symm⟩⟩

set_option maxHeartbeats 1800000 in
theorem slot_entry {m : ℕ} {x y : P.Space} (hH : 4 ≤ P.H) (hV : 0 < VV P.ε P.H P.Jp)
    (ha : P.allowed x.1.val y.1.val) (hxy : x.2 = y.2) (hx : (P.support x.2).card ≤ m)
    (hx' : P.coherent x.1.val x.2) (hy' : P.coherent y.1.val y.2) :
    let d := divisor x.1.val y.1.val
    let j := P.blockIndex d x
    (((JJ P.ε P.H + 1) ^ P.k : ℕ) : ℂ) * (P.weight x : ℂ) * P.matrix m x y =
      (Real.sqrt (P.weight x) : ℂ) * (Real.sqrt (P.weight y) : ℂ) * P.blockKernel j x y := by
  let d := divisor x.1.val y.1.val
  dsimp only
  let a := incoming x.1.val y.1.val
  let b := departing x.1.val y.1.val
  let V := VV P.ε P.H P.Jp
  let S := P.κ * P.memoryMass x.2 * primeMass d
  have hm (z : P.Memory) : 0 ≤ P.memoryMass z := by
    exact Finset.prod_nonneg (fun q _ => by split <;> first | exact zero_le_one | exact atom_nonneg)
  have hS : 0 ≤ S := by
    unfold S
    apply mul_nonneg _ (primeMass_pos _).le
    exact mul_nonneg (by unfold κ; positivity) (hm _)
  have hcommon := P.common_slot hxy hx hx' hy' ha
  have hinx := P.in_block_facts (m := m) (x := x) (j := P.blockIndex d x) hcommon.1 hH
  have hiny := P.in_block_facts (m := m) (x := y) (j := P.blockIndex d x) hcommon.2 hH
  have hab := P.allowed_arithmetic hH x.1.property y.1.property ha
  have hbd : Nat.Coprime b d := (Finset.mem_filter.mp hinx.2.2.1).2
  have had : Nat.Coprime a d := (Finset.mem_filter.mp hiny.2.2.1).2
  have hba : Nat.Coprime b a := Nat.coprime_div_gcd_div_gcd
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props x.1.property).2.1))
  have hwx : P.weight x = S * primeMass b := by
    rw [show P.weight x = P.κ * P.memoryMass x.2 * primeMass x.1.val.2 from P.coherent_weight _ _ hx',
      hab.2.2.2.2, primeMass_mul hbd]
    unfold S
    ring
  have hwy : P.weight y = S * primeMass a := by
    rw [show P.weight y = P.κ * P.memoryMass y.2 * primeMass y.1.val.2 from P.coherent_weight _ _ hy',
      ← hxy, hab.2.2.2.1, primeMass_mul had]
    unfold S
    ring
  have hh := symmetrize_mass hS (primeMass_pos a).le (primeMass_pos b).le hV.le
  rw [← hwx, ← hwy, ← mwt_eq_primeMass, ← mwt_eq_primeMass] at hh
  have hl : P.lineTransition x.1.val x.2 y.1.val y.2 = primeMass a := by
    rw [← hxy]
    exact P.diagonal_transition hH x.1.property y.1.property ha hx' (hxy ▸ hy')
  let N : ℝ := ((JJ P.ε P.H : ℝ) + 1) ^ P.k
  have hN : N ≠ 0 := by unfold N; positivity
  have hN' : (((JJ P.ε P.H + 1) ^ P.k : ℕ) : ℂ) = (N : ℂ) := by unfold N; push_cast; rfl
  have he : P.matrix m x y = P.edge x.1.val y.1.val * (primeMass a : ℂ) := by
    simp only [matrix, restricted, hx, hxy ▸ hx, and_self, ite_true, transfer, projectedEdge, ha, hl]
  have hc : Real.sqrt (P.weight x) * Real.sqrt (P.weight y) *
      Real.sqrt (mwt P.ε P.H P.Jp a * mwt P.ε P.H P.Jp b) = P.weight x * primeMass a / V := by
    simpa only [← hwx] using hh
  let G : ℂ := (((P.D : ℝ) / d : ℝ) : ℂ) * (P.η (a / (P.Y : ℝ)) : ℂ) * (P.η (b / (P.Y : ℝ)) : ℂ) *
    Hrel P.ψ P.level P.Y ((-det x.1.val.1 y.1.val.1) / (d : ℤ)) a b
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hs := congrArg (fun t : ℝ => (t : ℂ)) hc
  simp only [Complex.ofReal_mul, Complex.ofReal_div] at hs
  have hedge : P.edge x.1.val y.1.val = 1 / ((N : ℂ) * (V : ℂ)) * G := by
    dsimp only [edge, G, N, V, d, a, b, divisor, incoming, departing]
    push_cast
    ring
  have hblock : P.blockKernel (P.blockIndex d x) x y =
      (Real.sqrt (mwt P.ε P.H P.Jp a * mwt P.ε P.H P.Jp b) : ℂ) * G := by
    dsimp only [blockKernel, unlinkKernel, blockIndex, blockCoords]
    have hba' : Nat.Coprime (x.1.val.2 / d) (y.1.val.2 / d) := hba
    rw [ite_eq_left hba']
    dsimp only [G, a, b, d, divisor, incoming, departing, level]
    push_cast
    ring
  rw [he, hN', hedge]
  change _ = _ * P.blockKernel (P.blockIndex d x) x y
  rw [hblock]
  calc _ = ((P.weight x : ℂ) * (primeMass a : ℂ) / (V : ℂ)) * G := by
         simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
         linear_combination (P.weight x : ℂ) * (primeMass a : ℂ) * (V : ℂ)⁻¹ * G * mul_inv_cancel₀ hNc
    _ = _ := by rw [← hs]; ring

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

section BlockTerms

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

def coveredValue (μ : ι → ℝ) (slots : ι → Finset β) (T : β → ι → ι → ℂ)
    (j : β) (u v : ι) : ℂ :=
  if j ∈ slots u ∧ j ∈ slots v then (Real.sqrt (μ u) : ℂ) * (Real.sqrt (μ v) : ℂ) * T j u v else 0

theorem cover_by_values (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (slots : ι → Finset β)
    (K : ι → ι → ℂ) (T : β → ι → ι → ℂ) {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x, (slots x).card ≤ N) (hop : ∀ j, OpBound (blockSet slots j) (T j) B)
    (hval : ∀ x y, (N : ℂ) * (μ x : ℂ) * K x y = ∑ j ∈ allBlocks slots, coveredValue μ slots T j x y) :
    weightedBound μ K B :=
  cover_bound μ hμ slots K T hN hB hdeg (fun j _ => hop j) hval

end BlockTerms

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def diagMatrix (m : ℕ) (x y : P.Space) := if x.2 = y.2 then P.matrix m x y else 0

set_option maxHeartbeats 1800000 in
theorem cover_entry (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H) (hV : 0 < VV P.ε P.H P.Jp) :
    (((JJ P.ε P.H + 1) ^ P.k : ℕ) : ℂ) * (P.weight x : ℂ) * P.diagMatrix m x y =
      ∑ j ∈ allBlocks (P.slots m), coveredValue P.weight (P.slots m) P.blockKernel j x y := by
  unfold coveredValue
  let d := divisor x.1.val y.1.val
  let j₀ := P.blockIndex d x
  have hh : Nat.Coprime (x.1.val.2 / d) (y.1.val.2 / d) := Nat.coprime_div_gcd_div_gcd
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props x.1.property).2.1))
  rw [Finset.sum_eq_single j₀]
  · by_cases hboth : j₀ ∈ P.slots m x ∧ j₀ ∈ P.slots m y
    · obtain ⟨hx, hy⟩ := hboth
      have hx' := (P.mem_slot (m := m) (x := x) (j := j₀)).mp hx
      have hy' := (P.mem_slot (m := m) (x := y) (j := j₀)).mp hy
      have hxy : x.2 = y.2 := hx'.2.2.2.2.trans hy'.2.2.2.2.symm
      have hA := (P.block_edge (m := m) (x := x) (y := y) (j := j₀) hH hx hy hh).1
      rw [ite_eq_left (And.intro hx hy), diagMatrix, ite_eq_left hxy]
      exact P.slot_entry hH hV hA hxy hx'.1 hx'.2.1 hy'.2.1
    · rw [ite_eq_right hboth]
      suffices P.diagMatrix m x y = 0 by rw [this, mul_zero]
      by_cases hxy : x.2 = y.2
      · rw [diagMatrix, ite_eq_left hxy]
        by_cases ha : P.allowed x.1.val y.1.val
        · by_cases hx : (P.support x.2).card ≤ m
          · have hinc : ¬P.coherent x.1.val x.2 ∨ ¬P.coherent y.1.val x.2 := by
              by_contra! hg
              exact hboth (P.common_slot hxy hx hg.1 (hxy ▸ hg.2) ha)
            have hz := P.diagonal_incoherent hinc
            have ht : P.lineTransition x.1.val x.2 y.1.val y.2 = 0 := by rwa [← hxy]
            simp [matrix, restricted, transfer, ht]
          · simp [matrix, restricted, hx]
        · simp [matrix, restricted, transfer, projectedEdge, ha]
      · simp [diagMatrix, hxy]
  · intro j _ hne
    by_cases hboth : j ∈ P.slots m x ∧ j ∈ P.slots m y
    · rw [ite_eq_left hboth]
      have hc : ¬Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1) :=
        fun h => hne (P.block_edge (m := m) (x := x) (y := y) (j := j) hH hboth.1 hboth.2 h).2
      simp [blockKernel, blockCoords, unlinkKernel, hc]
    · exact ite_eq_right hboth
  · intro hmiss
    exact ite_eq_right (fun h => hmiss (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h.1⟩))

set_option maxHeartbeats 1800000 in
theorem global_unlinked_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hJ : P.Jp.card = P.k)
    (hV : 0 < VV P.ε P.H P.Jp) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ d, IsProdCard P.ε P.H P.Jp (JJ P.ε P.H) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood P.H P.M P.N₀ P.Y P.D d P.s P.t P.r v ×ˢ Ad P.ε P.H P.Jp P.Y d)
          (unlinkKernel P.ε P.A P.H P.Jp P.Y d P.η P.ψ) B) :
    weightedBound P.weight (P.diagMatrix m) B := by
  exact cover_by_values (ι := P.Space) (β := P.Block) (N := (JJ P.ε P.H + 1) ^ P.k)
    P.weight P.weight_nonneg (P.slots m) (P.diagMatrix m) P.blockKernel
    (pow_pos (Nat.succ_pos _) _) hB (fun x => P.block_degree m x hH hJ)
    (P.assembled_block_bound m hH hD hB h) (fun x y => P.cover_entry m x y hH hV)

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def slotNumber := (JJ P.ε P.H + 1) ^ P.k

def scalarFactor := 1 / ((P.slotNumber : ℝ) * VV P.ε P.H P.Jp)

def physicalRow (K : ℤ → ℕ → ℕ → ℂ) (u : Vertex) (z : P.Memory) (v : Vertex) : ℝ :=
  ‖K (frequency u v) (incoming u v) (departing u v)‖ * P.rowMass u z v

theorem factor_nonneg (hV : 0 < VV P.ε P.H P.Jp) : 0 ≤ P.scalarFactor := by unfold scalarFactor; positivity

theorem prefactor_norm {u v : Vertex} (ha : P.allowed u v) (hD : 1 ≤ P.D)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hV : 0 < VV P.ε P.H P.Jp) :
    ‖(P.prefactor u v : ℂ)‖ ≤ P.scalarFactor := by
  let d := u.2.gcd v.2
  have hn : 0 < (d : ℝ) := by exact_mod_cast hD.trans ha.2.2.1
  have hratio : (P.D : ℝ) / d ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast ha.2.2.1)
  have he : P.prefactor u v = P.scalarFactor * (P.D / (d : ℝ)) *
      P.η (incoming u v / (P.Y : ℝ)) * P.η (departing u v / (P.Y : ℝ)) := by
    simp only [prefactor, scalarFactor, slotNumber, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (P.factor_nonneg hV) (by positivity)) (hη _).1) (hη _).1)]
  calc _ ≤ P.scalarFactor * 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hratio (P.factor_nonneg hV)) (hη _).2
            (hη _).1 (by simpa using P.factor_nonneg hV)) (hη _).2 (hη _).1 (by simpa using P.factor_nonneg hV)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
theorem row_compression (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space) (Q : Vertex → Prop)
    (hD : 1 ≤ P.D) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hV : 0 < VV P.ε P.H P.Jp) :
    (∑ y, if Q y.1.val then ‖P.kernelMatrix K m x y‖ else 0) ≤
      P.scalarFactor * ∑ v ∈ P.states.filter (fun v => P.allowed x.1.val v ∧ Q v),
        P.physicalRow K x.1.val x.2 v := by
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  rw [← Finset.sum_coe_sort P.states (fun v => if P.allowed x.1.val v ∧ Q v then P.physicalRow K x.1.val x.2 v else 0), Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases ha : P.allowed x.1.val v.val <;> by_cases hq : Q v.val
  · rw [ite_eq_left ⟨ha, hq⟩, physicalRow, rowMass, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [ite_eq_left hq]
    by_cases hm : (P.support x.2).card ≤ m ∧ (P.support t).card ≤ m
    · have hp := P.prefactor_norm ha hD hη hV
      rw [Complex.norm_real, Real.norm_eq_abs] at hp
      simp only [kernelMatrix, hm.1, hm.2, ha, and_self, ite_true, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
        (norm_nonneg (K (frequency x.1.val v.val) (incoming x.1.val v.val) (departing x.1.val v.val))))
        (abs_nonneg (P.lineTransition x.1.val x.2 v.val t))
    · have hn : ¬((P.support x.2).card ≤ m ∧ (P.support t).card ≤ m ∧ P.allowed x.1.val v.val) :=
        fun h => hm ⟨h.1, h.2.1⟩
      rw [kernelMatrix, ite_eq_right hn, norm_zero]
      exact mul_nonneg (mul_nonneg (P.factor_nonneg hV) (norm_nonneg _)) (abs_nonneg _)
  · simp [hq]
  · simp [kernelMatrix, ha]
  · simp [hq]

theorem physical_partition (u : Vertex) (z : P.Memory) (q : Finset ℕ → Prop) (f : Vertex → ℝ)
    (hYH : 4 * P.Y ≤ P.H) :
    ∑ v ∈ P.states.filter (fun v => P.allowed u v ∧ q (P.returnIndices u z v)), f v =
      ∑ I ∈ P.Jp.powerset.filter q, ∑ T ∈ P.productsOn (P.Jp \ I),
        ∑ v ∈ P.cohort u z I T, f v := by
  let S := P.states.filter (fun v => P.allowed u v ∧ q (P.returnIndices u z v))
  have hm (v) (hv : v ∈ S) : P.returnIndices u z v ∈ P.Jp.powerset.filter q :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp hv).2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  refine Finset.sum_congr rfl fun I hI => ?_
  let S' := S.filter (fun v => P.returnIndices u z v = I)
  have hm' (v) (hv : v ∈ S') : P.partialProduct u v (P.Jp \ I) ∈ P.productsOn (P.Jp \ I) :=
    P.partial_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1 hYH Finset.sdiff_subset
  rw [← Finset.sum_fiberwise_of_maps_to hm' f]
  refine Finset.sum_congr rfl fun T _ => ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [S', S, cohort, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hv, ha, _⟩, hi⟩, ht⟩
    exact ⟨hv, ha, hi, ht⟩
  · rintro ⟨hv, ha, hi, ht⟩
    exact ⟨⟨⟨hv, ha, hi ▸ (Finset.mem_filter.mp hI).2⟩, hi⟩, ht⟩

theorem physical_raw_le {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hD : 1 ≤ P.D) :
    ∑ v ∈ P.cohort u z I T, P.physicalRow (rawKernel P.ψ P.Y) u z v ≤
      ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v := by
  rw [rawTargets, Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  have ha := (Finset.mem_filter.mp hv).2.1
  have he : frequency u v = (departing u v : ℤ) - incoming u v ↔ rawDet u v := P.raw_hit_iff ha hD
  have hmass : 0 ≤ P.rowMass u z v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  change ‖rawKernel P.ψ P.Y _ _ _‖ * _ ≤ _
  by_cases h : rawDet u v
  · rw [ite_eq_left h, rawKernel, ite_eq_left (he.mpr h), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hψ _).1]
    exact (mul_le_mul_of_nonneg_right (hψ _).2 hmass).trans_eq (one_mul _)
  · rw [ite_eq_right h, rawKernel, ite_eq_right (he.not.mpr h), norm_zero, zero_mul]

theorem physical_major_le {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hY : 1 ≤ P.Y) (hP : 1 ≤ P.level) :
    ∑ v ∈ P.cohort u z I T, P.physicalRow (majorKernel P.ψ P.level P.Y) u z v ≤
      (16 * P.level ^ 3 / P.Y) * ∑ v ∈ P.cohort u z I T, P.rowMass u z v := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (major_kernel_bound hψ hP hY _ _ _)
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

def firstScale := LL P.H ^ (P.ε / 8)

theorem firstScale_le (hH : 4 ≤ P.H) (i : ℕ) : P.firstScale ≤ P.logScale i := by
  have hn : 0 ≤ P.firstScale := Real.rpow_nonneg (zero_le_one.trans (VJ_one_lt_log_of_four_le hH).le) _
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hn)

theorem subinterval_mass (I : Finset ℕ) (hI : I ⊆ P.Jp) (hJ : P.Jp.card = P.k)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.ε P.H j) :
    0 < VV P.ε P.H (P.Jp \ I) ∧ VV P.ε P.H (P.Jp \ I) ≤ 30 ^ P.k * VV P.ε P.H P.Jp := by
  have hp (j) (hj : j ∈ P.Jp) : 0 < Vj P.ε P.H j := lt_of_lt_of_le (by norm_num) (hv j hj)
  have ho : 0 < VV P.ε P.H (P.Jp \ I) := Finset.prod_pos (fun j hj => hp j (Finset.mem_sdiff.mp hj).1)
  have hb : (1 : ℝ) ≤ 30 ^ P.k * VV P.ε P.H I := by
    have hcard := (Finset.card_le_card hI).trans_eq hJ
    calc (1 : ℝ) = ∏ _j ∈ I, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ I, (30 * Vj P.ε P.H j) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            (fun j hj => by linarith [hv j (hI hj)])
      _ = 30 ^ I.card * VV P.ε P.H I := by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
            (Finset.prod_nonneg (fun j hj => (hp j (hI hj)).le))
  have he : VV P.ε P.H (P.Jp \ I) * VV P.ε P.H I = VV P.ε P.H P.Jp := Finset.prod_sdiff hI
  refine ⟨ho, ?_⟩
  calc VV P.ε P.H (P.Jp \ I) = VV P.ε P.H (P.Jp \ I) * 1 := (mul_one _).symm
    _ ≤ VV P.ε P.H (P.Jp \ I) * (30 ^ P.k * VV P.ε P.H I) := mul_le_mul_of_nonneg_left hb ho.le
    _ = _ := by rw [← he]; ring

theorem bad_reciprocal {u : Vertex} (hu : u ∈ P.states) {I : Finset ℕ} (hI : I ⊆ P.Jp)
    (hI' : I.Nonempty) (ho : 0 < VV P.ε P.H (P.Jp \ I)) :
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional u.2 (rrel P.r u.1) I (I.max' hI')),
      (1 : ℝ) / T ≤ VV P.ε P.H (P.Jp \ I) * Real.exp (-(P.logScale (I.max' hI')) / 4) := by
  have h := (P.state_props hu).2.2.2.2.2 I (Finset.mem_powerset.mpr hI) hI'
  simp only [div_mul_eq_div_div, ← Finset.sum_div] at h
  exact ((div_le_iff₀ ho).mp h).trans_eq (mul_comm _ _)

theorem max_support_factor (u : Vertex) (z : P.Memory) (I : Finset ℕ) (m : ℕ)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) (hI : I ⊆ P.Jp)
    (hm : (P.support z).card ≤ m) :
    P.candidateBound u z I ≤ (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k := by
  have hc : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by exact_mod_cast P.cofactors_card hH hJ hu
  have hx : ((P.support z).card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm.trans (Nat.le_succ _)
  exact mul_le_mul hc ((pow_le_pow_left₀ (Nat.cast_nonneg _) hx _).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m : ℝ) + 1) ((Finset.card_le_card hI).trans_eq hJ)))
    (by positivity) (Nat.cast_nonneg _)

theorem sum_scaled_le (T : Finset ℕ) (f : ℕ → ℝ) (W C : ℝ) (hC : 0 ≤ C)
    (hw : ∑ t ∈ T, (1 : ℝ) / t ≤ W) (h : ∀ t ∈ T, f t ≤ C * (1 / (t : ℝ))) :
    ∑ t ∈ T, f t ≤ C * W := by
  exact (Finset.sum_le_sum h).trans ((Finset.mul_sum T _ C).symm.le.trans (mul_le_mul_of_nonneg_left hw hC))

theorem sum_with_exception (T : Finset ℕ) (bad : ℕ → Prop) (f : ℕ → ℝ) {W e G B : ℝ}
    (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hw : ∑ t ∈ T, (1 : ℝ) / t ≤ W) (he : ∑ t ∈ T.filter bad, (1 : ℝ) / t ≤ W * e)
    (hg : ∀ t ∈ T, ¬bad t → f t ≤ G * (1 / (t : ℝ))) (hb : ∀ t ∈ T, bad t → f t ≤ B * (1 / (t : ℝ))) :
    ∑ t ∈ T, f t ≤ (G + B * e) * W := by
  have hsplit := Finset.sum_filter_add_sum_filter_not T bad f
  rw [← hsplit]
  have hnog := sum_scaled_le (T.filter (fun t => ¬bad t)) f W G hG
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans hw)
    (fun t ht => hg t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  have hbad := sum_scaled_le (T.filter bad) f (W * e) B hB he
    (fun t ht => hb t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  exact (add_le_add hbad hnog).trans_eq (by ring)

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

def rawSaving (m : ℕ) : ℝ := (m : ℝ) / P.slotNumber + 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4)

def majorSaving : ℝ := 2 * Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)

theorem active_sum_raw {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) (hi : I.Nonempty) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hYH : 4 * P.Y ≤ P.H) (hs : 0 < P.s) (m : ℕ) (hm : (P.support z).card ≤ m)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.ε P.H j) :
    ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      (3 : ℝ) ^ P.k * (P.slotNumber : ℝ) * P.rawSaving m * VV P.ε P.H (P.Jp \ I) := by
  let i := I.max' hi
  let S := P.productsOn (P.Jp \ I)
  let W := VV P.ε P.H (P.Jp \ I)
  let e := Real.exp (-P.logScale i / 4)
  let e' := Real.exp (-P.logScale i)
  let K := (3 : ℝ) ^ P.k
  let B := P.candidateBound u z I
  let bad := P.exceptional u.2 (rrel P.r u.1) I i
  let f := fun T => ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v
  have ho := (P.subinterval_mass I hI hJ hv).1
  have he := P.bad_reciprocal hu hI hi ho
  have hl := P.firstScale_le hH i
  have hp : 16 ≤ Real.exp (P.logScale i) := by linarith [Real.add_one_le_exp (P.logScale i)]
  have hBn : 0 ≤ B := by unfold B candidateBound; positivity
  have hgood (T : ℕ) (_ : T ∈ S) (h : ¬bad T) :
      f T ≤ (((P.support z).card : ℝ) + 33 * B * e') * K * (1 / T) := by
    exact (P.raw_cohort_good z (I.max'_mem hi) hI T hH hJ hYH hu hs hp h).trans_eq (by unfold B e' K; ring)
  have hbad (T : ℕ) (_ : T ∈ S) (_ : bad T) : f T ≤ 33 * B * K * (1 / T) := by
    exact (P.raw_cohort_crude z I T hH hJ hu hs).trans_eq (by unfold B K; ring)
  have h := sum_with_exception S bad f (by positivity) (by positivity) (P.product_mass _) he hgood hbad
  have he' : e' ≤ Real.exp (-P.firstScale / 4) := Real.exp_le_exp.mpr (by linarith)
  have hei : e ≤ Real.exp (-P.firstScale / 4) := Real.exp_le_exp.mpr (by linarith)
  let N : ℝ := P.slotNumber
  let U := ((m : ℝ) + 1) ^ P.k
  have hN : 0 < N := by unfold N slotNumber; positivity
  have hB : B ≤ N * U := P.max_support_factor u z I m hH hJ hu hI hm
  have hm' : ((P.support z).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ho.le)
  have h₁ := mul_le_mul hB he' (Real.exp_pos _).le (by unfold U; positivity)
  have h₂ := mul_le_mul hB hei (Real.exp_pos _).le (by unfold U; positivity)
  have hn := mul_nonneg (show 0 ≤ N * U by unfold U; positivity) (Real.exp_pos (-P.firstScale / 4)).le
  have hinner : (P.support z).card + 33 * B * e' + 33 * B * e ≤
      (m : ℝ) + 100 * (N * U * Real.exp (-P.firstScale / 4)) := by linarith only [h₁, h₂, hm', hn]
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ K)
  change _ ≤ K * N * _
  rw [rawSaving]
  change _ ≤ K * N * ((m : ℝ) / N + 100 * U * Real.exp (-P.firstScale / 4))
  have ht : N * ((m : ℝ) / N) = m := by field_simp
  change ((P.support z).card + 33 * B * e') * K + 33 * B * K * e ≤ _
  linear_combination hmul - K * ht

theorem empty_sum_raw {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hs : 0 < P.s) :
    ∑ T ∈ P.productsOn (P.Jp \ ∅), ∑ v ∈ P.rawTargets u z ∅ T, P.rowMass u z v ≤
      33 * (P.slotNumber : ℝ) * 3 ^ P.k * VV P.ε P.H (P.Jp \ ∅) := by
  apply sum_scaled_le _ _ _ _ (by positivity) (P.product_mass _)
  intro T _
  have h := P.raw_cohort_crude z ∅ T hH hJ hu hs
  simp only [candidateBound, Finset.card_empty, pow_zero, mul_one] at h
  have hc : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by exact_mod_cast P.cofactors_card hH hJ hu
  calc _ ≤ 33 * ((P.cofactors u.2).card : ℝ) * (3 ^ P.k / (T : ℝ)) := h
    _ ≤ 33 * P.slotNumber * (3 ^ P.k / (T : ℝ)) := by gcongr
    _ = _ := by ring

theorem large_Y_below_H (hε : 0 < P.ε) (hL : 16 ≤ LL P.H) (hY : (P.Y : ℝ) ≤ Real.exp (2 * LL P.H ^ (1 / 2 - P.ε / 8))) :
    4 * P.Y ≤ P.H := by
  let L := LL P.H
  have h₁ : (1 : ℝ) ≤ L := by change 16 ≤ L at hL; linarith
  have hpow : L ^ (1 / 2 - P.ε / 8) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  have hs : 4 ≤ Real.sqrt L := by
    apply (Real.le_sqrt (by norm_num) (zero_le_one.trans h₁)).mpr
    norm_num
    exact hL
  have hsq := Real.sq_sqrt (zero_le_one.trans h₁)
  have hn : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlog : 4 + 2 * L ^ (1 / 2 - P.ε / 8) ≤ L := by nlinarith [sq_nonneg (Real.sqrt L - 4)]
  have hH₀ : 0 < (P.H : ℝ) := by
    by_contra! h
    have hz : P.H = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg P.H)
    norm_num [LL, hz] at hL
  have he : Real.exp L = P.H := Real.exp_log hH₀
  have : (4 : ℝ) * P.Y ≤ P.H := by
    calc _ ≤ Real.exp 4 * Real.exp (2 * L ^ (1 / 2 - P.ε / 8)) := mul_le_mul hn hY (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (4 + 2 * L ^ (1 / 2 - P.ε / 8)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hlog
      _ = _ := he
  exact_mod_cast this

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def rowFlag (q : Finset ℕ → Prop) (x y : P.Space) := q (P.returnIndices x.1.val x.2 y.1.val)

theorem row_from_intervals (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space) (q : Finset ℕ → Prop)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hD : 1 ≤ P.D) (hYH : 4 * P.Y ≤ P.H)
    (hJ : P.Jp.card = P.k) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.ε P.H j) (G : ℝ) (hG : 0 ≤ G)
    (h : (P.support x.2).card ≤ m → ∀ I ⊆ P.Jp, q I →
      ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T, P.physicalRow K x.1.val x.2 v ≤
        (P.slotNumber : ℝ) * G * VV P.ε P.H (P.Jp \ I)) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix K m x y‖ else 0) ≤ (60 : ℝ) ^ P.k * G := by
  have hV : 0 < VV P.ε P.H P.Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  by_cases hm : (P.support x.2).card ≤ m
  · have hr := P.row_compression K m x (fun v => q (P.returnIndices x.1.val x.2 v)) hD hη hV
    rw [P.physical_partition x.1.val x.2 q _ hYH] at hr
    refine hr.trans ?_
    let Z := P.Jp.powerset.filter q
    let N : ℝ := P.slotNumber
    let V := VV P.ε P.H P.Jp
    have hN : 0 < N := by unfold N slotNumber; positivity
    have hsum : (∑ I ∈ Z, ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T,
          P.physicalRow K x.1.val x.2 v) ≤ (2 : ℝ) ^ P.k * (N * G * (30 ^ P.k * V)) := by
      apply sum_const_card_bound Z _ (by positivity)
      · have hc := (Finset.card_le_card (Finset.filter_subset q P.Jp.powerset)).trans_eq
          (Finset.card_powerset P.Jp)
        rw [hJ] at hc
        exact_mod_cast hc
      · intro I hI
        have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        exact (h hm I hsub (Finset.mem_filter.mp hI).2).trans
          (mul_le_mul_of_nonneg_left (P.subinterval_mass I hsub hJ hv).2 (mul_nonneg hN.le hG))
    calc _ ≤ P.scalarFactor * (2 ^ P.k * (N * G * (30 ^ P.k * V))) :=
             mul_le_mul_of_nonneg_left hsum (P.factor_nonneg hV)
      _ = _ := by
        change 1 / (N * V) * _ = _
        rw [show (60 : ℝ) = 2 * 30 by norm_num, mul_pow]
        field_simp [hN.ne', hV.ne', show V ≠ 0 from hV.ne']
  · have hz (y : P.Space) : P.kernelMatrix K m x y = 0 := by simp [kernelMatrix, hm]
    simp only [hz, norm_zero, ite_self, Finset.sum_const_zero]
    positivity

theorem raw_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.ε P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.ε P.H j) (q : Finset ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (he : q ∅ → 33 ≤ B) (hn : P.rawSaving m ≤ B) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ else 0) ≤
      180 ^ P.k * B := by
  have hJ := (Finset.mem_powersetCard.mp sc.intervals).2
  have hS := P.row_from_intervals (rawKernel P.ψ P.Y) m x q hη sc.dOne hYH hJ hv (3 ^ P.k * B) (by positivity)
  rw [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow, mul_assoc]
  apply hS
  intro hm I hI hq
  let W := VV P.ε P.H (P.Jp \ I)
  have ho := (P.subinterval_mass I hI hJ hv).1
  refine (Finset.sum_le_sum (fun T _ => P.physical_raw_le x.2 I T hψ sc.dOne)).trans ?_
  obtain rfl | hI' := I.eq_empty_or_nonempty
  · refine (P.empty_sum_raw x.1.property x.2 hH hJ (by linarith [sc.sRange.1])).trans ?_
    have hh := mul_le_mul_of_nonneg_right (he hq) (by positivity : 0 ≤ (P.slotNumber : ℝ) * 3 ^ P.k * W)
    linarith only [hh, show 33 * (P.slotNumber : ℝ) * 3 ^ P.k * W = 33 * (P.slotNumber * 3 ^ P.k * W) by ring,
      show (P.slotNumber : ℝ) * (3 ^ P.k * B) * W = B * (P.slotNumber * 3 ^ P.k * W) by ring]
  · refine (P.active_sum_raw x.1.property x.2 hI hI' hH hJ hYH (by linarith [sc.sRange.1]) m hm h40 hv).trans ?_
    calc _ ≤ 3 ^ P.k * (P.slotNumber : ℝ) * B * W := by gcongr
      _ = _ := by ring

theorem major_scale_identity (hY : 1 ≤ P.Y) (i : ℕ) (hH : 4 ≤ P.H) :
    (2 * (P.Y : ℝ) * Real.exp (-P.logScale i) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) ≤ (P.Y : ℝ) * P.majorSaving := by
  have hpos : 0 < (P.Y : ℝ) := by exact_mod_cast hY
  have h₁ : Real.exp (-P.logScale i) ≤ Real.exp (-P.firstScale) := Real.exp_le_exp.mpr (neg_le_neg (P.firstScale_le hH i))
  have h₂ : (P.Y : ℝ) ^ ((4 : ℝ) / 5) = P.Y * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by
    have h := Real.rpow_add hpos 1 (-(1 : ℝ) / 5)
    norm_num at h
    simpa only [neg_div] using h
  rw [h₂, majorSaving, mul_add]
  have hh := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
  linarith only [hh, show (P.Y : ℝ) * (2 * Real.exp (-P.firstScale)) = (2 * P.Y) * Real.exp (-P.firstScale) by ring]

theorem major_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.ε P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (hP : 1 ≤ P.level)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.ε P.H j)
    (q : Finset ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (hchoice : 1 ≤ B ∨ ((∀ I, q I → I.Nonempty) ∧ P.majorSaving ≤ B)) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix (majorKernel P.ψ P.level P.Y) m x y‖ else 0) ≤
      16 * 10 ^ 13 * 180 ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k * B := by
  let U := ((m : ℝ) + 1) ^ P.k
  let Q := 16 * 10 ^ 13 * 3 ^ P.k * P.level ^ 3 * U * B
  have hJ := (Finset.mem_powersetCard.mp sc.intervals).2
  have hl : 0 ≤ P.level := zero_le_one.trans hP
  have hY : 0 < (P.Y : ℝ) := by exact_mod_cast sc.yOne
  have hQ : 0 ≤ Q := by unfold Q U; positivity
  refine (P.row_from_intervals _ m x q hη sc.dOne hYH hJ hv Q hQ ?_).trans_eq ?_
  · intro hm I hI hq
    have hc := P.max_support_factor x.1.val x.2 I m hH hJ x.1.property hI hm
    have ho := (P.subinterval_mass I hI hJ hv).1
    apply sum_scaled_le _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) hQ) (P.product_mass _)
    intro T _
    have hgeom : ∑ v ∈ P.cohort x.1.val x.2 I T, P.rowMass x.1.val x.2 v ≤
        (P.slotNumber : ℝ) * U * (10 ^ 13 * (P.Y : ℝ) * B * (3 ^ P.k / T)) := by
      obtain hb | ⟨hn, hb⟩ := hchoice
      · refine (P.major_cohort_crude x.2 I T hH x.1.property sc).trans ?_
        apply mul_le_mul hc _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      · let i := I.max' (hn I hq)
        refine (P.major_cohort_return x.2 (I.max'_mem (hn I hq)) hI T hH x.1.property sc).trans ?_
        apply mul_le_mul hc _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc 10 ^ 13 * _ ≤ 10 ^ 13 * ((P.Y : ℝ) * P.majorSaving) :=
               mul_le_mul_of_nonneg_left (P.major_scale_identity sc.yOne i hH) (by norm_num)
          _ ≤ _ := by rw [← mul_assoc]; gcongr
    refine (P.physical_major_le x.2 I T hψ sc.yOne hP).trans
      ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_)
    unfold Q
    field_simp [hY.ne']
  · unfold Q U
    rw [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow]
    ring

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem offdiag_from_rows {ι β : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (K T : ι → ι → ℂ) (label : ι → β) (q : ι → ι → Prop) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ i j, μ i * ‖K i j‖ = μ j * ‖K j i‖)
    (hcover : ∀ i j, label i ≠ label j → K i j ≠ 0 → q i j ∨ q j i)
    (hreturn : ∀ i, ∑ j, (if q i j then ‖K i j‖ else 0) ≤ R)
    (hall : ∀ i, ∑ j, ‖K i j‖ ≤ C)
    (heq : ∀ i j, label i = label j → T i j = 0)
    (hne : ∀ i j, label i ≠ label j → T i j = K i j) :
    weightedBound μ T (2 * (Real.sqrt R * Real.sqrt C)) := by
  have he : T = fun i j => if label i = label j then 0 else K i j := by
    funext i j
    by_cases hh : label i = label j
    · simpa only [hh, ite_true] using heq i j hh
    · simpa only [hh, ite_false] using hne i j hh
  rw [he]
  exact schur_offdiag μ hμ K label q hR hC hK hcover hreturn hall

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def offMatrix (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x y : P.Space) :=
  if x.2 = y.2 then 0 else P.kernelMatrix K m x y

theorem offdiag_coverage {K : ℤ → ℕ → ℕ → ℂ} (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H)
    (hz : x.2 ≠ y.2) (hk : P.kernelMatrix K m x y ≠ 0) :
    P.rowFlag Finset.Nonempty x y ∨ P.rowFlag Finset.Nonempty y x := by
  have ha : P.allowed x.1.val y.1.val := by
    by_contra h
    exact hk (by simp [kernelMatrix, h])
  have he : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := by
    intro h
    exact hk (by simp [kernelMatrix, h])
  obtain h | h := P.positive_return_of_change hz he
  · exact Or.inl (P.return_index_exists hH x.1.property y.1.property ha x.2 h)
  · exact Or.inr (P.return_index_exists hH y.1.property x.1.property (P.allowed_symm ha) y.2 h)

set_option maxHeartbeats 1800000 in
theorem off_schur {K : ℤ → ℕ → ℕ → ℂ} (hK : ∀ u a b, K (-u) b a = star (K u a b))
    (m : ℕ) (hH : 4 ≤ P.H) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ x, ∑ y, (if P.rowFlag Finset.Nonempty x y then ‖P.kernelMatrix K m x y‖ else 0) ≤ R)
    (hc : ∀ x, ∑ y, ‖P.kernelMatrix K m x y‖ ≤ C) :
    weightedBound P.weight (P.offMatrix K m) (2 * (Real.sqrt R * Real.sqrt C)) := by
  refine offdiag_from_rows (ι := P.Space) (β := P.Memory) P.weight P.weight_nonneg
    (P.kernelMatrix K m) (P.offMatrix K m) Prod.snd (P.rowFlag Finset.Nonempty) hR hC
    (P.kernel_balance hK m) (fun x y => P.offdiag_coverage m x y hH) ?_ hc ?_ ?_
  · intro x
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun y _ => ?_))) (hr x)
    by_cases hh : P.rowFlag Finset.Nonempty x y <;> simp only [hh, ite_true, ite_false]
  · intro x y hh
    simp only [offMatrix, ite_eq_left hh]
  · intro x y hh
    simp only [offMatrix, ite_eq_right hh]

/-- Equal memory labels give the unlinked part. On unequal labels the minor-arc kernel
 splits as the difference of its raw and major-arc kernels. -/
theorem full_from_three (m : ℕ) {B B' B'' : ℝ}
    (hd : weightedBound P.weight (P.diagMatrix m) B)
    (hr : weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) m) B')
    (hm : weightedBound P.weight (P.offMatrix (majorKernel P.ψ P.level P.Y) m) B'') :
    weightedBound P.weight (P.matrix m) (B + B' + B'') := by
  have he (x y : P.Space) : P.matrix m x y = P.diagMatrix m x y +
      P.offMatrix (rawKernel P.ψ P.Y) m x y + -(P.offMatrix (majorKernel P.ψ P.level P.Y) m x y) := by
    by_cases h : x.2 = y.2
    · simp [diagMatrix, offMatrix, h]
    · simpa only [diagMatrix, offMatrix, ite_eq_right h, zero_add, sub_eq_add_neg] using P.matrix_as_split m x y
  have hmat : P.matrix m = fun x y => P.diagMatrix m x y + P.offMatrix (rawKernel P.ψ P.Y) m x y +
    -P.offMatrix (majorKernel P.ψ P.level P.Y) m x y := funext (fun x => funext (he x))
  rw [hmat]
  exact bound_sum (bound_sum hd hr) (bound_neg hm)

theorem weighted_bound_mono (m : P.Space → P.Space → ℂ) {B B' : ℝ}
    (h : weightedBound P.weight m B) (he : B ≤ B') : weightedBound P.weight m B' :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

theorem schur_absorb {L E c R C : ℝ} (hL : 6 ≤ L) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : R ≤ L ^ (-2 * E - c - 4)) (hc : C ≤ L ^ c) :
    2 * (Real.sqrt R * Real.sqrt C) ≤ L ^ (-E) / 3 := by
  have hpos : 0 < L := by linarith
  have hm := mul_le_mul hr hc hC (Real.rpow_pos_of_pos hpos _).le
  rw [← Real.rpow_add hpos, show -2 * E - c - 4 + c = -2 * E - 4 by ring] at hm
  have hsq := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul hR, Real.sqrt_eq_rpow (L ^ _), ← Real.rpow_mul hpos.le,
    show (-2 * E - 4) * (1 / 2 : ℝ) = -E - 2 by ring] at hsq
  have he : L ^ (-E - 2) * L ^ (2 : ℕ) = L ^ (-E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    norm_num
  have hn : 6 ≤ L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1)]
  calc 2 * (Real.sqrt R * Real.sqrt C) ≤ 2 * L ^ (-E - 2) := by gcongr
    _ ≤ L ^ (-E - 2) * L ^ 2 / 3 := by
      have := mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hpos (-E - 2)).le
      linarith
    _ = _ := by rw [he]

theorem small_y_power {L Y E : ℝ} (hL : 0 < L) (hY : L ^ (5 * E) ≤ Y) :
    Y ^ (-(1 : ℝ) / 5) ≤ L ^ (-E) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL _) hY (by norm_num : -(1 : ℝ) / 5 ≤ 0)
  rw [← Real.rpow_mul hL.le, show 5 * E * (-(1 : ℝ) / 5) = -E by ring] at h
  exact h

theorem natural_power_bound {L : ℝ} {m k : ℕ} (hL : 2 ≤ L) (hm : (m : ℝ) ≤ L) :
    ((m : ℝ) + 1) ^ k ≤ L ^ (2 * (k : ℝ)) := by
  have hp : 0 ≤ L := by linarith
  have hm' : (m : ℝ) + 1 ≤ L ^ 2 := by nlinarith only [hL, hm, sq_nonneg (L - 1)]
  rw [Real.rpow_mul hp, Real.rpow_natCast, Real.rpow_two]
  exact pow_le_pow_left₀ (by positivity) hm' _

theorem normalize_slot {H k m : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hm : (m : ℝ) ≤ LL H) :
    (m : ℝ) / (((JJ ε H : ℝ) + 1) ^ k) ≤ LL H ^ (1 - ε / 16 * k) := by
  have hp : 0 < LL H := zero_lt_one.trans (VJ_one_lt_log_of_four_le hH)
  have hd := slot_lower (ε := ε) hH k
  calc (m : ℝ) / (((JJ ε H : ℝ) + 1) ^ k) ≤ LL H / (LL H ^ (ε / 16 * k)) :=
          div_le_div₀ hp.le hm (Real.rpow_pos_of_pos hp _) hd
    _ = _ := by rw [Real.rpow_sub hp, Real.rpow_one]

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem rpow_single_sum {L s X Y : ℝ} (hL : 2 ≤ L) (hX : X ≤ L ^ (s - 1)) (hY : Y ≤ L ^ (s - 1)) :
    X + Y ≤ L ^ s := by
  have hp : 0 < L := by linarith
  have he : L ^ (s - 1) * L = L ^ s := by
    simpa only [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hp (s - 1) 1).symm
  calc X + Y ≤ 2 * L ^ (s - 1) := by linarith
    _ ≤ L ^ (s - 1) * L := by rw [mul_comm (L ^ _) L]; exact mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hp _).le
    _ = _ := he

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem numeric_raw (E : ℝ) (hE : 0 < E) (hH : 4 ≤ P.H) (hL : 34 ≤ LL P.H)
    (hk : E + 8 ≤ P.ε / 32 * P.k)
    (hC : (180 : ℝ) ^ P.k ≤ LL P.H) (m : ℕ) (hm : (m : ℝ) ≤ LL P.H)
    (he : 100 * LL P.H ^ (2 * (P.k : ℝ)) * Real.exp (-P.firstScale / 4) ≤ LL P.H ^ (-(2 * E + 9))) :
    P.rawSaving m ≤ 1 ∧
    180 ^ P.k * P.rawSaving m ≤ LL P.H ^ (-2 * E - 2 - 4) ∧
    180 ^ P.k * (33 + P.rawSaving m) ≤ LL P.H ^ (2 : ℝ) := by
  let L := LL P.H
  have hl : 34 ≤ L := hL
  have h₁ : 1 ≤ L := by linarith
  have h₂ : 2 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hx : P.rawSaving m ≤ L ^ (-2 * E - 8) := by
    apply rpow_single_sum h₂
    · have hs := normalize_slot (ε := P.ε) (k := P.k) hH hm
      simp only [slotNumber, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact hs.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith))
    · calc 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤
             100 * L ^ (2 * (P.k : ℝ)) * Real.exp (-P.firstScale / 4) := by
                 exact mul_le_mul_of_nonneg_right
                   (mul_le_mul_of_nonneg_left (natural_power_bound h₂ hm) (by norm_num)) (Real.exp_pos _).le
        _ ≤ _ := by dsimp only [L]; convert he using 2; ring
  have hs : P.rawSaving m ≤ 1 := hx.trans (Real.rpow_le_one_of_one_le_of_nonpos h₁ (by linarith))
  refine ⟨hs, ?_, ?_⟩
  · calc 180 ^ P.k * P.rawSaving m ≤ L * L ^ (-2 * E - 8) :=
          mul_le_mul hC hx (by unfold rawSaving; positivity) hpos.le
      _ = L ^ (1 + (-2 * E - 8)) := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  · rw [Real.rpow_two]
    exact (mul_le_mul hC (by linarith : 33 + P.rawSaving m ≤ L)
      (by unfold rawSaving; positivity) hpos.le).trans_eq (sq _).symm

theorem numeric_major (E c : ℝ) (hH : 4 ≤ P.H) (hL : 2 ≤ LL P.H)
    (hc : c = 1 + 3 * P.A + 2 * P.k) (hC : 16 * 10 ^ 13 * (180 : ℝ) ^ P.k ≤ LL P.H)
    (m : ℕ) (hm : (m : ℝ) ≤ LL P.H)
    (he : 2 * Real.exp (-P.firstScale) ≤ LL P.H ^ (-2 * E - 2 * c - 5))
    (hy : LL P.H ^ (5 * (2 * E + 2 * c + 5)) ≤ (P.Y : ℝ)) :
    let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
    Q * P.majorSaving ≤ LL P.H ^ (-2 * E - c - 4) ∧ Q ≤ LL P.H ^ c := by
  let L := LL P.H
  have hp : 0 < L := zero_lt_one.trans (VJ_one_lt_log_of_four_le hH)
  have ha : P.level ^ 3 = L ^ (3 * P.A) := by
    change (L ^ P.A) ^ 3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    push_cast
    rw [mul_comm]
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hq : Q ≤ L ^ c := by
    change _ * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k ≤ _
    rw [ha]
    calc _ ≤ L * L ^ (3 * P.A) * L ^ (2 * (P.k : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hp _).le)
              (natural_power_bound hL hm) (by positivity) (mul_nonneg hp.le (Real.rpow_pos_of_pos hp _).le)
      _ = _ := by
        rw [hc, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
  have hs : P.majorSaving ≤ L ^ (-2 * E - 2 * c - 4) := by
    apply rpow_single_sum hL
    · exact he.trans_eq (congrArg (fun t : ℝ => L ^ t) (by ring))
    · convert small_y_power hp hy using 2; ring
  refine ⟨?_, hq⟩
  calc Q * P.majorSaving ≤ L ^ c * L ^ (-2 * E - 2 * c - 4) :=
         mul_le_mul hq hs (by unfold majorSaving; positivity) (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

end MomentParams

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

local instance (P : MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

def OneStepEstimate (ε E : ℝ) (η ψ : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ N : ℕ, 4 ≤ N ∧
    ∀ (H : ℕ), N ≤ H → ∀ Jp M N₀ Y D s t r,
      ScaleConditions ε H k Jp M N₀ Y D s t r →
      let P : MomentParams := ⟨ε, A, k, η, ψ, H, Jp, M, N₀, Y, D, s, t, r⟩
      weightedBound P.weight (P.matrix (k * (2 * P.R))) (LL H ^ (-E))

def SingleStepContraction : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℝ, 0 < E →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) → OneStepEstimate ε E η ψ

set_option maxHeartbeats 3000000 in
theorem frozen_of_single_step (hstep : SingleStepContraction) : (by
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
          ‖M_R‖ ≤ C * L ^ (-(2 * (R : ℝ)) * E₀)) := by
  classical
  intro ε hε hε' E hE η hη hη₀ hηb ψ hψ hψ₁ hψ₀ hψe hψb
  obtain ⟨A, hA, k, hk, N, hN, hs₀⟩ := hstep ε hε hε' E hE η hη hη₀ hηb ψ hψ hψ₁ hψ₀ hψe hψb
  obtain ⟨N₁, _, hpar⟩ := params_exist hε hε' hA
  refine ⟨A, hA, k, hk, 1, one_pos, max N N₁, hN.trans (le_max_left _ _), ?_⟩
  intro H hH hev L B J R inInt Pj₀ Vj₀ Jp hJ hsp V act prod M N₀ Y D
    hM hN₀ hMN hY hylo hyhi hhy hay hD hdlo hdhi s hs t ht r hr
  let P : MomentParams := ⟨ε, A, k, η, ψ, H, Jp, M, N₀, Y, D, s, t, r⟩
  have hsc : ScaleConditions ε H k Jp M N₀ Y D s t r :=
    ⟨hev, hJ, hsp, hM, hN₀, hMN, hY, hylo, hyhi, hhy, hay, hD, hdlo, hdhi, hs, ht, hr⟩
  have hn := (le_max_left N N₁).trans hH
  have hsize := hN.trans hn
  have hpar' := hpar H ((le_max_right N N₁).trans hH)
  have hV : 0 < VV ε H Jp := lt_of_lt_of_le (by positivity)
    (VV_lower hsize hε hε' hJ hpar'.1 hpar'.2.1 hpar'.2.2.1)
  have hc := P.moment_bound_of_contraction hsize (Finset.mem_powersetCard.mp hJ).2 hV E (2 * P.R)
    (hs₀ H hn Jp M N₀ Y D s t r hsc)
  intro A_Y M_arc m_arc H_min_rel κ_J δ isProdOn goodState W_bound C_set r_rel W_box relStates validLoop M_R
  have hR : R = P.R := rfl
  have hAY : A_Y = P.active := rfl
  have hMin : H_min_rel = Hrel P.ψ P.level P.Y := rfl
  have hκ : κ_J = P.κ := rfl
  have hδ : δ = ChowlaRUON.distInt := rfl
  have hProd : isProdOn = IsActiveProd P.ε P.H := rfl
  have hG : goodState = P.good := by
    funext c ρ
    dsimp only [goodState, MomentParams.good, MomentParams.cofactors, MomentParams.divisors,
      MomentParams.exceptional, MomentParams.productsOn, MomentParams.logScale, VV]
    rw [hδ, hAY, hProd]
    congr! 4
    apply Iff.of_eq
    apply congrArg₂ (fun x y : ℝ => x ≤ y) _ rfl
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    dsimp only [MomentParams.exceptional, MomentParams.cofactors, MomentParams.productsOn, MomentParams.divisors, MomentParams.logScale]
    congr! 20 <;> exact Finset.mem_filter.symm
  have hcset : C_set = P.cset := rfl
  have hrrel : r_rel = rrel P.r := rfl
  have hbox : W_box = P.wbox := rfl
  have hstates : relStates = P.states := by
    ext u
    simp only [relStates, MomentParams.states, Finset.mem_filter, hG, hbox, hcset, hrrel]
  have hvalid : validLoop = fun γ : Fin (2 * R + 1) → Vertex =>
      (γ 0).1 = (1, 0) ∧ (γ (Fin.last (2 * R))).1 = (1, 0) ∧
      (∀ j : Fin (2 * R), P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ := by
    funext γ
    dsimp only [validLoop]
    have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
    rw [hzero]
    rfl
  have hmoment : M_R = P.moment (2 * R) := by
    unfold M_R MomentParams.moment
    apply Finset.sum_congr
    · ext γ
      simp only [Finset.mem_filter, hstates, hvalid]
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [hMin]
    rfl
  rw [hmoment, hR, one_mul, show L = LL P.H from rfl]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

local instance (P : MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem single_step_holds : SingleStepContraction := by
  intro ε hε hε' E hE η hη hη₀ hηb ψ hψ hψ₁ hψ₀ hψe hψb
  obtain ⟨k, hk, hk'⟩ := exists_interval_count (E := E + 4) hε
  have hkE : E + 8 ≤ ε / 32 * k := by linarith
  let A := E + 2
  let c := 1 + 3 * A + 2 * (k : ℝ)
  have hA : 0 < A := by unfold A; linarith
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N, hN, hUn⟩ := unlinked_block_contraction hε hε' hE hk η ψ hη hη₀ hηb hψ hψ₁ hψ₀ hψe hψb
  obtain ⟨N₁, _, hpar⟩ := params_exist hε hε' (show 0 < 5 * (2 * E + 2 * c + 5) by positivity)
  have ht : Filter.Tendsto LL Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hα : 0 < ε / 8 := by linarith
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      34 ≤ LL H ∧ (2 * (k : ℝ)) ^ 2 ≤ LL H ∧ 16 * 10 ^ 13 * (180 : ℝ) ^ k ≤ LL H ∧
      100 * LL H ^ (2 * (k : ℝ)) * Real.exp (-(LL H ^ (ε / 8)) / 4) ≤ LL H ^ (-(2 * E + 9)) ∧
      2 * Real.exp (-(LL H ^ (ε / 8))) ≤ LL H ^ (-2 * E - 2 * c - 5) := by
    filter_upwards [ht.eventually_ge_atTop 34, ht.eventually_ge_atTop ((2 * (k : ℝ)) ^ 2),
      ht.eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ k),
      ht.eventually (eventually_drop_exponential hα (by norm_num : (0 : ℝ) < 1 / 4) (2 * k) (2 * E + 9) 100),
      ht.eventually (eventually_drop_exponential hα zero_lt_one 0 (2 * E + 2 * c + 5) 2)] with H h₁ h₂ h₃ h₄ h₅
    refine ⟨h₁, h₂, h₃, ?_, ?_⟩
    · convert h₄ using 3
      ring
    · simp only [Real.rpow_zero, mul_one, neg_one_mul] at h₅
      exact h₅.trans_eq (congrArg (fun t : ℝ => LL H ^ t) (by ring))
  obtain ⟨N₂, hth⟩ := Filter.eventually_atTop.mp hev
  refine ⟨A, hA, k, hk, max N (max N₁ N₂), hN.trans (le_max_left _ _), ?_⟩
  intro H hH Jp M N₀ Y D s t r sc
  let P : MomentParams := ⟨ε, A, k, η, ψ, H, Jp, M, N₀, Y, D, s, t, r⟩
  let m := k * (2 * P.R)
  change weightedBound P.weight (P.matrix m) (LL H ^ (-E))
  have hn := (le_max_left N (max N₁ N₂)).trans hH
  have hn' := (le_max_right N (max N₁ N₂)).trans hH
  have h4 := hN.trans hn
  obtain ⟨hl, hm, hC, he, he'⟩ := hth H ((le_max_right N₁ N₂).trans hn')
  obtain ⟨h40, hh, hsub, hY₁, hY₂⟩ := hpar H ((le_max_left N₁ N₂).trans hn')
  have hY : LL H ^ (5 * (2 * E + 2 * c + 5)) ≤ (Y : ℝ) := by linarith [sc.yLow]
  have hpos : 0 < LL H := by linarith
  have hsup : (m : ℝ) ≤ LL H := P.support_budget_le h4 hε hε' hm
  have hJ := (Finset.mem_powersetCard.mp sc.intervals).2
  have hv (j) (hj : j ∈ Jp) : (1 : ℝ) / 30 ≤ Vj ε H j := VJ_Vj_lower h4 hε hε'
    (Finset.mem_range.mp ((Finset.mem_powersetCard.mp sc.intervals).1 hj)) h40 hh hsub
  have hV : 0 < VV ε H Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have hP : 1 ≤ P.level := Real.one_le_rpow (by linarith : 1 ≤ LL H) hA.le
  have hYH := P.large_Y_below_H hε (by change 16 ≤ LL H; linarith) sc.yHigh
  have hC' : (180 : ℝ) ^ k ≤ LL H := by nlinarith only [hC, show 0 ≤ (180 : ℝ) ^ k by positivity]
  have hraw := P.numeric_raw E hE h4 hl hkE hC' m hsup he
  have hmaj := P.numeric_major E c h4 (by change 2 ≤ LL H; linarith) rfl hC m hsup he' hY
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ k * P.level ^ 3 * ((m : ℝ) + 1) ^ k
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hRs : 0 ≤ P.rawSaving m := by unfold MomentParams.rawSaving; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold MomentParams.majorSaving; positivity
  have h6 : 6 ≤ LL H := by linarith
  have hdiag := P.global_unlinked_bound m h4 sc.dOne hJ hV (show 0 ≤ LL H ^ (-E) / 3 by positivity)
    (fun _ hd hDd hdD _ hvg => hUn hn sc hd hDd hdD hvg)
  have hr := P.off_schur (raw_symmetry hψe Y) m h4
    (R := (180 : ℝ) ^ k * P.rawSaving m) (C := (180 : ℝ) ^ k * (33 + P.rawSaving m))
    (by positivity) (by positivity)
    (fun x => P.raw_rows m x h4 sc hηb hψb hYH h40 hv Finset.Nonempty _ hRs
      (fun h => (Finset.not_nonempty_empty h).elim) le_rfl) (fun x => by
      have hall := P.raw_rows m x h4 sc hηb hψb hYH h40 hv
        (fun _ => True) (33 + P.rawSaving m) (by positivity) (fun _ => by linarith) (by linarith)
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)

  have hmj := P.off_schur (major_symmetry hψe P.level Y) m h4 (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x h4 sc hηb hψb hYH hP hv Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x h4 sc hηb hψb hYH hP hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)

  have hr' := P.weighted_bound_mono _ hr (schur_absorb (c := 2) h6 (by positivity) (by positivity)
    hraw.2.1 hraw.2.2)
  have hm' := P.weighted_bound_mono _ hmj (schur_absorb h6 (mul_nonneg hQ hMs) hQ hmaj.1 hmaj.2)
  exact P.weighted_bound_mono _ (P.full_from_three m hdiag hr' hm') (by linarith)

end

end ChowlaRMC

theorem Conjectures.Goldbach.ChowlaRelativeMomentContraction : (by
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
          ‖M_R‖ ≤ C * L ^ (-(2 * (R : ℝ)) * E₀)) := by
  exact ChowlaRMC.frozen_of_single_step ChowlaRMC.single_step_holds
