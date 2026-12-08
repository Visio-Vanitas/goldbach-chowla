import Mathlib
import GoldbachChowlaUpstream.ChowlaHadicFiberEquidistribution

/-!
Skeleton for the H-adic moment transfer.  All statements are about the parametrised
definitions below, which mirror the let-bindings of the frozen statement verbatim
(Prop-valued ones are reducible so that decidability instances agree).
-/

namespace ChowlaMT

open scoped BigOperators
open Classical

/-- all free parameters of the frozen statement -/
structure Prm where
  ε : ℝ
  A₀ : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  H : ℕ
  Jp : Finset ℕ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ

noncomputable section

variable (P : Prm)

/-! ## 0. Mirror definitions (verbatim copies of the let-bindings) -/

def Lg : ℝ := Real.log (P.H : ℝ)
def BB : ℕ := ⌊(1 / 2 - P.ε / 4) * Real.log (Lg P) / Real.log 2⌋₊
def JJ : ℕ := ⌊(Lg P) ^ (P.ε / 16)⌋₊
def RR : ℕ := 2 ^ ⌊((1 / 2 - P.ε / 16) * Real.log (Lg P) / Real.log 2)⌋₊

abbrev inInt (j p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ P.H ∧
    Real.exp ((2 : ℝ) ^ j * (Lg P) ^ (P.ε / 8)) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Lg P) ^ (P.ε / 8)))

def P_j (j : ℕ) : Finset ℕ := (Finset.Icc 1 P.H).filter (inInt P j)

def V_j (j : ℕ) : ℝ := ∑ p ∈ P_j P j, (1 : ℝ) / (p : ℝ)

def Vp : ℝ := ∏ j ∈ P.Jp, V_j P j

abbrev isActiveProd (a : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ j ∈ P.Jp, inInt P j (f j)) ∧ a = ∏ j ∈ P.Jp, f j

abbrev isProdCard (m c : ℕ) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j ∈ P.Jp, S j ∈ (P_j P j).powersetCard m) ∧
    c = ∏ j ∈ P.Jp, ∏ p ∈ S j, p

def A_Y : Finset ℕ := (Finset.Icc P.Y (4 * P.Y)).filter (isActiveProd P)

def M_arc : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊(Lg P) ^ P.A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * (Lg P) ^ P.A₀ / (P.Y : ℝ)}

def m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc P

def H_min (t : ℤ) (a b : ℕ) : ℂ :=
  if (P.H : ℤ) ∣ t then
    ((P.ψ ((t : ℝ) / ((P.H : ℝ) * (P.Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (m_arc P))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (P.H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

def H_min_rel (u : ℤ) (a b : ℕ) : ℂ :=
  ((P.ψ ((u : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (m_arc P))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))

def κ_J : ℝ := ((Nat.factorial (JJ P + 1) : ℝ) ^ P.k) / (Vp P ^ (JJ P + 1))

def B_D : Finset (ℕ × ℕ) :=
  Finset.Icc (P.D * P.Y * P.M) (16 * P.D * P.Y * P.M) ×ˢ Finset.Icc P.N₀ (2 * P.N₀)

abbrev inFiber (α : ℕ) (v : ℕ × ℕ) : Prop :=
  (P.H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (P.H : ℤ)) = 1

def S_fiber (α : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((B_D P).filter (inFiber P α)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)).image
      (fun c => (v, c)))

def r_fib (α : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (P.H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

def distInt (u : ℝ) : ℝ := |u - (round u : ℝ)|

abbrev isProdOn (U : Finset ℕ) (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt P j (f j)) ∧ n = ∏ j ∈ U, f j

abbrev goodState (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D),
    ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I ∈ P.Jp.powerset, ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := (2 : ℝ) ^ i_star * (Lg P) ^ (P.ε / 8)
    let Z_set := (Finset.Icc 1 P.H).filter (isProdOn P (I.erase i_star))
    let T_set := (Finset.Icc 1 P.H).filter (isProdOn P (P.Jp \ I))
    let V_out := ∏ j ∈ P.Jp \ I, V_j P j
    let D_sub := (c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)).image
      (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

def K_T (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ A_Y P ∧ a ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
      P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
      H_min P (detv / (d : ℤ)) a b
  else 0

def K_A (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodState P u.2 (r_fib P α u.1) ∧ goodState P u'.2 (r_fib P α u'.1) then K_T P u u' else 0

def A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun α m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ S_fiber P α, K_A P α u w * prev w u')
    m

def T_R : ℂ :=
  ∑ α ∈ Finset.range P.H, ∑ v ∈ (B_D P).filter (inFiber P α), (κ_J P : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_pow P α (2 * RR P) (v, c) (v, c')

def W_bound : ℤ := 520 * (P.D : ℤ) * (P.Y : ℤ) + 20

def C_set : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (isProdCard P (JJ P + 1))

def r_rel (w : ℤ × ℤ) (r_tilde : ℝ) : ℝ :=
  ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
    ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))

def M_R (s t₀ r_tilde : ℝ) : ℂ :=
  let W_box :=
    ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
      (fun w =>
        Int.gcd w.1 w.2 = 1 ∧
        1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
        s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
        1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
          ((P.H : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
        t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
          ((P.H : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
  let relStates := (W_box ×ˢ C_set P).filter (fun sc => goodState P sc.2 (r_rel sc.1 r_tilde))
  let validLoop := fun (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) =>
    (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
    (γ ⟨2 * RR P, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
    (∀ j : Fin (2 * RR P),
      let u := γ j.castSucc
      let u' := γ j.succ
      let d := Nat.gcd u.2 u'.2
      (u.2 / d) ∈ A_Y P ∧ (u'.2 / d) ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
      (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
    (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
      ∀ j₁ j₂ : Fin (2 * RR P + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
        (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => relStates)).filter validLoop,
    (κ_J P : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * RR P),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
          P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
          H_min_rel P ((-detw) / (d : ℤ)) a b)

def avgM : ℂ :=
  ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r_tilde : ℝ => M_R P s t₀ r_tilde)))

/-! ## 1. Auxiliary definitions for the proof -/

/-- the normalisation `A = D Y M` -/
def Areal : ℝ := (P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ)

/-- primitive relative vectors in the window -/
def primW : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
    (fun w => Int.gcd w.1 w.2 = 1)

/-- relative states (independent of `(s, t₀, r̃)`) -/
def WC : Finset ((ℤ × ℤ) × ℕ) := primW P ×ˢ C_set P

/-- the validLoop predicate of `M_R`, verbatim -/
abbrev validLoop (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * RR P, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * RR P),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ A_Y P ∧ (u'.2 / d) ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * RR P + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

/-- the set of all valid relative loops -/
def Gam : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => WC P)).filter (validLoop P)

/-- one step condition of a relative walk -/
abbrev stepCond (u u' : (ℤ × ℤ) × ℕ) : Prop :=
  (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧
    P.D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * P.D ∧
    (Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)

/-- the edge factor of `M_R`, verbatim -/
def relEdge (u u' : (ℤ × ℤ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
  (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
    P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
    H_min_rel P ((-detw) / (d : ℤ)) a b

/-- the weight of a relative loop (without the local density) -/
def wt (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℂ :=
  (κ_J P : ℂ) * ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)

/-- the primes of a loop, the local density and the modulus -/
def Pset {n : ℕ} (γ : Fin n → (ℤ × ℤ) × ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun j : Fin n => (γ j).2.primeFactors)

def rho {n : ℕ} (γ : Fin n → (ℤ × ℤ) × ℕ) : ℝ := ∏ p ∈ Pset γ, (1 : ℝ) / ((p : ℝ) + 1)

def Sg {n : ℕ} (γ : Fin n → (ℤ × ℤ) × ℕ) : ℕ := ∏ p ∈ Pset γ, p

/-- a representative vertex for each prime -/
def repIdx {n : ℕ} (γ : Fin (n + 1) → (ℤ × ℤ) × ℕ) (p : ℕ) : Fin (n + 1) :=
  if h : ∃ j, p ∣ (γ j).2 then Classical.choose h else 0

def apOf {n : ℕ} (γ : Fin (n + 1) → (ℤ × ℤ) × ℕ) (p : ℕ) : ℤ := (γ (repIdx γ p)).1.1

def bpOf {n : ℕ} (γ : Fin (n + 1) → (ℤ × ℤ) × ℕ) (p : ℕ) : ℤ := (γ (repIdx γ p)).1.2

/-- the sheared box of `M_R` as a subset of `(s, t₀, r̃)`-space -/
def boxSet (a b : ℝ) (w : ℤ × ℤ) : Set (ℝ × ℝ × ℝ) :=
  {q | 1 ≤ q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) ∧
    q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) ≤ 16 ∧
    1 ≤ q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ) ∧
    q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ) ≤ 2}

/-- the region of `(s, t₀, r̃)` in which the loop `γ` contributes to `M_R` -/
def Region (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∀ j, q ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∧
    goodState P (γ j).2 (r_rel (γ j).1 q.2.2)}

/-- base triples `(α, x, y)` -/
def Base : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range P.H ×ˢ B_D P).filter (fun t => inFiber P t.1 t.2)

def zOf (t : ℕ × ℕ × ℕ) : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (P.H : ℤ)

def x0Of (t : ℕ × ℕ × ℕ) : ℕ := (((zOf P t : ℤ) : ZMod t.2.1)⁻¹).val

def kOf (t : ℕ × ℕ × ℕ) : ℤ := (zOf P t * (x0Of P t : ℤ) - 1) / (t.2.1 : ℤ)

/-- the lattice basis map `w ↦ w.1 v + w.2 g`, `g = (x₀, α x₀ + H k)` -/
def vtx (t : ℕ × ℕ × ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  (w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ),
   w.1 * (t.2.2 : ℤ) + w.2 * ((t.1 : ℤ) * (x0Of P t : ℤ) + (P.H : ℤ) * kOf P t))

def toNat2 (v : ℤ × ℤ) : ℕ × ℕ := (v.1.toNat, v.2.toNat)

/-- the coordinates `(s, t₀, r̃)` of a base triple -/
def phi (t : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ), r_fib P t.1 t.2)

/-- base triples satisfying the line congruences of `γ` -/
def Xg (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Base P).filter (fun t => ∀ p ∈ Pset γ,
    (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ))

/-- the lattice count attached to `γ` -/
def cnt (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℕ :=
  ((Xg P γ).filter (fun t => phi P t ∈ Region P γ)).card

/-- fiber walks based at `t` -/
def FW (t : ℕ × ℕ × ℕ) : Finset (Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P t.1)).filter
    (fun γ' => (γ' 0).1 = t.2 ∧ (γ' (Fin.last (2 * RR P))).1 = t.2)

def walkWt (t : ℕ × ℕ × ℕ) (γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) : ℂ :=
  ∏ j : Fin (2 * RR P), K_A P t.1 (γ' j.castSucc) (γ' j.succ)

def liftWalk (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ :=
  fun j => (toNat2 (vtx P t (γ j).1), (γ j).2)

abbrev condT (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  phi P t ∈ Region P γ ∧ ∀ j, ((γ j).2 : ℤ) ∣ (vtx P t (γ j).1).1

/-- grid cells of `[1,16] × [1,2] × [0,1]` -/
def bigBox : Set (ℝ × ℝ × ℝ) := Set.Icc (1 : ℝ) 16 ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1)

def cellBox (N : ℕ) (i : ℕ × ℕ × ℕ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (1 + 15 * (i.1 : ℝ) / N) (1 + 15 * ((i.1 : ℝ) + 1) / N) ×ˢ
    (Set.Icc (1 + (i.2.1 : ℝ) / N) (1 + ((i.2.1 : ℝ) + 1) / N) ×ˢ
      Set.Icc ((i.2.2 : ℝ) / N) (((i.2.2 : ℝ) + 1) / N))

def mixedCells (N : ℕ) (Ω : Set (ℝ × ℝ × ℝ)) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
    (fun i => (cellBox N i ∩ Ω).Nonempty ∧ (cellBox N i \ Ω).Nonempty)

def mixed1D (N : ℕ) (G : Set ℝ) : Finset ℕ :=
  (Finset.range N).filter (fun i =>
    (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩ G).Nonempty ∧
    (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) \ G).Nonempty)

/-- the one-dimensional goodState set, relaxed where `ℓ < 1/16` -/
def goodSet (w : ℤ × ℤ) (c : ℕ) : Set ℝ :=
  {r | 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) → goodState P c (r_rel w r)}

/-- agreement of two points on one distInt test -/
abbrev testAgree (x : ℤ × ℝ) (r r' : ℝ) : Prop :=
  (distInt ((x.1 : ℝ) * r) < x.2 ↔ distInt ((x.1 : ℝ) * r') < x.2) ∧
  (x.2 < distInt ((x.1 : ℝ) * r) ↔ x.2 < distInt ((x.1 : ℝ) * r'))

/-- the point set counted by the dependency theorem, verbatim -/
def depPts (H : ℕ) (A B₀ : ℝ) (S : ℕ) (ap bp : ℕ → ℤ) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range H) ×ˢ ((Finset.Icc (Nat.ceil (A * a₁)) (Nat.floor (A * a₂))) ×ˢ
    (Finset.Icc (Nat.ceil (B₀ * b₁)) (Nat.floor (B₀ * b₂))))).filter
    (fun t : ℕ × ℕ × ℕ =>
      let α : ℕ := t.1
      let x : ℕ := t.2.1
      let y : ℕ := t.2.2
      ∃ z : ℤ, (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z ∧ Nat.Coprime x z.natAbs ∧
        ∃ x₀ ∈ Finset.range x, (x : ℤ) ∣ z * (x₀ : ℤ) - 1 ∧
          c₁ * (x : ℝ) ≤ (x₀ : ℝ) ∧ (x₀ : ℝ) ≤ c₂ * (x : ℝ) ∧
          ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * (x : ℤ) + bp p * (x₀ : ℤ))

/-! size functions -/

def Ymax : ℝ := Real.exp (2 * (Lg P) ^ (1 / 2 - P.ε / 8))

def TB1 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) +
    2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3

def TB2 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) + 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2

def XB : ℝ :=
  (2 * (RR P : ℝ) + 1) *
    (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))))

def NminB : ℝ := 32 * (W_bound P : ℝ) + 32

def GamB : ℝ := ((2 * (W_bound P : ℝ) + 1) ^ 2 * (8 * (P.D : ℝ) * (P.Y : ℝ))) ^ (2 * RR P + 1)

def WtB : ℝ :=
  ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) *
    ((30 : ℝ) ^ P.k) ^ (2 * RR P)

def SB : ℝ := (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ (2 * RR P + 1)

def Lam : ℝ := Real.exp ((Lg P) ^ (1 - P.ε / 16))

end

/-- the hypotheses on the parameters (smoothness of η, ψ is never used) -/
structure Hyp (P : Prm) : Prop where
  hε0 : 0 < P.ε
  hε1 : P.ε < 1
  hA₀ : 0 < P.A₀
  hk : 1 ≤ P.k
  hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1
  hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1
  hH : 4 ≤ P.H
  hEven : Even P.H
  hJp : P.Jp ∈ (Finset.range (BB P)).powersetCard P.k
  hsp : ∀ j₁ ∈ P.Jp, ∀ j₂ ∈ P.Jp, j₁ < j₂ → j₁ + 3 ≤ j₂
  hM : (P.H : ℝ) ^ ((1 : ℝ) / 100) ≤ (P.M : ℝ)
  hN : (P.H : ℝ) ^ ((1 : ℝ) / 100) ≤ (P.N₀ : ℝ)
  hMN : P.M * P.N₀ < P.H
  hY1 : 1 ≤ P.Y
  hYlo : Real.exp ((Lg P) ^ (P.ε / 8)) / 4 ≤ (P.Y : ℝ)
  hYhi : (P.Y : ℝ) ≤ Real.exp (2 * (Lg P) ^ (1 / 2 - P.ε / 8))
  hHYMN : (P.H : ℝ) ≤ (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)
  hAY : (A_Y P).Nonempty
  hD1 : 1 ≤ P.D
  hDlo : Real.exp ((JJ P : ℝ) * (Lg P) ^ (P.ε / 8)) / 2 ≤ (P.D : ℝ)
  hDhi : P.D ≤ (4 * P.Y) ^ (2 * JJ P)

variable (P : Prm)

/-! ## G1. Walk expansion of the matrix power -/

theorem natRec_path {ι : Type*} [DecidableEq ι] (S : Finset ι) (K : ι → ι → ℂ) (m : ℕ)
    {u u' : ι} (hu : u ∈ S) (hu' : u' ∈ S) :
    (Nat.rec (motive := fun _ => ι → ι → ℂ) (fun u u' => if u = u' then (1 : ℂ) else 0)
      (fun _ prev u u' => ∑ w ∈ S, K u w * prev w u') m) u u' =
    ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => S)).filter
        (fun γ => γ 0 = u ∧ γ (Fin.last m) = u'),
      ∏ j : Fin m, K (γ j.castSucc) (γ j.succ) := by
  induction m generalizing u with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    by_cases h : u = u'
    · subst h
      have : (Fintype.piFinset (fun _ : Fin (0 + 1) => S)).filter
          (fun γ => γ 0 = u ∧ γ (Fin.last 0) = u) = {fun _ => u} := by
        ext γ
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h0, -⟩
          funext i
          rw [Fin.fin_one_eq_zero i, h0]
        · rintro rfl
          exact ⟨fun _ => hu, rfl, rfl⟩
      rw [this]
      simp
    · have : (Fintype.piFinset (fun _ : Fin (0 + 1) => S)).filter
          (fun γ => γ 0 = u ∧ γ (Fin.last 0) = u') = ∅ := by
        ext γ
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h0 h1
        exact h (h0.symm.trans h1)
      rw [this]
      simp [h]
  | succ n ih =>
    show ∑ w ∈ S, K u w * _ = _
    calc
      _ = ∑ w ∈ S, ∑ γ ∈ ((Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
            (fun γ => γ (Fin.last n) = u')).filter (fun γ => γ 0 = w),
            K u (γ 0) * ∏ j : Fin n, K (γ j.castSucc) (γ j.succ) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [ih hw, Finset.mul_sum, Finset.filter_filter]
          refine Finset.sum_congr (Finset.filter_congr fun γ _ => and_comm) fun γ hγ => ?_
          rw [(Finset.mem_filter.mp hγ).2.2]
      _ = ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
            (fun γ => γ (Fin.last n) = u'),
            K u (γ 0) * ∏ j : Fin n, K (γ j.castSucc) (γ j.succ) := by
          refine Finset.sum_fiberwise_of_maps_to (fun γ hγ => ?_) _
          exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 0
      _ = _ := by
          refine Finset.sum_bij' (fun γ _ => Fin.cons u γ) (fun γ _ => Fin.tail γ)
            ?_ ?_ ?_ ?_ ?_
          · intro γ hγ
            simp only [Finset.mem_filter, Fintype.mem_piFinset] at hγ ⊢
            refine ⟨fun i => ?_, Fin.cons_zero _ _, ?_⟩
            · refine Fin.cases ?_ (fun j => ?_) i
              · simpa using hu
              · simpa using hγ.1 j
            · rw [← Fin.succ_last, Fin.cons_succ]
              exact hγ.2
          · intro γ hγ
            simp only [Finset.mem_filter, Fintype.mem_piFinset] at hγ ⊢
            refine ⟨fun i => hγ.1 i.succ, ?_⟩
            simp only [Fin.tail]
            rw [Fin.succ_last]
            exact hγ.2.2
          · intro γ _
            exact Fin.tail_cons _ _
          · intro γ hγ
            simp only [Finset.mem_filter] at hγ
            rw [← hγ.2.1]
            exact Fin.cons_self_tail γ
          · intro γ _
            rw [Fin.prod_univ_succ]
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one]
            congr 1

theorem G1_merge {ι X Y : Type*} [DecidableEq X] [DecidableEq Y] (G : Finset ι)
    (e₀ e₁ : ι → X × Y) (v : X) (D : Finset Y)
    (hD : ∀ γ ∈ G, ((e₀ γ).1 = v → (e₀ γ).2 ∈ D) ∧ ((e₁ γ).1 = v → (e₁ γ).2 ∈ D))
    (f : ι → ℂ) :
    ∑ c ∈ D, ∑ c' ∈ D, ∑ γ ∈ G.filter (fun γ => e₀ γ = (v, c) ∧ e₁ γ = (v, c')), f γ =
      ∑ γ ∈ G.filter (fun γ => (e₀ γ).1 = v ∧ (e₁ γ).1 = v), f γ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ => ((e₀ γ).2, (e₁ γ).2)) (t := D ×ˢ D)
    (fun γ hγ => by
      obtain ⟨hγG, h0, h1⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_product.mpr ⟨(hD γ hγG).1 h0, (hD γ hγG).2 h1⟩)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun γ _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨⟨by rw [h0], by rw [h1]⟩, by rw [h0, h1]⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    simp only [Prod.mk.injEq] at h2
    exact ⟨Prod.ext h0 h2.1, Prod.ext h1 h2.2⟩

theorem G1_S_fiber_snd {α : ℕ} {p : (ℕ × ℕ) × ℕ} (hp : p ∈ S_fiber P α) {v : ℕ × ℕ}
    (hv : p.1 = v) :
    p.2 ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c) := by
  unfold S_fiber at hp
  obtain ⟨v', -, hp'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp'
  subst hv
  exact hc

theorem G1_S_fiber_mem {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) {c : ℕ}
    (hc : c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)) :
    (v, c) ∈ S_fiber P α := by
  unfold S_fiber
  exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩

theorem G1_inner {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) :
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_pow P α (2 * RR P) (v, c) (v, c') = ∑ γ' ∈ FW P (α, v), walkWt P (α, v) γ' := by
  calc _ = ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α)).filter
          (fun γ => γ 0 = (v, c) ∧ γ (Fin.last (2 * RR P)) = (v, c')),
          ∏ j : Fin (2 * RR P), K_A P α (γ j.castSucc) (γ j.succ) := by
        refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun c' hc' => ?_
        unfold A_pow
        exact natRec_path (S_fiber P α) (K_A P α) (2 * RR P)
          (G1_S_fiber_mem P hv hc) (G1_S_fiber_mem P hv hc')
    _ = _ := by
        rw [G1_merge (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α))
          (fun γ => γ 0) (fun γ => γ (Fin.last (2 * RR P))) v _
          (fun γ hγ => ⟨fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h,
            fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h⟩)]
        rfl

theorem TR_walks : T_R P = ∑ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWt P t γ' := by
  calc T_R P = ∑ α ∈ Finset.range P.H, ∑ v ∈ (B_D P).filter (inFiber P α),
        (κ_J P : ℂ) * ∑ γ' ∈ FW P (α, v), walkWt P (α, v) γ' := by
        unfold T_R
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun v hv => ?_
        rw [G1_inner P hv]
    _ = _ := by
        rw [Base, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_filter]

/-! ## G2. The lattice basis of a fiber -/

theorem G2_x_pos (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 1 ≤ t.2.1 := by
  obtain ⟨hmem, -⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, hB⟩ := Finset.mem_product.mp hmem
  obtain ⟨hx, -⟩ := Finset.mem_product.mp hB
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hM' : 1 ≤ P.M := by exact_mod_cast hM
  have hD := hP.hD1
  have hY := hP.hY1
  have : 1 ≤ P.D * P.Y * P.M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem zOf_spec (_hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (P.H : ℤ) * zOf P t ∧
      Int.gcd (t.2.1 : ℤ) (zOf P t) = 1 := by
  obtain ⟨-, hfib⟩ := Finset.mem_filter.mp ht
  refine ⟨?_, hfib.2⟩
  have h := Int.mul_ediv_cancel' hfib.1
  unfold zOf
  linarith

theorem x0Of_spec (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    x0Of P t < t.2.1 ∧ (t.2.1 : ℤ) ∣ zOf P t * (x0Of P t : ℤ) - 1 := by
  have hx := G2_x_pos P hP ht
  obtain ⟨-, hg⟩ := zOf_spec P hP ht
  set x := t.2.1 with hxdef
  have : NeZero x := ⟨by omega⟩
  have hab := Int.gcd_eq_gcd_ab (x : ℤ) (zOf P t)
  rw [hg] at hab
  have hunit : (zOf P t : ZMod x) * ((Int.gcdB (x : ℤ) (zOf P t) : ℤ) : ZMod x) = 1 := by
    have := congrArg (fun n : ℤ => (n : ZMod x)) hab
    simp only [Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add, Int.cast_one] at this
    exact this.symm
  have hU : IsUnit (zOf P t : ZMod x) := IsUnit.of_mul_eq_one _ hunit
  have hinv := ZMod.mul_inv_of_unit _ hU
  refine ⟨ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold x0Of
  rw [← hxdef]
  push_cast
  rw [ZMod.natCast_zmod_val, hinv, sub_self]

theorem kOf_spec (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    zOf P t * (x0Of P t : ℤ) - kOf P t * (t.2.1 : ℤ) = 1 := by
  have h := Int.mul_ediv_cancel' (x0Of_spec P hP ht).2
  unfold kOf
  linarith

theorem vtx_one_zero (t : ℕ × ℕ × ℕ) : vtx P t (1, 0) = ((t.2.1 : ℤ), (t.2.2 : ℤ)) := by
  simp [vtx]

theorem vtx_fiber_z (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (vtx P t w).2 - (t.1 : ℤ) * (vtx P t w).1 = (P.H : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  ring

theorem G2_inv1 (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.1 = -kOf P t * (vtx P t w).1 + (x0Of P t : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.1) * hk

theorem G2_inv2 (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.2 = zOf P t * (vtx P t w).1 - (t.2.1 : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.2) * hk

theorem vtx_gcd (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    Int.gcd (vtx P t w).1 (w.1 * zOf P t + w.2 * kOf P t) = Int.gcd w.1 w.2 := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have hd := dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (-kOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (x0Of P t : ℤ))
      rwa [← G2_inv1 P hP ht w] at hd
    · have hd := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (zOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (t.2.1 : ℤ))
      rwa [← G2_inv2 P hP ht w] at hd
  · apply Int.dvd_gcd
    · simp only [vtx]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    · exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem vtx_det (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) :
    (vtx P t w).1 * (vtx P t w').2 - (vtx P t w).2 * (vtx P t w').1 =
      -(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  linear_combination (-(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1)) * hk

theorem vtx_inFiber (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    inFiber P t.1 (toNat2 (vtx P t w)) := by
  have hH0 : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  have hz := vtx_fiber_z P hP ht w
  have e1 : (((vtx P t w).1.toNat : ℕ) : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1
  have e2 : (((vtx P t w).2.toNat : ℕ) : ℤ) = (vtx P t w).2 := Int.toNat_of_nonneg h2
  simp only [inFiber, toNat2]
  rw [e1, e2, hz, Int.mul_ediv_cancel_left _ hH0, vtx_gcd P hP ht w]
  exact ⟨dvd_mul_right _ _, hw⟩

theorem vtx_injective (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Function.Injective (vtx P t) := by
  intro w w' h
  have hH0 : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  have hz := vtx_fiber_z P hP ht w
  have hz' := vtx_fiber_z P hP ht w'
  rw [h] at hz
  have hZ : w.1 * zOf P t + w.2 * kOf P t = w'.1 * zOf P t + w'.2 * kOf P t :=
    mul_left_cancel₀ hH0 (hz.symm.trans hz')
  have a1 := G2_inv1 P hP ht w
  have a1' := G2_inv1 P hP ht w'
  have a2 := G2_inv2 P hP ht w
  have a2' := G2_inv2 P hP ht w'
  rw [h, hZ] at a1 a2
  exact Prod.ext (a1.trans a1'.symm) (a2.trans a2'.symm)

theorem vtx_surj (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {v : ℕ × ℕ}
    (hv : inFiber P t.1 v) :
    ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧ vtx P t w = ((v.1 : ℤ), (v.2 : ℤ)) := by
  obtain ⟨hdv, hg⟩ := hv
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  set zv : ℤ := ((v.2 : ℤ) - (t.1 : ℤ) * (v.1 : ℤ)) / (P.H : ℤ) with hzv
  have hzv' : (v.2 : ℤ) = (t.1 : ℤ) * (v.1 : ℤ) + (P.H : ℤ) * zv := by
    have := Int.mul_ediv_cancel' hdv
    rw [← hzv] at this
    linarith
  set w : ℤ × ℤ := (-kOf P t * (v.1 : ℤ) + (x0Of P t : ℤ) * zv,
    zOf P t * (v.1 : ℤ) - (t.2.1 : ℤ) * zv) with hw
  have hv1 : (vtx P t w).1 = (v.1 : ℤ) := by
    simp only [vtx, hw]
    linear_combination (v.1 : ℤ) * hk
  have hZ : w.1 * zOf P t + w.2 * kOf P t = zv := by
    simp only [hw]
    linear_combination zv * hk
  have hv2 : (vtx P t w).2 = (v.2 : ℤ) := by
    have := vtx_fiber_z P hP ht w
    rw [hZ, hv1] at this
    linarith
  refine ⟨w, ?_, Prod.ext hv1 hv2⟩
  rw [← vtx_gcd P hP ht w, hv1, hZ]
  exact hg

/-! ## G3. Box translation and size of relative vectors -/

theorem r_fib_eq (t : ℕ × ℕ × ℕ) : r_fib P t.1 t.2 = (x0Of P t : ℝ) / (t.2.1 : ℝ) := by
  rfl

theorem Areal_N₀_pos (hP : Hyp P) : 0 < Areal P * (P.N₀ : ℝ) := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  have hD : (0 : ℝ) < (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  unfold Areal
  positivity

theorem G3_pos (hP : Hyp P) : 0 < P.M ∧ 0 < P.N₀ ∧ 0 < P.D ∧ 0 < P.Y := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  exact ⟨by exact_mod_cast hM, by exact_mod_cast hN, hP.hD1, hP.hY1⟩

theorem G3_base_mem {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    t.1 < P.H ∧ (P.D * P.Y * P.M ≤ t.2.1 ∧ t.2.1 ≤ 16 * P.D * P.Y * P.M) ∧
      (P.N₀ ≤ t.2.2 ∧ t.2.2 ≤ 2 * P.N₀) := by
  obtain ⟨h1, -⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_product, Finset.mem_range, B_D, Finset.mem_Icc] at h1
  exact h1

theorem G3_box_iff_real (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ↔
      (Areal P ≤ ((vtx P t w).1 : ℝ) ∧ ((vtx P t w).1 : ℝ) ≤ 16 * Areal P ∧
        (P.N₀ : ℝ) ≤ ((vtx P t w).2 : ℝ) ∧ ((vtx P t w).2 : ℝ) ≤ 2 * (P.N₀ : ℝ)) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, -⟩, -⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := by
    have : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
    linarith
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = (P.H : ℤ) * w.2 := by
    linear_combination hdet
  have hR : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) =
      (P.H : ℝ) * (w.2 : ℝ) := by
    exact_mod_cast hdetZ
  have hx'R : ((vtx P t w).1 : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    simp only [vtx]; push_cast; ring
  have hphi : phi P t = ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ),
      (x0Of P t : ℝ) / (t.2.1 : ℝ)) := by
    simp only [phi, r_fib_eq]
  have e1 : (w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ) =
      ((vtx P t w).1 : ℝ) / (t.2.1 : ℝ) := by
    rw [hx'R]; field_simp
  have key1 : (t.2.1 : ℝ) / Areal P * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) =
      ((vtx P t w).1 : ℝ) / Areal P := by
    rw [e1]; field_simp
  have key2 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) -
      (P.H : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P)) *
        (w.2 : ℝ) = ((vtx P t w).2 : ℝ) / (P.N₀ : ℝ) := by
    rw [hAeq, e1]
    have e2 : Areal P * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P) = (P.N₀ : ℝ) * (t.2.1 : ℝ) := by
      field_simp
    rw [e2]
    have e3 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * (((vtx P t w).1 : ℝ) / (t.2.1 : ℝ)) -
        (P.H : ℝ) / ((P.N₀ : ℝ) * (t.2.1 : ℝ)) * (w.2 : ℝ) =
        (((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w.2 : ℝ)) /
          ((P.N₀ : ℝ) * (t.2.1 : ℝ)) := by
      ring
    rw [e3]
    have e4 : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w.2 : ℝ) =
        ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) := by linarith
    rw [e4, mul_div_mul_right _ _ hx.ne']
  rw [hphi]
  simp only [boxSet, Set.mem_ofPred_eq]
  rw [key1, key2, le_div_iff₀ hA, div_le_iff₀ hA, le_div_iff₀ hN, div_le_iff₀ hN, one_mul,
    one_mul]

theorem G3_box_iff_int (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ↔
      (((P.D * P.Y * P.M : ℕ) : ℤ) ≤ (vtx P t w).1 ∧
        (vtx P t w).1 ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℤ) ∧
        ((P.N₀ : ℕ) : ℤ) ≤ (vtx P t w).2 ∧ (vtx P t w).2 ≤ ((2 * P.N₀ : ℕ) : ℤ)) := by
  rw [G3_box_iff_real P hP ht w]
  have hAeq : Areal P = (((P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by unfold Areal; push_cast; ring
  have h16 : 16 * Areal P = (((16 * P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by
    unfold Areal; push_cast; ring
  have h2 : 2 * (P.N₀ : ℝ) = (((2 * P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hN : (P.N₀ : ℝ) = (((P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h16, hAeq, h2, hN]
  simp only [Int.cast_le]

theorem phi_mem_bigBox (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : phi P t ∈ bigBox := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have h16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx1R : Areal P ≤ (t.2.1 : ℝ) := by rw [← hAeq]; exact_mod_cast hx1
  have hx2R : (t.2.1 : ℝ) ≤ 16 * Areal P := by rw [← h16]; exact_mod_cast hx2
  have hy1R : (P.N₀ : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hy1
  have hy2R : (t.2.2 : ℝ) ≤ 2 * (P.N₀ : ℝ) := by exact_mod_cast hy2
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := hA.trans_le hx1R
  have hx0 : (x0Of P t : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast (x0Of_spec P hP ht).1
  simp only [bigBox, phi, r_fib_eq, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [le_div_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN]; linarith
  · positivity
  · rw [div_le_iff₀ hx]; linarith

theorem vtx_mem_BD_iff (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (0 ≤ (vtx P t w).1 ∧ 0 ≤ (vtx P t w).2 ∧ toNat2 (vtx P t w) ∈ B_D P) ↔
      phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w := by
  rw [G3_box_iff_int P hP ht w]
  have e16 : 16 * P.D * P.Y * P.M = 16 * (P.D * P.Y * P.M) := by ring
  simp only [toNat2, B_D, Finset.mem_product, Finset.mem_Icc, e16]
  generalize P.D * P.Y * P.M = a
  generalize (vtx P t w).1 = X
  generalize (vtx P t w).2 = Yv
  omega

theorem vtx_pos_of_boxSet (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w) :
    0 < (vtx P t w).1 ∧ 0 < (vtx P t w).2 := by
  rw [G3_box_iff_int P hP ht w] at hw
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have ha : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  obtain ⟨h1, -, h3, -⟩ := hw
  generalize P.D * P.Y * P.M = a at ha h1
  constructor <;> omega

theorem vtx_bound (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w) :
    |w.1| ≤ W_bound P ∧ |w.2| ≤ W_bound P := by
  rw [G3_box_iff_int P hP ht w] at hw
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := G3_base_mem P ht
  obtain ⟨hX1, hX2, hY1, hY2⟩ := hw
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = (P.H : ℤ) * w.2 := by
    linear_combination hdet
  have hx'Z : (vtx P t w).1 = w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ) := by simp only [vtx]
  have hx0 : (x0Of P t : ℤ) < (t.2.1 : ℤ) := by exact_mod_cast (x0Of_spec P hP ht).1
  have hMN : (P.M : ℤ) * (P.N₀ : ℤ) + 1 ≤ (P.H : ℤ) := by
    have h : P.M * P.N₀ + 1 ≤ P.H := hP.hMN
    exact_mod_cast h
  -- integer versions
  set a : ℤ := ((P.D * P.Y * P.M : ℕ) : ℤ) with ha_def
  have ha16 : ((16 * P.D * P.Y * P.M : ℕ) : ℤ) = 16 * a := by rw [ha_def]; push_cast; ring
  have haN : a * (P.N₀ : ℤ) = ((P.D : ℤ) * (P.Y : ℤ)) * ((P.M : ℤ) * (P.N₀ : ℤ)) := by
    rw [ha_def]; push_cast; ring
  rw [ha16] at hX2
  have hx1Z : a ≤ (t.2.1 : ℤ) := by rw [ha_def]; exact_mod_cast hx1
  have hx2Z : (t.2.1 : ℤ) ≤ 16 * a := by rw [← ha16]; exact_mod_cast hx2
  have hy1Z : (P.N₀ : ℤ) ≤ (t.2.2 : ℤ) := by exact_mod_cast hy1
  have hy2Z : (t.2.2 : ℤ) ≤ 2 * (P.N₀ : ℤ) := by exact_mod_cast hy2
  have hY2' : (vtx P t w).2 ≤ 2 * (P.N₀ : ℤ) := by
    have : ((2 * P.N₀ : ℕ) : ℤ) = 2 * (P.N₀ : ℤ) := by push_cast; ring
    rw [← this]; exact hY2
  have hN0 : (0 : ℤ) ≤ (P.N₀ : ℤ) := by positivity
  have ha0 : (0 : ℤ) ≤ a := by rw [ha_def]; positivity
  have hDY : (1 : ℤ) ≤ (P.D : ℤ) * (P.Y : ℤ) := by
    have : 1 ≤ P.D * P.Y := Nat.mul_pos hDp hYp
    exact_mod_cast this
  have hH0 : (0 : ℤ) < (P.H : ℤ) := by
    have : 0 < P.H := by have := hP.hH; omega
    exact_mod_cast this
  -- products
  have p1 : (vtx P t w).1 * (t.2.2 : ℤ) ≤ (16 * a) * (2 * (P.N₀ : ℤ)) :=
    mul_le_mul hX2 hy2Z (by linarith) (by linarith)
  have p2 : a * (P.N₀ : ℤ) ≤ (vtx P t w).1 * (t.2.2 : ℤ) :=
    mul_le_mul hX1 hy1Z hN0 (by linarith)
  have p3 : (vtx P t w).2 * (t.2.1 : ℤ) ≤ (2 * (P.N₀ : ℤ)) * (16 * a) :=
    mul_le_mul hY2' hx2Z (by linarith) (by linarith)
  have p4 : (P.N₀ : ℤ) * a ≤ (vtx P t w).2 * (t.2.1 : ℤ) :=
    mul_le_mul hY1 hx1Z ha0 (by linarith)
  have hw2a : |w.2| * (P.H : ℤ) ≤ 31 * (a * (P.N₀ : ℤ)) := by
    rw [mul_comm, ← abs_of_pos hH0, ← abs_mul, ← hdetZ]
    rw [abs_le]; constructor <;> linarith
  have hw2b : 31 * (a * (P.N₀ : ℤ)) < 31 * ((P.D : ℤ) * (P.Y : ℤ)) * (P.H : ℤ) := by
    rw [haN]
    have := mul_le_mul_of_nonneg_left hMN (by linarith : (0 : ℤ) ≤ (P.D : ℤ) * (P.Y : ℤ))
    linarith
  have hw2 : |w.2| < 31 * ((P.D : ℤ) * (P.Y : ℤ)) := by
    have := lt_of_le_of_lt hw2a hw2b
    exact lt_of_mul_lt_mul_right this hH0.le
  -- first coordinate
  have hx : (0 : ℤ) < (t.2.1 : ℤ) := by linarith
  have hx0' : (0 : ℤ) ≤ (x0Of P t : ℤ) := by positivity
  have hw1x : |w.1| * (t.2.1 : ℤ) ≤ (16 + |w.2|) * (t.2.1 : ℤ) := by
    have e : w.1 * (t.2.1 : ℤ) = (vtx P t w).1 - w.2 * (x0Of P t : ℤ) := by rw [hx'Z]; ring
    have h1 : |w.1| * (t.2.1 : ℤ) = |(vtx P t w).1 - w.2 * (x0Of P t : ℤ)| := by
      rw [← e, abs_mul, abs_of_pos hx]
    rw [h1]
    have h2 := abs_sub ((vtx P t w).1) (w.2 * (x0Of P t : ℤ))
    rw [abs_mul, abs_of_nonneg hx0', abs_of_nonneg (by linarith : (0 : ℤ) ≤ (vtx P t w).1)] at h2
    have h3 : |w.2| * (x0Of P t : ℤ) ≤ |w.2| * (t.2.1 : ℤ) :=
      mul_le_mul_of_nonneg_left hx0.le (abs_nonneg _)
    linarith
  have hw1 : |w.1| ≤ 16 + |w.2| := le_of_mul_le_mul_right hw1x hx
  unfold W_bound
  constructor <;> linarith [abs_nonneg w.2]

/-! ## G4. Integer shifts: r_fib versus r_rel, invariance of goodState -/

theorem G4_x_pos (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 0 < t.2.1 :=
  lt_of_le_of_lt (Nat.zero_le _) (x0Of_spec P hP ht).1

theorem G4_real (a b w1 w2 x x0 X q : ℝ) (hx : x ≠ 0) (hX : X ≠ 0)
    (hXe : X = w1 * x + w2 * x0) :
    ((a * x0 - b * x) - X * q) / X = (-b + x0 / x * a) / (w1 + x0 / x * w2) + -q := by
  have h : w1 + x0 / x * w2 = X / x := by
    rw [hXe]; field_simp
  rw [h]
  field_simp
  ring

theorem r_fib_vtx (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    ∃ m : ℤ, r_fib P t.1 (toNat2 (vtx P t w)) = r_rel w (r_fib P t.1 t.2) + m := by
  have hx : 0 < t.2.1 := G4_x_pos P hP ht
  have hk := kOf_spec P hP ht
  have hz := vtx_fiber_z P hP ht w
  have hg : (1 : ℤ) = w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2 := by
    have := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hw] at this
    exact_mod_cast this
  have hX : ((vtx P t w).1.toNat : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1.le
  have hXpos : 0 < (vtx P t w).1.toNat := by omega
  have : NeZero (vtx P t w).1.toNat := ⟨hXpos.ne'⟩
  have hvx : (vtx P t w).1 = w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ) := rfl
  have hiden : (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
      (w.1 * zOf P t + w.2 * kOf P t) - 1 =
      (Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t) * ((vtx P t w).1.toNat : ℤ) := by
    rw [hX, hvx]
    linear_combination (w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2) * hk - hg
  have hHne : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  have hinv : (((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat))⁻¹ =
      ((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ) : ℤ) :
        ZMod (vtx P t w).1.toNat) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h3 : (((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
        (w.1 * zOf P t + w.2 * kOf P t) : ℤ) : ZMod (vtx P t w).1.toNat) =
        ((1 : ℤ) : ZMod (vtx P t w).1.toNat) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-(Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t), by linear_combination -hiden⟩
    rw [Int.cast_mul, Int.cast_one] at h3
    rw [mul_comm]
    exact h3
  have hv := ZMod.val_intCast (n := (vtx P t w).1.toNat)
    (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ))
  have hL : r_fib P t.1 (toNat2 (vtx P t w)) =
      ((((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) /
        ((vtx P t w).1.toNat : ℝ) := by
    show ((((((vtx P t w).2.toNat : ℤ) - (t.1 : ℤ) * ((vtx P t w).1.toNat : ℤ)) / (P.H : ℤ) :
        ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) / ((vtx P t w).1.toNat : ℝ) = _
    rw [Int.toNat_of_nonneg h2, hX, hz, Int.mul_ediv_cancel_left _ hHne]
  refine ⟨-((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) /
    ((vtx P t w).1.toNat : ℤ)), ?_⟩
  rw [hL, hinv, ← Int.cast_natCast, hv, Int.emod_def, r_fib_eq]
  have hXr : (((vtx P t w).1.toNat : ℕ) : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    rw [← Int.cast_natCast, hX, hvx]; push_cast; ring
  unfold r_rel
  push_cast
  exact G4_real _ _ _ _ _ _ _ _ (by exact_mod_cast hx.ne') (by exact_mod_cast hXpos.ne') hXr

theorem distInt_add_int (u : ℝ) (m : ℤ) : distInt (u + m) = distInt u := by
  simp only [distInt, round_add_intCast, Int.cast_add]
  ring_nf

theorem G4_distInt_shift (x : ℝ) (n : ℤ) (hx : x = n) (r : ℝ) (m : ℤ) :
    distInt (x * (r + m)) = distInt (x * r) := by
  have h : x * (r + m) = x * r + ((n * m : ℤ) : ℝ) := by rw [hx]; push_cast; ring
  rw [h, distInt_add_int]

theorem goodState_add_int (c : ℕ) (r : ℝ) (m : ℤ) :
    goodState P c (r + m) ↔ goodState P c r := by
  have h1 : ∀ l b : ℕ, distInt ((l : ℝ) * (b : ℝ) * (r + m)) = distInt ((l : ℝ) * (b : ℝ) * r) :=
    fun l b => G4_distInt_shift _ ((l : ℤ) * (b : ℤ)) (by push_cast; ring) r m
  have h3 : ∀ (a a' : ℤ) (b : ℕ),
      distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * (r + m)) =
        distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * r) :=
    fun a a' b => G4_distInt_shift _ ((a - a') * (b : ℤ)) (by push_cast; ring) r m
  simp only [goodState, h1, h3]

/-! ## G5. Edge weights in relative coordinates -/

theorem G4_H_min_mul (hH : (P.H : ℤ) ≠ 0) (u : ℤ) (a b : ℕ) :
    H_min P ((P.H : ℤ) * u) a b = H_min_rel P u a b := by
  have hHr : (P.H : ℝ) ≠ 0 := by exact_mod_cast hH
  have harg : ((((P.H : ℤ) * u : ℤ) : ℝ) / ((P.H : ℝ) * (P.Y : ℝ))) = (u : ℝ) / (P.Y : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, mul_div_mul_left _ _ hHr]
  unfold H_min H_min_rel
  rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hH, harg]

theorem K_T_vtx (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.H) :
    K_T P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if stepCond P (w, c) (w', c') then relEdge P (w, c) (w', c') else 0 := by
  have hdet := vtx_det P hP ht w w'
  have hd : Nat.Coprime (Nat.gcd c c') P.H :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left c c') hc
  have hdz : IsCoprime ((Nat.gcd c c' : ℕ) : ℤ) (P.H : ℤ) := Nat.isCoprime_iff_coprime.mpr hd
  have hiff : ((Nat.gcd c c' : ℕ) : ℤ) ∣ -(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1) ↔
      ((Nat.gcd c c' : ℕ) : ℤ) ∣ (w.1 * w'.2 - w.2 * w'.1) := by
    constructor
    · intro h
      rw [neg_mul, dvd_neg] at h
      exact hdz.dvd_of_dvd_mul_left h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hHne : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  unfold K_T
  simp only [toNat2, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1',
    Int.toNat_of_nonneg h2', hdet]
  split_ifs with hA hB hB
  · obtain ⟨q, hq⟩ := hiff.mp hA.2.2.2.2
    have hdpos : 0 < Nat.gcd c c' := lt_of_lt_of_le hP.hD1 hA.2.2.1
    have hd0 : ((Nat.gcd c c' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have e1 : -(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1) / ((Nat.gcd c c' : ℕ) : ℤ) =
        (P.H : ℤ) * (-q) := by
      rw [hq, show -(P.H : ℤ) * (((Nat.gcd c c' : ℕ) : ℤ) * q) =
        ((P.H : ℤ) * (-q)) * ((Nat.gcd c c' : ℕ) : ℤ) by ring, Int.mul_ediv_cancel _ hd0]
    have e2 : (-(w.1 * w'.2 - w.2 * w'.1)) / ((Nat.gcd c c' : ℕ) : ℤ) = -q := by
      rw [hq, show -(((Nat.gcd c c' : ℕ) : ℤ) * q) = (-q) * ((Nat.gcd c c' : ℕ) : ℤ) by ring,
        Int.mul_ediv_cancel _ hd0]
    dsimp only [relEdge]
    rw [e1, e2, G4_H_min_mul P hHne]
  · exact absurd ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hiff.mp hA.2.2.2.2⟩ hB
  · exact absurd ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hiff.mpr hB.2.2.2.2⟩ hA
  · rfl

theorem K_A_vtx (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (hw : Int.gcd w.1 w.2 = 1) (hw' : Int.gcd w'.1 w'.2 = 1)
    (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 < (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) :
    K_A P t.1 (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if goodState P c (r_rel w (r_fib P t.1 t.2)) ∧ goodState P c' (r_rel w' (r_fib P t.1 t.2))
      then K_T P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') else 0 := by
  obtain ⟨m, hm⟩ := r_fib_vtx P hP ht hw h1 h2
  obtain ⟨m', hm'⟩ := r_fib_vtx P hP ht hw' h1' h2'
  have e : (goodState P c (r_fib P t.1 (toNat2 (vtx P t w))) ∧
      goodState P c' (r_fib P t.1 (toNat2 (vtx P t w')))) ↔
      (goodState P c (r_rel w (r_fib P t.1 t.2)) ∧
        goodState P c' (r_rel w' (r_fib P t.1 t.2))) := by
    rw [hm, hm', goodState_add_int, goodState_add_int]
  unfold K_A
  exact if_congr e rfl rfl


/-! ## G6 helpers -/

theorem G6_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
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

theorem G6_squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) :=
      hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := G6_prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
    ext x; simp

theorem G6_inInt_lt {j₁ j₂ p : ℕ} (hlt : j₁ < j₂) (h1 : inInt P j₁ p) (h2 : inInt P j₂ p) :
    False := by
  have hL : 0 ≤ (Lg P) ^ (P.ε / 8) :=
    Real.rpow_nonneg (by unfold Lg; exact Real.log_natCast_nonneg _) _
  have hpow : (2 : ℝ) * (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := by
    have : j₁ + 1 ≤ j₂ := hlt
    calc (2 : ℝ) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ (j₁ + 1) := by rw [pow_succ, mul_comm]
      _ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) this
  have hexp : Real.exp (2 * ((2 : ℝ) ^ j₁ * (Lg P) ^ (P.ε / 8))) ≤
      Real.exp ((2 : ℝ) ^ j₂ * (Lg P) ^ (P.ε / 8)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hpow hL
    linarith
  linarith [h1.2.2.2, h2.2.2.1]

theorem G6_inInt_disjoint {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂) (h1 : inInt P j₁ p)
    (h2 : inInt P j₂ p) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact G6_inInt_lt P hlt h1 h2
  · exact G6_inInt_lt P hgt h2 h1

theorem G6_mem_Pset {n : ℕ} {γ : Fin n → (ℤ × ℤ) × ℕ} {p : ℕ} (hp : p ∈ Pset γ) :
    p.Prime ∧ ∃ j, p ∣ (γ j).2 := by
  unfold Pset at hp
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hj, j, Nat.dvd_of_mem_primeFactors hj⟩

theorem G6_repIdx_spec {n : ℕ} (γ : Fin (n + 1) → (ℤ × ℤ) × ℕ) {p : ℕ}
    (h : ∃ j, p ∣ (γ j).2) : p ∣ (γ (repIdx γ p)).2 := by
  unfold repIdx
  split_ifs
  exact Classical.choose_spec h

theorem G6_not_dvd_both {a b : ℤ} (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
  have h := Int.dvd_gcd ha hb
  rw [hab] at h
  have h1 : p ∣ 1 := by exact_mod_cast h
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-! ## G6. Line congruences and the modulus of a loop -/

theorem C_set_props (hP : Hyp P) {c : ℕ} (hc : c ∈ C_set P) :
    1 ≤ c ∧ c ≤ 8 * P.D * P.Y ∧ Squarefree c ∧ Nat.Coprime c P.H := by
  obtain ⟨hIcc, S, hS, hc_eq⟩ := Finset.mem_filter.mp hc
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨h1, h2, ?_⟩
  have hdisj : Set.PairwiseDisjoint (P.Jp : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₁ hj₁)).1 hp1)
    have hp2' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₂ hj₂)).1 hp2)
    exact G6_inInt_disjoint P hne hp1'.2 hp2'.2
  have hc_U : c = ∏ p ∈ P.Jp.biUnion S, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU : ∀ p ∈ P.Jp.biUnion S, p.Prime ∧ ¬ p ∣ P.H := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    have := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2
    exact ⟨this.1, this.2.1⟩
  obtain ⟨hsq, -⟩ := G6_squarefree_prod_distinct_primes (P.Jp.biUnion S) id
    (fun p hp => (hU p hp).1) (fun _ _ _ _ h => h)
  refine ⟨?_, ?_⟩
  · rw [hc_U]; simpa using hsq
  · rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hU p hp).1.coprime_iff_not_dvd.mpr (hU p hp).2

theorem dvd_iff_line {n : ℕ} (γ : Fin (n + 1) → (ℤ × ℤ) × ℕ)
    (hprim : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1) (hsq : ∀ j, Squarefree (γ j).2)
    (hline : ∀ p ∈ Pset γ, ∀ j₁ j₂ : Fin (n + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
    (x x₀ : ℤ) :
    (∀ j, ((γ j).2 : ℤ) ∣ (γ j).1.1 * x + (γ j).1.2 * x₀) ↔
      (∀ p ∈ Pset γ, (p : ℤ) ∣ apOf γ p * x + bpOf γ p * x₀) := by
  constructor
  · intro h p hp
    obtain ⟨-, hex⟩ := G6_mem_Pset hp
    have hr := G6_repIdx_spec γ hex
    have h1 : (p : ℤ) ∣ ((γ (repIdx γ p)).2 : ℤ) := by exact_mod_cast hr
    exact h1.trans (h (repIdx γ p))
  · intro h j
    set u := (γ j).1 with hu
    have hc0 : (γ j).2 ≠ 0 := (hsq j).ne_zero
    rw [Int.natCast_dvd]
    rw [← Nat.prod_primeFactors_of_squarefree (hsq j)]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => ?_)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpj : p ∣ (γ j).2 := Nat.dvd_of_mem_primeFactors hp
    have hPs : p ∈ Pset γ := by
      unfold Pset
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩
    have hr := G6_repIdx_spec γ ⟨j, hpj⟩
    have hdet := hline p hPs j (repIdx γ p) hpj hr
    have hlin := h p hPs
    unfold apOf bpOf at hlin
    set a := (γ (repIdx γ p)).1 with ha
    rw [← Int.natCast_dvd]
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    by_contra hnd
    have e1 : (u.1 * x + u.2 * x₀) * a.1 =
        u.1 * (a.1 * x + a.2 * x₀) - x₀ * (u.1 * a.2 - u.2 * a.1) := by ring
    have e2 : (u.1 * x + u.2 * x₀) * a.2 =
        u.2 * (a.1 * x + a.2 * x₀) + x * (u.1 * a.2 - u.2 * a.1) := by ring
    have d1 : (p : ℤ) ∣ (u.1 * x + u.2 * x₀) * a.1 := by
      rw [e1]
      exact dvd_sub (dvd_mul_of_dvd_right hlin _) (dvd_mul_of_dvd_right hdet _)
    have d2 : (p : ℤ) ∣ (u.1 * x + u.2 * x₀) * a.2 := by
      rw [e2]
      exact dvd_add (dvd_mul_of_dvd_right hlin _) (dvd_mul_of_dvd_right hdet _)
    have a1 := (hpZ.dvd_or_dvd d1).resolve_left hnd
    have a2 := (hpZ.dvd_or_dvd d2).resolve_left hnd
    exact G6_not_dvd_both (hprim (repIdx γ p)) hpp a1 a2

theorem Sg_props {n : ℕ} (γ : Fin n → (ℤ × ℤ) × ℕ) (H : ℕ)
    (hcop : ∀ j, Nat.Coprime (γ j).2 H) :
    1 ≤ Sg γ ∧ Squarefree (Sg γ) ∧ (Sg γ).primeFactors = Pset γ ∧ Nat.Coprime (Sg γ) H := by
  obtain ⟨hsq, hpf⟩ := G6_squarefree_prod_distinct_primes (Pset γ) id
    (fun p hp => (G6_mem_Pset hp).1) (fun _ _ _ _ h => h)
  have hS : Sg γ = ∏ p ∈ Pset γ, id p := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => (G6_mem_Pset hp).1.pos
  · rw [hS]; exact hsq
  · rw [hS, hpf, Finset.image_id]
  · unfold Sg
    refine Nat.Coprime.prod_left fun p hp => ?_
    unfold Pset at hp
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hj) (hcop j)

theorem ap_bp_not_both {n : ℕ} (γ : Fin (n + 1) → (ℤ × ℤ) × ℕ)
    (hprim : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1) :
    ∀ p ∈ Pset γ, ¬ ((p : ℤ) ∣ apOf γ p ∧ (p : ℤ) ∣ bpOf γ p) := by
  intro p hp ⟨h1, h2⟩
  exact G6_not_dvd_both (hprim (repIdx γ p)) (G6_mem_Pset hp).1 h1 h2

theorem kappa_bounds {n : ℕ} (γ : Fin n → (ℤ × ℤ) × ℕ) :
    0 ≤ 6 / Real.pi ^ 2 * rho γ ∧ 6 / Real.pi ^ 2 * rho γ ≤ 1 := by
  have hρ0 : 0 ≤ rho γ := Finset.prod_nonneg (fun p _ => by positivity)
  have hρ1 : rho γ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p _ => by positivity) (fun p _ => ?_)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
  have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h6 : 6 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨mul_nonneg (by positivity) hρ0, ?_⟩
  calc 6 / Real.pi ^ 2 * rho γ ≤ 1 * 1 := mul_le_mul h6 hρ1 hρ0 zero_le_one
    _ = 1 := by norm_num

/-! ## G7. The walk bijection at a fixed base triple -/

theorem G7_mem_S_fiber_iff {α : ℕ} {x : (ℕ × ℕ) × ℕ} :
    x ∈ S_fiber P α ↔ (x.1 ∈ B_D P ∧ inFiber P α x.1) ∧ x.2 ∈ x.1.1.divisors ∧
      x.2 ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) x.2 := by
  obtain ⟨v, c⟩ := x
  simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨v', ⟨hv', hf⟩, c', ⟨hc', hle, hpc⟩, rfl, rfl⟩
    exact ⟨⟨hv', hf⟩, hc', hle, hpc⟩
  · rintro ⟨⟨hv, hf⟩, hc, hle, hpc⟩
    exact ⟨v, ⟨hv, hf⟩, c, ⟨hc, hle, hpc⟩, rfl, rfl⟩

theorem G7_mem_Gam_iff {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} :
    γ ∈ Gam P ↔ (∀ j, γ j ∈ WC P) ∧ validLoop P γ := by
  unfold Gam
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem G7_mem_WC_iff {u : (ℤ × ℤ) × ℕ} :
    u ∈ WC P ↔ ((-(W_bound P) ≤ u.1.1 ∧ u.1.1 ≤ W_bound P) ∧
      (-(W_bound P) ≤ u.1.2 ∧ u.1.2 ≤ W_bound P) ∧ Int.gcd u.1.1 u.1.2 = 1) ∧
      ((1 ≤ u.2 ∧ u.2 ≤ 8 * P.D * P.Y) ∧ isProdCard P (JJ P + 1) u.2) := by
  unfold WC primW C_set
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem G7_toNat2_natCast (a b : ℕ) : toNat2 ((a : ℤ), (b : ℤ)) = (a, b) := by
  simp [toNat2]

theorem G7_zero_eq : (0 : Fin (2 * RR P + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp)

theorem G7_RR_pos : 0 < RR P := by
  unfold RR
  exact Nat.two_pow_pos _

theorem liftWalk_mem_FW (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condT P t γ) :
    liftWalk P t γ ∈ FW P t := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, hdvd⟩ := hc
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
  · have hbox := (hreg j).1
    obtain ⟨⟨-, -, hgcd⟩, ⟨⟨-, hle⟩, hpc⟩⟩ := (G7_mem_WC_iff P).mp (hpi j)
    obtain ⟨h1, h2, hB⟩ := (vtx_mem_BD_iff P hP ht (γ j).1).mpr hbox
    have hpos := vtx_pos_of_boxSet P hP ht hbox
    have hfib := vtx_inFiber P hP ht hgcd h1 h2
    refine (G7_mem_S_fiber_iff P).mpr ⟨⟨hB, hfib⟩, ?_, hle, hpc⟩
    show (γ j).2 ∈ (vtx P t (γ j).1).1.toNat.divisors
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    have h3 : (((vtx P t (γ j).1).1.toNat : ℕ) : ℤ) = (vtx P t (γ j).1).1 := Int.toNat_of_nonneg h1
    have h4 := hdvd j
    rw [← h3] at h4
    exact Int.natCast_dvd_natCast.mp h4
  · show toNat2 (vtx P t (γ 0).1) = t.2
    rw [G7_zero_eq P, hvl.1, vtx_one_zero, G7_toNat2_natCast]
  · show toNat2 (vtx P t (γ (Fin.last (2 * RR P))).1) = t.2
    have h := hvl.2.1
    rw [show (Fin.last (2 * RR P)) = ⟨2 * RR P, Nat.lt_succ_self _⟩ from rfl, h, vtx_one_zero,
      G7_toNat2_natCast]

theorem walkWt_liftWalk (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condT P t γ) :
    walkWt P t (liftWalk P t γ) = ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, -⟩ := hc
  have key : ∀ i, Int.gcd (γ i).1.1 (γ i).1.2 = 1 ∧ 0 < (vtx P t (γ i).1).1 ∧
      0 < (vtx P t (γ i).1).2 ∧ goodState P (γ i).2 (r_rel (γ i).1 (r_fib P t.1 t.2)) ∧
      Nat.Coprime (γ i).2 P.H := by
    intro i
    obtain ⟨⟨-, -, hgcd⟩, hC⟩ := (G7_mem_WC_iff P).mp (hpi i)
    have hCs : (γ i).2 ∈ C_set P := by
      unfold C_set
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hC.1, hC.2⟩
    have hpos := vtx_pos_of_boxSet P hP ht (hreg i).1
    exact ⟨hgcd, hpos.1, hpos.2, (hreg i).2, (C_set_props P hP hCs).2.2.2⟩
  unfold walkWt
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨hw, h1, h2, hg, hcop⟩ := key j.castSucc
  obtain ⟨hw', h1', h2', hg', -⟩ := key j.succ
  have hstep : stepCond P ((γ j.castSucc).1, (γ j.castSucc).2) ((γ j.succ).1, (γ j.succ).2) :=
    hvl.2.2.1 j
  show K_A P t.1 (toNat2 (vtx P t (γ j.castSucc).1), (γ j.castSucc).2)
      (toNat2 (vtx P t (γ j.succ).1), (γ j.succ).2) = _
  rw [K_A_vtx P hP ht _ _ _ _ hw hw' h1 h2.le h1' h2'.le, ite_eq_left ⟨hg, hg'⟩,
    K_T_vtx P hP ht _ _ _ _ h1.le h2.le h1'.le h2'.le hcop, ite_eq_left hstep]

theorem liftWalk_injOn (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Set.InjOn (liftWalk P t) {γ | condT P t γ} := by
  intro γ₁ h₁ γ₂ h₂ heq
  funext j
  have hj := congrFun heq j
  simp only [liftWalk, toNat2, Prod.mk.injEq] at hj
  obtain ⟨⟨hx, hy⟩, hc⟩ := hj
  have p1 := vtx_pos_of_boxSet P hP ht (h₁.1 j).1
  have p2 := vtx_pos_of_boxSet P hP ht (h₂.1 j).1
  have hvv : vtx P t (γ₁ j).1 = vtx P t (γ₂ j).1 := by
    have e1 := Int.toNat_of_nonneg p1.1.le
    have e2 := Int.toNat_of_nonneg p1.2.le
    have e3 := Int.toNat_of_nonneg p2.1.le
    have e4 := Int.toNat_of_nonneg p2.2.le
    refine Prod.ext ?_ ?_
    · rw [← e1, ← e3, hx]
    · rw [← e2, ← e4, hy]
  exact Prod.ext (vtx_injective P hP ht hvv) hc

theorem exists_of_walkWt_ne_zero (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ} (hγ' : γ' ∈ FW P t) (hne : walkWt P t γ' ≠ 0) :
    ∃ γ ∈ Gam P, condT P t γ ∧ liftWalk P t γ = γ' := by
  obtain ⟨hpi, h0, hlast⟩ := Finset.mem_filter.mp hγ'
  rw [Fintype.mem_piFinset] at hpi
  have hS := fun j => (G7_mem_S_fiber_iff P).mp (hpi j)
  have hex : ∀ j, ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧
      vtx P t w = (((γ' j).1.1 : ℤ), ((γ' j).1.2 : ℤ)) :=
    fun j => vtx_surj P hP ht (hS j).1.2
  choose w hw using hex
  have hne0 : ∀ j, (γ' j).1.1 ≠ 0 := fun j => (Nat.mem_divisors.mp (hS j).2.1).2
  have hcdvd : ∀ j, (γ' j).2 ∣ (γ' j).1.1 := fun j => (Nat.mem_divisors.mp (hS j).2.1).1
  have hv1 : ∀ j, (vtx P t (w j)).1 = ((γ' j).1.1 : ℤ) := fun j => by rw [(hw j).2]
  have hv2 : ∀ j, (vtx P t (w j)).2 = ((γ' j).1.2 : ℤ) := fun j => by rw [(hw j).2]
  have hvtx1 : ∀ j, 0 < (vtx P t (w j)).1 := fun j => by
    rw [hv1 j]; exact_mod_cast Nat.pos_of_ne_zero (hne0 j)
  have hvtx2 : ∀ j, 0 ≤ (vtx P t (w j)).2 := fun j => by
    rw [hv2 j]; exact Int.natCast_nonneg _
  have htoNat : ∀ j, toNat2 (vtx P t (w j)) = (γ' j).1 := fun j => by
    rw [(hw j).2, G7_toNat2_natCast]
  have hbox : ∀ j, phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (w j) :=
    fun j => (vtx_mem_BD_iff P hP ht (w j)).mp
      ⟨(hvtx1 j).le, hvtx2 j, by rw [htoNat j]; exact (hS j).1.1⟩
  have hC : ∀ j, (γ' j).2 ∈ C_set P := fun j => by
    unfold C_set
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (hS j).2.2.1⟩, (hS j).2.2.2⟩
    exact Nat.pos_of_mem_divisors (hS j).2.1
  have hcop : ∀ j, Nat.Coprime (γ' j).2 P.H := fun j => (C_set_props P hP (hC j)).2.2.2
  have hγ'eq : ∀ j, γ' j = (toNat2 (vtx P t (w j)), (γ' j).2) := fun j => by
    rw [htoNat j]
  have hedge : ∀ j : Fin (2 * RR P),
      goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
      goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
      stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) := by
    intro j
    have h : K_A P t.1 (γ' j.castSucc) (γ' j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
    rw [hγ'eq j.castSucc, hγ'eq j.succ,
      K_A_vtx P hP ht _ _ _ _ (hw _).1 (hw _).1 (hvtx1 _) (hvtx2 _) (hvtx1 _) (hvtx2 _)] at h
    by_cases hg : goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2))
    · rw [ite_eq_left hg, K_T_vtx P hP ht _ _ _ _ (hvtx1 _).le (hvtx2 _) (hvtx1 _).le (hvtx2 _)
        (hcop _)] at h
      by_cases hs : stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      · exact ⟨hg.1, hg.2, hs⟩
      · rw [ite_eq_right hs] at h
        exact absurd rfl h
    · rw [ite_eq_right hg] at h
      exact absurd rfl h
  have hgood : ∀ i, goodState P (γ' i).2 (r_rel (w i) (r_fib P t.1 t.2)) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact (hedge j).1
    · have hR := G7_RR_pos P
      have hj : (⟨2 * RR P - 1, by omega⟩ : Fin (2 * RR P)).succ = Fin.last (2 * RR P) :=
        Fin.ext (by simp; omega)
      have := (hedge ⟨2 * RR P - 1, by omega⟩).2.1
      rwa [hj] at this
  have hw0 : ∀ i, (γ' i).1 = t.2 → w i = (1, 0) := by
    intro i hi
    apply vtx_injective P hP ht
    rw [vtx_one_zero, (hw i).2, hi]
  refine ⟨fun j => (w j, (γ' j).2), ?_, ⟨fun j => ⟨hbox j, hgood j⟩, fun j => ?_⟩, ?_⟩
  · refine (G7_mem_Gam_iff P).mpr ⟨fun j => ?_, ?_, ?_, fun j => (hedge j).2.2, ?_⟩
    · obtain ⟨hb1, hb2⟩ := vtx_bound P hP ht (hbox j)
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp (hC j)
      refine (G7_mem_WC_iff P).mpr ⟨⟨abs_le.mp hb1, abs_le.mp hb2, (hw j).1⟩,
        Finset.mem_Icc.mp hC1, hC2⟩
    · show w ⟨0, Nat.succ_pos _⟩ = (1, 0)
      apply hw0
      rw [← G7_zero_eq P]
      exact h0
    · show w ⟨2 * RR P, Nat.lt_succ_self _⟩ = (1, 0)
      exact hw0 _ hlast
    · intro p hp j₁ j₂ hd1 hd2
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hi
      have hx1 : (p : ℤ) ∣ (vtx P t (w j₁)).1 := by
        rw [hv1 j₁]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd1 (hcdvd j₁))
      have hx2 : (p : ℤ) ∣ (vtx P t (w j₂)).1 := by
        rw [hv1 j₂]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd2 (hcdvd j₂))
      have hdet := vtx_det P hP ht (w j₁) (w j₂)
      have hmul : (p : ℤ) ∣ -(P.H : ℤ) * ((w j₁).1 * (w j₂).2 - (w j₁).2 * (w j₂).1) := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_left hx1 _) (dvd_mul_of_dvd_right hx2 _)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpZ.dvd_or_dvd hmul with h | h
      · exfalso
        rw [dvd_neg] at h
        have hpH : p ∣ P.H := Int.natCast_dvd_natCast.mp h
        have hcp : Nat.Coprime p P.H := Nat.Coprime.coprime_dvd_left hd1 (hcop j₁)
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp hpH)
      · exact h
  · show ((γ' j).2 : ℤ) ∣ (vtx P t (w j)).1
    rw [hv1 j]
    exact Int.natCast_dvd_natCast.mpr (hcdvd j)
  · funext j
    show (toNat2 (vtx P t (w j)), (γ' j).2) = γ' j
    rw [htoNat j]

/-! ## G8. T_R as a sum over relative loops -/

theorem walk_sum_eq (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    ∑ γ' ∈ FW P t, walkWt P t γ' =
      ∑ γ ∈ Gam P, if condT P t γ then
        ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) else 0 := by
  have hcond : ∀ γ ∈ Gam P,
      (if condT P t γ then ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) else 0) ≠ 0 →
        condT P t γ := by
    intro γ _ hne
    by_contra hc
    exact hne (ite_eq_right hc)
  symm
  refine Finset.sum_bij_ne_zero (fun γ _ _ => liftWalk P t γ) ?_ ?_ ?_ ?_
  · intro γ hγ hne
    exact liftWalk_mem_FW P hP ht hγ (hcond γ hγ hne)
  · intro γ₁ h₁ h₁' γ₂ h₂ h₂' heq
    exact liftWalk_injOn P hP ht (hcond γ₁ h₁ h₁') (hcond γ₂ h₂ h₂') heq
  · intro γ' hγ' hne
    obtain ⟨γ, hγ, hc, rfl⟩ := exists_of_walkWt_ne_zero P hP ht hγ' hne
    refine ⟨γ, hγ, ?_, rfl⟩
    rw [ite_eq_left hc, ← walkWt_liftWalk P hP ht hγ hc]
    exact hne
  · intro γ hγ hne
    have hc := hcond γ hγ hne
    rw [ite_eq_left hc, walkWt_liftWalk P hP ht hγ hc]

theorem condT_iff (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    condT P t γ ↔ (t ∈ Xg P γ ∧ phi P t ∈ Region P γ) := by
  obtain ⟨hpi, hv⟩ := Finset.mem_filter.mp hγ
  have hWC : ∀ j, γ j ∈ WC P := fun j => Fintype.mem_piFinset.mp hpi j
  have hprim : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
    (Finset.mem_filter.mp (Finset.mem_product.mp (hWC j)).1).2
  have hsq : ∀ j, Squarefree (γ j).2 := fun j =>
    (C_set_props P hP (Finset.mem_product.mp (hWC j)).2).2.2.1
  have hline := dvd_iff_line γ hprim hsq hv.2.2.2 (t.2.1 : ℤ) (x0Of P t : ℤ)
  have hXg : t ∈ Xg P γ ↔ ∀ p ∈ Pset γ,
      (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ) := by
    unfold Xg
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  have hvtx : ∀ j, (vtx P t (γ j).1).1 = (γ j).1.1 * (t.2.1 : ℤ) + (γ j).1.2 * (x0Of P t : ℤ) :=
    fun j => rfl
  constructor
  · rintro ⟨hR, hd⟩
    refine ⟨hXg.mpr (hline.mp fun j => ?_), hR⟩
    rw [← hvtx j]
    exact hd j
  · rintro ⟨hX, hR⟩
    refine ⟨hR, fun j => ?_⟩
    rw [hvtx j]
    exact hline.mpr (hXg.mp hX) j

theorem TR_eq (hP : Hyp P) : T_R P = ∑ γ ∈ Gam P, wt P γ * ((cnt P γ : ℕ) : ℂ) := by
  rw [TR_walks P]
  have step1 : ∀ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWt P t γ' =
      ∑ γ ∈ Gam P, if t ∈ (Xg P γ).filter (fun t => phi P t ∈ Region P γ) then wt P γ else 0 := by
    intro t ht
    rw [walk_sum_eq P hP ht, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have hiff : condT P t γ ↔ t ∈ (Xg P γ).filter (fun t => phi P t ∈ Region P γ) := by
      rw [condT_iff P hP ht hγ, Finset.mem_filter]
    by_cases h : condT P t γ
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  have hsub : (Xg P γ).filter (fun t => phi P t ∈ Region P γ) ⊆ Base P := fun t ht =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

theorem cnt_eq_inter (hP : Hyp P) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    cnt P γ = ((Xg P γ).filter (fun t => phi P t ∈ Region P γ ∩ bigBox)).card := by
  unfold cnt
  congr 1
  refine Finset.filter_congr (fun t ht => ?_)
  have hB : t ∈ Base P := (Finset.mem_filter.mp ht).1
  exact ⟨fun h => ⟨h, phi_mem_bigBox P hP hB⟩, fun h => h.1⟩


/-! ## G9. avgM as a sum of volumes -/

theorem M_R_eq (s t r : ℝ) :
    M_R P s t r = ∑ γ ∈ Gam P, if (s, t, r) ∈ Region P γ then (rho γ : ℂ) * wt P γ else 0 := by
  rw [← Finset.sum_filter]
  unfold M_R
  dsimp only
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, Gam, Finset.mem_filter]
    simp only [Fintype.mem_piFinset, WC, primW, Finset.mem_product, Finset.mem_filter,
      Region, Set.mem_ofPred_eq, boxSet]
    constructor
    · rintro ⟨h, hv⟩
      exact ⟨⟨fun j => ⟨⟨(h j).1.1.1, (h j).1.1.2.1⟩, (h j).1.2⟩, hv⟩,
        fun j => ⟨(h j).1.1.2.2, (h j).2⟩⟩
    · rintro ⟨⟨h, hv⟩, h'⟩
      exact ⟨fun j => ⟨⟨⟨(h j).1.1, (h j).1.2, (h' j).1⟩, (h j).2⟩, (h' j).2⟩, hv⟩
  · intro γ _
    simp only [rho, wt, Pset, relEdge]
    push_cast
    ring

theorem G9b_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => f a ≤ g a :=
  measurableSet_setOfPred.mp (measurableSet_le hf hg)

theorem G9b_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => f a < g a :=
  measurableSet_setOfPred.mp (measurableSet_lt hf hg)

theorem G9b_distInt_measurable : Measurable distInt := by
  have h : distInt = fun u : ℝ => |u - ((⌊u + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext u
    simp only [distInt, round_eq]
  rw [h]
  fun_prop

theorem G9b_r_rel_measurable (w : ℤ × ℤ) : Measurable (r_rel w) := by
  unfold r_rel
  fun_prop

theorem G9b_boxSet_measurable (a b : ℝ) (w : ℤ × ℤ) : MeasurableSet (boxSet a b w) := by
  unfold boxSet
  refine measurableSet_setOfPred.mpr ?_
  refine Measurable.and (G9b_le (by fun_prop) (by fun_prop))
    (Measurable.and (G9b_le (by fun_prop) (by fun_prop))
      (Measurable.and (G9b_le (by fun_prop) (by fun_prop)) (G9b_le (by fun_prop) (by fun_prop))))

theorem G9b_sumfilter {T : Finset ℕ} (g : ℕ → ℝ) (p : ℕ → ℝ → Prop)
    (inst : ∀ r, DecidablePred fun n => p n r) (hp : ∀ n, Measurable (p n)) :
    Measurable fun r => ∑ n ∈ @Finset.filter ℕ (fun n => p n r) (inst r) T, g n := by
  have h : ∀ r, ∑ n ∈ @Finset.filter ℕ (fun n => p n r) (inst r) T, g n =
      ∑ n ∈ T, {r' | p n r'}.indicator (fun _ => g n) r := by
    intro r
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : p n r
    · simp [h]
    · simp [h]
  rw [show (fun r => ∑ n ∈ @Finset.filter ℕ (fun n => p n r) (inst r) T, g n) =
      fun r => ∑ n ∈ T, {r' | p n r'}.indicator (fun _ => g n) r from funext h]
  exact Finset.measurable_sum _
    (fun n _ => measurable_const.indicator (measurableSet_setOfPred.mpr (hp n)))

theorem G9b_goodState_measurable (c : ℕ) : Measurable (fun r : ℝ => goodState P c r) := by
  have hd := G9b_distInt_measurable
  unfold goodState
  refine Measurable.and ?_ ?_
  · refine Measurable.forall fun b => Measurable.imp measurable_const ?_
    refine Measurable.forall fun l => Measurable.imp measurable_const ?_
    exact G9b_lt measurable_const (hd.comp (measurable_const.mul measurable_id'))
  · refine Measurable.forall fun I => Measurable.imp measurable_const ?_
    refine Measurable.forall fun hI => ?_
    dsimp only
    refine G9b_le ?_ measurable_const
    refine G9b_sumfilter _ _ _ (fun Tf => ?_)
    refine Measurable.exists fun d₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun d₂ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₂ => Measurable.and measurable_const ?_
    refine Measurable.and measurable_const ?_
    exact G9b_lt (hd.comp (measurable_const.mul measurable_id')) measurable_const

theorem Region_measurable (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    MeasurableSet (Region P γ) := by
  unfold Region
  refine measurableSet_setOfPred.mpr (Measurable.forall fun j => Measurable.and ?_ ?_)
  · exact measurable_mem.mpr (G9b_boxSet_measurable _ _ _)
  · exact (G9b_goodState_measurable P _).comp
      ((G9b_r_rel_measurable _).comp (measurable_snd.snd))

theorem G9b_bigBox_eq : MeasureTheory.volume.restrict bigBox =
    (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16)).prod
      ((MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
    ← MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.volume_eq_prod]
  rfl

theorem G9b_iter (f : ℝ × ℝ × ℝ → ℂ)
    (hf : MeasureTheory.Integrable f (MeasureTheory.volume.restrict bigBox)) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s' : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r : ℝ => f (s', t₀, r)))) =
      MeasureTheory.integral (MeasureTheory.volume.restrict bigBox) f := by
  rw [G9b_bigBox_eq] at hf ⊢
  rw [MeasureTheory.integral_prod f hf]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with s' hs'
  exact (MeasureTheory.integral_prod _ hs').symm

theorem iter_integral_indicator {ι : Type*} (s : Finset ι) (Ω : ι → Set (ℝ × ℝ × ℝ))
    (hΩ : ∀ i ∈ s, MeasurableSet (Ω i)) (c : ι → ℂ) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s' : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r : ℝ => ∑ i ∈ s, if (s', t₀, r) ∈ Ω i then c i else 0))) =
      ∑ i ∈ s, c i * (((MeasureTheory.volume (Ω i ∩ bigBox)).toReal : ℝ) : ℂ) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict bigBox) := by
    rw [G9b_bigBox_eq]; infer_instance
  have hind : ∀ i, (fun q : ℝ × ℝ × ℝ => if q ∈ Ω i then c i else 0) =
      (Ω i).indicator (fun _ => c i) := by
    intro i
    funext q
    by_cases h : q ∈ Ω i
    · simp [h]
    · simp [h]
  have hint : ∀ i ∈ s, MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => if q ∈ Ω i then c i else 0)
      (MeasureTheory.volume.restrict bigBox) := by
    intro i hi
    rw [hind i]
    exact (MeasureTheory.integrable_const (c i)).indicator (hΩ i hi)
  have hf : MeasureTheory.Integrable
      (fun q : ℝ × ℝ × ℝ => ∑ i ∈ s, if q ∈ Ω i then c i else 0)
      (MeasureTheory.volume.restrict bigBox) := by
    exact MeasureTheory.integrable_finsetSum s hint
  rw [G9b_iter (fun q : ℝ × ℝ × ℝ => ∑ i ∈ s, if q ∈ Ω i then c i else 0) hf,
    MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hind i, MeasureTheory.integral_indicator_const _ (hΩ i hi),
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply (hΩ i hi),
    Complex.real_smul, mul_comm]

theorem avgM_eq :
    avgM P = ∑ γ ∈ Gam P, wt P γ *
      (((6 / Real.pi ^ 2 * rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal : ℝ)) : ℂ) := by
  have h := iter_integral_indicator (Gam P) (Region P) (fun γ _ => Region_measurable P γ)
    (fun γ => (rho γ : ℂ) * wt P γ)
  unfold avgM
  simp only [M_R_eq P]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  push_cast
  ring

theorem error_decomp (hP : Hyp P) :
    ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| := by
  have hZ : (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) =
      ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) := by
    unfold Areal
    push_cast
    ring
  rw [TR_eq P hP, avgM_eq P, hZ, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  have e : wt P γ * ((cnt P γ : ℕ) : ℂ) / ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) -
      wt P γ * (((6 / Real.pi ^ 2 * rho γ *
        (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal : ℝ)) : ℂ) =
      wt P γ * ((((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ## G10. Generic grid-cell transfer -/

theorem G10_idx_bounds (N : ℕ) {i : ℕ × ℕ × ℕ}
    (hi : i ∈ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)) :
    1 ≤ 1 + 15 * (i.1 : ℝ) / N ∧ 1 + 15 * (i.1 : ℝ) / N ≤ 1 + 15 * ((i.1 : ℝ) + 1) / N ∧
    1 + 15 * ((i.1 : ℝ) + 1) / N ≤ 16 ∧
    1 ≤ 1 + (i.2.1 : ℝ) / N ∧ 1 + (i.2.1 : ℝ) / N ≤ 1 + ((i.2.1 : ℝ) + 1) / N ∧
    1 + ((i.2.1 : ℝ) + 1) / N ≤ 2 ∧
    0 ≤ (i.2.2 : ℝ) / N ∧ (i.2.2 : ℝ) / N ≤ ((i.2.2 : ℝ) + 1) / N ∧
    ((i.2.2 : ℝ) + 1) / N ≤ 1 := by
  simp only [Finset.mem_product, Finset.mem_range] at hi
  obtain ⟨h1, h2, h3⟩ := hi
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h1)
  have e1 : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast h1
  have e2 : (i.2.1 : ℝ) + 1 ≤ N := by exact_mod_cast h2
  have e3 : (i.2.2 : ℝ) + 1 ≤ N := by exact_mod_cast h3
  have z1 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have z2 : (0 : ℝ) ≤ i.2.1 := Nat.cast_nonneg _
  have z3 : (0 : ℝ) ≤ i.2.2 := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ 15 * (i.1 : ℝ) / N := by positivity
    linarith
  · have : 15 * (i.1 : ℝ) / N ≤ 15 * ((i.1 : ℝ) + 1) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    linarith
  · have : 15 * ((i.1 : ℝ) + 1) / N ≤ 15 := by
      rw [div_le_iff₀ hNpos]; nlinarith
    linarith
  · have : 0 ≤ (i.2.1 : ℝ) / N := by positivity
    linarith
  · have : (i.2.1 : ℝ) / N ≤ ((i.2.1 : ℝ) + 1) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    linarith
  · have : ((i.2.1 : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_iff₀ hNpos]; linarith
    linarith
  · positivity
  · apply div_le_div_of_nonneg_right _ hNpos.le; linarith
  · rw [div_le_iff₀ hNpos]; linarith

theorem cellBox_subset (N : ℕ) {i : ℕ × ℕ × ℕ}
    (hi : i ∈ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)) :
    cellBox N i ⊆ bigBox := by
  obtain ⟨h1, -, h3, h4, -, h6, h7, -, h9⟩ := G10_idx_bounds N hi
  intro q hq
  simp only [cellBox, bigBox, Set.mem_prod, Set.mem_Icc] at hq ⊢
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem G10_exists_idx (N : ℕ) (hN : 1 ≤ N) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∃ k < N, (k : ℝ) / N ≤ u ∧ u ≤ ((k : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hk : ⌊u * N⌋₊ < N
  · refine ⟨⌊u * N⌋₊, hk, ?_, ?_⟩
    · rw [div_le_iff₀ hNpos]; exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hNpos]; exact (Nat.lt_floor_add_one _).le
  · push Not at hk
    have hNu : (N : ℝ) ≤ u * N := by
      have h2 := Nat.floor_le (show 0 ≤ u * N by positivity)
      have h3 : (N : ℝ) ≤ (⌊u * N⌋₊ : ℝ) := by exact_mod_cast hk
      linarith
    have hu : u = 1 := by
      by_contra h
      have : u < 1 := lt_of_le_of_ne h1 h
      nlinarith
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hNpos, hu]
      have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      linarith
    · rw [le_div_iff₀ hNpos, hu]
      push_cast [Nat.cast_sub hN]
      linarith

theorem exists_cell (N : ℕ) (hN : 1 ≤ N) {q : ℝ × ℝ × ℝ} (hq : q ∈ bigBox) :
    ∃ i ∈ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N), q ∈ cellBox N i := by
  simp only [bigBox, Set.mem_prod, Set.mem_Icc] at hq
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hq
  obtain ⟨k1, hk1, l1, u1⟩ := G10_exists_idx N hN (u := (q.1 - 1) / 15)
    (div_nonneg (by linarith) (by norm_num)) ((div_le_one (by norm_num)).2 (by linarith))
  obtain ⟨k2, hk2, l2, u2⟩ := G10_exists_idx N hN (u := q.2.1 - 1) (by linarith) (by linarith)
  obtain ⟨k3, hk3, l3, u3⟩ := G10_exists_idx N hN (u := q.2.2) c1 c2
  refine ⟨(k1, k2, k3), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]; exact ⟨hk1, hk2, hk3⟩
  · simp only [cellBox, Set.mem_prod, Set.mem_Icc]
    have e1 : 15 * (k1 : ℝ) / N = 15 * ((k1 : ℝ) / N) := by ring
    have e2 : 15 * ((k1 : ℝ) + 1) / N = 15 * (((k1 : ℝ) + 1) / N) := by ring
    have f1 : 15 * ((q.1 - 1) / 15) = q.1 - 1 := by ring
    refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ⟨l3, u3⟩⟩
    · rw [e1]; linarith
    · rw [e2]; linarith

theorem G10_vol_box (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    (MeasureTheory.volume (Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).toReal =
      (a₂ - a₁) * ((b₂ - b₁) * (c₂ - c₁)) := by
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 ha), ENNReal.toReal_ofReal (sub_nonneg.2 hb),
    ENNReal.toReal_ofReal (sub_nonneg.2 hc)]

theorem volume_cellBox (N : ℕ) (hN : 1 ≤ N) (i : ℕ × ℕ × ℕ) :
    (MeasureTheory.volume (cellBox N i)).toReal = 15 / (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [cellBox, G10_vol_box _ _ _ _ _ _ ?_ ?_ ?_]
  · field_simp
    ring
  · have : 15 * (i.1 : ℝ) / N ≤ 15 * ((i.1 : ℝ) + 1) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    linarith
  · have : (i.2.1 : ℝ) / N ≤ ((i.2.1 : ℝ) + 1) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    linarith
  · apply div_le_div_of_nonneg_right _ hNpos.le; linarith

theorem G10_cellBox_finite (N : ℕ) (i : ℕ × ℕ × ℕ) :
    MeasureTheory.volume (cellBox N i) ≠ ⊤ :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top).ne

theorem G10_bigBox_finite : MeasureTheory.volume bigBox ≠ ⊤ :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top).ne

theorem G10_bigBox_vol : (MeasureTheory.volume bigBox).toReal = 15 := by
  rw [bigBox, G10_vol_box 1 16 1 2 0 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem grid_transfer {T : Type*} (X : Finset T) (φ : T → ℝ × ℝ × ℝ) (Z κ E : ℝ)
    (hZ : 0 < Z) (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hcount : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
      0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
      |((X.filter (fun t => φ t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card : ℝ) / Z -
        κ * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁))| ≤ E)
    (Ω : Set (ℝ × ℝ × ℝ)) (hΩ : MeasurableSet Ω) (N : ℕ) (hN : 1 ≤ N) :
    |((X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card : ℝ) / Z -
        κ * (MeasureTheory.volume (Ω ∩ bigBox)).toReal| ≤
      κ * (15 / (N : ℝ) ^ 3) * ((mixedCells N Ω).card : ℝ) + ((N : ℝ) ^ 3 + 1) * E := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 15 / (N : ℝ) ^ 3 := ⟨_, rfl⟩
  rw [← hv]
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hvN : (N : ℝ) ^ 3 * v = 15 := by rw [hv]; field_simp
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (ℕ × ℕ × ℕ),
      S = Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N) := ⟨_, rfl⟩
  have hScard : (S.card : ℝ) = (N : ℝ) ^ 3 := by
    rw [hSdef, Finset.card_product, Finset.card_product, Finset.card_range]; push_cast; ring
  -- cell counts
  have hcell : ∀ i ∈ S,
      |((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ) / Z - κ * v| ≤ E := by
    intro i hi
    rw [hSdef] at hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := G10_idx_bounds N hi
    have hc := hcount _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hvol : ((1 + 15 * ((i.1 : ℝ) + 1) / N) - (1 + 15 * (i.1 : ℝ) / N)) *
        ((1 + ((i.2.1 : ℝ) + 1) / N) - (1 + (i.2.1 : ℝ) / N)) *
        (((i.2.2 : ℝ) + 1) / N - (i.2.2 : ℝ) / N) = v := by
      rw [hv]; field_simp; ring
    rw [hvol] at hc
    convert hc using 4
    congr 2
    exact Finset.filter_congr (fun t _ => Iff.rfl)
  -- big box count
  have hbig : |((X.filter (fun t => φ t ∈ bigBox)).card : ℝ) / Z - κ * 15| ≤ E := by
    have hc := hcount 1 16 1 2 0 1 le_rfl (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
      le_rfl zero_le_one le_rfl
    have h15 : ((16 : ℝ) - 1) * (2 - 1) * (1 - 0) = 15 := by norm_num
    rw [h15] at hc
    convert hc using 4
    congr 2
    exact Finset.filter_congr (fun t _ => Iff.rfl)
  -- the two families of cells
  obtain ⟨R, hR⟩ : ∃ R : Finset (ℕ × ℕ × ℕ),
      R = S.filter (fun i => (cellBox N i ∩ Ω).Nonempty) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (ℕ × ℕ × ℕ),
      C = S.filter (fun i => (cellBox N i \ Ω).Nonempty) := ⟨_, rfl⟩
  have hRS : R ⊆ S := by rw [hR]; exact Finset.filter_subset _ _
  have hCS : C ⊆ S := by rw [hC]; exact Finset.filter_subset _ _
  have hM : mixedCells N Ω = R ∩ C := by
    ext i
    simp only [mixedCells, hR, hC, hSdef, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hRC : R ∪ C = S := by
    apply Finset.Subset.antisymm (Finset.union_subset hRS hCS)
    intro i hi
    have hi' := hi
    rw [hSdef] at hi'
    obtain ⟨-, h2, -, -, h5, -, -, h8, -⟩ := G10_idx_bounds N hi'
    have hp : ((1 + 15 * (i.1 : ℝ) / N), (1 + (i.2.1 : ℝ) / N), ((i.2.2 : ℝ) / N)) ∈
        cellBox N i := by
      simp only [cellBox, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨le_rfl, h2⟩, ⟨le_rfl, h5⟩, ⟨le_rfl, h8⟩⟩
    rw [Finset.mem_union]
    by_cases hΩp : ((1 + 15 * (i.1 : ℝ) / N), (1 + (i.2.1 : ℝ) / N), ((i.2.2 : ℝ) / N)) ∈ Ω
    · left; rw [hR]; exact Finset.mem_filter.2 ⟨hi, _, hp, hΩp⟩
    · right; rw [hC]; exact Finset.mem_filter.2 ⟨hi, _, hp, hΩp⟩
  have hcardRC : (R.card : ℝ) + C.card = (N : ℝ) ^ 3 + (mixedCells N Ω).card := by
    rw [hM, ← hScard, ← hRC]
    exact_mod_cast (Finset.card_union_add_card_inter R C).symm
  have hRle : (R.card : ℝ) ≤ (N : ℝ) ^ 3 := by
    rw [← hScard]; exact_mod_cast Finset.card_le_card hRS
  have hCle : (C.card : ℝ) ≤ (N : ℝ) ^ 3 := by
    rw [← hScard]; exact_mod_cast Finset.card_le_card hCS
  -- union bounds for counts
  have hd : ((X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card : ℝ) ≤
      ∑ i ∈ R, ((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ) := by
    have : (X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card ≤
        ∑ i ∈ R, (X.filter (fun t => φ t ∈ cellBox N i)).card := by
      refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨i, hi, hti⟩ := exists_cell N hN ht.2.2
      rw [Finset.mem_biUnion]
      refine ⟨i, ?_, Finset.mem_filter.2 ⟨ht.1, hti⟩⟩
      rw [hR, ← hSdef] at *
      exact Finset.mem_filter.2 ⟨hi, φ t, hti, ht.2.1⟩
    exact_mod_cast this
  have he : ((X.filter (fun t => φ t ∈ bigBox)).card : ℝ) ≤
      ((X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card : ℝ) +
        ∑ i ∈ C, ((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ) := by
    have : (X.filter (fun t => φ t ∈ bigBox)).card ≤
        (X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card +
          ∑ i ∈ C, (X.filter (fun t => φ t ∈ cellBox N i)).card := by
      refine le_trans (Finset.card_le_card ?_)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_union]
      by_cases h : φ t ∈ Ω
      · left; exact Finset.mem_filter.2 ⟨ht.1, h, ht.2⟩
      · right
        obtain ⟨i, hi, hti⟩ := exists_cell N hN ht.2
        rw [Finset.mem_biUnion]
        refine ⟨i, ?_, Finset.mem_filter.2 ⟨ht.1, hti⟩⟩
        rw [hC, hSdef]
        exact Finset.mem_filter.2 ⟨hi, φ t, hti, h⟩
    exact_mod_cast this
  -- measure bounds
  have hcellvol : ∀ i, (MeasureTheory.volume (cellBox N i)).toReal = v := by
    intro i; rw [hv]; exact volume_cellBox N hN i
  have hf : (MeasureTheory.volume (Ω ∩ bigBox)).toReal ≤ R.card * v := by
    have h1 : MeasureTheory.volume (Ω ∩ bigBox) ≤
        ∑ i ∈ R, MeasureTheory.volume (cellBox N i) := by
      refine le_trans (MeasureTheory.measure_mono ?_) (MeasureTheory.measure_biUnion_finset_le R _)
      intro q hq
      obtain ⟨i, hi, hqi⟩ := exists_cell N hN hq.2
      refine Set.mem_iUnion₂.2 ⟨i, ?_, hqi⟩
      rw [hR, hSdef]
      exact Finset.mem_filter.2 ⟨hi, q, hqi, hq.1⟩
    have h2 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 (fun i _ => G10_cellBox_finite N i)) h1
    rw [ENNReal.toReal_sum (fun i _ => G10_cellBox_finite N i)] at h2
    have h3 : ∑ i ∈ R, (MeasureTheory.volume (cellBox N i)).toReal = ∑ _i ∈ R, v :=
      Finset.sum_congr rfl (fun i _ => hcellvol i)
    rw [h3, Finset.sum_const, nsmul_eq_mul] at h2
    exact h2
  have hg : 15 ≤ (MeasureTheory.volume (Ω ∩ bigBox)).toReal + C.card * v := by
    have h1 : MeasureTheory.volume bigBox ≤
        MeasureTheory.volume (Ω ∩ bigBox) + ∑ i ∈ C, MeasureTheory.volume (cellBox N i) := by
      refine le_trans (MeasureTheory.measure_mono
        (t := (Ω ∩ bigBox) ∪ ⋃ i ∈ C, cellBox N i) ?_)
        (le_trans (MeasureTheory.measure_union_le _ _)
          (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le C _)))
      intro q hq
      by_cases h : q ∈ Ω
      · exact Or.inl ⟨h, hq⟩
      · right
        obtain ⟨i, hi, hqi⟩ := exists_cell N hN hq
        refine Set.mem_iUnion₂.2 ⟨i, ?_, hqi⟩
        rw [hC, hSdef]
        exact Finset.mem_filter.2 ⟨hi, q, hqi, h⟩
    have hΩfin : MeasureTheory.volume (Ω ∩ bigBox) ≠ ⊤ :=
      ne_top_of_le_ne_top G10_bigBox_finite (MeasureTheory.measure_mono Set.inter_subset_right)
    have hsumfin : ∑ i ∈ C, MeasureTheory.volume (cellBox N i) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 (fun i _ => G10_cellBox_finite N i)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hΩfin, hsumfin⟩) h1
    rw [ENNReal.toReal_add hΩfin hsumfin, ENNReal.toReal_sum (fun i _ => G10_cellBox_finite N i),
      G10_bigBox_vol] at h2
    have h3 : ∑ i ∈ C, (MeasureTheory.volume (cellBox N i)).toReal = ∑ _i ∈ C, v :=
      Finset.sum_congr rfl (fun i _ => hcellvol i)
    rw [h3, Finset.sum_const, nsmul_eq_mul] at h2
    exact h2
  -- sums of cell counts
  have hsum : ∀ U ⊆ S,
      (∑ i ∈ U, ((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ)) / Z ≤
        U.card * (κ * v + E) := by
    intro U hU
    rw [Finset.sum_div]
    calc ∑ i ∈ U, ((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ) / Z
        ≤ ∑ _i ∈ U, (κ * v + E) := by
          apply Finset.sum_le_sum
          intro i hi
          have := (abs_le.1 (hcell i (hU hi))).2
          linarith
      _ = U.card * (κ * v + E) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsR := hsum R hRS
  have hsC := hsum C hCS
  have hd' : ((X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card : ℝ) / Z ≤
      (∑ i ∈ R, ((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ)) / Z :=
    div_le_div_of_nonneg_right hd hZ.le
  have he' : ((X.filter (fun t => φ t ∈ bigBox)).card : ℝ) / Z ≤
      ((X.filter (fun t => φ t ∈ Ω ∩ bigBox)).card : ℝ) / Z +
        (∑ i ∈ C, ((X.filter (fun t => φ t ∈ cellBox N i)).card : ℝ)) / Z := by
    rw [← add_div]; exact div_le_div_of_nonneg_right he hZ.le
  have hb' := (abs_le.1 hbig).1
  have k1 : κ * (15 - C.card * v) ≤ κ * (MeasureTheory.volume (Ω ∩ bigBox)).toReal :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  have k2 : κ * (MeasureTheory.volume (Ω ∩ bigBox)).toReal ≤ κ * (R.card * v) :=
    mul_le_mul_of_nonneg_left hf hκ
  have k3 : κ * v * ((R.card : ℝ) + C.card) = κ * v * ((N : ℝ) ^ 3 + (mixedCells N Ω).card) := by
    rw [hcardRC]
  have k4 : κ * 15 = κ * v * (N : ℝ) ^ 3 := by rw [← hvN]; ring
  have k5 : (R.card : ℝ) * E ≤ (N : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right hRle hE
  have k6 : (C.card : ℝ) * E ≤ (N : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right hCle hE
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## G11. Cell counts from the verified fiber equidistribution -/

theorem dep_count :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ A B₀ : ℝ, (H : ℝ) ^ ((1 : ℝ) / 100) ≤ A → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ B₀ →
        (H : ℝ) ≤ A * B₀ →
      ∀ S : ℕ, 1 ≤ S → Squarefree S → Nat.Coprime S H → (S : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) →
      ∀ ap bp : ℕ → ℤ, (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
        1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 →
        1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        |((depPts H A B₀ S ap bp a₁ a₂ b₁ b₂ c₁ c₂).card : ℝ) / (A * B₀) -
          (6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))| ≤
          C * (S : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) := by
  exact Conjectures.Goldbach.ChowlaHadicFiberEquidistribution

theorem G11_coord_iff {A a₁ a₂ m : ℝ} {K K' x : ℕ} (hA : 0 < A) (hK : (K : ℝ) = A)
    (hK' : (K' : ℝ) = m * A) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ m) :
    (⌈A * a₁⌉₊ ≤ x ∧ x ≤ ⌊A * a₂⌋₊) ↔
      ((K ≤ x ∧ x ≤ K') ∧ a₁ ≤ (x : ℝ) / A ∧ (x : ℝ) / A ≤ a₂) := by
  have hAa : 0 ≤ A * a₂ := mul_nonneg hA.le (by linarith)
  rw [Nat.ceil_le, Nat.le_floor_iff hAa, le_div_iff₀ hA, div_le_iff₀ hA]
  have h1 : A * 1 ≤ A * a₁ := mul_le_mul_of_nonneg_left ha₁ hA.le
  have h2 : A * a₂ ≤ A * m := mul_le_mul_of_nonneg_left ha₂ hA.le
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
    · have : (K : ℝ) ≤ (x : ℝ) := by rw [hK]; linarith
      exact_mod_cast this
    · have : (x : ℝ) ≤ (K' : ℝ) := by rw [hK']; linarith
      exact_mod_cast this
  · rintro ⟨-, hx1, hx2⟩
    constructor <;> linarith

theorem G11_pos (hP : Hyp P) :
    0 < Areal P ∧ 0 < (P.N₀ : ℝ) ∧ (P.H : ℝ) ^ ((1 : ℝ) / 100) ≤ Areal P ∧
      (P.H : ℝ) ≤ Areal P * (P.N₀ : ℝ) := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  have hD : (1 : ℝ) ≤ (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hDY : 1 ≤ (P.D : ℝ) * (P.Y : ℝ) := by nlinarith
  have hYMN : 0 ≤ (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ) := by positivity
  refine ⟨mul_pos (by linarith) hM, hN, ?_, ?_⟩
  · unfold Areal
    calc (P.H : ℝ) ^ ((1 : ℝ) / 100) ≤ P.M := hP.hM
      _ = 1 * P.M := by ring
      _ ≤ (P.D : ℝ) * P.Y * P.M := mul_le_mul_of_nonneg_right hDY hM.le
  · unfold Areal
    calc (P.H : ℝ) ≤ (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ) := hP.hHYMN
      _ = 1 * ((P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) := by ring
      _ ≤ (P.D : ℝ) * ((P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hD hYMN
      _ = (P.D : ℝ) * P.Y * P.M * P.N₀ := by ring

theorem G11_mem {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (j : Fin (2 * RR P + 1)) :
    γ j ∈ WC P :=
  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1) j

theorem G11_cop (hP : Hyp P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Nat.Coprime (γ j).2 P.H := fun j =>
  (C_set_props P hP (Finset.mem_product.mp (G11_mem P hγ j)).2).2.2.2

theorem G11_prim {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
  (Finset.mem_filter.mp (Finset.mem_product.mp (G11_mem P hγ j)).1).2

theorem Xg_cell_eq (hP : Hyp P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 16)
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 2) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1) :
    ((Xg P γ).filter (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card =
      (depPts P.H (Areal P) (P.N₀ : ℝ) (Sg γ) (apOf γ) (bpOf γ) a₁ a₂ b₁ b₂ c₁ c₂).card := by
  obtain ⟨hA, hN, -, -⟩ := G11_pos P hP
  have hpf : (Sg γ).primeFactors = Pset γ := (Sg_props γ P.H (G11_cop P hP hγ)).2.2.1
  have hH0 : (P.H : ℤ) ≠ 0 := by
    have := hP.hH
    omega
  congr 1
  ext ⟨α, x, y⟩
  have hxiff := G11_coord_iff (x := x) (K := P.D * P.Y * P.M) (K' := 16 * P.D * P.Y * P.M)
    (m := 16) hA (by unfold Areal; push_cast; ring) (by unfold Areal; push_cast; ring)
    ha₁ ha₁₂ ha₂
  have hyiff := G11_coord_iff (x := y) (K := P.N₀) (K' := 2 * P.N₀) (m := 2) hN rfl
    (by push_cast; ring) hb₁ hb₁₂ hb₂
  have hr : r_fib P α (x, y) = (x0Of P (α, x, y) : ℝ) / (x : ℝ) := r_fib_eq P (α, x, y)
  simp only [Xg, Base, depPts, B_D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, phi, Set.mem_prod, Set.mem_Icc, hpf, hr]
  constructor
  · rintro ⟨⟨⟨⟨hα, hxB, hyB⟩, hfib⟩, hcong⟩, hxa, hyb, hc⟩
    have ht : (α, x, y) ∈ Base P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hα,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxB, Finset.mem_Icc.mpr hyB⟩⟩, hfib⟩
    obtain ⟨hz, hg⟩ := zOf_spec P hP ht
    obtain ⟨hlt, hdvd⟩ := x0Of_spec P hP ht
    have hx : (0 : ℝ) < (x : ℝ) := by
      have h1 : (0 : ℝ) < (x : ℝ) / Areal P := by linarith [hxa.1]
      exact (div_pos_iff_of_pos_right hA).mp h1
    refine ⟨⟨hα, hxiff.mpr ⟨hxB, hxa⟩, hyiff.mpr ⟨hyB, hyb⟩⟩, zOf P (α, x, y), hz, ?_,
      x0Of P (α, x, y), hlt, hdvd, (le_div_iff₀ hx).mp hc.1,
      (div_le_iff₀ hx).mp hc.2, hcong⟩
    have := hg
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at this
    exact this
  · rintro ⟨⟨hα, hxI, hyI⟩, z, hz, hcop', x₀, hx₀, hdvd, hc1, hc2, hcong⟩
    obtain ⟨hxB, hxa⟩ := hxiff.mp hxI
    obtain ⟨hyB, hyb⟩ := hyiff.mp hyI
    have hx : (0 : ℝ) < (x : ℝ) := by
      have h1 : (0 : ℝ) < (x : ℝ) / Areal P := by linarith [hxa.1]
      exact (div_pos_iff_of_pos_right hA).mp h1
    have hsub : (y : ℤ) - (α : ℤ) * (x : ℤ) = (P.H : ℤ) * z := by linarith
    have hq : ((y : ℤ) - (α : ℤ) * (x : ℤ)) / (P.H : ℤ) = z := by
      rw [hsub]; exact Int.mul_ediv_cancel_left z hH0
    have hgz : Int.gcd (x : ℤ) z = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact hcop'
    have hfib : inFiber P α (x, y) := by
      refine ⟨⟨z, hsub⟩, ?_⟩
      show Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / (P.H : ℤ)) = 1
      rw [hq]; exact hgz
    have ht : (α, x, y) ∈ Base P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hα,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxB, Finset.mem_Icc.mpr hyB⟩⟩, hfib⟩
    obtain ⟨hz', -⟩ := zOf_spec P hP ht
    obtain ⟨hlt, hdvd'⟩ := x0Of_spec P hP ht
    have hzz : zOf P (α, x, y) = z := by
      have h1 : (P.H : ℤ) * zOf P (α, x, y) = (P.H : ℤ) * z := by
        simp only at hz'
        linarith
      exact mul_left_cancel₀ hH0 h1
    rw [hzz] at hdvd'
    have hx₀' : x₀ < x := hx₀
    have heq : x₀ = x0Of P (α, x, y) := by
      have h1 : (x : ℤ) ∣ z * ((x₀ : ℤ) - (x0Of P (α, x, y) : ℤ)) := by
        have h2 : z * ((x₀ : ℤ) - (x0Of P (α, x, y) : ℤ)) =
            (z * (x₀ : ℤ) - 1) - (z * (x0Of P (α, x, y) : ℤ) - 1) := by ring
        rw [h2]
        exact dvd_sub hdvd hdvd'
      have h2 : (x : ℤ) ∣ (x₀ : ℤ) - (x0Of P (α, x, y) : ℤ) :=
        (Int.isCoprime_iff_gcd_eq_one.mpr hgz).dvd_of_dvd_mul_left h1
      have h3 : |(x₀ : ℤ) - (x0Of P (α, x, y) : ℤ)| < (x : ℤ) := by
        simp only at hlt
        rw [abs_lt]
        constructor <;> omega
      have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
      omega
    subst heq
    exact ⟨⟨⟨⟨hα, hxB, hyB⟩, hfib⟩, hcong⟩, hxa, hyb, (le_div_iff₀ hx).mpr hc1,
      (div_le_iff₀ hx).mpr hc2⟩

theorem cell_count_bound :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ H₀ : ℕ, ∀ P : Prm, Hyp P → H₀ ≤ P.H →
      ∀ γ ∈ Gam P, (Sg γ : ℝ) ≤ (P.H : ℝ) ^ ((1 : ℝ) / 10000) →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        |(((Xg P γ).filter
            (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card : ℝ) /
            (Areal P * (P.N₀ : ℝ)) -
          (6 / Real.pi ^ 2 * rho γ) * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁))| ≤
          C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) := by
  obtain ⟨c₀, C, hc₀, hC, H₀, -, h⟩ := dep_count
  refine ⟨c₀, C, hc₀, hC, H₀, ?_⟩
  intro P hP hH γ hγ hS a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  obtain ⟨-, -, hAH, hAB⟩ := G11_pos P hP
  obtain ⟨hS1, hSsq, hpf, hScop⟩ := Sg_props γ P.H (G11_cop P hP hγ)
  have hnb : ∀ p ∈ (Sg γ).primeFactors, ¬ ((p : ℤ) ∣ apOf γ p ∧ (p : ℤ) ∣ bpOf γ p) := by
    rw [hpf]; exact ap_bp_not_both γ (G11_prim P hγ)
  have key := h P.H hH hP.hEven (Areal P) (P.N₀ : ℝ) hAH hP.hN hAB (Sg γ) hS1 hSsq hScop hS
    (apOf γ) (bpOf γ) hnb a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  rw [Xg_cell_eq P hP hγ a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂]
  rw [hpf] at key
  have hrho : 6 / Real.pi ^ 2 * rho γ * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁)) =
      6 / Real.pi ^ 2 * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        ∏ p ∈ Pset γ, (1 : ℝ) / ((p : ℝ) + 1) := by
    unfold rho; ring
  rw [hrho]
  exact key

/-! ## G12. Generic mixed-cell bookkeeping -/

theorem G12_cellBox_subset (N : ℕ) {i : ℕ × ℕ × ℕ}
    (hi : i ∈ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)) :
    cellBox N i ⊆ bigBox := by
  simp only [Finset.mem_product, Finset.mem_range] at hi
  obtain ⟨h1, h2, h3⟩ := hi
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e1 : ((i.1 : ℝ) + 1) ≤ N := by exact_mod_cast (show i.1 + 1 ≤ N by omega)
  have e2 : ((i.2.1 : ℝ) + 1) ≤ N := by exact_mod_cast (show i.2.1 + 1 ≤ N by omega)
  have e3 : ((i.2.2 : ℝ) + 1) ≤ N := by exact_mod_cast (show i.2.2 + 1 ≤ N by omega)
  intro q hq
  simp only [cellBox, bigBox, Set.mem_prod, Set.mem_Icc] at hq ⊢
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hq
  have f1 : 15 * ((i.1 : ℝ) + 1) / N ≤ 15 := by rw [div_le_iff₀ hN]; linarith
  have f2 : ((i.2.1 : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
  have f3 : ((i.2.2 : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
  have g1 : 0 ≤ 15 * (i.1 : ℝ) / N := by positivity
  have g2 : 0 ≤ (i.2.1 : ℝ) / N := by positivity
  have g3 : 0 ≤ (i.2.2 : ℝ) / N := by positivity
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem mixed_eq_of_inter_eq (N : ℕ) {Ω Ω' : Set (ℝ × ℝ × ℝ)} (h : Ω ∩ bigBox = Ω' ∩ bigBox) :
    mixedCells N Ω = mixedCells N Ω' := by
  unfold mixedCells
  apply Finset.filter_congr
  intro i hi
  have hsub := G12_cellBox_subset N hi
  have key : ∀ q ∈ cellBox N i, (q ∈ Ω ↔ q ∈ Ω') := by
    intro q hq
    have hb := hsub hq
    constructor
    · intro hΩ
      have h' : q ∈ Ω ∩ bigBox := ⟨hΩ, hb⟩
      rw [h] at h'
      exact h'.1
    · intro hΩ
      have h' : q ∈ Ω' ∩ bigBox := ⟨hΩ, hb⟩
      rw [← h] at h'
      exact h'.1
  have e1 : cellBox N i ∩ Ω = cellBox N i ∩ Ω' := by
    ext q
    constructor
    · rintro ⟨hc, hq⟩
      exact ⟨hc, (key q hc).1 hq⟩
    · rintro ⟨hc, hq⟩
      exact ⟨hc, (key q hc).2 hq⟩
  have e2 : cellBox N i \ Ω = cellBox N i \ Ω' := by
    ext q
    constructor
    · rintro ⟨hc, hq⟩
      exact ⟨hc, fun h' => hq ((key q hc).2 h')⟩
    · rintro ⟨hc, hq⟩
      exact ⟨hc, fun h' => hq ((key q hc).1 h')⟩
  rw [e1, e2]

theorem mixed_inter_le (N : ℕ) (Ω₁ Ω₂ : Set (ℝ × ℝ × ℝ)) :
    (mixedCells N (Ω₁ ∩ Ω₂)).card ≤ (mixedCells N Ω₁).card + (mixedCells N Ω₂).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [mixedCells, Finset.mem_filter, Finset.mem_union] at hi ⊢
  obtain ⟨hr, ⟨q, hq, hq1, hq2⟩, ⟨q', hq', hq'n⟩⟩ := hi
  by_cases h1 : q' ∈ Ω₁
  · right
    exact ⟨hr, ⟨q, hq, hq2⟩, ⟨q', hq', fun h2 => hq'n ⟨h1, h2⟩⟩⟩
  · left
    exact ⟨hr, ⟨q, hq, hq1⟩, ⟨q', hq', h1⟩⟩

theorem mixed_iInter_le (N : ℕ) {ι : Type*} (s : Finset ι) (Ω : ι → Set (ℝ × ℝ × ℝ)) :
    (mixedCells N {q | ∀ i ∈ s, q ∈ Ω i}).card ≤ ∑ i ∈ s, (mixedCells N (Ω i)).card := by
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro c hc
  simp only [mixedCells, Finset.mem_filter, Finset.mem_biUnion] at hc ⊢
  obtain ⟨hr, ⟨q, hq, hqa⟩, ⟨q', hq', hq'n⟩⟩ := hc
  have hqa' : ∀ i ∈ s, q ∈ Ω i := hqa
  have hq'n' : ¬ ∀ i ∈ s, q' ∈ Ω i := hq'n
  push_neg at hq'n'
  obtain ⟨i, hi, hni⟩ := hq'n'
  exact ⟨i, hi, hr, ⟨q, hq, hqa' i hi⟩, ⟨q', hq', hni⟩⟩

theorem mixed_rOnly (N : ℕ) (G : Set ℝ) :
    (mixedCells N {q : ℝ × ℝ × ℝ | q.2.2 ∈ G}).card = N ^ 2 * (mixed1D N G).card := by
  have e : mixedCells N {q : ℝ × ℝ × ℝ | q.2.2 ∈ G} =
      Finset.range N ×ˢ (Finset.range N ×ˢ mixed1D N G) := by
    ext i
    obtain ⟨a, b, c⟩ := i
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have ha : (1 + 15 * (a : ℝ) / N) ≤ 1 + 15 * ((a : ℝ) + 1) / N := by
      have : 15 * (a : ℝ) / N ≤ 15 * ((a : ℝ) + 1) / N :=
        div_le_div_of_nonneg_right (by linarith) hN0
      linarith
    have hb : (1 + (b : ℝ) / N) ≤ 1 + ((b : ℝ) + 1) / N := by
      have : (b : ℝ) / N ≤ ((b : ℝ) + 1) / N :=
        div_le_div_of_nonneg_right (by linarith) hN0
      linarith
    have k1 : (cellBox N (a, b, c) ∩ {q : ℝ × ℝ × ℝ | q.2.2 ∈ G}).Nonempty ↔
        (Set.Icc ((c : ℝ) / N) (((c : ℝ) + 1) / N) ∩ G).Nonempty := by
      constructor
      · rintro ⟨q, hq, hG⟩
        exact ⟨q.2.2, hq.2.2, hG⟩
      · rintro ⟨r, hr, hG⟩
        exact ⟨(1 + 15 * (a : ℝ) / N, 1 + (b : ℝ) / N, r),
          ⟨⟨le_refl _, ha⟩, ⟨le_refl _, hb⟩, hr⟩, hG⟩
    have k2 : (cellBox N (a, b, c) \ {q : ℝ × ℝ × ℝ | q.2.2 ∈ G}).Nonempty ↔
        (Set.Icc ((c : ℝ) / N) (((c : ℝ) + 1) / N) \ G).Nonempty := by
      constructor
      · rintro ⟨q, hq, hG⟩
        exact ⟨q.2.2, hq.2.2, hG⟩
      · rintro ⟨r, hr, hG⟩
        exact ⟨(1 + 15 * (a : ℝ) / N, 1 + (b : ℝ) / N, r),
          ⟨⟨le_refl _, ha⟩, ⟨le_refl _, hb⟩, hr⟩, hG⟩
    simp only [mixedCells, mixed1D, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rw [k1, k2]
    tauto
  rw [e, Finset.card_product, Finset.card_product, Finset.card_range]
  ring

theorem mixed1D_le_breakpoints (N : ℕ) (G : Set ℝ) (Bk : Finset ℝ)
    (hBk : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → (∀ b ∈ Bk, b < x ∨ y < b) → (x ∈ G ↔ y ∈ G)) :
    (mixed1D N G).card ≤ 2 * Bk.card := by
  have hsub : mixed1D N G ⊆
      Bk.biUnion (fun b => ({⌊b * (N : ℝ)⌋₊, ⌊b * (N : ℝ)⌋₊ - 1} : Finset ℕ)) := by
    intro i hi
    simp only [mixed1D, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiN, ⟨x, ⟨hx1, hx2⟩, hxG⟩, ⟨y, ⟨hy1, hy2⟩, hyG⟩⟩ := hi
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hiN' : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    have h0 : 0 ≤ (i : ℝ) / N := by positivity
    have h1 : ((i : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
    have hex : ∃ b ∈ Bk, min x y ≤ b ∧ b ≤ max x y := by
      by_contra hcon
      push_neg at hcon
      have hG := hBk (min x y) (max x y) (le_trans h0 (le_min hx1 hy1)) min_le_max
        (le_trans (max_le hx2 hy2) h1) (fun b hb => by
          by_cases hb1 : min x y ≤ b
          · exact Or.inr (hcon b hb hb1)
          · exact Or.inl (not_le.mp hb1))
      rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy, max_eq_right hxy] at hG
        exact hyG (hG.1 hxG)
      · rw [min_eq_right hxy, max_eq_left hxy] at hG
        exact hyG (hG.2 hxG)
    obtain ⟨b, hb, hb1, hb2⟩ := hex
    have hbl : (i : ℝ) / N ≤ b := le_trans (le_min hx1 hy1) hb1
    have hbu : b ≤ ((i : ℝ) + 1) / N := le_trans hb2 (max_le hx2 hy2)
    rw [div_le_iff₀ hN] at hbl
    rw [le_div_iff₀ hN] at hbu
    have hb0 : 0 ≤ b * N := le_trans (Nat.cast_nonneg i) hbl
    have f1 : i ≤ ⌊b * (N : ℝ)⌋₊ := Nat.le_floor hbl
    have f2 : (⌊b * (N : ℝ)⌋₊ : ℝ) ≤ b * N := Nat.floor_le hb0
    have f3 : ⌊b * (N : ℝ)⌋₊ ≤ i + 1 := by
      have h' : (⌊b * (N : ℝ)⌋₊ : ℝ) ≤ (i : ℝ) + 1 := le_trans f2 hbu
      exact_mod_cast h'
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨b, hb, ?_⟩
    omega
  calc (mixed1D N G).card
      ≤ (Bk.biUnion (fun b => ({⌊b * (N : ℝ)⌋₊, ⌊b * (N : ℝ)⌋₊ - 1} : Finset ℕ))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b ∈ Bk, ({⌊b * (N : ℝ)⌋₊, ⌊b * (N : ℝ)⌋₊ - 1} : Finset ℕ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ Bk, 2 := Finset.sum_le_sum (fun b _ => Finset.card_le_two)
    _ = 2 * Bk.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem Region_inter_bigBox (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Region P γ ∩ bigBox =
      {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
        q ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2}} ∩ bigBox := by
  ext q
  constructor
  · rintro ⟨hR, hb⟩
    exact ⟨fun j _ => ⟨(hR j).1, fun _ => (hR j).2⟩, hb⟩
  · rintro ⟨hR, hb⟩
    refine ⟨fun j => ⟨(hR j (Finset.mem_univ _)).1, (hR j (Finset.mem_univ _)).2 ?_⟩, hb⟩
    have hbox := (hR j (Finset.mem_univ _)).1
    obtain ⟨h1, -, -, -⟩ := hbox
    obtain ⟨⟨hq1, hq16⟩, -⟩ := hb
    by_contra hlt
    push_neg at hlt
    nlinarith

/-! ## G13. Mixed cells of a sheared box -/

theorem G13_count1D (N : ℕ) (f : ℕ → ℝ) (u₀ σ β δ : ℝ) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hf : ∀ i, f i = u₀ + (i : ℝ) * σ) :
    (((Finset.range N).filter (fun i => |f i - β| ≤ δ)).card : ℝ) ≤ 2 * δ / σ + 1 := by
  set S := (Finset.range N).filter (fun i => |f i - β| ≤ δ) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  · have hm := S.min'_mem h
    have hM := S.max'_mem h
    have hsub : S ⊆ Finset.Icc (S.min' h) (S.max' h) := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hle : S.min' h ≤ S.max' h := S.min'_le _ hM
    have hcardR : (S.card : ℝ) ≤ ((S.max' h : ℕ) : ℝ) - ((S.min' h : ℕ) : ℝ) + 1 := by
      have : (S.card : ℝ) ≤ ((S.max' h + 1 - S.min' h : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
      linarith
    have h1 := (Finset.mem_filter.mp hm).2
    have h2 := (Finset.mem_filter.mp hM).2
    rw [hf] at h1 h2
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    have hdiff : (((S.max' h : ℕ) : ℝ) - ((S.min' h : ℕ) : ℝ)) * σ ≤ 2 * δ := by
      linarith [a1.1, a1.2, a2.1, a2.2]
    have : ((S.max' h : ℕ) : ℝ) - ((S.min' h : ℕ) : ℝ) ≤ 2 * δ / σ := by
      rw [le_div_iff₀ hσ]; exact hdiff
    linarith

theorem G13_card_image_filter (N : ℕ) (f : ℕ → ℝ) (e : ℕ → ℕ × ℕ × ℕ) (u₀ σ β δ : ℝ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ) (hf : ∀ i, f i = u₀ + (i : ℝ) * σ) :
    ((((Finset.range N).filter (fun i => |f i - β| ≤ δ)).image e).card : ℝ) ≤ 2 * δ / σ + 1 :=
  le_trans (by exact_mod_cast Finset.card_image_le) (G13_count1D N f u₀ σ β δ hσ hδ hf)

theorem G13_card_biUnion {T : Finset (ℕ × ℕ)} {g : ℕ × ℕ → Finset (ℕ × ℕ × ℕ)} {B X : ℝ}
    (hB : ∀ p ∈ T, ((g p).card : ℝ) ≤ B) (hB0 : 0 ≤ B) (hT : (T.card : ℝ) ≤ X) :
    ((T.biUnion g).card : ℝ) ≤ X * B := by
  calc ((T.biUnion g).card : ℝ) ≤ ((∑ p ∈ T, (g p).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ p ∈ T, ((g p).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _p ∈ T, B := Finset.sum_le_sum hB
    _ = T.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ X * B := mul_le_mul_of_nonneg_right hT hB0

theorem G13_card_filter_sq (N : ℕ) (pr : ℕ × ℕ → Prop) [DecidablePred pr] :
    ((((Finset.range N ×ˢ Finset.range N).filter pr).card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
  have : ((Finset.range N ×ˢ Finset.range N).filter pr).card ≤ N * N := by
    calc ((Finset.range N ×ˢ Finset.range N).filter pr).card
        ≤ (Finset.range N ×ˢ Finset.range N).card := Finset.card_filter_le _ _
      _ = N * N := by rw [Finset.card_product, Finset.card_range]
  calc ((((Finset.range N ×ˢ Finset.range N).filter pr).card : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = (N : ℝ) ^ 2 := by push_cast; ring

/-- cells whose corner has `F₁` within `δ` of `β`, indexed by `(i₂, i₃)` -/
noncomputable def G13_U1 (N : ℕ) (w : ℤ × ℤ) (δ β : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ => (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ))).biUnion
    (fun p => ((Finset.range N).filter (fun j : ℕ =>
        |(1 + 15 * (j : ℝ) / N) * ((w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ)) - β| ≤ δ)).image
      (fun j => (j, p.1, p.2)))

/-- cells whose corner has `F₂` within `δ` of `β`, indexed by `(i₁, i₃)` -/
noncomputable def G13_U2 (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (δ β : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ => (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ))).biUnion
    (fun p => ((Finset.range N).filter (fun j : ℕ =>
        |(1 + (j : ℝ) / N) * ((w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ)) -
          (a / (b * (1 + 15 * (p.1 : ℝ) / N))) * (w.2 : ℝ) - β| ≤ δ)).image
      (fun j => (p.1, j, p.2)))

theorem G13_U1_card (N : ℕ) (w : ℤ × ℤ) (W β : ℝ) (hW : 0 ≤ W) (hN : (0 : ℝ) < N) :
    ((G13_U1 N w (46 * W / N) β).card : ℝ) ≤ (N : ℝ) ^ 2 * (200 * W + 1) := by
  unfold G13_U1
  refine G13_card_biUnion ?_ (by positivity) (G13_card_filter_sq N _)
  intro p hp
  have hl : (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ) := (Finset.mem_filter.mp hp).2
  set l0 := (w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ) with hl0
  have hσ : 0 < 15 * l0 / N := div_pos (by linarith) hN
  refine le_trans (G13_card_image_filter N (fun j : ℕ => (1 + 15 * (j : ℝ) / N) * l0) _ l0
    (15 * l0 / N) β (46 * W / N) hσ (by positivity) (fun j => by ring)) ?_
  have h92 : 92 * W ≤ 3000 * W * l0 := by nlinarith
  have : 2 * (46 * W / N) / (15 * l0 / N) ≤ 200 * W := by
    rw [div_le_iff₀ hσ]
    calc 2 * (46 * W / N) = (92 * W) / N := by ring
      _ ≤ (3000 * W * l0) / N := div_le_div_of_nonneg_right h92 hN.le
      _ = 200 * W * (15 * l0 / N) := by ring
  linarith

theorem G13_U2_card (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (W β : ℝ) (hW : 0 ≤ W) (hN : (0 : ℝ) < N) :
    ((G13_U2 N a b w (46 * W / N) β).card : ℝ) ≤ (N : ℝ) ^ 2 * (3000 * W + 1) := by
  unfold G13_U2
  refine G13_card_biUnion ?_ (by positivity) (G13_card_filter_sq N _)
  intro p hp
  have hl : (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ) := (Finset.mem_filter.mp hp).2
  set l0 := (w.1 : ℝ) + ((p.2 : ℝ) / N) * (w.2 : ℝ) with hl0
  have hσ : 0 < l0 / N := div_pos (by linarith) hN
  refine le_trans (G13_card_image_filter N
    (fun j : ℕ => (1 + (j : ℝ) / N) * l0 - (a / (b * (1 + 15 * (p.1 : ℝ) / N))) * (w.2 : ℝ)) _
    (l0 - (a / (b * (1 + 15 * (p.1 : ℝ) / N))) * (w.2 : ℝ))
    (l0 / N) β (46 * W / N) hσ (by positivity) (fun j => by ring)) ?_
  have h92 : 92 * W ≤ 3000 * W * l0 := by nlinarith
  have : 2 * (46 * W / N) / (l0 / N) ≤ 3000 * W := by
    rw [div_le_iff₀ hσ]
    calc 2 * (46 * W / N) = (92 * W) / N := by ring
      _ ≤ (3000 * W * l0) / N := div_le_div_of_nonneg_right h92 hN.le
      _ = 3000 * W * (l0 / N) := by ring
  linarith

theorem G13_cell_bounds (N : ℕ) (hN : (0 : ℝ) < N) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N)
    (hi2 : i.2.1 < N) (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) :
    1 + 15 * (i.1 : ℝ) / N ≤ q.1 ∧ q.1 ≤ 1 + 15 * (i.1 : ℝ) / N + 15 / N ∧ q.1 ≤ 16 ∧
    1 ≤ 1 + 15 * (i.1 : ℝ) / N ∧ 1 + 15 * (i.1 : ℝ) / N ≤ 16 ∧
    1 + (i.2.1 : ℝ) / N ≤ q.2.1 ∧ q.2.1 ≤ 1 + (i.2.1 : ℝ) / N + 1 / N ∧
    1 ≤ 1 + (i.2.1 : ℝ) / N ∧ 1 + (i.2.1 : ℝ) / N ≤ 2 ∧
    (i.2.2 : ℝ) / N ≤ q.2.2 ∧ q.2.2 ≤ (i.2.2 : ℝ) / N + 1 / N ∧ 0 ≤ (i.2.2 : ℝ) / N ∧
    q.2.2 ≤ 1 := by
  simp only [cellBox, Set.mem_prod, Set.mem_Icc] at hq
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hq
  have e1 : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi1
  have e2 : (i.2.1 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi2
  have e3 : (i.2.2 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi3
  have r1 : 1 + 15 * ((i.1 : ℝ) + 1) / N = 1 + 15 * (i.1 : ℝ) / N + 15 / N := by ring
  have r2 : 1 + ((i.2.1 : ℝ) + 1) / N = 1 + (i.2.1 : ℝ) / N + 1 / N := by ring
  have r3 : ((i.2.2 : ℝ) + 1) / N = (i.2.2 : ℝ) / N + 1 / N := by ring
  have f1 : 15 * ((i.1 : ℝ) + 1) / N ≤ 15 := by rw [div_le_iff₀ hN]; linarith
  have f2 : ((i.2.1 : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
  have f3 : ((i.2.2 : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
  have g1 : 0 ≤ 15 * (i.1 : ℝ) / N := by positivity
  have g2 : 0 ≤ (i.2.1 : ℝ) / N := by positivity
  have g3 : 0 ≤ (i.2.2 : ℝ) / N := by positivity
  have k1 : 0 ≤ 15 / (N : ℝ) := by positivity
  have k2 : 0 ≤ 1 / (N : ℝ) := by positivity
  refine ⟨h1, by linarith, by linarith, by linarith, by linarith, h3, by linarith, by linarith,
    by linarith, h5, by linarith, g3, by linarith⟩

theorem G13_F1_close (w : ℤ × ℤ) (W : ℝ) (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : (0 : ℝ) < N) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) :
    |q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) -
      (1 + 15 * (i.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ))| ≤ 46 * W / N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    G13_cell_bounds N hN i hi1 hi2 hi3 q hq
  set s0 := 1 + 15 * (i.1 : ℝ) / N with hs0
  set r0 := (i.2.2 : ℝ) / N with hr0
  have hl : |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ 2 * W := by
    calc |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ |(w.1 : ℝ)| + |q.2.2| * |(w.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ W + 1 * W := by
          gcongr
          rw [abs_of_nonneg (by linarith)]; exact h13
      _ = 2 * W := by ring
  have hds : |q.1 - s0| ≤ 15 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have hdr : |q.2.2 - r0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have hs0' : |s0| ≤ 16 := by rw [abs_of_nonneg (by linarith)]; linarith
  have key : q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - s0 * ((w.1 : ℝ) + r0 * (w.2 : ℝ)) =
      (q.1 - s0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + s0 * ((q.2.2 - r0) * (w.2 : ℝ)) := by ring
  rw [key]
  calc _ ≤ |(q.1 - s0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ))| + |s0 * ((q.2.2 - r0) * (w.2 : ℝ))| :=
        abs_add_le _ _
    _ = |q.1 - s0| * |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| + |s0| * (|q.2.2 - r0| * |(w.2 : ℝ)|) := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ 15 / N * (2 * W) + 16 * (1 / N * W) := by gcongr
    _ = 46 * W / N := by ring

theorem G13_F2_close (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : (0 : ℝ) < N) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) :
    |(q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)) -
      ((1 + (i.2.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) -
        (a / (b * (1 + 15 * (i.1 : ℝ) / N))) * (w.2 : ℝ))| ≤ 46 * W / N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    G13_cell_bounds N hN i hi1 hi2 hi3 q hq
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  set s0 := 1 + 15 * (i.1 : ℝ) / N with hs0
  set t0 := 1 + (i.2.1 : ℝ) / N with ht0
  set r0 := (i.2.2 : ℝ) / N with hr0
  have hl : |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ 2 * W := by
    calc |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ |(w.1 : ℝ)| + |q.2.2| * |(w.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ W + 1 * W := by
          gcongr
          rw [abs_of_nonneg (by linarith)]; exact h13
      _ = 2 * W := by ring
  have hdt : |q.2.1 - t0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have hdr : |q.2.2 - r0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have ht0' : |t0| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hK : |a / b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha hb.le)]; exact div_le_one_of_le₀ hab hb.le
  have hq1pos : 0 < q.1 := by linarith
  have hs0pos : 0 < s0 := by linarith
  have hinv : |1 / q.1 - 1 / s0| ≤ 15 / N := by
    rw [div_sub_div _ _ hq1pos.ne' hs0pos.ne', abs_div, abs_of_pos (mul_pos hq1pos hs0pos),
      div_le_iff₀ (mul_pos hq1pos hs0pos)]
    have hh : |1 * s0 - q.1 * 1| ≤ 15 / N := by
      rw [abs_le]; constructor <;> linarith
    have h1le : 1 ≤ q.1 * s0 := by nlinarith
    calc |1 * s0 - q.1 * 1| ≤ 15 / N := hh
      _ = 15 / N * 1 := by ring
      _ ≤ 15 / N * (q.1 * s0) := by gcongr
  clear_value s0 t0 r0
  have key : (q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)) -
      (t0 * ((w.1 : ℝ) + r0 * (w.2 : ℝ)) - (a / (b * s0)) * (w.2 : ℝ)) =
      ((q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + t0 * ((q.2.2 - r0) * (w.2 : ℝ))) -
        (a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ)) := by ring
  rw [key]
  calc _ ≤ |(q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + t0 * ((q.2.2 - r0) * (w.2 : ℝ))| +
        |(a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ))| := abs_sub _ _
    _ ≤ (|(q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ))| + |t0 * ((q.2.2 - r0) * (w.2 : ℝ))|) +
        |(a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ))| := by gcongr; exact abs_add_le _ _
    _ = (|q.2.1 - t0| * |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| + |t0| * (|q.2.2 - r0| * |(w.2 : ℝ)|)) +
        |a / b| * (|1 / q.1 - 1 / s0| * |(w.2 : ℝ)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ (1 / N * (2 * W) + 2 * (1 / N * W)) + 1 * (15 / N * W) := by gcongr
    _ = 19 * W / N := by ring
    _ ≤ 46 * W / N := by gcongr; norm_num

theorem G13_l0_ge (a b : ℝ) (w : ℤ × ℤ) (W : ℝ) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ)
    (hN : 32 * W + 32 ≤ (N : ℝ)) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) (hqb : q ∈ boxSet a b w) :
    (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw2
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    G13_cell_bounds N hNpos i hi1 hi2 hi3 q hq
  have hb1 : 1 ≤ q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) := hqb.1
  have hq1pos : 0 < q.1 := by linarith
  have hl : 1 / 16 ≤ (w.1 : ℝ) + q.2.2 * (w.2 : ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hdr : |q.2.2 - (i.2.2 : ℝ) / N| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have hd : |(q.2.2 - (i.2.2 : ℝ) / N) * (w.2 : ℝ)| ≤ 1 / N * W := by
    rw [abs_mul]; gcongr
  have hWN : 1 / (N : ℝ) * W ≤ 1 / 32 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]; linarith
  have := (abs_le.mp hd).2
  nlinarith

theorem G13_mem (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ) (hN : 32 * W + 32 ≤ (N : ℝ))
    (i : ℕ × ℕ × ℕ) (hi : i ∈ mixedCells N (boxSet a b w)) :
    i ∈ (G13_U1 N w (46 * W / N) 1 ∪ G13_U1 N w (46 * W / N) 16) ∪
      (G13_U2 N a b w (46 * W / N) 1 ∪ G13_U2 N a b w (46 * W / N) 2) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  unfold mixedCells at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range] at hi
  obtain ⟨⟨hi1, hi2, hi3⟩, ⟨q1, hq1c, hq1b⟩, ⟨q2, hq2c, hq2b⟩⟩ := hi
  have c11 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q1 hq1c
  have c12 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q2 hq2c
  have c21 := G13_F2_close a b ha hb hab w W hw1 hw2 N hNpos i hi1 hi2 hi3 q1 hq1c
  have c22 := G13_F2_close a b ha hb hab w W hw1 hw2 N hNpos i hi1 hi2 hi3 q2 hq2c
  have hl0 := G13_l0_ge a b w W hw2 N hN i hi1 hi2 hi3 q1 hq1c hq1b
  have mem1 : ∀ β : ℝ, |(1 + 15 * (i.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) - β|
      ≤ 46 * W / N → i ∈ G13_U1 N w (46 * W / N) β := by
    intro β hβ
    unfold G13_U1
    rw [Finset.mem_biUnion]
    refine ⟨(i.2.1, i.2.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi2, hi3⟩, hl0⟩
    · rw [Finset.mem_image]
      refine ⟨i.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi1, hβ⟩
  have mem2 : ∀ β : ℝ, |(1 + (i.2.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) -
        (a / (b * (1 + 15 * (i.1 : ℝ) / N))) * (w.2 : ℝ) - β|
      ≤ 46 * W / N → i ∈ G13_U2 N a b w (46 * W / N) β := by
    intro β hβ
    unfold G13_U2
    rw [Finset.mem_biUnion]
    refine ⟨(i.1, i.2.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi1, hi3⟩, hl0⟩
    · rw [Finset.mem_image]
      refine ⟨i.2.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi2, hβ⟩
  simp only [boxSet, Set.mem_ofPred_eq] at hq1b hq2b
  obtain ⟨b1, b2, b3, b4⟩ := hq1b
  have a11 := abs_le.mp c11
  have a12 := abs_le.mp c12
  have a21 := abs_le.mp c21
  have a22 := abs_le.mp c22
  rw [not_and_or, not_and_or, not_and_or] at hq2b
  rcases hq2b with e | e | e | e
  · rw [not_le] at e
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (mem1 1 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (mem1 16 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (mem2 1 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (mem2 2 ?_))
    rw [abs_le]; constructor <;> linarith

theorem mixed_boxSet_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ) (hN : 32 * W + 32 ≤ (N : ℝ)) :
    ((mixedCells N (boxSet a b w)).card : ℝ) ≤ (N : ℝ) ^ 2 * (10000 * (W + 1)) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  have hsub : mixedCells N (boxSet a b w) ⊆
      (G13_U1 N w (46 * W / N) 1 ∪ G13_U1 N w (46 * W / N) 16) ∪
        (G13_U2 N a b w (46 * W / N) 1 ∪ G13_U2 N a b w (46 * W / N) 2) :=
    fun i hi => G13_mem a b ha hb hab w W hw1 hw2 N hN i hi
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hcR : ((mixedCells N (boxSet a b w)).card : ℝ) ≤
      ((G13_U1 N w (46 * W / N) 1).card : ℝ) + ((G13_U1 N w (46 * W / N) 16).card : ℝ) +
        (((G13_U2 N a b w (46 * W / N) 1).card : ℝ) +
          ((G13_U2 N a b w (46 * W / N) 2).card : ℝ)) := by
    exact_mod_cast hc
  have u1 := G13_U1_card N w W 1 hW hNpos
  have u2 := G13_U1_card N w W 16 hW hNpos
  have u3 := G13_U2_card N a b w W 1 hW hNpos
  have u4 := G13_U2_card N a b w W 2 hW hNpos
  have hsq : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hW]

/-! ## G14. Breakpoints of the goodState condition along r̃ -/

theorem G14_continuous_distInt : Continuous distInt := by
  have h : distInt = fun u : ℝ => ‖(u : UnitAddCircle)‖ := by
    funext u
    rw [UnitAddCircle.norm_eq]
    rfl
  rw [h]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

theorem G14_r_rel_sub (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (r r' : ℝ)
    (h1 : (w.1 : ℝ) + r * (w.2 : ℝ) ≠ 0) (h2 : (w.1 : ℝ) + r' * (w.2 : ℝ) ≠ 0) :
    r_rel w r - r_rel w r' =
      (r - r') / (((w.1 : ℝ) + r * (w.2 : ℝ)) * ((w.1 : ℝ) + r' * (w.2 : ℝ))) := by
  have hb : (w.1 : ℝ) * (Int.gcdA w.1 w.2 : ℝ) + (w.2 : ℝ) * (Int.gcdB w.1 w.2 : ℝ) = 1 := by
    have h := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hw] at h
    exact_mod_cast h.symm
  unfold r_rel
  rw [div_sub_div _ _ h1 h2]
  congr 1
  linear_combination (r - r') * hb

theorem G14_r_rel_bound (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (r r' : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hl : 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ))
    (h0' : 0 ≤ r') (h1' : r' ≤ 1) (hl' : 1 / 16 ≤ (w.1 : ℝ) + r' * (w.2 : ℝ)) :
    |r_rel w r - r_rel w r'| ≤ 256 := by
  have hp : 0 < ((w.1 : ℝ) + r * (w.2 : ℝ)) * ((w.1 : ℝ) + r' * (w.2 : ℝ)) :=
    mul_pos (by linarith) (by linarith)
  have hp' : 1 / 256 ≤ ((w.1 : ℝ) + r * (w.2 : ℝ)) * ((w.1 : ℝ) + r' * (w.2 : ℝ)) := by
    nlinarith
  rw [G14_r_rel_sub w hw r r' (by linarith) (by linarith), abs_div, abs_of_pos hp,
    div_le_iff₀ hp]
  have hd : |r - r'| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  nlinarith

theorem G14_injOn (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) :
    Set.InjOn (r_rel w) {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ)} := by
  intro r hr r' hr' h
  have hs := G14_r_rel_sub w hw r r' (by linarith [hr.2.2]) (by linarith [hr'.2.2])
  rw [h, sub_self] at hs
  have hp : 0 < ((w.1 : ℝ) + r * (w.2 : ℝ)) * ((w.1 : ℝ) + r' * (w.2 : ℝ)) :=
    mul_pos (by linarith [hr.2.2]) (by linarith [hr'.2.2])
  have := (div_eq_zero_iff.1 hs.symm).resolve_right hp.ne'
  linarith

theorem G14_level_finset (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (n : ℤ) (hn : n ≠ 0) (δ : ℝ) :
    ∃ B : Finset ℝ, (B.card : ℝ) ≤ 2 * (512 * |(n : ℝ)| + 3) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) →
        distInt ((n : ℝ) * r_rel w r) = δ → r ∈ B := by
  set I : Set ℝ := {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ)} with hI
  have hinj : Set.InjOn (r_rel w) I := G14_injOn w hw
  by_cases hne : I.Nonempty
  · obtain ⟨r₁, hr₁⟩ := hne
    set m₀ : ℤ := round ((n : ℝ) * r_rel w r₁) with hm₀
    set K : ℤ := 256 * |n| + 1 with hK
    have hK0 : 0 ≤ K := by positivity
    refine ⟨((Finset.Icc (m₀ - K) (m₀ + K)) ×ˢ ({δ, -δ} : Finset ℝ)).image
      (fun p => Function.invFunOn (r_rel w) I (((p.1 : ℝ) + p.2) / (n : ℝ))), ?_, ?_⟩
    · have hc1 : ((Finset.Icc (m₀ - K) (m₀ + K)).card : ℤ) = 2 * K + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
        ring
      have hc1' : ((Finset.Icc (m₀ - K) (m₀ + K)).card : ℝ) = 512 * |(n : ℝ)| + 3 := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) hc1
        simp only [Int.cast_natCast] at h
        rw [h, hK]
        push_cast
        ring
      have hc2 : (({δ, -δ} : Finset ℝ).card : ℝ) ≤ 2 := by
        have h := Finset.card_insert_le δ ({-δ} : Finset ℝ)
        rw [Finset.card_singleton] at h
        exact_mod_cast h
      have hc3 := Finset.card_image_le (s := (Finset.Icc (m₀ - K) (m₀ + K)) ×ˢ ({δ, -δ} : Finset ℝ))
        (f := fun p => Function.invFunOn (r_rel w) I (((p.1 : ℝ) + p.2) / (n : ℝ)))
      rw [Finset.card_product] at hc3
      have hc3' : (((Finset.Icc (m₀ - K) (m₀ + K) ×ˢ ({δ, -δ} : Finset ℝ)).image
          (fun p => Function.invFunOn (r_rel w) I (((p.1 : ℝ) + p.2) / (n : ℝ)))).card : ℝ) ≤
          ((Finset.Icc (m₀ - K) (m₀ + K)).card : ℝ) * (({δ, -δ} : Finset ℝ).card : ℝ) := by
        exact_mod_cast hc3
      rw [hc1'] at hc3'
      have : 0 ≤ 512 * |(n : ℝ)| + 3 := by positivity
      nlinarith
    · intro r h0 h1 hl hd
      have hr : r ∈ I := ⟨h0, h1, hl⟩
      set u : ℝ := (n : ℝ) * r_rel w r with hu
      rw [Finset.mem_image]
      refine ⟨(round u, u - (round u : ℝ)), ?_, ?_⟩
      · rw [Finset.mem_product]
        constructor
        · have hb := G14_r_rel_bound w hw r r₁ h0 h1 hl hr₁.1 hr₁.2.1 hr₁.2.2
          have e1 := abs_sub_round u
          have e2 := abs_sub_round ((n : ℝ) * r_rel w r₁)
          have e3 : |u - (n : ℝ) * r_rel w r₁| ≤ 256 * |(n : ℝ)| := by
            rw [hu, ← mul_sub, abs_mul]
            nlinarith [abs_nonneg (n : ℝ)]
          have e4 : |((round u : ℤ) : ℝ) - (m₀ : ℝ)| ≤ 256 * |(n : ℝ)| + 1 := by
            have := abs_sub_le ((round u : ℤ) : ℝ) u (m₀ : ℝ)
            have := abs_sub_le u ((n : ℝ) * r_rel w r₁) (m₀ : ℝ)
            rw [abs_sub_comm] at e1
            rw [hm₀]
            linarith
          have e5 : |round u - m₀| ≤ K := by
            rw [hK]
            have : ((|round u - m₀| : ℤ) : ℝ) ≤ ((256 * |n| + 1 : ℤ) : ℝ) := by
              push_cast
              exact e4
            exact_mod_cast this
          rw [Finset.mem_Icc]
          constructor <;> linarith [(abs_le.1 e5).1, (abs_le.1 e5).2]
        · unfold distInt at hd
          rcases abs_choice (u - (round u : ℝ)) with h | h
          · rw [h] at hd
            simp [hd]
          · rw [h] at hd
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right
            linarith
      · show Function.invFunOn (r_rel w) I ((((round u : ℤ) : ℝ) + (u - (round u : ℝ))) / (n : ℝ)) = r
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have : (((round u : ℤ) : ℝ) + (u - (round u : ℝ))) / (n : ℝ) = r_rel w r := by
          rw [hu]
          field_simp
          ring
        rw [this]
        exact hinj.leftInvOn_invFunOn hr
  · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
    intro r h0 h1 hl _
    exact absurd ⟨r, h0, h1, hl⟩ hne

theorem G14_ell_iff (w : ℤ × ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : (1 / 16 - (w.1 : ℝ)) / (w.2 : ℝ) < x ∨ y < (1 / 16 - (w.1 : ℝ)) / (w.2 : ℝ)) :
    (1 / 16 ≤ (w.1 : ℝ) + x * (w.2 : ℝ) ↔ 1 / 16 ≤ (w.1 : ℝ) + y * (w.2 : ℝ)) := by
  rcases lt_trichotomy (w.2 : ℝ) 0 with hw | hw | hw
  · have key : ∀ r : ℝ, (1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) ↔
        r ≤ (1 / 16 - (w.1 : ℝ)) / (w.2 : ℝ)) := by
      intro r
      rw [le_div_iff_of_neg hw]
      constructor <;> intro h <;> linarith
    rw [key, key]
    rcases h with h | h <;> constructor <;> intro <;> linarith
  · simp [hw]
  · have key : ∀ r : ℝ, (1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) ↔
        (1 / 16 - (w.1 : ℝ)) / (w.2 : ℝ) ≤ r) := by
      intro r
      rw [div_le_iff₀ hw]
      constructor <;> intro h <;> linarith
    rw [key, key]
    rcases h with h | h <;> constructor <;> intro <;> linarith

theorem G14_ell_between (w : ℤ × ℤ) (x y r : ℝ) (hr : r ∈ Set.Icc x y)
    (hx : 1 / 16 ≤ (w.1 : ℝ) + x * (w.2 : ℝ)) (hy : 1 / 16 ≤ (w.1 : ℝ) + y * (w.2 : ℝ)) :
    1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) := by
  rcases le_total 0 (w.2 : ℝ) with h | h
  · nlinarith [hr.1]
  · nlinarith [hr.2]

theorem G14_testAgree (w : ℤ × ℤ) (x y : ℝ) (hxy : x ≤ y)
    (hx : 1 / 16 ≤ (w.1 : ℝ) + x * (w.2 : ℝ)) (hy : 1 / 16 ≤ (w.1 : ℝ) + y * (w.2 : ℝ))
    (t : ℤ × ℝ) (hne : ∀ r ∈ Set.Icc x y, distInt ((t.1 : ℝ) * r_rel w r) ≠ t.2) :
    testAgree t (r_rel w x) (r_rel w y) := by
  have hf : ContinuousOn (fun r : ℝ => ((-(Int.gcdB w.1 w.2 : ℝ) + r * (Int.gcdA w.1 w.2 : ℝ)) /
      ((w.1 : ℝ) + r * (w.2 : ℝ)))) (Set.Icc x y) := by
    have h1 : ContinuousOn (fun r : ℝ => -(Int.gcdB w.1 w.2 : ℝ) + r * (Int.gcdA w.1 w.2 : ℝ))
        (Set.Icc x y) := (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    have h2 : ContinuousOn (fun r : ℝ => (w.1 : ℝ) + r * (w.2 : ℝ))
        (Set.Icc x y) := (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    have h3 : ∀ r ∈ Set.Icc x y, (fun r : ℝ => (w.1 : ℝ) + r * (w.2 : ℝ)) r ≠ 0 := by
      intro r hr
      have := G14_ell_between w x y r hr hx hy
      show (w.1 : ℝ) + r * (w.2 : ℝ) ≠ 0
      linarith
    exact ContinuousOn.div h1 h2 h3
  have hf2 : ContinuousOn (fun r : ℝ => (t.1 : ℝ) * r_rel w r) (Set.Icc x y) := by
    have e : (fun r : ℝ => (t.1 : ℝ) * r_rel w r) = fun r : ℝ => (t.1 : ℝ) *
        ((-(Int.gcdB w.1 w.2 : ℝ) + r * (Int.gcdA w.1 w.2 : ℝ)) / ((w.1 : ℝ) + r * (w.2 : ℝ))) := by
      funext r
      rw [r_rel]
    rw [e]
    exact ContinuousOn.mul continuousOn_const hf
  have hf3 : ContinuousOn (fun r : ℝ => distInt ((t.1 : ℝ) * r_rel w r)) (Set.Icc x y) :=
    ContinuousOn.comp (g := distInt) G14_continuous_distInt.continuousOn hf2 (Set.mapsTo_univ _ _)
  have hg : ContinuousOn (fun r => distInt ((t.1 : ℝ) * r_rel w r) - t.2) (Set.Icc x y) :=
    ContinuousOn.sub hf3 continuousOn_const
  have hgne : ∀ r ∈ Set.Icc x y, distInt ((t.1 : ℝ) * r_rel w r) - t.2 ≠ 0 := by
    intro r hr h
    exact hne r hr (by linarith)
  have hx' := hgne x ⟨le_rfl, hxy⟩
  have hy' := hgne y ⟨hxy, le_rfl⟩
  have s1 : distInt ((t.1 : ℝ) * r_rel w x) - t.2 < 0 →
      ¬ 0 < distInt ((t.1 : ℝ) * r_rel w y) - t.2 := by
    intro h h'
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxy hg ⟨h.le, h'.le⟩
    exact hgne c hc hc0
  have s2 : 0 < distInt ((t.1 : ℝ) * r_rel w x) - t.2 →
      ¬ distInt ((t.1 : ℝ) * r_rel w y) - t.2 < 0 := by
    intro h h'
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy hg ⟨h'.le, h.le⟩
    exact hgne c hc hc0
  rcases lt_or_gt_of_ne hx' with h1 | h1 <;> rcases lt_or_gt_of_ne hy' with h2 | h2
  · constructor <;> constructor <;> intro <;> linarith
  · exact absurd h2 (s1 h1)
  · exact absurd h2 (s2 h1)
  · constructor <;> constructor <;> intro <;> linarith

theorem breakpoints_goodSet (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (Q : ℝ → Prop)
    (TS : Finset (ℤ × ℝ)) (T₂ : ℝ) (hTS : ∀ x ∈ TS, x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ T₂)
    (hQ : ∀ r r' : ℝ, (∀ x ∈ TS, testAgree x r r') → (Q r ↔ Q r')) :
    ∃ Bk : Finset ℝ, (Bk.card : ℝ) ≤ 1 + (TS.card : ℝ) * (2 * (512 * T₂ + 4)) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → (∀ b ∈ Bk, b < x ∨ y < b) →
        ((1 / 16 ≤ (w.1 : ℝ) + x * (w.2 : ℝ) → Q (r_rel w x)) ↔
          (1 / 16 ≤ (w.1 : ℝ) + y * (w.2 : ℝ) → Q (r_rel w y))) := by
  have hA : ∀ t : ℤ × ℝ, ∃ B : Finset ℝ, t.1 ≠ 0 →
      ((B.card : ℝ) ≤ 2 * (512 * |(t.1 : ℝ)| + 3) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) →
          distInt ((t.1 : ℝ) * r_rel w r) = t.2 → r ∈ B) := by
    intro t
    by_cases ht : t.1 = 0
    · exact ⟨∅, fun h => absurd ht h⟩
    · obtain ⟨B, hB1, hB2⟩ := G14_level_finset w hw t.1 ht t.2
      exact ⟨B, fun _ => ⟨hB1, hB2⟩⟩
  choose Bf hBf using hA
  set rs : ℝ := (1 / 16 - (w.1 : ℝ)) / (w.2 : ℝ) with hrs_def
  refine ⟨insert rs (TS.biUnion Bf), ?_, ?_⟩
  · have h1 : (insert rs (TS.biUnion Bf)).card ≤ (TS.biUnion Bf).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (TS.biUnion Bf).card ≤ ∑ t ∈ TS, (Bf t).card := Finset.card_biUnion_le
    have h3 : ∑ t ∈ TS, ((Bf t).card : ℝ) ≤ ∑ _t ∈ TS, (2 * (512 * T₂ + 4)) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hn, hT⟩ := hTS t ht
      have := (hBf t hn).1
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((insert rs (TS.biUnion Bf)).card : ℝ) ≤ ∑ t ∈ TS, ((Bf t).card : ℝ) + 1 := by
      have := h1.trans (Nat.add_le_add_right h2 1)
      exact_mod_cast this
    linarith
  · intro x y hx0 hxy hy1 hB
    have hrs : rs < x ∨ y < rs := hB rs (Finset.mem_insert_self _ _)
    have hiff := G14_ell_iff w x y hxy hrs
    by_cases hlx : 1 / 16 ≤ (w.1 : ℝ) + x * (w.2 : ℝ)
    · have hly := hiff.1 hlx
      have hagree : ∀ t ∈ TS, testAgree t (r_rel w x) (r_rel w y) := by
        intro t ht
        apply G14_testAgree w x y hxy hlx hly t
        intro r hr hd
        have hn := (hTS t ht).1
        have hl := G14_ell_between w x y r hr hlx hly
        have hmem := (hBf t hn).2 r (by linarith [hr.1]) (by linarith [hr.2]) hl hd
        have := hB r (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, hmem⟩))
        rcases this with h | h <;> linarith [hr.1, hr.2]
      have hQ' := hQ _ _ hagree
      constructor
      · intro h _
        exact hQ'.1 (h hlx)
      · intro h _
        exact hQ'.2 (h hly)
    · have hly : ¬ 1 / 16 ≤ (w.1 : ℝ) + y * (w.2 : ℝ) := fun h => hlx (hiff.2 h)
      constructor
      · intro _ h
        exact absurd h hly
      · intro _ h
        exact absurd h hlx

/-! ## G15. goodState is decided by finitely many distInt tests -/

theorem G15_one_lt_Lg (hP : Hyp P) : (1 : ℝ) < Lg P := by
  have hHreal : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  unfold Lg
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem G15_Ymax_nonneg : 0 ≤ Ymax P := (Real.exp_pos _).le

theorem isProdOn_le (hP : Hyp P) {U : Finset ℕ} (hU : U ⊆ P.Jp) {n : ℕ} (hn : isProdOn P U n) :
    (n : ℝ) ≤ Ymax P := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hJsub : P.Jp ⊆ Finset.range (BB P) := (Finset.mem_powersetCard.mp hP.hJp).1
  have hL : (1 : ℝ) < Lg P := G15_one_lt_Lg P hP
  have hLpos : (0 : ℝ) < Lg P := by linarith
  have hLeps : (0 : ℝ) < Lg P ^ (P.ε / 8) := Real.rpow_pos_of_pos hLpos _
  have hprod_le : ((∏ j ∈ U, f j : ℕ) : ℝ) ≤
      Real.exp ((∑ j ∈ U, 2 * (2 : ℝ) ^ j) * Lg P ^ (P.ε / 8)) := by
    rw [Nat.cast_prod]
    calc ∏ j ∈ U, (f j : ℝ)
        ≤ ∏ j ∈ U, Real.exp (2 * ((2 : ℝ) ^ j * Lg P ^ (P.ε / 8))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => (hf j hj).2.2.2)
      _ = Real.exp (∑ j ∈ U, 2 * ((2 : ℝ) ^ j * Lg P ^ (P.ε / 8))) := (Real.exp_sum _ _).symm
      _ = Real.exp ((∑ j ∈ U, 2 * (2 : ℝ) ^ j) * Lg P ^ (P.ε / 8)) := by
          congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have hsum_le : ∑ j ∈ U, 2 * (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ BB P := by
    have hsub : ∑ j ∈ U, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range (BB P), (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (hU.trans hJsub) fun _ _ _ => by positivity
    have hgeom : ∑ j ∈ Finset.range (BB P), (2 : ℝ) ^ j = (2 : ℝ) ^ BB P - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
    rw [← Finset.mul_sum]
    linarith
  have h2B : (2 : ℝ) ^ BB P ≤ Lg P ^ (1 / 2 - P.ε / 4) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h12 : 0 ≤ 1 / 2 - P.ε / 4 := by linarith [hP.hε1]
    have hlogL0 : 0 ≤ Real.log (Lg P) := Real.log_nonneg hL.le
    have hB : (BB P : ℝ) ≤ (1 / 2 - P.ε / 4) * Real.log (Lg P) / Real.log 2 :=
      Nat.floor_le (by positivity)
    have hlog : (BB P : ℝ) * Real.log 2 ≤ (1 / 2 - P.ε / 4) * Real.log (Lg P) :=
      (le_div_iff₀ hlog2).mp hB
    calc (2 : ℝ) ^ BB P = Real.exp ((BB P : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      _ ≤ Real.exp ((1 / 2 - P.ε / 4) * Real.log (Lg P)) := Real.exp_le_exp.mpr hlog
      _ = Lg P ^ (1 / 2 - P.ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
  refine le_trans hprod_le ?_
  unfold Ymax
  refine Real.exp_le_exp.mpr ?_
  calc (∑ j ∈ U, 2 * (2 : ℝ) ^ j) * Lg P ^ (P.ε / 8)
      ≤ (2 * (2 : ℝ) ^ BB P) * Lg P ^ (P.ε / 8) := mul_le_mul_of_nonneg_right hsum_le hLeps.le
    _ ≤ (2 * Lg P ^ (1 / 2 - P.ε / 4)) * Lg P ^ (P.ε / 8) := by gcongr
    _ = 2 * (Lg P ^ (1 / 2 - P.ε / 4) * Lg P ^ (P.ε / 8)) := by ring
    _ = 2 * Lg P ^ (1 / 2 - P.ε / 8) := by rw [← Real.rpow_add hLpos]; congr 2; ring

noncomputable section

/-- the divisors `b` of `c` used in the first goodState clause -/
def G15_Bset (c : ℕ) : Finset ℕ :=
  c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)

/-- the tests of the first goodState clause -/
def G15_TS1 (c : ℕ) : Finset (ℤ × ℝ) :=
  (G15_Bset P c ×ˢ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊).image
    (fun bl => (((bl.2 * (c / bl.1) : ℕ) : ℤ), (P.Y : ℝ) ^ (-(7 : ℝ) / 10)))

def G15_lam (I : Finset ℕ) : ℝ :=
  if hI : I.Nonempty then (2 : ℝ) ^ I.max' hI * (Lg P) ^ (P.ε / 8) else 0

def G15_Zs (I : Finset ℕ) : Finset ℕ :=
  if hI : I.Nonempty then (Finset.Icc 1 P.H).filter (isProdOn P (I.erase (I.max' hI))) else ∅

def G15_Ts (I : Finset ℕ) : Finset ℕ := (Finset.Icc 1 P.H).filter (isProdOn P (P.Jp \ I))

def G15_Dsub (c : ℕ) : Finset ℕ := (G15_Bset P c).image (fun b => c / b)

/-- the tests of the second goodState clause for one subset `I` -/
def G15_TS2I (c : ℕ) (I : Finset ℕ) : Finset (ℤ × ℝ) :=
  ((((G15_Dsub P c ×ˢ G15_Dsub P c) ×ˢ (G15_Zs P I ×ˢ G15_Zs P I)) ×ˢ G15_Ts P I).filter
      (fun q => q.1.1.1 * q.1.2.1 ≠ q.1.1.2 * q.1.2.2)).image
    (fun q => ((((q.1.1.1 * q.1.2.1 : ℕ) : ℤ) - ((q.1.1.2 * q.1.2.2 : ℕ) : ℤ)) * (q.2 : ℤ),
      100 * Real.exp (-(G15_lam P I))))

def G15_TS2 (c : ℕ) : Finset (ℤ × ℝ) := P.Jp.powerset.biUnion (G15_TS2I P c)

end

theorem G15_floorY_le (hP : Hyp P) : ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ≤ P.Y := by
  apply Nat.floor_le_of_le
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  calc (P.Y : ℝ) ^ ((1 : ℝ) / 5) ≤ (P.Y : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ = P.Y := Real.rpow_one _

theorem G15_Bset_card (c : ℕ) : (G15_Bset P c).card ≤ c :=
  (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self c)

theorem G15_Dsub_card_le (c : ℕ) : (G15_Dsub P c).card ≤ c :=
  Finset.card_image_le.trans (G15_Bset_card P c)

theorem G15_filter_card (hP : Hyp P) {U : Finset ℕ} (hU : U ⊆ P.Jp) :
    (((Finset.Icc 1 P.H).filter (isProdOn P U)).card : ℝ) ≤ Ymax P := by
  have hsub : (Finset.Icc 1 P.H).filter (isProdOn P U) ⊆ Finset.Icc 1 ⌊Ymax P⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, Nat.le_floor (isProdOn_le P hP hU hn.2)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : ((⌊Ymax P⌋₊ : ℕ) : ℝ) ≤ Ymax P := Nat.floor_le (G15_Ymax_nonneg P)
  have h3 : (((Finset.Icc 1 P.H).filter (isProdOn P U)).card : ℝ) ≤ ((⌊Ymax P⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

theorem G15_Zs_card (hP : Hyp P) {I : Finset ℕ} (hI : I ⊆ P.Jp) :
    ((G15_Zs P I).card : ℝ) ≤ Ymax P := by
  unfold G15_Zs
  split_ifs with hne
  · exact G15_filter_card P hP ((Finset.erase_subset _ _).trans hI)
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact G15_Ymax_nonneg P

theorem G15_Ts_card (hP : Hyp P) (I : Finset ℕ) : ((G15_Ts P I).card : ℝ) ≤ Ymax P :=
  G15_filter_card P hP Finset.sdiff_subset

theorem G15_TS1_card (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS1 P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by
  have h : (G15_TS1 P c).card ≤ (8 * P.D * P.Y) * P.Y := by
    unfold G15_TS1
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul ((G15_Bset_card P c).trans hc8) (G15_floorY_le P hP)
  exact_mod_cast h

theorem G15_TS2I_card (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) :
    ((G15_TS2I P c I).card : ℝ) ≤ (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by
  have h : (G15_TS2I P c I).card ≤ (G15_Dsub P c).card * (G15_Dsub P c).card *
      ((G15_Zs P I).card * (G15_Zs P I).card) * (G15_Ts P I).card := by
    unfold G15_TS2I
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, le_refl]
  have hD : ((G15_Dsub P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by
    exact_mod_cast (G15_Dsub_card_le P c).trans hc8
  have hZ := G15_Zs_card P hP hI
  have hT := G15_Ts_card P hP I
  have hY0 := G15_Ymax_nonneg P
  have hZ' : ((G15_Zs P I).card : ℝ) ≤ Ymax P + 1 := by linarith
  have hT' : ((G15_Ts P I).card : ℝ) ≤ Ymax P + 1 := by linarith
  calc ((G15_TS2I P c I).card : ℝ)
      ≤ ((G15_Dsub P c).card : ℝ) * (G15_Dsub P c).card *
          (((G15_Zs P I).card : ℝ) * (G15_Zs P I).card) * (G15_Ts P I).card := by
        exact_mod_cast h
    _ ≤ (8 * (P.D : ℝ) * (P.Y : ℝ)) * (8 * (P.D : ℝ) * (P.Y : ℝ)) *
          ((Ymax P + 1) * (Ymax P + 1)) * (Ymax P + 1) := by gcongr
    _ = (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by ring

theorem G15_TS2_card (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS2 P c).card : ℝ) ≤ 2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by
  have hcard : P.Jp.card = P.k := (Finset.mem_powersetCard.mp hP.hJp).2
  have h1 : (G15_TS2 P c).card ≤ ∑ I ∈ P.Jp.powerset, (G15_TS2I P c I).card :=
    Finset.card_biUnion_le
  have h2 : ((G15_TS2 P c).card : ℝ) ≤ ∑ I ∈ P.Jp.powerset, ((G15_TS2I P c I).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ I ∈ P.Jp.powerset, ((G15_TS2I P c I).card : ℝ) ≤
      ∑ I ∈ P.Jp.powerset, (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 :=
    Finset.sum_le_sum fun I hI => G15_TS2I_card P hP hc8 (Finset.mem_powerset.mp hI)
  rw [Finset.sum_const, Finset.card_powerset, hcard, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

theorem G15_TS1_bound (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
    (hx : x ∈ G15_TS1 P c) : x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P := by
  unfold G15_TS1 at hx
  obtain ⟨⟨b, l⟩, hbl, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb, hl⟩ := Finset.mem_product.mp hbl
  unfold G15_Bset at hb
  dsimp only at hb hl ⊢
  obtain ⟨-, -, hDb, -⟩ := Finset.mem_filter.mp hb
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
  have hD1 := hP.hD1
  refine ⟨?_, ?_⟩
  · have hpos : 0 < l * (c / b) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hpos.ne'
  · have hle : l * (c / b) ≤ P.Y * (8 * P.D * P.Y) :=
      Nat.mul_le_mul (hl2.trans (G15_floorY_le P hP)) ((Nat.div_le_self c b).trans hc8)
    have hle' : ((l * (c / b) : ℕ) : ℝ) ≤ (P.Y : ℝ) * (8 * (P.D : ℝ) * (P.Y : ℝ)) := by
      exact_mod_cast hle
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    unfold TB2
    have : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2 := by positivity
    linarith

theorem G15_TS2_bound (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
    (hx : x ∈ G15_TS2 P c) : x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P := by
  unfold G15_TS2 at hx
  obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp hx
  have hIJ : I ⊆ P.Jp := Finset.mem_powerset.mp hI
  unfold G15_TS2I at hxI
  obtain ⟨⟨⟨⟨d₁, d₂⟩, ⟨Z₁, Z₂⟩⟩, Tf⟩, hq, rfl⟩ := Finset.mem_image.mp hxI
  obtain ⟨hq, hne⟩ := Finset.mem_filter.mp hq
  simp only [Finset.mem_product] at hq
  obtain ⟨⟨⟨hd₁, hd₂⟩, ⟨hZ₁, hZ₂⟩⟩, hTf⟩ := hq
  dsimp only at hne ⊢
  have hdle : ∀ d ∈ G15_Dsub P c, d ≤ 8 * P.D * P.Y := by
    intro d hd
    unfold G15_Dsub at hd
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.div_le_self c b).trans hc8
  have hZle : ∀ Z ∈ G15_Zs P I, (Z : ℝ) ≤ Ymax P := by
    intro Z hZ
    unfold G15_Zs at hZ
    split_ifs at hZ with hIne
    · exact isProdOn_le P hP ((Finset.erase_subset _ _).trans hIJ) (Finset.mem_filter.mp hZ).2
    · simp at hZ
  unfold G15_Ts at hTf
  obtain ⟨hTf1, hTf2⟩ := Finset.mem_filter.mp hTf
  have hTpos : 1 ≤ Tf := (Finset.mem_Icc.mp hTf1).1
  refine ⟨?_, ?_⟩
  · refine mul_ne_zero ?_ ?_
    · refine sub_ne_zero.mpr ?_
      intro h
      exact hne (by exact_mod_cast h)
    · have : (0 : ℤ) < (Tf : ℤ) := by exact_mod_cast hTpos
      exact this.ne'
  · have hD8 : (0 : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by positivity
    have hY0 := G15_Ymax_nonneg P
    have ha : (d₁ : ℝ) * (Z₁ : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P :=
      mul_le_mul (by exact_mod_cast hdle d₁ hd₁) (hZle Z₁ hZ₁) (Nat.cast_nonneg _) hD8
    have hb : (d₂ : ℝ) * (Z₂ : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P :=
      mul_le_mul (by exact_mod_cast hdle d₂ hd₂) (hZle Z₂ hZ₂) (Nat.cast_nonneg _) hD8
    have ha0 : 0 ≤ (d₁ : ℝ) * (Z₁ : ℝ) := by positivity
    have hb0 : 0 ≤ (d₂ : ℝ) * (Z₂ : ℝ) := by positivity
    have hT : (Tf : ℝ) ≤ Ymax P := isProdOn_le P hP Finset.sdiff_subset hTf2
    have hT0 : (0 : ℝ) ≤ (Tf : ℝ) := Nat.cast_nonneg _
    have habs : |(d₁ : ℝ) * (Z₁ : ℝ) - (d₂ : ℝ) * (Z₂ : ℝ)| ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    push_cast
    rw [abs_mul, abs_of_nonneg hT0]
    have hM0 : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P := by positivity
    have e1 : |(d₁ : ℝ) * (Z₁ : ℝ) - (d₂ : ℝ) * (Z₂ : ℝ)| * (Tf : ℝ) ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P * Ymax P := mul_le_mul habs hT hT0 hM0
    have e2 : 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P * Ymax P) ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD8
    have e3 : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by positivity
    unfold TB2
    linarith

theorem G15_sum_filter_congr (s : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (f : ℕ → ℝ) (e : ℝ) (h : ∀ x ∈ s, (p x ↔ q x)) :
    (∑ x ∈ s.filter p, f x ≤ e) ↔ (∑ x ∈ s.filter q, f x ≤ e) := by
  rw [Finset.filter_congr h]

theorem goodState_tests (hP : Hyp P) {c : ℕ} (hc : c ∈ C_set P) :
    ∃ TS : Finset (ℤ × ℝ), (TS.card : ℝ) ≤ TB1 P ∧
      (∀ x ∈ TS, x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P) ∧
      ∀ r r' : ℝ, (∀ x ∈ TS, testAgree x r r') → (goodState P c r ↔ goodState P c r') := by
  have hc8 : c ≤ 8 * P.D * P.Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
  refine ⟨G15_TS1 P c ∪ G15_TS2 P c, ?_, ?_, ?_⟩
  · have h1 := G15_TS1_card P hP hc8
    have h2 := G15_TS2_card P hP hc8
    have h3 : ((G15_TS1 P c ∪ G15_TS2 P c).card : ℝ) ≤
        ((G15_TS1 P c).card : ℝ) + ((G15_TS2 P c).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (G15_TS1 P c) (G15_TS2 P c)
    unfold TB1
    linarith
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact G15_TS1_bound P hP hc8 hx
    · exact G15_TS2_bound P hP hc8 hx
  · intro r r' hT
    refine and_congr ?_ ?_
    · refine forall₂_congr (fun b hb => forall₂_congr (fun l hl => ?_))
      have hmem : (((l * (c / b) : ℕ) : ℤ), (P.Y : ℝ) ^ (-(7 : ℝ) / 10)) ∈
          G15_TS1 P c ∪ G15_TS2 P c := by
        refine Finset.mem_union_left _ ?_
        unfold G15_TS1
        exact Finset.mem_image.mpr ⟨(b, l), Finset.mem_product.mpr ⟨hb, hl⟩, rfl⟩
      have hx := (hT _ hmem).2
      dsimp only at hx
      rw [Int.cast_natCast, Nat.cast_mul] at hx
      exact hx
    · refine forall₂_congr (fun I hI => forall_congr' (fun hne => ?_))
      dsimp only
      apply G15_sum_filter_congr
      intro Tf hTf
      refine exists_congr (fun d₁ => and_congr_right (fun hd₁ => ?_))
      refine exists_congr (fun d₂ => and_congr_right (fun hd₂ => ?_))
      refine exists_congr (fun Z₁ => and_congr_right (fun hZ₁ => ?_))
      refine exists_congr (fun Z₂ => and_congr_right (fun hZ₂ => ?_))
      refine and_congr_right (fun hne' => ?_)
      have hmem : ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℤ),
          100 * Real.exp (-(G15_lam P I))) ∈ G15_TS1 P c ∪ G15_TS2 P c := by
        refine Finset.mem_union_right _ ?_
        unfold G15_TS2
        refine Finset.mem_biUnion.mpr ⟨I, hI, ?_⟩
        unfold G15_TS2I
        refine Finset.mem_image.mpr ⟨(((d₁, d₂), (Z₁, Z₂)), Tf), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, hne'⟩
        simp only [Finset.mem_product]
        refine ⟨⟨⟨hd₁, hd₂⟩, ⟨?_, ?_⟩⟩, hTf⟩
        · simp only [G15_Zs, hne, ↓reduceDIte]; exact hZ₁
        · simp only [G15_Zs, hne, ↓reduceDIte]; exact hZ₂
      have hx := (hT _ hmem).1
      have hlam : G15_lam P I = (2 : ℝ) ^ I.max' hne * (Lg P) ^ (P.ε / 8) := by
        simp only [G15_lam, hne, ↓reduceDIte]
      dsimp only at hx
      rw [hlam, Int.cast_mul, Int.cast_natCast, Int.cast_sub] at hx
      exact hx

/-! ## G12b. Mixed cells of a loop region (assembly of G12-G15) -/

theorem G12_mixed_j (hP : Hyp P) {w : ℤ × ℤ} {c : ℕ} (hw : w ∈ primW P) (hc : c ∈ C_set P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      (N : ℝ) ^ 2 *
        (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) := by
  obtain ⟨hwbox, hgcd⟩ := Finset.mem_filter.mp hw
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hwbox
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hwbox
  have hw1 : |(w.1 : ℝ)| ≤ (W_bound P : ℝ) := by
    have h' : |w.1| ≤ W_bound P := abs_le.mpr ⟨a1, a2⟩
    exact_mod_cast h'
  have hw2 : |(w.2 : ℝ)| ≤ (W_bound P : ℝ) := by
    have h' : |w.2| ≤ W_bound P := abs_le.mpr ⟨b1, b2⟩
    exact_mod_cast h'
  have hD : (1 : ℝ) ≤ P.D := by exact_mod_cast hP.hD1
  have hHpos : (0 : ℝ) < P.H := by exact_mod_cast (show 0 < P.H by have := hP.hH; omega)
  have hab : (P.H : ℝ) ≤ ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := by
    have h := hP.hHYMN
    have hYMN : (0 : ℝ) ≤ (P.Y : ℝ) * P.M * P.N₀ := by positivity
    have hm := mul_le_mul_of_nonneg_right hD hYMN
    push_cast
    nlinarith
  have hb : (0 : ℝ) < ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := lt_of_lt_of_le hHpos hab
  have hNW : 32 * (W_bound P : ℝ) + 32 ≤ (N : ℝ) := by
    unfold NminB at hN
    exact hN
  have hbox := mixed_boxSet_le (P.H : ℝ) _ (Nat.cast_nonneg _) hb hab w (W_bound P : ℝ) hw1 hw2
    N hNW
  obtain ⟨TS, hTScard, hTS, hQ⟩ := goodState_tests P hP hc
  obtain ⟨Bk, hBkcard, hBk⟩ := breakpoints_goodSet w hgcd (goodState P c) TS (TB2 P) hTS hQ
  have h3 := mixed1D_le_breakpoints N (goodSet P w c) Bk hBk
  have h1 := mixed_inter_le N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w)
    {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c}
  rw [mixed_rOnly N (goodSet P w c)] at h1
  have h1' : ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w)).card : ℝ) +
        (N : ℝ) ^ 2 * ((mixed1D N (goodSet P w c)).card : ℝ) := by
    exact_mod_cast h1
  have h3' : ((mixed1D N (goodSet P w c)).card : ℝ) ≤ 2 * (Bk.card : ℝ) := by exact_mod_cast h3
  have hTB2 : 0 ≤ TB2 P := by unfold TB2; positivity
  have hfac : 0 ≤ 2 * (512 * TB2 P + 4) := by positivity
  have h5 : (TS.card : ℝ) * (2 * (512 * TB2 P + 4)) ≤ TB1 P * (2 * (512 * TB2 P + 4)) :=
    mul_le_mul_of_nonneg_right hTScard hfac
  have hm1 : ((mixed1D N (goodSet P w c)).card : ℝ) ≤
      2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))) := by linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hm1' := mul_le_mul_of_nonneg_left hm1 hN2
  calc _ ≤ _ := h1'
    _ ≤ (N : ℝ) ^ 2 * (10000 * ((W_bound P : ℝ) + 1)) +
        (N : ℝ) ^ 2 * (2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) := add_le_add hbox hm1'
    _ = _ := by ring

theorem mixed_Region_le (hP : Hyp P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (Region P γ)).card : ℝ) ≤ (N : ℝ) ^ 2 * XB P := by
  rw [mixed_eq_of_inter_eq N (Region_inter_bigBox P γ)]
  have hmem : ∀ j, γ j ∈ WC P := by
    have h' := (Finset.mem_filter.mp hγ).1
    rw [Fintype.mem_piFinset] at h'
    exact h'
  have h1 := mixed_iInter_le N (Finset.univ : Finset (Fin (2 * RR P + 1)))
    (fun j => boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})
  have h1' : ((mixedCells N {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
        q ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2}}).card : ℝ) ≤
      ∑ j : Fin (2 * RR P + 1),
        ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})).card : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans ?_
  calc ∑ j : Fin (2 * RR P + 1),
        ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})).card : ℝ)
      ≤ ∑ _j : Fin (2 * RR P + 1), (N : ℝ) ^ 2 *
        (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) :=
        Finset.sum_le_sum (fun j _ => G12_mixed_j P hP (Finset.mem_product.mp (hmem j)).1
          (Finset.mem_product.mp (hmem j)).2 N hN)
    _ = (N : ℝ) ^ 2 * XB P := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold XB
      push_cast
      ring

/-! ## G17 copied prime-sum helpers -/

theorem G17_one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem G17_rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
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

theorem G17_exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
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
  have hfac := G17_rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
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

theorem G17_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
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

open Classical in
theorem G17_sum_inv_primes_dyadic_le {x : ℝ} (hx : 4 ≤ x) :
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

theorem G17_sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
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
theorem G17_sum_inv_primes_exp_interval_le {T : ℝ} (hT : 4 ≤ T) :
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
    exact (G17_sum_inv_primes_dyadic_le hx4).trans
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
          G17_sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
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
theorem G17_sum_inv_primes_quad_ge {x : ℝ} (hx : (10 : ℝ) ^ 16 ≤ x) :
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
theorem G17_sum_inv_primes_exp_interval_ge {T : ℝ} (hT : 40 ≤ T) :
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
      (G17_sum_inv_primes_quad_ge hx16)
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


theorem G17_primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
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
theorem G17_Vj_bounds {H k : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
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
  have hL : (1 : ℝ) < L := G17_one_lt_log_of_four_le hH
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
        _ ≤ 6 := G17_sum_inv_primes_exp_interval_le (by linarith : 4 ≤ T)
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
              mul_le_mul_of_nonneg_right (G17_primeFactors_card_le_two_log (by omega)) (by positivity)
        _ ≤ 1 / 120 := hHsub
    have hlower : (1 : ℝ) / 30 ≤ V_j j := by
      have hF_ge := G17_sum_inv_primes_exp_interval_ge hT_ge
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
      _ ≤ ∏ j ∈ Jp, V_j j := G17_prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hper j hj).1)
  · calc ∏ j ∈ Jp, V_j j ≤ ∏ _j ∈ Jp, (6 : ℝ) :=
          G17_prod_le_prod_nonneg (fun j hj => by linarith [(hper j hj).1]) (fun j hj => (hper j hj).2)
      _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, hJp_card]

/-! ## G17 helpers -/

theorem G17_Vj_apply (hP : Hyp P)
    (hT40 : 40 ≤ (Lg P) ^ (P.ε / 8))
    (hExpH : 2 * (Lg P) ^ (1 / 2 - P.ε / 8) ≤ Lg P)
    (hHsub : 2 * Lg P * Real.exp (-((Lg P) ^ (P.ε / 8))) ≤ 1 / 120) :
    ((1 : ℝ) / 30) ^ P.k ≤ Vp P ∧ Vp P ≤ 6 ^ P.k :=
  (G17_Vj_bounds hP.hH hP.hε0 hP.hε1 hP.hJp hT40 hExpH hHsub).2

theorem G17_Lg_ge_of (L₁ : ℝ) (h : ⌈Real.exp L₁⌉₊ ≤ P.H) : L₁ ≤ Lg P := by
  have hHreal : Real.exp L₁ ≤ (P.H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
  calc L₁ = Real.log (Real.exp L₁) := (Real.log_exp _).symm
    _ ≤ Real.log (P.H : ℝ) := Real.log_le_log (Real.exp_pos _) hHreal

theorem G17_W_bound_ge : (20 : ℤ) ≤ W_bound P := by
  unfold W_bound
  have : (0 : ℤ) ≤ 520 * (P.D : ℤ) * (P.Y : ℤ) := by positivity
  linarith

theorem G17_card_primW : ((primW P).card : ℝ) ≤ (2 * (W_bound P : ℝ) + 1) ^ 2 := by
  have h1 : (primW P).card ≤ ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ
      (Finset.Icc (-(W_bound P)) (W_bound P))).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Int.card_Icc] at h1
  have hW := G17_W_bound_ge P
  have h0 : (0 : ℤ) ≤ W_bound P + 1 - -W_bound P := by linarith
  have h2 : (((W_bound P + 1 - -W_bound P).toNat : ℕ) : ℝ) = 2 * (W_bound P : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  calc ((primW P).card : ℝ)
      ≤ (((W_bound P + 1 - -W_bound P).toNat * (W_bound P + 1 - -W_bound P).toNat : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = (2 * (W_bound P : ℝ) + 1) ^ 2 := by
        rw [Nat.cast_mul, h2]
        ring

theorem G17_card_C_set : ((C_set P).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by
  have h1 : (C_set P).card ≤ 8 * P.D * P.Y := by
    unfold C_set
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  exact_mod_cast h1

theorem G17_norm_H_min_rel_le (hP : Hyp P) (u : ℤ) (a b : ℕ) : ‖H_min_rel P u a b‖ ≤ 1 := by
  unfold H_min_rel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.hψ _).1]
  have hvol : MeasureTheory.volume (m_arc P) ≤ 1 := by
    calc MeasureTheory.volume (m_arc P) ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono Set.sdiff_subset
      _ = 1 := by rw [Real.volume_Icc]; norm_num
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (m_arc P)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hvol ENNReal.one_lt_top
  have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
      (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
    intro θ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
        ((2 * Real.pi * θ * ((u - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (m_arc P)) (C := (1 : ℝ))
    (MeasureTheory.ae_of_all _ hbd)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
  have h2 : (MeasureTheory.volume (m_arc P)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hvol
    simpa using this
  calc P.ψ ((u : ℝ) / (P.Y : ℝ)) * ‖MeasureTheory.integral _ _‖ ≤ 1 * 1 :=
        mul_le_mul (hP.hψ _).2 (h1.trans h2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem G17_prod_le (a b c e h A : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ A) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1) (_hh0 : 0 ≤ h) (hh : h ≤ 1) :
    |a * b * c * e| * h ≤ A := by
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have habc0 : 0 ≤ a * b * c := mul_nonneg hab0 hc0
  have habce0 : 0 ≤ a * b * c * e := mul_nonneg habc0 he0
  rw [abs_of_nonneg habce0]
  have h1 : a * b ≤ a := mul_le_of_le_one_right ha0 hb
  have h2 : a * b * c ≤ a := (mul_le_of_le_one_right hab0 hc).trans h1
  have h3 : a * b * c * e ≤ a := (mul_le_of_le_one_right habc0 he).trans h2
  have h4 : a * b * c * e * h ≤ a := (mul_le_of_le_one_right habce0 hh).trans h3
  linarith

theorem G17_one_le_30pow_mul (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P) : 1 ≤ (30 : ℝ) ^ P.k * Vp P := by
  have h := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 30 ^ P.k)
  rwa [← mul_pow, show (30 : ℝ) * (1 / 30) = 1 by norm_num, one_pow] at h

theorem G17_norm_relEdge_le (hP : Hyp P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    (u u' : (ℤ × ℤ) × ℕ) (hd : P.D ≤ Nat.gcd u.2 u'.2) :
    ‖relEdge P u u'‖ ≤ (30 : ℝ) ^ P.k := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hJ : (1 : ℝ) ≤ ((JJ P : ℝ) + 1) ^ P.k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (JJ P) : (0 : ℝ) ≤ JJ P)])
  have h30 := G17_one_le_30pow_mul P hV
  have hA : 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) ≤ 30 ^ P.k := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ 30 ^ P.k * Vp P := by positivity
    nlinarith
  have hA0 : 0 ≤ 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) := by positivity
  have hDd : (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hDd0 : 0 ≤ (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) := by positivity
  have heq : relEdge P u u' =
      ((1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) * ((P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ)) *
        P.η (((u'.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) *
        P.η (((u.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
      H_min_rel P ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ))
        (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2) := by
    unfold relEdge
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact G17_prod_le _ _ _ _ _ _ hA0 hA hDd0 hDd (hP.hη _).1 (hP.hη _).2 (hP.hη _).1 (hP.hη _).2
    (norm_nonneg _) (G17_norm_H_min_rel_le P hP _ _ _)

/-! ## G16. Combinatorial size bounds -/

theorem Vp_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H →
      ((1 : ℝ) / 30) ^ P.k ≤ Vp P ∧ Vp P ≤ 6 ^ P.k := by
  obtain ⟨L₀, _hL₀1, hL₀⟩ := G17_exists_rpow_le_exp_rpow (α := ε / 8) (P := 2)
    (by positivity) (by norm_num)
  refine ⟨⌈Real.exp (max L₀ (max 240 ((40 : ℝ) ^ (8 / ε))))⌉₊, fun P hP hPε hHP => ?_⟩
  have hL := G17_Lg_ge_of P _ hHP
  have hLL₀ : L₀ ≤ Lg P := (le_max_left _ _).trans hL
  have hL240 : 240 ≤ Lg P := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL40 : (40 : ℝ) ^ (8 / ε) ≤ Lg P := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < Lg P := by linarith
  have h1 : 40 ≤ (Lg P) ^ (ε / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hL40 (by positivity : (0 : ℝ) ≤ ε / 8)
    rwa [← Real.rpow_mul (by norm_num), show 8 / ε * (ε / 8) = (1 : ℝ) by field_simp,
      Real.rpow_one] at h
  have h2 : 2 * (Lg P) ^ (1 / 2 - ε / 8) ≤ Lg P := by
    have ha : (Lg P) ^ (1 / 2 - ε / 8) ≤ (Lg P) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hs : ((Lg P) ^ ((1 : ℝ) / 2)) ^ 2 = Lg P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    have hs0 : 0 ≤ (Lg P) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hLpos.le _
    nlinarith
  have h3 : 2 * Lg P * Real.exp (-((Lg P) ^ (ε / 8))) ≤ 1 / 120 := by
    have hq := hL₀ (Lg P) hLL₀
    rw [Real.rpow_two] at hq
    have hexp : 0 < Real.exp ((Lg P) ^ (ε / 8)) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp]
    nlinarith
  exact G17_Vj_apply P hP (by rw [hPε]; exact h1) (by rw [hPε]; exact h2) (by rw [hPε]; exact h3)

theorem card_Gam_le : ((Gam P).card : ℝ) ≤ GamB P := by
  have h1 : (Gam P).card ≤ (WC P).card ^ (2 * RR P + 1) := by
    unfold Gam
    exact (Finset.card_filter_le _ _).trans (Fintype.card_piFinset_const _ _).le
  have h2 : ((WC P).card : ℝ) ≤ (2 * (W_bound P : ℝ) + 1) ^ 2 * (8 * (P.D : ℝ) * (P.Y : ℝ)) := by
    unfold WC
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (G17_card_primW P) (G17_card_C_set P) (Nat.cast_nonneg _) (by positivity)
  calc ((Gam P).card : ℝ) ≤ ((WC P).card : ℝ) ^ (2 * RR P + 1) := by exact_mod_cast h1
    _ ≤ GamB P := by unfold GamB; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _

theorem norm_wt_le (hP : Hyp P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) : ‖wt P γ‖ ≤ WtB P := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  obtain ⟨-, -, hloop, -⟩ := (Finset.mem_filter.mp hγ).2
  have hκ : ‖(κ_J P : ℂ)‖ ≤
      ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) := by
    have hκ0 : 0 ≤ κ_J P := by unfold κ_J; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    unfold κ_J
    rw [div_le_iff₀ (by positivity)]
    have h30 : 1 ≤ (30 : ℝ) ^ (P.k * (JJ P + 1)) * Vp P ^ (JJ P + 1) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (G17_one_le_30pow_mul P hV)
    have hf : 0 ≤ ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k := by positivity
    nlinarith
  have hprod : ‖∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)‖ ≤
      ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
    rw [norm_prod]
    calc ∏ j : Fin (2 * RR P), ‖relEdge P (γ j.castSucc) (γ j.succ)‖
        ≤ ∏ _j : Fin (2 * RR P), (30 : ℝ) ^ P.k :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun j _ => G17_norm_relEdge_le P hP hV _ _ (hloop j).2.2.1)
      _ = ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold wt WtB
  rw [norm_mul]
  exact mul_le_mul hκ hprod (norm_nonneg _) (by positivity)

theorem Sg_le (hP : Hyp P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    (Sg γ : ℝ) ≤ SB P := by
  clear hP
  have hmem : ∀ j, γ j ∈ WC P := fun j => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 j
  have hc : ∀ j, 1 ≤ (γ j).2 ∧ (γ j).2 ≤ 8 * P.D * P.Y := by
    intro j
    have h := (Finset.mem_product.mp (hmem j)).2
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
  have hn0 : (∏ j, (γ j).2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by have := (hc j).1; omega)
  have hsub : Pset γ ⊆ (∏ j, (γ j).2).primeFactors := by
    intro p hp
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
    exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hn0 hj
  have hdvd : Sg γ ∣ ∏ j, (γ j).2 := by
    unfold Sg
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have hle : Sg γ ≤ ∏ j, (γ j).2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have hn_le : (∏ j, (γ j).2) ≤ (8 * P.D * P.Y) ^ (2 * RR P + 1) := by
    calc (∏ j, (γ j).2) ≤ ∏ _j : Fin (2 * RR P + 1), 8 * P.D * P.Y :=
          Finset.prod_le_prod (fun j _ => (hc j).2)
      _ = (8 * P.D * P.Y) ^ (2 * RR P + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := hle.trans hn_le
  unfold SB
  exact_mod_cast h

/-! ## G17. Asymptotics -/

/-! ## G18a helpers -/

theorem G18a_c (c u : ℝ) (hc : 0 ≤ c) (hu : 1 ≤ u) :
    0 ≤ c ∧ 0 ≤ c ∧ c ≤ Real.exp (c * u) := by
  refine ⟨hc, hc, ?_⟩
  have h1 : c ≤ c * u := le_mul_of_one_le_right hc hu
  have h2 := Real.add_one_le_exp (c * u)
  linarith

theorem G18a_add {a b x y u : ℝ} (hu : 1 ≤ u)
    (ha : 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * u)) (hb : 0 ≤ b ∧ 0 ≤ y ∧ b ≤ Real.exp (y * u)) :
    0 ≤ a + b ∧ 0 ≤ x + y + 1 ∧ a + b ≤ Real.exp ((x + y + 1) * u) := by
  obtain ⟨ha0, hx, ha⟩ := ha
  obtain ⟨hb0, hy, hb⟩ := hb
  refine ⟨by linarith, by linarith, ?_⟩
  have hu0 : 0 ≤ u := by linarith
  have h1 : Real.exp (x * u) ≤ Real.exp ((x + y) * u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (y * u) ≤ Real.exp ((x + y) * u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (2 : ℝ) ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have h4 : Real.exp ((x + y + 1) * u) = Real.exp ((x + y) * u) * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have h5 : 0 ≤ Real.exp ((x + y) * u) := (Real.exp_pos _).le
  rw [h4]
  nlinarith

theorem G18a_mul {a b x y u : ℝ}
    (ha : 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * u)) (hb : 0 ≤ b ∧ 0 ≤ y ∧ b ≤ Real.exp (y * u)) :
    0 ≤ a * b ∧ 0 ≤ x + y ∧ a * b ≤ Real.exp ((x + y) * u) := by
  obtain ⟨ha0, hx, ha⟩ := ha
  obtain ⟨hb0, hy, hb⟩ := hb
  refine ⟨mul_nonneg ha0 hb0, by linarith, ?_⟩
  have := mul_le_mul ha hb hb0 (Real.exp_pos _).le
  rw [← Real.exp_add] at this
  convert this using 2
  ring

theorem G18a_pow {a x u : ℝ} (ha : 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * u)) (n : ℕ) :
    0 ≤ a ^ n ∧ 0 ≤ (n : ℝ) * x ∧ a ^ n ≤ Real.exp (((n : ℝ) * x) * u) := by
  obtain ⟨ha0, hx, ha⟩ := ha
  refine ⟨pow_nonneg ha0 n, mul_nonneg (Nat.cast_nonneg n) hx, ?_⟩
  have := pow_le_pow_left₀ ha0 ha n
  rw [← Real.exp_nat_mul] at this
  convert this using 2
  ring

theorem G18a_powR {a x u : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * u))
    (R : ℕ) (hR : (R : ℝ) ≤ u) :
    a ^ (2 * R + 1) ≤ Real.exp (3 * x * u * u) := by
  have h := (G18a_pow ha (2 * R + 1)).2.2
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have h3 : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * u := by push_cast; linarith
  have hxu : 0 ≤ x * u := mul_nonneg ha.2.1 (by linarith)
  calc ((2 * R + 1 : ℕ) : ℝ) * x * u = ((2 * R + 1 : ℕ) : ℝ) * (x * u) := by ring
    _ ≤ (3 * u) * (x * u) := mul_le_mul_of_nonneg_right h3 hxu
    _ = 3 * x * u * u := by ring

theorem G18a_thresh {p : ℝ → Prop} (h : ∀ᶠ L in Filter.atTop, p L) :
    ∃ H₁ : ℕ, ∀ P : Prm, H₁ ≤ P.H → p (Lg P) := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨⌈Real.exp L₀⌉₊, fun P hP => hL₀ _ ?_⟩
  have h1 : Real.exp L₀ ≤ (P.H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hP)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  exact h2

theorem G18a_final (ε K : ℝ) (hε0 : 0 < ε) :
    ∀ᶠ L in Filter.atTop, K * L ^ (1 / 2 - ε / 16) * L ^ (1 / 2 - ε / 16) ≤ L ^ (1 - ε / 16) := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 16)).eventually_ge_atTop K] with L hL hK
  have h1 : L ^ (1 / 2 - ε / 16) * L ^ (1 / 2 - ε / 16) = L ^ (1 - ε / 8) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have h2 : L ^ (1 - ε / 16) = L ^ (ε / 16) * L ^ (1 - ε / 8) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  rw [mul_assoc, h1, h2]
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL.le _)

theorem size_facts (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H →
      2 ≤ Lg P ∧ 1 ≤ RR P ∧ (RR P : ℝ) ≤ (Lg P) ^ (1 / 2 - ε / 16) ∧
      (JJ P : ℝ) ≤ (Lg P) ^ (ε / 16) ∧ (P.k : ℝ) ≤ Real.log (Lg P) / Real.log 2 ∧
      Real.log (P.Y : ℝ) ≤ 2 * (Lg P) ^ (1 / 2 - ε / 8) ∧
      Real.log (P.D : ℝ) ≤ 6 * (Lg P) ^ (1 / 2 - ε / 16) := by
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 2 ≤ L ∧ 3 ≤ L ^ (1 / 2 - ε / 8) :=
    (Filter.eventually_ge_atTop 2).and
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - ε / 8)).eventually_ge_atTop 3)
  obtain ⟨H₁, hH₁⟩ := G18a_thresh hev
  refine ⟨H₁, fun P hP hPε hH => ?_⟩
  obtain ⟨hL2, hv3⟩ := hH₁ P hH
  subst hPε
  have hε0' := hP.hε0
  have hε1' := hP.hε1
  have hL0 : (0 : ℝ) < Lg P := by linarith
  have hlogL : 0 < Real.log (Lg P) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY0 : (0 : ℝ) < P.Y := by
    have := hP.hY1
    exact_mod_cast (show 0 < P.Y by omega)
  have hD0 : (0 : ℝ) < P.D := by
    have := hP.hD1
    exact_mod_cast (show 0 < P.D by omega)
  -- R
  have hRR : ((RR P : ℕ) : ℝ) ≤ (Lg P) ^ (1 / 2 - P.ε / 16) := by
    have hx0 : 0 ≤ (1 / 2 - P.ε / 16) * Real.log (Lg P) / Real.log 2 :=
      div_nonneg (mul_nonneg (by linarith) hlogL.le) hlog2.le
    unfold RR
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((⌊(1 / 2 - P.ε / 16) * Real.log (Lg P) / Real.log 2⌋₊ : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((1 / 2 - P.ε / 16) * Real.log (Lg P) / Real.log 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hx0)
      _ = (Lg P) ^ (1 / 2 - P.ε / 16) := by
          rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hL0]
          congr 1
          field_simp
  -- J
  have hJ : (JJ P : ℝ) ≤ (Lg P) ^ (P.ε / 16) := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  -- k
  have hk : (P.k : ℝ) ≤ Real.log (Lg P) / Real.log 2 := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP.hJp
    have h1 : P.k ≤ BB P := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      exact this
    have hx0 : 0 ≤ (1 / 2 - P.ε / 4) * Real.log (Lg P) / Real.log 2 :=
      div_nonneg (mul_nonneg (by linarith) hlogL.le) hlog2.le
    have h2 : ((BB P : ℕ) : ℝ) ≤ (1 / 2 - P.ε / 4) * Real.log (Lg P) / Real.log 2 :=
      Nat.floor_le hx0
    have h3 : (1 / 2 - P.ε / 4) * Real.log (Lg P) / Real.log 2 ≤
        Real.log (Lg P) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ hlog2.le
      nlinarith
    calc (P.k : ℝ) ≤ (BB P : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2.trans h3
  -- Y
  have hlogY : Real.log (P.Y : ℝ) ≤ 2 * (Lg P) ^ (1 / 2 - P.ε / 8) := by
    have := Real.log_le_log hY0 hP.hYhi
    rwa [Real.log_exp] at this
  -- D
  have hlogD : Real.log (P.D : ℝ) ≤ 6 * (Lg P) ^ (1 / 2 - P.ε / 16) := by
    have h1 : (P.D : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (2 * JJ P) := by exact_mod_cast hP.hDhi
    have h2 := Real.log_le_log hD0 h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hY0.ne'] at h2
    push_cast at h2
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    have hlog40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlogY0 : 0 ≤ Real.log (P.Y : ℝ) := Real.log_nonneg (by exact_mod_cast hP.hY1)
    have hA : Real.log 4 + Real.log (P.Y : ℝ) ≤ 3 * (Lg P) ^ (1 / 2 - P.ε / 8) := by linarith
    have hB : 0 ≤ Real.log 4 + Real.log (P.Y : ℝ) := by linarith
    have hC : 2 * (JJ P : ℝ) ≤ 2 * (Lg P) ^ (P.ε / 16) := by linarith
    have hmul : (Lg P) ^ (P.ε / 16) * (Lg P) ^ (1 / 2 - P.ε / 8) =
        (Lg P) ^ (1 / 2 - P.ε / 16) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    calc Real.log (P.D : ℝ) ≤ 2 * (JJ P : ℝ) * (Real.log 4 + Real.log (P.Y : ℝ)) := h2
      _ ≤ (2 * (Lg P) ^ (P.ε / 16)) * (3 * (Lg P) ^ (1 / 2 - P.ε / 8)) :=
          mul_le_mul hC hA hB (by positivity)
      _ = 6 * ((Lg P) ^ (P.ε / 16) * (Lg P) ^ (1 / 2 - P.ε / 8)) := by ring
      _ = 6 * (Lg P) ^ (1 / 2 - P.ε / 16) := by rw [hmul]
  exact ⟨hL2, Nat.one_le_two_pow, hRR, hJ, hk, hlogY, hlogD⟩

/-- exponential-scale bounds on the basic parameters -/
theorem G18a_basic (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H →
      1 ≤ (Lg P) ^ (1 / 2 - ε / 16) ∧ (RR P : ℝ) ≤ (Lg P) ^ (1 / 2 - ε / 16) ∧
      (0 ≤ (P.D : ℝ) ∧ 0 ≤ (6 : ℝ) ∧ (P.D : ℝ) ≤ Real.exp (6 * (Lg P) ^ (1 / 2 - ε / 16))) ∧
      (0 ≤ (P.Y : ℝ) ∧ 0 ≤ (2 : ℝ) ∧ (P.Y : ℝ) ≤ Real.exp (2 * (Lg P) ^ (1 / 2 - ε / 16))) ∧
      (0 ≤ Ymax P ∧ 0 ≤ (2 : ℝ) ∧ Ymax P ≤ Real.exp (2 * (Lg P) ^ (1 / 2 - ε / 16))) ∧
      (0 ≤ (2 : ℝ) ^ P.k ∧ 0 ≤ (3 : ℝ) ∧
        (2 : ℝ) ^ P.k ≤ Real.exp (3 * (Lg P) ^ (1 / 2 - ε / 16))) ∧
      (0 ≤ 2 * (RR P : ℝ) + 1 ∧ 0 ≤ (3 : ℝ) ∧
        2 * (RR P : ℝ) + 1 ≤ Real.exp (3 * (Lg P) ^ (1 / 2 - ε / 16))) := by
  obtain ⟨H₁, hH₁⟩ := size_facts ε hε0 hε1
  refine ⟨H₁, fun P hP hPε hH => ?_⟩
  obtain ⟨hL2, _, hR, _, hk, hlY, hlD⟩ := hH₁ P hP hPε hH
  have hL0 : (0 : ℝ) < Lg P := by linarith
  have hu1 : 1 ≤ (Lg P) ^ (1 / 2 - ε / 16) := Real.one_le_rpow (by linarith) (by linarith)
  have hvu : (Lg P) ^ (1 / 2 - ε / 8) ≤ (Lg P) ^ (1 / 2 - ε / 16) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hY1 : (1 : ℝ) ≤ P.Y := by exact_mod_cast hP.hY1
  have hD1 : (1 : ℝ) ≤ P.D := by exact_mod_cast hP.hD1
  refine ⟨hu1, hR, ⟨by linarith, by norm_num, ?_⟩, ⟨by linarith, by norm_num, ?_⟩,
    ⟨?_, by norm_num, ?_⟩, ⟨by positivity, by norm_num, ?_⟩, ⟨by positivity, by norm_num, ?_⟩⟩
  · calc (P.D : ℝ) = Real.exp (Real.log P.D) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlD
  · calc (P.Y : ℝ) = Real.exp (Real.log P.Y) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · exact (Real.exp_pos _).le
  · unfold Ymax
    rw [hPε]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hlogL : Real.log (Lg P) ≤ 3 * (Lg P) ^ (1 / 2 - ε / 16) := by
      have h1 := Real.log_le_rpow_div hL0.le (by linarith : (0 : ℝ) < 1 / 2 - ε / 16)
      have h2 : (Lg P) ^ (1 / 2 - ε / 16) / (1 / 2 - ε / 16) ≤
          3 * (Lg P) ^ (1 / 2 - ε / 16) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (zero_le_one.trans hu1) (by linarith : (0 : ℝ) ≤ 1 / 2 - 3 * ε / 16)]
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk2 : (P.k : ℝ) * Real.log 2 ≤ Real.log (Lg P) := by
      rwa [le_div_iff₀ hlog2] at hk
    calc (2 : ℝ) ^ P.k = Real.exp (Real.log ((2 : ℝ) ^ P.k)) :=
          (Real.exp_log (by positivity)).symm
      _ = Real.exp ((P.k : ℝ) * Real.log 2) := by rw [Real.log_pow]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have := Real.add_one_le_exp (3 * (Lg P) ^ (1 / 2 - ε / 16))
    linarith

theorem G18a_W (P : Prm) : ((W_bound P : ℤ) : ℝ) = 520 * (P.D : ℝ) * (P.Y : ℝ) + 20 := by
  unfold W_bound
  push_cast
  ring

theorem G18a_alg_NminB {D Y u : ℝ} (hu : 1 ≤ u)
    (hD : 0 ≤ D ∧ 0 ≤ (6 : ℝ) ∧ D ≤ Real.exp (6 * u))
    (hY : 0 ≤ Y ∧ 0 ≤ (2 : ℝ) ∧ Y ≤ Real.exp (2 * u)) :
    32 * (520 * D * Y + 20) + 32 ≤ Real.exp (1000000 * u) := by
  have h := G18a_add hu (G18a_mul (G18a_c 32 u (by norm_num) hu)
    (G18a_add hu (G18a_mul (G18a_mul (G18a_c 520 u (by norm_num) hu) hD) hY)
      (G18a_c 20 u (by norm_num) hu))) (G18a_c 32 u (by norm_num) hu)
  refine h.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))
  norm_num

theorem G18a_alg_base {D Y u : ℝ} (hu : 1 ≤ u)
    (hD : 0 ≤ D ∧ 0 ≤ (6 : ℝ) ∧ D ≤ Real.exp (6 * u))
    (hY : 0 ≤ Y ∧ 0 ≤ (2 : ℝ) ∧ Y ≤ Real.exp (2 * u)) :
    0 ≤ (2 * (520 * D * Y + 20) + 1) ^ 2 * (8 * D * Y) ∧ 0 ≤ (2000 : ℝ) ∧
      (2 * (520 * D * Y + 20) + 1) ^ 2 * (8 * D * Y) ≤ Real.exp (2000 * u) := by
  have h := G18a_mul (G18a_pow (G18a_add hu (G18a_mul (G18a_c 2 u (by norm_num) hu)
    (G18a_add hu (G18a_mul (G18a_mul (G18a_c 520 u (by norm_num) hu) hD) hY)
      (G18a_c 20 u (by norm_num) hu))) (G18a_c 1 u (by norm_num) hu)) 2)
    (G18a_mul (G18a_mul (G18a_c 8 u (by norm_num) hu) hD) hY)
  refine ⟨h.1, by norm_num, h.2.2.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  norm_num

theorem G18a_alg_SB {D Y u : ℝ} (hu : 1 ≤ u)
    (hD : 0 ≤ D ∧ 0 ≤ (6 : ℝ) ∧ D ≤ Real.exp (6 * u))
    (hY : 0 ≤ Y ∧ 0 ≤ (2 : ℝ) ∧ Y ≤ Real.exp (2 * u)) :
    0 ≤ 8 * D * Y ∧ 0 ≤ (16 : ℝ) ∧ 8 * D * Y ≤ Real.exp (16 * u) := by
  have h := G18a_mul (G18a_mul (G18a_c 8 u (by norm_num) hu) hD) hY
  refine ⟨h.1, by norm_num, h.2.2.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  norm_num

theorem G18a_alg_XB {D Y Ym tk R u : ℝ} (hu : 1 ≤ u)
    (hD : 0 ≤ D ∧ 0 ≤ (6 : ℝ) ∧ D ≤ Real.exp (6 * u))
    (hY : 0 ≤ Y ∧ 0 ≤ (2 : ℝ) ∧ Y ≤ Real.exp (2 * u))
    (hYm : 0 ≤ Ym ∧ 0 ≤ (2 : ℝ) ∧ Ym ≤ Real.exp (2 * u))
    (htk : 0 ≤ tk ∧ 0 ≤ (3 : ℝ) ∧ tk ≤ Real.exp (3 * u))
    (hR : 0 ≤ 2 * R + 1 ∧ 0 ≤ (3 : ℝ) ∧ 2 * R + 1 ≤ Real.exp (3 * u)) :
    (2 * R + 1) * (10000 * ((520 * D * Y + 20) + 1) +
      2 * (1 + (8 * D * Y * Y + tk * (8 * D * Y) ^ 2 * (Ym + 1) ^ 3) *
        (2 * (512 * (8 * D * Y * Y + 8 * D * Y * (Ym + 1) ^ 2) + 4)))) ≤
      Real.exp (1000000 * u) := by
  have c := fun (r : ℝ) (hr : 0 ≤ r) => G18a_c r u hr hu
  have e8DY := G18a_mul (G18a_mul (c 8 (by norm_num)) hD) hY
  have e8DYY := G18a_mul e8DY hY
  have eYm1 := G18a_add hu hYm (c 1 (by norm_num))
  have eTB1 := G18a_add hu e8DYY (G18a_mul (G18a_mul htk (G18a_pow e8DY 2)) (G18a_pow eYm1 3))
  have eTB2 := G18a_add hu e8DYY (G18a_mul e8DY (G18a_pow eYm1 2))
  have eW := G18a_add hu (G18a_mul (G18a_mul (c 520 (by norm_num)) hD) hY) (c 20 (by norm_num))
  have einner := G18a_add hu (G18a_mul (c 10000 (by norm_num)) (G18a_add hu eW (c 1 (by norm_num))))
    (G18a_mul (c 2 (by norm_num)) (G18a_add hu (c 1 (by norm_num))
      (G18a_mul eTB1 (G18a_mul (c 2 (by norm_num))
        (G18a_add hu (G18a_mul (c 512 (by norm_num)) eTB2) (c 4 (by norm_num)))))))
  have h := G18a_mul hR einner
  refine h.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))
  norm_num

theorem GamB_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H → GamB P ≤ Lam P := by
  obtain ⟨H₁, hH₁⟩ := G18a_basic ε hε0 hε1
  obtain ⟨H₂, hH₂⟩ := G18a_thresh (G18a_final ε 6000 hε0)
  refine ⟨max H₁ H₂, fun P hP hPε hH => ?_⟩
  obtain ⟨hu1, hR, hD, hY, -, -, -⟩ := hH₁ P hP hPε (le_of_max_le_left hH)
  have hfin := hH₂ P (le_of_max_le_right hH)
  have hb := G18a_powR hu1 (G18a_alg_base hu1 hD hY) (RR P) hR
  unfold GamB Lam
  rw [G18a_W, hPε]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  linarith

/-! G18b helpers: pure real-analysis cores of WtB_le and final_numeric -/

theorem G18b_H_of_L (L₀ : ℝ) : ∃ H₁ : ℕ, ∀ H : ℕ, H₁ ≤ H → L₀ ≤ Real.log (H : ℝ) := by
  refine ⟨⌈Real.exp L₀⌉₊, fun H hH => ?_⟩
  have h1 : Real.exp L₀ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hH)
  have h2 : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1
  exact (Real.le_log_iff_exp_le h2).mpr h1

theorem G18b_wt_core (ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k J R : ℕ)
    (hL1 : 1 ≤ L) (hu8 : 8 ≤ L ^ ((1 : ℝ) / 16))
    (hk : (k : ℝ) ≤ Real.log L / Real.log 2) (hJ : (J : ℝ) ≤ L ^ (ε / 16))
    (hR : (R : ℝ) ≤ L ^ (1 / 2 - ε / 16)) :
    ((Nat.factorial (J + 1) : ℕ) : ℝ) ^ k * (30 : ℝ) ^ (k * (J + 1)) * ((30 : ℝ) ^ k) ^ (2 * R) ≤
      Real.exp (L ^ (1 - ε / 16)) := by
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = L ^ ((1 : ℝ) / 16) := ⟨_, rfl⟩
  rw [← hu] at hu8
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hJu : (J : ℝ) ≤ u := by
    rw [hu]; exact hJ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hRu : (R : ℝ) ≤ u ^ 8 := by
    have h8 : L ^ ((1 : ℝ) / 2) = u ^ 8 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
    rw [← h8]; exact hR.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have h15 : u ^ 15 ≤ L ^ (1 - ε / 16) := by
    have h : L ^ ((15 : ℝ) / 16) = u ^ 15 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
    rw [← h]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hlog : Real.log L ≤ 16 * u := by
    have h := Real.log_le_rpow_div hL0 (by norm_num : (0 : ℝ) < 1 / 16)
    have h' : L ^ ((1 : ℝ) / 16) / (1 / 16) = 16 * u := by rw [hu]; ring
    linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hK : (k : ℝ) ≤ 32 * u := by
    rw [le_div_iff₀ (by linarith)] at hk
    nlinarith
  have hlog30 : Real.log 30 ≤ 29 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30); linarith
  have hlog30' : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  have hA : ((Nat.factorial (J + 1) : ℕ) : ℝ) ≤ Real.exp (J : ℝ) ^ (J + 1) := by
    have h1 : ((Nat.factorial (J + 1) : ℕ) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow (J + 1)
    refine h1.trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (J : ℝ)]) _
  have p1 : (Real.exp (J : ℝ) ^ (J + 1)) ^ k = Real.exp (((J : ℝ) + 1) * k * J) := by
    rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  have p2 : (30 : ℝ) ^ (k * (J + 1)) = Real.exp (k * ((J : ℝ) + 1) * Real.log 30) := by
    rw [show (k : ℝ) * ((J : ℝ) + 1) * Real.log 30 = ((k * (J + 1) : ℕ) : ℝ) * Real.log 30 by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have p3 : ((30 : ℝ) ^ k) ^ (2 * R) = Real.exp (k * (2 * R) * Real.log 30) := by
    rw [← pow_mul, show (k : ℝ) * (2 * R) * Real.log 30 = ((k * (2 * R) : ℕ) : ℝ) * Real.log 30 by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc ((Nat.factorial (J + 1) : ℕ) : ℝ) ^ k * (30 : ℝ) ^ (k * (J + 1)) * ((30 : ℝ) ^ k) ^ (2 * R)
      ≤ (Real.exp (J : ℝ) ^ (J + 1)) ^ k * (30 : ℝ) ^ (k * (J + 1)) * ((30 : ℝ) ^ k) ^ (2 * R) := by
        gcongr
    _ = Real.exp (((J : ℝ) + 1) * k * J + k * ((J : ℝ) + 1) * Real.log 30 +
          k * (2 * R) * Real.log 30) := by
        rw [p1, p2, p3, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (L ^ (1 - ε / 16)) := by
        apply Real.exp_le_exp.mpr
        have t1 : ((J : ℝ) + 1) * k * J ≤ (2 * u) * (32 * u) * u := by
          gcongr; linarith
        have t2 : (k : ℝ) * ((J : ℝ) + 1) * Real.log 30 ≤ (32 * u) * (2 * u) * 29 := by
          gcongr; linarith
        have t3 : (k : ℝ) * (2 * R) * Real.log 30 ≤ (32 * u) * (2 * u ^ 8) * 29 := by
          gcongr
        have hu2 : u ^ 2 ≤ u ^ 9 := pow_le_pow_right₀ hu1 (by norm_num)
        have hu3 : u ^ 3 ≤ u ^ 9 := pow_le_pow_right₀ hu1 (by norm_num)
        have hu6 : (262144 : ℝ) ≤ u ^ 6 := by
          have := pow_le_pow_left₀ (by norm_num) hu8 6; norm_num at this; linarith
        have hu9 : 0 ≤ u ^ 9 := by positivity
        have hm := mul_le_mul_of_nonneg_right hu6 hu9
        have he : u ^ 15 = u ^ 6 * u ^ 9 := by ring
        nlinarith

theorem G18b_final_core (ε E c₀ C₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hE : 0 < E) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (H L R : ℝ) (hH : 0 < H) (hHL : Real.log H = L) (hL1 : 1 ≤ L)
    (hv : max 10000 (112 / c₀) ≤ L ^ (ε / 16)) (hw : 128 * E / c₀ ≤ L ^ ((1 : ℝ) / 4))
    (hL3 : 16 * Real.log (15 + 9 * C₀) / c₀ ≤ L)
    (_hR0 : 0 ≤ R) (hR : R ≤ L ^ (1 / 2 - ε / 16)) :
    Real.exp (L ^ (1 - ε / 16)) ≤ (⌈H ^ (c₀ / 4)⌉₊ : ℝ) ∧
    Real.exp (L ^ (1 - ε / 16)) ≤ H ^ ((1 : ℝ) / 10000) ∧
    Real.exp (L ^ (1 - ε / 16)) * Real.exp (L ^ (1 - ε / 16)) *
      (15 * Real.exp (L ^ (1 - ε / 16)) / (⌈H ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈H ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Real.exp (L ^ (1 - ε / 16)) ^ 5 * H ^ (-c₀))) ≤
      L ^ (-(2 * R) * E) := by
  have hL0 : 0 < L := by linarith
  have hv0 : 0 < L ^ (ε / 16) := Real.rpow_pos_of_pos hL0 _
  have hsplit : L ^ (1 - ε / 16) = L / L ^ (ε / 16) := by rw [Real.rpow_sub hL0, Real.rpow_one]
  have hv1 : 10000 ≤ L ^ (ε / 16) := le_trans (le_max_left _ _) hv
  have hv2 : 112 / c₀ ≤ L ^ (ε / 16) := le_trans (le_max_right _ _) hv
  have hX : L ^ (1 - ε / 16) ≤ c₀ * L / 112 := by
    rw [hsplit, div_le_div_iff₀ hv0 (by norm_num)]
    have h112 : 112 ≤ c₀ * L ^ (ε / 16) := by rwa [div_le_iff₀ hc₀, mul_comm] at hv2
    nlinarith
  have hX2 : L ^ (1 - ε / 16) ≤ L / 10000 := by
    rw [hsplit]; exact div_le_div_of_nonneg_left hL0.le (by norm_num) hv1
  have hX0 : 0 ≤ L ^ (1 - ε / 16) := Real.rpow_nonneg hL0.le _
  -- the rpow of H as exponentials
  have hT : H ^ (c₀ / 4) = Real.exp (L * (c₀ / 4)) := by rw [Real.rpow_def_of_pos hH, hHL]
  have hHc : H ^ (-c₀) = Real.exp (L * (-c₀)) := by rw [Real.rpow_def_of_pos hH, hHL]
  have hH4 : H ^ ((1 : ℝ) / 10000) = Real.exp (L * (1 / 10000)) := by
    rw [Real.rpow_def_of_pos hH, hHL]
  have hc0L : 0 ≤ c₀ * L := by positivity
  have hΛT : Real.exp (L ^ (1 - ε / 16)) ≤ H ^ (c₀ / 4) := by
    rw [hT]; apply Real.exp_le_exp.mpr; nlinarith
  refine ⟨hΛT.trans (Nat.le_ceil _), ?_, ?_⟩
  · rw [hH4]; apply Real.exp_le_exp.mpr; linarith
  -- main inequality
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.exp (L ^ (1 - ε / 16)) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = H ^ (c₀ / 4) := ⟨_, rfl⟩
  rw [← hΛ, ← hTd]
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Real.one_le_exp hX0
  have hΛ0 : 0 ≤ Λ := by linarith
  have hT1 : 1 ≤ T := by rw [hTd, hT]; exact Real.one_le_exp (by positivity)
  have hT0 : 0 < T := by linarith
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one hT0.le; linarith
  have hHc0 : 0 ≤ H ^ (-c₀) := Real.rpow_nonneg hH.le _
  have hTH : T ^ 4 * H ^ (-c₀) = 1 := by
    rw [hTd, hT, hHc, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring_nf
  have hHinv : H ^ (-c₀) = (T ^ 4)⁻¹ := eq_inv_of_mul_eq_one_right hTH
  -- step A
  have ha : 15 * Λ / (⌈T⌉₊ : ℝ) ≤ 15 * Λ / T :=
    div_le_div_of_nonneg_left (by positivity) hT0 hN1
  have hN3 : (⌈T⌉₊ : ℝ) ^ 3 + 1 ≤ 9 * T ^ 3 := by
    have h1 : (⌈T⌉₊ : ℝ) ^ 3 ≤ (2 * T) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN2 3
    have h2 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT1
    nlinarith
  have hb : ((⌈T⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀)) ≤
      9 * T ^ 3 * (C₀ * Λ ^ 5 * H ^ (-c₀)) :=
    mul_le_mul_of_nonneg_right hN3 (by positivity)
  have hb' : 9 * T ^ 3 * (C₀ * Λ ^ 5 * H ^ (-c₀)) = 9 * C₀ * Λ ^ 5 / T := by
    rw [hHinv]; field_simp
  have hΛ37 : Λ ^ 3 ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hstepA : Λ * Λ * (15 * Λ / (⌈T⌉₊ : ℝ) +
      ((⌈T⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀))) ≤ (15 + 9 * C₀) * Λ ^ 7 / T := by
    calc Λ * Λ * (15 * Λ / (⌈T⌉₊ : ℝ) + ((⌈T⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀)))
        ≤ Λ * Λ * (15 * Λ / T + 9 * C₀ * Λ ^ 5 / T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (15 * Λ ^ 3 + 9 * C₀ * Λ ^ 7) / T := by ring
      _ ≤ (15 + 9 * C₀) * Λ ^ 7 / T := by
          apply div_le_div_of_nonneg_right _ hT0.le
          nlinarith
  refine hstepA.trans ?_
  -- step B
  have hQ : (0 : ℝ) < 15 + 9 * C₀ := by linarith
  have hB : (15 + 9 * C₀) * Λ ^ 7 / T =
      Real.exp (Real.log (15 + 9 * C₀) + 7 * L ^ (1 - ε / 16) - L * (c₀ / 4)) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hQ, hTd, hT, hΛ, ← Real.exp_nat_mul]
    norm_num
  rw [hB, Real.rpow_def_of_pos hL0 (-(2 * R) * E)]
  apply Real.exp_le_exp.mpr
  -- step C: exponent comparison
  have hQb : Real.log (15 + 9 * C₀) ≤ c₀ * L / 16 := by
    rw [div_le_iff₀ hc₀] at hL3; linarith
  obtain ⟨w, hwd⟩ : ∃ w : ℝ, w = L ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hwd] at hw
  have hw0 : 0 ≤ w := by rw [hwd]; exact Real.rpow_nonneg hL0.le _
  have hLw : L = w ^ 4 := by
    rw [hwd, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hRw : R ≤ w ^ 2 := by
    have h2 : L ^ ((1 : ℝ) / 2) = w ^ 2 := by
      rw [hwd, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    rw [← h2]; exact hR.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hlogw : Real.log L ≤ 4 * w := by
    have h := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 4)
    have h' : L ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * w := by rw [hwd]; ring
    linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hcw : 128 * E ≤ c₀ * w := by rw [div_le_iff₀ hc₀] at hw; linarith
  have hRlog : 2 * R * E * Real.log L ≤ 8 * E * w ^ 3 := by
    have h1 : R * Real.log L ≤ w ^ 2 * (4 * w) := mul_le_mul hRw hlogw hlogL0 (by positivity)
    calc 2 * R * E * Real.log L = 2 * E * (R * Real.log L) := by ring
      _ ≤ 2 * E * (w ^ 2 * (4 * w)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * E * w ^ 3 := by ring
  have hw3 : 8 * E * w ^ 3 ≤ c₀ * L / 16 := by
    rw [hLw]
    have h3 : 0 ≤ w ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right hcw h3
    have e4 : c₀ * w ^ 4 = c₀ * w * w ^ 3 := by ring
    rw [e4]; linarith
  linarith

theorem WtB_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H → WtB P ≤ Lam P := by
  obtain ⟨Hs, hHs⟩ := size_facts ε hε0 hε1
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L ∧ 8 ≤ L ^ ((1 : ℝ) / 16) :=
    (Filter.eventually_ge_atTop 1).and
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop 8)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Hl, hHl⟩ := G18b_H_of_L L₀
  refine ⟨max Hs Hl, fun P hP hPε hH => ?_⟩
  obtain ⟨-, -, hR, hJ, hk, -, -⟩ := hHs P hP hPε (le_trans (le_max_left _ _) hH)
  obtain ⟨hL1, hu8⟩ := hL₀ (Lg P) (hHl P.H (le_trans (le_max_right _ _) hH))
  have hΛ : Lam P = Real.exp ((Lg P) ^ (1 - ε / 16)) := by rw [← hPε]; rfl
  rw [hΛ]
  exact G18b_wt_core ε (Lg P) hε0 hε1 P.k (JJ P) (RR P) hL1 hu8 hk hJ hR

theorem SB_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H → SB P ≤ Lam P := by
  obtain ⟨H₁, hH₁⟩ := G18a_basic ε hε0 hε1
  obtain ⟨H₂, hH₂⟩ := G18a_thresh (G18a_final ε 48 hε0)
  refine ⟨max H₁ H₂, fun P hP hPε hH => ?_⟩
  obtain ⟨hu1, hR, hD, hY, -, -, -⟩ := hH₁ P hP hPε (le_of_max_le_left hH)
  have hfin := hH₂ P (le_of_max_le_right hH)
  have hb := G18a_powR hu1 (G18a_alg_SB hu1 hD hY) (RR P) hR
  unfold SB Lam
  rw [hPε]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  linarith

theorem XB_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H → XB P ≤ Lam P := by
  obtain ⟨H₁, hH₁⟩ := G18a_basic ε hε0 hε1
  obtain ⟨H₂, hH₂⟩ := G18a_thresh (G18a_final ε 1000000 hε0)
  refine ⟨max H₁ H₂, fun P hP hPε hH => ?_⟩
  obtain ⟨hu1, -, hD, hY, hYm, htk, hR⟩ := hH₁ P hP hPε (le_of_max_le_left hH)
  have hfin := hH₂ P (le_of_max_le_right hH)
  have hb := G18a_alg_XB hu1 hD hY hYm htk hR
  unfold XB TB1 TB2 Lam
  rw [G18a_W, hPε]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  nlinarith

theorem NminB_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H → NminB P ≤ Lam P := by
  obtain ⟨H₁, hH₁⟩ := G18a_basic ε hε0 hε1
  obtain ⟨H₂, hH₂⟩ := G18a_thresh (G18a_final ε 1000000 hε0)
  refine ⟨max H₁ H₂, fun P hP hPε hH => ?_⟩
  obtain ⟨hu1, -, hD, hY, -, -, -⟩ := hH₁ P hP hPε (le_of_max_le_left hH)
  have hfin := hH₂ P (le_of_max_le_right hH)
  have hb := G18a_alg_NminB hu1 hD hY
  unfold NminB Lam
  rw [G18a_W, hPε]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  nlinarith








theorem final_numeric (ε E c₀ C₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hE : 0 < E) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) :
    ∃ H₁ : ℕ, ∀ P : Prm, Hyp P → P.ε = ε → H₁ ≤ P.H →
      Lam P ≤ (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ∧ Lam P ≤ (P.H : ℝ) ^ ((1 : ℝ) / 10000) ∧
      Lam P * Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) ≤
        (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨Hs, hHs⟩ := size_facts ε hε0 hε1
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L ∧ max 10000 (112 / c₀) ≤ L ^ (ε / 16) ∧
      128 * E / c₀ ≤ L ^ ((1 : ℝ) / 4) ∧ 16 * Real.log (15 + 9 * C₀) / c₀ ≤ L :=
    (Filter.eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 16)).eventually_ge_atTop _).and
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop _).and
          (Filter.eventually_ge_atTop _)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Hl, hHl⟩ := G18b_H_of_L L₀
  refine ⟨max Hs Hl, fun P hP hPε hH => ?_⟩
  obtain ⟨-, -, hR, -, -, -, -⟩ := hHs P hP hPε (le_trans (le_max_left _ _) hH)
  obtain ⟨hL1, hv, hw, hL3⟩ := hL₀ (Lg P) (hHl P.H (le_trans (le_max_right _ _) hH))
  have hΛ : Lam P = Real.exp ((Lg P) ^ (1 - ε / 16)) := by rw [← hPε]; rfl
  have hH0 : (0 : ℝ) < (P.H : ℝ) := by
    have h4 : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
    linarith
  rw [hΛ]
  exact G18b_final_core ε E c₀ C₀ hε0 hε1 hE hc₀ hC₀ (P.H : ℝ) (Lg P) (RR P : ℝ) hH0 rfl hL1
    hv hw hL3 (Nat.cast_nonneg _) hR

theorem combine_bound (κ Q X E E' Λ : ℝ) (N : ℕ) (hN : 1 ≤ N) (_hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ (N : ℝ) ^ 2 * X) (hXΛ : X ≤ Λ) (_hE0 : 0 ≤ E) (hEE : E ≤ E') :
    κ * (15 / (N : ℝ) ^ 3) * Q + ((N : ℝ) ^ 3 + 1) * E ≤
      15 * Λ / (N : ℝ) + ((N : ℝ) ^ 3 + 1) * E' := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hA : 0 ≤ 15 / (N : ℝ) ^ 3 * Q := mul_nonneg (by positivity) hQ0
  have h1 : κ * (15 / (N : ℝ) ^ 3) * Q ≤ 15 / (N : ℝ) ^ 3 * Q := by
    rw [mul_assoc]; exact mul_le_of_le_one_left hA hκ1
  have h2 : 15 / (N : ℝ) ^ 3 * Q ≤ 15 / (N : ℝ) ^ 3 * ((N : ℝ) ^ 2 * X) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have h3 : 15 / (N : ℝ) ^ 3 * ((N : ℝ) ^ 2 * X) = 15 * X / (N : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  have h4 : 15 * X / (N : ℝ) ≤ 15 * Λ / (N : ℝ) := by gcongr
  have h5 : ((N : ℝ) ^ 3 + 1) * E ≤ ((N : ℝ) ^ 3 + 1) * E' :=
    mul_le_mul_of_nonneg_left hEE (by positivity)
  linarith

theorem Lam_nonneg : 0 ≤ Lam P := (Real.exp_pos _).le

/-! ## Main assembly -/

theorem main_def (ε A₀ : ℝ) (k : ℕ) (E : ℝ) (η ψ : ℝ → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (_hA₀ : 0 < A₀) (_hk : 1 ≤ k) (hE : 0 < E)
    (_hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (_hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ P : Prm, P.ε = ε → P.A₀ = A₀ → P.k = k →
      P.η = η → P.ψ = ψ → Hyp P → H₀ ≤ P.H →
      ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
        C * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, Hc, hHc⟩ := cell_count_bound
  obtain ⟨Hv, hHv⟩ := Vp_bounds ε hε0 hε1
  obtain ⟨H1, hH1⟩ := GamB_le ε hε0 hε1
  obtain ⟨H2, hH2⟩ := WtB_le ε hε0 hε1
  obtain ⟨H3, hH3⟩ := SB_le ε hε0 hε1
  obtain ⟨H4, hH4⟩ := XB_le ε hε0 hε1
  obtain ⟨H5, hH5⟩ := NminB_le ε hε0 hε1
  obtain ⟨H6, hH6⟩ := final_numeric ε E c₀ C₀ hε0 hε1 hE hc₀ hC₀
  refine ⟨1, one_pos, max 4 (max Hc (max Hv (max H1 (max H2 (max H3 (max H4 (max H5 H6))))))),
    le_max_left _ _, ?_⟩
  intro P hPε _ _ _ _ hP hHP
  obtain ⟨-, hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hHc', hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hHv', hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hH1', hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hH2', hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hH3', hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hH4', hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hH5', hH6'⟩ := max_le_iff.mp hHP
  have hV := hHv P hP hPε hHv'
  have hG := hH1 P hP hPε hH1'
  have hW := hH2 P hP hPε hH2'
  have hS := hH3 P hP hPε hH3'
  have hX := hH4 P hP hPε hH4'
  have hNm := hH5 P hP hPε hH5'
  obtain ⟨hΛN, hΛS, hfin⟩ := hH6 P hP hPε hH6'
  have hΛ0 : 0 ≤ Lam P := Lam_nonneg P
  have hHpos : (0 : ℝ) < (P.H : ℝ) := by
    have h4 : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
    linarith
  have hN1 : 1 ≤ ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hHpos _)))
  have hNpos : (0 : ℝ) < (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) := by exact_mod_cast hN1
  have hErr0 : 0 ≤ 15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
      ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)) := by
    have h1 : 0 ≤ (P.H : ℝ) ^ (-c₀) := Real.rpow_nonneg hHpos.le _
    positivity
  have hterm : ∀ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| ≤
      Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) := by
    intro γ hγ
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV.1 hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := (Sg_le P hP hγ).trans hS
    have hκ := kappa_bounds γ
    have hHE : 0 ≤ (P.H : ℝ) ^ (-c₀) := Real.rpow_nonneg hHpos.le _
    have hgrid := grid_transfer (Xg P γ) (phi P) (Areal P * (P.N₀ : ℝ)) (6 / Real.pi ^ 2 * rho γ)
      (C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀)) (Areal_N₀_pos P hP) hκ.1 (by positivity)
      (hHc P hP hHc' γ hγ (hSg.trans hΛS)) (Region P γ) (Region_measurable P γ)
      ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ hN1
    have hmix := mixed_Region_le P hP hγ ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ (hNm.trans hΛN)
    have hEE : C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) ≤ C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀) := by
      have h5 : (Sg γ : ℝ) ^ 5 ≤ Lam P ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 5
      have := mul_le_mul_of_nonneg_left h5 hC₀.le
      exact mul_le_mul_of_nonneg_right this hHE
    have hcomb := combine_bound (6 / Real.pi ^ 2 * rho γ)
      ((mixedCells ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ (Region P γ)).card : ℝ) (XB P)
      (C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀)) (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)) (Lam P)
      ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ hN1 hκ.1 hκ.2 (Nat.cast_nonneg _) hmix hX (by positivity) hEE
    rw [cnt_eq_inter P hP γ]
    exact mul_le_mul hwt (hgrid.trans hcomb) (abs_nonneg _) hΛ0
  refine (error_decomp P hP).trans ?_
  calc
    _ ≤ ∑ γ ∈ Gam P, Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((Gam P).card : ℝ) * (Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right ((card_Gam_le P).trans hG) (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) := by
        ring
    _ ≤ (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

end ChowlaMT

set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.ChowlaHadicMomentTransfer : (by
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
          C * L ^ (-(2 * (R : ℝ)) * E)) := by
  intro ε hε0 hε1 A₀ hA₀ k hk E hE η _ _ hη ψ _ _ _ _ hψ
  obtain ⟨C, hC, H₀, hH₀, hmain⟩ := ChowlaMT.main_def ε A₀ k E η ψ hε0 hε1 hA₀ hk hE hη hψ
  refine ⟨C, hC, H₀, hH₀, ?_⟩
  intro H hH hEven L B J R inInt P_j V_j Jp hJp hsp V isActiveProd isProdCard M N₀ Y D
    hM hN hMN hY1 hYlo hYhi hHYMN hAY hD1 hDlo hDhi
  exact hmain ⟨ε, A₀, k, η, ψ, H, Jp, M, N₀, Y, D⟩ rfl rfl rfl rfl rfl
    ⟨hε0, hε1, hA₀, hk, hη, hψ, le_trans hH₀ hH, hEven, hJp, hsp, hM, hN, hMN, hY1, hYlo, hYhi, hHYMN,
      hAY, hD1, hDlo, hDhi⟩ hH
