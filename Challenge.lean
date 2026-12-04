module

public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

namespace OeisA372536

def IsHannaSeries {R : Type*} [CommRing R] (r : R) (A : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
    ∀ U : PowerSeries R, U * (1 + PowerSeries.C r * A) ^ 2 = A ^ 2 →
      PowerSeries.subst U A = PowerSeries.X * A

def IsSeriesReversion {R : Type*} [CommRing R] (A B : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 B = 0 ∧
    PowerSeries.subst B A = PowerSeries.X ∧ PowerSeries.subst A B = PowerSeries.X

def hannaGenCoeff {R : Type*} [CommRing R] (r : R) (n : ℕ) : R :=
  let sp (w : ℕ → R) : ℕ → ℕ → R :=
    Nat.rec (fun j => if j = 0 then 1 else 0)
      (fun _ go j => (Finset.range (j + 1)).sum (fun i => go i * w (j - i)))
  let b : ℕ → R := fun j => if j = 1 then 1 else 0
  (Nat.rec (motive := fun _ => (ℕ → R) × (ℕ → R)) (b, b)
    (fun k wa =>
      if k = 0 then (b, b)
      else
        let m := k + 1
        let wm :=
          (Finset.Icc 1 (m / 2)).sum (fun d => r * wa.2 d * sp wa.1 (2 * d) m) -
            (Finset.Icc 2 ((m + 1) / 2)).sum (fun d => wa.2 d * sp wa.1 (2 * d - 1) m)
        let am := wm + r * (Finset.Icc 1 (m - 1)).sum (fun i => wa.2 i * wa.1 (m - i))
        (fun j => if j = m then wm else wa.1 j, fun j => if j = m then am else wa.2 j))
    n).2 n

def hannaConjCoeff {R : Type*} [CommRing R] (r : R) (n : ℕ) : R :=
  let sp (w : ℕ → R) : ℕ → ℕ → R :=
    Nat.rec (fun j => if j = 0 then 1 else 0)
      (fun _ go j => (Finset.range (j + 1)).sum (fun i => go i * w (j - i)))
  let b : ℕ → R := fun j => if j = 1 then 1 else 0
  (Nat.rec (motive := fun _ => (ℕ → R) × (ℕ → R)) (b, b)
    (fun k wa =>
      if k = 0 then (b, b)
      else
        let m := k + 1
        let wm :=
          (Finset.Icc 1 (m / 2)).sum (fun d => r * wa.2 d * sp wa.1 (2 * d) m) -
            (Finset.Icc 2 ((m + 1) / 2)).sum (fun d => wa.2 d * sp wa.1 (2 * d - 1) m)
        let am := wm + r * (Finset.Icc 1 (m - 1)).sum (fun i => wa.2 i * wa.1 (m - i))
        (fun j => if j = m then wm else wa.1 j, fun j => if j = m then am else wa.2 j))
    n).1 n

def hannaRevCoeff {R : Type*} [CommRing R] (r : R) : ℕ → R
  | 0 => 0
  | n + 1 =>
    let u : ℕ → R := fun j => if j < 2 then 0 else (-r) ^ (j - 2) * ((j - 1 : ℕ) : R)
    let sp : ℕ → ℕ → R :=
      Nat.rec (fun j => if j = 0 then 1 else 0)
        (fun _ go j => (Finset.range (j + 1)).sum (fun i => go i * u (j - i)))
    (Finset.Icc 1 ((n + 2) / 2)).sum (fun k => hannaGenCoeff r k * sp k (n + 2))

noncomputable def hannaGenSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  PowerSeries.mk (hannaGenCoeff r)

noncomputable def hannaConjSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  PowerSeries.mk (hannaConjCoeff r)

noncomputable def hannaRevSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  PowerSeries.mk (hannaRevCoeff r)

noncomputable def hannaKernelSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  let a := hannaGenCoeff r
  let ks : ℕ → ℕ → R :=
    Nat.rec (fun _ => 0) (fun t prev =>
      let m := t + 1
      let km := a (m + 2) - 2 * r * a (m + 1) -
        (Finset.Icc 1 (m - 1)).sum (fun i => prev i * a (m + 1 - i))
      fun j => if j = m then km else prev j)
  PowerSeries.mk (fun n => ks n n)

noncomputable def hannaPoly (n : ℕ) : Polynomial ℤ :=
  hannaGenCoeff (Polynomial.X : Polynomial ℤ) n

noncomputable def hannaRevPoly (n : ℕ) : Polynomial ℤ :=
  hannaRevCoeff (Polynomial.X : Polynomial ℤ) n

def seqA (n : ℕ) : ℤ :=
  hannaGenCoeff (3 : ℤ) n

noncomputable def seriesA : PowerSeries ℤ :=
  hannaGenSeries (3 : ℤ)

def seqR (n : ℕ) : ℤ :=
  hannaRevCoeff (3 : ℤ) n

def popcount (m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ go x => x % 2 + go (x / 2)) m m

def mod27Pow2 (j : ℕ) : ℤ :=
  match j % 6 with
  | 0 => 6
  | 1 => 12
  | 2 => 15
  | 3 => 3
  | 4 => 24
  | _ => 21

def mod27TwoBit (a b : ℕ) : ℤ :=
  match a % 6, b % 2 with
  | 0, 0 => 9
  | 1, 0 => 9
  | 1, _ => 18
  | 2, 0 => 18
  | 3, _ => 9
  | 5, 0 => 9
  | _, _ => 0

def mod27AutoStep (state bit : ℕ) : ℕ :=
  if state < 6 then
    if bit = 0 then (state + 1) % 6 else 6 + 2 * state + (state + 1) % 2
  else if state < 18 then
    let a := (state - 6) / 2
    let p := (state - 6) % 2
    if bit = 0 then 6 + 2 * a + (1 - p)
    else
      match a, p with
      | 0, 0 => 19
      | 1, 0 => 19
      | 1, _ => 20
      | 2, 0 => 20
      | 3, _ => 19
      | 5, 0 => 19
      | _, _ => 18
  else
    if bit = 0 then state else 18

def mod27AutoOutput (state : ℕ) : ℤ :=
  if state < 6 then 1
  else if state < 18 then mod27Pow2 ((state - 6) / 2)
  else if state = 19 then 9
  else if state = 20 then 18
  else 0

def mod27AutoRun (m : ℕ) : ℤ :=
  mod27AutoOutput
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ st => st)
      (fun _ go x st => if x = 0 then st else go (x / 2) (mod27AutoStep st (x % 2))) m m 0)

theorem hannaConjSeries_spec {R : Type*} [CommRing R] (r : R) :
    hannaConjSeries r * (1 + PowerSeries.C r * hannaGenSeries r) = hannaGenSeries r ∧
      hannaGenSeries r * (1 - PowerSeries.C r * hannaConjSeries r) = hannaConjSeries r ∧
      (1 - PowerSeries.C r * hannaConjSeries r) * (1 + PowerSeries.C r * hannaGenSeries r) =
        1 := by
  sorry

theorem isHannaSeries_hannaGenSeries {R : Type*} [CommRing R] (r : R) :
    IsHannaSeries r (hannaGenSeries r) := by
  sorry

theorem eq_hannaGenSeries_of_isHannaSeries {R : Type*} [CommRing R] (r : R) {A : PowerSeries R}
    (hA : IsHannaSeries r A) : A = hannaGenSeries r := by
  sorry

theorem exists_unique_isHannaSeries {R : Type*} [CommRing R] (r : R) :
    ∃ A : PowerSeries R, IsHannaSeries r A ∧ ∀ B : PowerSeries R, IsHannaSeries r B → B = A := by
  sorry

theorem map_hannaGenSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    PowerSeries.map f (hannaGenSeries r) = hannaGenSeries (f r) := by
  sorry

theorem hannaGenCoeff_eq_eval_hannaPoly {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    hannaGenCoeff r n = Polynomial.eval₂ (Int.castRingHom R) r (hannaPoly n) := by
  sorry

theorem seriesA_spec :
    IsHannaSeries (3 : ℤ) seriesA ∧
      (∀ n : ℕ, PowerSeries.coeff n seriesA = seqA n) ∧
      ∀ B : PowerSeries ℤ, IsHannaSeries (3 : ℤ) B → B = seriesA := by
  sorry

theorem hannaPoly_initial :
    hannaPoly 1 = 1 ∧
      hannaPoly 2 = 2 * Polynomial.X ∧
      hannaPoly 3 = 5 * Polynomial.X ^ 2 - 2 * Polynomial.X ∧
      hannaPoly 4 = 14 * Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 ∧
      hannaPoly 5 =
        42 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 +
          2 * Polynomial.X ∧
      hannaPoly 6 =
        132 * Polynomial.X ^ 5 - 240 * Polynomial.X ^ 4 + 72 * Polynomial.X ^ 3 +
          16 * Polynomial.X ^ 2 := by
  sorry

theorem seqA_initial :
    seqA 0 = 0 ∧ seqA 1 = 1 ∧ seqA 2 = 6 ∧ seqA 3 = 39 ∧ seqA 4 = 270 ∧ seqA 5 = 1959 ∧
      seqA 6 = 14724 ∧ seqA 7 = 113706 ∧ seqA 8 = 896994 ∧ seqA 9 = 7198257 ∧
      seqA 10 = 58580766 := by
  sorry

theorem isSeriesReversion_hannaRevSeries {R : Type*} [CommRing R] (r : R) :
    IsSeriesReversion (hannaGenSeries r) (hannaRevSeries r) ∧
      ∀ B : PowerSeries R, IsSeriesReversion (hannaGenSeries r) B → B = hannaRevSeries r := by
  sorry

theorem hannaRevCoeff_eq_eval_hannaRevPoly {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    hannaRevCoeff r n = Polynomial.eval₂ (Int.castRingHom R) r (hannaRevPoly n) := by
  sorry

theorem hanna_five_formulas {R : Type*} [CommRing R] (r : R) :
    (∀ U : PowerSeries R, U * (1 + PowerSeries.C r * hannaGenSeries r) ^ 2 =
        hannaGenSeries r ^ 2 →
        PowerSeries.subst U (hannaGenSeries r) = PowerSeries.X * hannaGenSeries r) ∧
      (∀ U Q : PowerSeries R,
        U * (1 + PowerSeries.C r * PowerSeries.X) ^ 2 = PowerSeries.X ^ 2 →
        PowerSeries.X * Q = PowerSeries.subst U (hannaGenSeries r) →
        PowerSeries.subst Q (hannaGenSeries r) = PowerSeries.X) ∧
      (∀ U : PowerSeries R,
        U * (1 + PowerSeries.C r * PowerSeries.X) ^ 2 = PowerSeries.X ^ 2 →
        PowerSeries.subst U (hannaGenSeries r) = PowerSeries.X * hannaRevSeries r) ∧
      (∀ V : PowerSeries R,
        V * (1 - PowerSeries.C r * PowerSeries.X) = PowerSeries.X →
        PowerSeries.subst (PowerSeries.X ^ 2) (hannaGenSeries r) =
          V * PowerSeries.subst V (hannaRevSeries r)) ∧
      (PowerSeries.subst (PowerSeries.X * hannaRevSeries r) (hannaRevSeries r) *
        (1 + PowerSeries.C r * PowerSeries.X) ^ 2 = PowerSeries.X ^ 2) := by
  sorry

theorem seqR_initial :
    seqR 0 = 0 ∧ seqR 1 = 1 ∧ seqR 2 = -6 ∧ seqR 3 = 33 ∧ seqR 4 = -180 ∧ seqR 5 = 984 ∧
      seqR 6 = -5400 ∧ seqR 7 = 29754 ∧ seqR 8 = -164592 := by
  sorry

theorem hannaKernelSeries_spec {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 0 (hannaKernelSeries r) = 0 ∧
      hannaGenSeries r =
        PowerSeries.X + PowerSeries.C (2 * r) * PowerSeries.X * hannaGenSeries r +
          PowerSeries.X * hannaKernelSeries r * hannaGenSeries r ∧
      hannaConjSeries r =
        PowerSeries.X + PowerSeries.C r * PowerSeries.X * hannaConjSeries r +
          PowerSeries.X * hannaKernelSeries r * hannaConjSeries r ∧
      hannaKernelSeries r =
        PowerSeries.C (r * (r - 2)) * hannaGenSeries r -
          hannaGenSeries r * PowerSeries.subst (hannaConjSeries r ^ 2) (hannaKernelSeries r) := by
  sorry

theorem hannaGenSeries_zero {R : Type*} [CommRing R] :
    hannaGenSeries (0 : R) = PowerSeries.X ∧
      hannaRevSeries (0 : R) = PowerSeries.X ∧
      ∀ n : ℕ, 2 ≤ n → Polynomial.eval 0 (hannaPoly n) = 0 := by
  sorry

theorem hannaGenSeries_two {R : Type*} [CommRing R] :
    hannaKernelSeries (2 : R) = 0 ∧
      hannaGenSeries (2 : R) * (1 - PowerSeries.C (4 : R) * PowerSeries.X) = PowerSeries.X ∧
      (∀ n : ℕ, 1 ≤ n → hannaGenCoeff (2 : R) n = (4 : R) ^ (n - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → hannaRevCoeff (2 : R) n = (-4 : R) ^ (n - 1)) := by
  sorry

theorem hannaGenCoeff_one_sign_change :
    hannaGenCoeff (1 : ℤ) 1 = 1 ∧ hannaGenCoeff (1 : ℤ) 2 = 2 ∧
      hannaGenCoeff (1 : ℤ) 3 = 3 ∧ hannaGenCoeff (1 : ℤ) 4 = 2 ∧
      hannaGenCoeff (1 : ℤ) 5 = -5 ∧ hannaGenCoeff (1 : ℤ) 6 = -20 := by
  sorry

theorem hannaGenCoeff_pos_and_bounds_of_four_le (c : ℤ) (hc : 4 ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    (2 * c) ^ (n - 1) ≤ hannaGenCoeff c n ∧
      0 < hannaGenCoeff c n ∧
      ((n + 1 : ℕ) : ℤ) * hannaGenCoeff c n ≤ (Nat.choose (2 * n) n : ℤ) * c ^ (n - 1) ∧
      c ^ (n - 1) ≤ hannaConjCoeff c n ∧
      (c - 1) * (c - 2) * hannaGenCoeff c n ≤ PowerSeries.coeff n (hannaKernelSeries c) ∧
      PowerSeries.coeff n (hannaKernelSeries c) ≤ c * (c - 2) * hannaGenCoeff c n := by
  sorry

theorem hannaPoly_leading_catalan (n : ℕ) (hn : 1 ≤ n) :
    (hannaPoly n).natDegree = n - 1 ∧
      ((n + 1 : ℕ) : ℤ) * (hannaPoly n).coeff (n - 1) = (Nat.choose (2 * n) n : ℤ) := by
  sorry

theorem hannaPoly_subleading :
    (hannaPoly 2).coeff 0 = 0 ∧
      ∀ n : ℕ, 3 ≤ n →
        (hannaPoly n).coeff (n - 2) = -2 * (Nat.choose (2 * n - 2) (n - 3) : ℤ) := by
  sorry

theorem hannaRevPoly_leading_and_subleading :
    (∀ n : ℕ, 1 ≤ n →
      (hannaRevPoly n).natDegree = n - 1 ∧
        (hannaRevPoly n).coeff (n - 1) = (-1 : ℤ) ^ (n - 1) * (n : ℤ)) ∧
      ∀ n : ℕ, 2 ≤ n →
        (hannaRevPoly n).coeff (n - 2) = (-1 : ℤ) ^ (n - 1) * 2 * (Nat.choose n 3 : ℤ) := by
  sorry

theorem popcount_properties :
    popcount 0 = 0 ∧
      (∀ m : ℕ, popcount (2 * m) = popcount m) ∧
      (∀ m : ℕ, popcount (2 * m + 1) = popcount m + 1) ∧
      (∀ a b : ℕ, popcount (a + b) ≤ popcount a + popcount b) ∧
      (∀ m : ℕ, popcount m ≤ m) ∧
      (∀ k : ℕ, popcount (2 ^ k - 1) = k) ∧
      (∀ m : ℕ, 1 ≤ m → 1 ≤ popcount m) := by
  sorry

theorem popcount_small_iff (m : ℕ) :
    (popcount m = 0 ↔ m = 0) ∧
      (popcount m = 1 ↔ ∃ j : ℕ, m = 2 ^ j) ∧
      (popcount m = 2 ↔ ∃ a b : ℕ, a < b ∧ m = 2 ^ a + 2 ^ b) := by
  sorry

theorem pow_popcount_dvd_hannaPoly_and_rev (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣ hannaPoly n ∧
      (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣ hannaRevPoly n ∧
      (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣
        hannaConjCoeff (Polynomial.X : Polynomial ℤ) n := by
  sorry

theorem pow_popcount_dvd_hannaGenCoeff {R : Type*} [CommRing R] (r : R) (n : ℕ) (hn : 1 ≤ n) :
    r ^ popcount (n - 1) ∣ hannaGenCoeff r n ∧ r ^ popcount (n - 1) ∣ hannaRevCoeff r n := by
  sorry

theorem three_pow_popcount_dvd_seqA (n : ℕ) (hn : 1 ≤ n) :
    (3 : ℤ) ^ popcount (n - 1) ∣ seqA n ∧ (3 : ℤ) ^ popcount (n - 1) ∣ seqR n := by
  sorry

theorem hanna_conjecture_one :
    (∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqA n) ∧
      (∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqR n) ∧
      (∀ n : ℕ, 1 ≤ n → ((3 : ℤ) ∣ seqA n ↔ 2 ≤ n)) := by
  sorry

theorem three_pow_dvd_seqA_pow_two (k : ℕ) :
    (3 : ℤ) ^ k ∣ seqA (2 ^ k) ∧ (3 : ℤ) ^ k ∣ seqR (2 ^ k) := by
  sorry

theorem hannaPoly_and_rev_coeff_one :
    (∀ j : ℕ, (hannaPoly (2 ^ j + 1)).coeff 1 = 2 * (-1 : ℤ) ^ j) ∧
      (∀ m : ℕ, (∀ j : ℕ, m ≠ 2 ^ j) → (hannaPoly (m + 1)).coeff 1 = 0) ∧
      (∀ j : ℕ, (hannaRevPoly (2 ^ j + 1)).coeff 1 = -2 * (-1 : ℤ) ^ j) ∧
      (∀ m : ℕ, (∀ j : ℕ, m ≠ 2 ^ j) → (hannaRevPoly (m + 1)).coeff 1 = 0) := by
  sorry

theorem hannaGenCoeff_mod_sq (c : ℤ) :
    (∀ k : ℕ, c ^ 2 ∣ hannaGenCoeff c (4 ^ k + 1) - 2 * c ∧
      c ^ 2 ∣ hannaGenCoeff c (2 * 4 ^ k + 1) + 2 * c) ∧
      (∀ k : ℕ, c ^ 2 ∣ hannaRevCoeff c (4 ^ k + 1) + 2 * c ∧
        c ^ 2 ∣ hannaRevCoeff c (2 * 4 ^ k + 1) - 2 * c) ∧
      (∀ n : ℕ, 1 ≤ n → 2 ≤ popcount (n - 1) →
        c ^ 2 ∣ hannaGenCoeff c n ∧ c ^ 2 ∣ hannaRevCoeff c n) := by
  sorry

theorem hanna_conjecture_two (n : ℕ) :
    seqA (4 ^ n + 1) % 9 = 6 ∧ seqA (2 * 4 ^ n + 1) % 9 = 3 := by
  sorry

theorem seqA_mod_nine_classification :
    (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 6 ↔ ∃ k : ℕ, n = 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 3 ↔ ∃ k : ℕ, n = 2 * 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 0 ↔ 2 ≤ popcount (n - 1))) ∧
      (∀ j : ℕ, (3 : ℤ) ∣ seqA (2 ^ j + 1) ∧ ¬ (9 : ℤ) ∣ seqA (2 ^ j + 1)) := by
  sorry

theorem seqR_mod_nine_classification :
    (∀ n : ℕ, 1 ≤ n → (seqR n % 9 = 3 ↔ ∃ k : ℕ, n = 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqR n % 9 = 6 ↔ ∃ k : ℕ, n = 2 * 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqR n % 9 = 0 ↔ 2 ≤ popcount (n - 1))) := by
  sorry

theorem hannaPoly_coeff_two :
    (hannaPoly 1).coeff 2 = 0 ∧
      (hannaPoly 2).coeff 2 = 0 ∧
      (∀ j : ℕ, 1 ≤ j →
        3 * (hannaPoly (2 ^ j + 1)).coeff 2 = 4 * (2 : ℤ) ^ j + 6 - (-1 : ℤ) ^ j) ∧
      (∀ a b : ℕ, a < b →
        3 * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2 =
          (-1 : ℤ) ^ (a + b) *
            (2 * (4 * ((2 : ℤ) ^ b + (2 : ℤ) ^ a) + 6 -
              (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) - 2)))) ∧
      (∀ a b : ℕ, a < b → 0 < (-1 : ℤ) ^ (a + b) * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (hannaPoly n).coeff 2 = 0) := by
  sorry

theorem hannaRevPoly_coeff_two :
    (hannaRevPoly 1).coeff 2 = 0 ∧
      (hannaRevPoly 2).coeff 2 = 0 ∧
      (∀ j : ℕ, 1 ≤ j →
        3 * (hannaRevPoly (2 ^ j + 1)).coeff 2 = (2 : ℤ) ^ (j + 1) + 6 + (-1 : ℤ) ^ j) ∧
      (∀ b : ℕ, 1 ≤ b →
        (hannaRevPoly (2 ^ b + 2)).coeff 2 = (-1 : ℤ) ^ b * ((2 : ℤ) ^ (b + 1) + 4)) ∧
      (∀ a b : ℕ, 1 ≤ a → a < b →
        (hannaRevPoly (2 ^ a + 2 ^ b + 1)).coeff 2 =
          (hannaPoly (2 ^ (a - 1) + 2 ^ (b - 1) + 1)).coeff 2) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (hannaRevPoly n).coeff 2 = 0) := by
  sorry

theorem hannaGenCoeff_mod_cube (c : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    c ^ 3 ∣ hannaGenCoeff c n - ((hannaPoly n).coeff 1 * c + (hannaPoly n).coeff 2 * c ^ 2) ∧
      c ^ 3 ∣
        hannaRevCoeff c n - ((hannaRevPoly n).coeff 1 * c + (hannaRevPoly n).coeff 2 * c ^ 2) := by
  sorry

theorem seqA_mod_27_classification :
    seqA 1 % 27 = 1 ∧
      (∀ j : ℕ, seqA (2 ^ j + 1) % 27 = mod27Pow2 j) ∧
      (∀ a b : ℕ, a < b → seqA (2 ^ a + 2 ^ b + 1) % 27 = mod27TwoBit a b) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (27 : ℤ) ∣ seqA n ∧ seqA n % 27 = 0) := by
  sorry

theorem twenty_seven_dvd_seqA_two_bit_iff (a b : ℕ) (hab : a < b) :
    (27 : ℤ) ∣ seqA (2 ^ a + 2 ^ b + 1) ↔
      a % 6 = 4 ∨ ((a % 6 = 0 ∨ a % 6 = 2 ∨ a % 6 = 5) ∧ b % 2 = 1) := by
  sorry

theorem seqR_mod_27_classification :
    seqR 1 % 27 = 1 ∧
      (∀ j : ℕ, seqR (2 ^ j + 1) % 27 = mod27Pow2 (j + 5)) ∧
      (∀ b : ℕ, 1 ≤ b → seqR (2 ^ b + 2) % 27 = if b % 2 = 1 then 9 else 0) ∧
      (∀ a b : ℕ, 1 ≤ a → a < b → seqR (2 ^ a + 2 ^ b + 1) % 27 = mod27TwoBit (a - 1) (b - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (27 : ℤ) ∣ seqR n ∧ seqR n % 27 = 0) := by
  sorry

theorem seqA_mod_27_eq_mod27AutoRun (m : ℕ) :
    seqA (m + 1) % 27 = mod27AutoRun m := by
  sorry

theorem hanna_conjectures_resolved :
    (∃ A : PowerSeries ℤ, IsHannaSeries (3 : ℤ) A ∧
        ∀ B : PowerSeries ℤ, IsHannaSeries (3 : ℤ) B → B = A) ∧
      (∀ n : ℕ, 1 ≤ n → (3 : ℤ) ^ popcount (n - 1) ∣ seqA n) ∧
      (∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqA n) ∧
      (∀ n : ℕ, seqA (4 ^ n + 1) % 9 = 6 ∧ seqA (2 * 4 ^ n + 1) % 9 = 3) ∧
      (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 6 ↔ ∃ k : ℕ, n = 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 3 ↔ ∃ k : ℕ, n = 2 * 4 ^ k + 1)) ∧
      (∀ j : ℕ, seqA (2 ^ j + 1) % 27 = mod27Pow2 j) ∧
      (∀ a b : ℕ, a < b → seqA (2 ^ a + 2 ^ b + 1) % 27 = mod27TwoBit a b) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (27 : ℤ) ∣ seqA n) ∧
      (∀ m : ℕ, seqA (m + 1) % 27 = mod27AutoRun m) := by
  sorry

end OeisA372536

end
