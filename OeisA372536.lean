module

public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# OEIS A372536: Universal Deformation, Binary Hamming-Weight Divisibility, and Modulo-27 Law

This module resolves both open conjectures of Paul D. Hanna (May 10, 2024) on OEIS A372536, the
integer sequence `a(n)` (`n >= 1`) defined by the self-compositional formal power series equation
`A( A(x)^2 / (1 + 3 * A(x))^2 ) = x * A(x)` with `A(x) = x + 6 x^2 + 39 x^3 + 270 x^4 + ...`, and
establishes the surrounding deformation, series-reversion, positivity, and `3`-adic theory:

1. **Universal family and series reversion**: Over every commutative ring `R` and parameter
   `r : R`, there exists a unique formal power series `A_r` satisfying `A_r(0) = 0`,
   `[X^1] A_r = 1`, and `A_r(A_r^2 / (1 + r A_r)^2) = X A_r`. Its coefficients are evaluations of
   universal polynomials `P_n in Z[c]`, and `A_r` and its compositional inverse `R_r` satisfy all
   five functional equations stated by Hanna.
2. **Continued-fraction kernel, positivity regime, and Catalan top coefficients**: The kernel
   `K_r` defined by `A_r = X + 2 r X A_r + X K_r A_r` satisfies
   `K_r = r (r - 2) A_r - A_r K_r(W_r^2)` with `W_r = A_r / (1 + r A_r)`, yielding `A_0 = X`,
   Hanna's comparison series `A_2 = X / (1 - 4 X)`, the sign failure `a_1(5) = -5 < 0`, universal
   strict positivity and the exponential-to-Catalan sandwich `(2 c)^(n - 1) <= a_c(n) <= C_n c^(n -
   1)`
   for all integers `c >= 4` and `n >= 1`, the Catalan leading term `[c^(n - 1)] P_n = C_n`, and
   the subleading term `[c^(n - 2)] P_n = -2 * choose(2 n - 2, n - 3)` for `n >= 3`.
3. **Binary Hamming-weight divisibility and Conjecture (1)**: For every `n >= 1`, both `P_n(c)`
   and the universal reversion polynomial `Q_n(c)` are divisible by `c^(popcount(n - 1))` in
   `Z[c]`. At `c = 3` this gives `3^(popcount(n - 1)) | a(n)` and `3^(popcount(n - 1)) | r(n)`,
   proving Conjecture (1) (`3 | a(n)` for all `n >= 2`) and unbounded `3`-adic divisibility
   `3^k | a(2^k)`.
4. **Linear and quadratic Mahler equations, Conjecture (2), and complete mod-9 and mod-27 laws**:
   Solving the induced Mahler equations for `[c^1] P_{m + 1}` and `[c^2] P_{m + 1}` in closed form
   proves Conjecture (2) (`a(4^n + 1) % 9 = 6` and `a(2 * 4^n + 1) % 9 = 3`), its sharp all-index
   mod-9 `iff` converse and the flipped dual reversion law, the complete zero-exception all-index
   classification of both `a(n) mod 27` and `r(n) mod 27`, and an explicit 21-state deterministic
   finite `2`-automaton computing `a(m + 1) mod 27` for all `m >= 0`.
-/

@[expose] public section

namespace OeisA372536

/-! ## Private Recursive Auxiliaries -/

private def seqPowCoeff {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → ℕ → R :=
  Nat.rec (fun j => if j = 0 then 1 else 0)
    (fun _ go j => (Finset.range (j + 1)).sum (fun i => go i * f (j - i)))

private def hannaStep {R : Type*} [CommRing R] (r : R) (m : ℕ)
    (wa : (ℕ → R) × (ℕ → R)) : (ℕ → R) × (ℕ → R) :=
  let wm :=
    (Finset.Icc 1 (m / 2)).sum (fun d => r * wa.2 d * seqPowCoeff wa.1 (2 * d) m) -
      (Finset.Icc 2 ((m + 1) / 2)).sum (fun d => wa.2 d * seqPowCoeff wa.1 (2 * d - 1) m)
  let am := wm + r * (Finset.Icc 1 (m - 1)).sum (fun i => wa.2 i * wa.1 (m - i))
  (fun j => if j = m then wm else wa.1 j, fun j => if j = m then am else wa.2 j)

private def hannaState {R : Type*} [CommRing R] (r : R) : ℕ → (ℕ → R) × (ℕ → R) :=
  let b : ℕ → R := fun j => if j = 1 then 1 else 0
  Nat.rec (b, b) (fun k wa => if k = 0 then (b, b) else hannaStep r (k + 1) wa)

private def unitSqCoeff {R : Type*} [CommRing R] (r : R) (j : ℕ) : R :=
  if j < 2 then 0 else (-r) ^ (j - 2) * ((j - 1 : ℕ) : R)

private def kernelStep {R : Type*} [CommRing R] (r : R) (a : ℕ → R) (m : ℕ)
    (prev : ℕ → R) : ℕ → R :=
  let km := a (m + 2) - 2 * r * a (m + 1) -
    (Finset.Icc 1 (m - 1)).sum (fun i => prev i * a (m + 1 - i))
  fun j => if j = m then km else prev j

private def kernelState {R : Type*} [CommRing R] (r : R) (a : ℕ → R) : ℕ → ℕ → R :=
  Nat.rec (fun _ => 0) (fun t prev => kernelStep r a (t + 1) prev)

private def popcountAux : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ go x => x % 2 + go (x / 2))

private def mod27AutoLoop (step : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ st => st) (fun _ go x st => if x = 0 then st else go (x / 2) (step st (x % 2)))

/-! ## Public Definitions -/

/-- Universal Hanna self-compositional functional equation over a commutative ring `R` with
parameter `r : R`: `A(0) = 0`, `[X^1] A = 1`, and `A(U) = X * A` whenever
`U * (1 + r * A)^2 = A^2`. At `R = ℤ` and `r = 3`, this defines OEIS A372536. -/
def IsHannaSeries {R : Type*} [CommRing R] (r : R) (A : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
    ∀ U : PowerSeries R, U * (1 + PowerSeries.C r * A) ^ 2 = A ^ 2 →
      PowerSeries.subst U A = PowerSeries.X * A

/-- Two-sided compositional inverse (series reversion) predicate for formal power series with zero
constant term: `B(0) = 0`, `A(B(X)) = X`, and `B(A(X)) = X`. -/
def IsSeriesReversion {R : Type*} [CommRing R] (A B : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 B = 0 ∧
    PowerSeries.subst B A = PowerSeries.X ∧ PowerSeries.subst A B = PowerSeries.X

/-- Coefficient sequence `a_r(n)` of the unique Hanna series with parameter `r` over any
commutative ring `R`, with `a_r(0) = 0` and `a_r(1) = 1`. -/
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

/-- Coefficient sequence `w_r(n)` of the conjugated Hanna series `W_r = A_r / (1 + r * A_r)` over
any commutative ring `R`, with `w_r(0) = 0` and `w_r(1) = 1`. -/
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

/-- Coefficient sequence `q_r(n)` of the series reversion `R_r` of `A_r` over any commutative ring
`R`, defined from `X * R_r(X) = A_r(X^2 / (1 + r * X)^2)`. -/
def hannaRevCoeff {R : Type*} [CommRing R] (r : R) : ℕ → R
  | 0 => 0
  | n + 1 =>
    let u : ℕ → R := fun j => if j < 2 then 0 else (-r) ^ (j - 2) * ((j - 1 : ℕ) : R)
    let sp : ℕ → ℕ → R :=
      Nat.rec (fun j => if j = 0 then 1 else 0)
        (fun _ go j => (Finset.range (j + 1)).sum (fun i => go i * u (j - i)))
    (Finset.Icc 1 ((n + 2) / 2)).sum (fun k => hannaGenCoeff r k * sp k (n + 2))

/-- Canonical formal power series `A_r(X) = sum_{n >= 1} a_r(n) X^n` solving `IsHannaSeries r`. -/
noncomputable def hannaGenSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  PowerSeries.mk (hannaGenCoeff r)

/-- Conjugated Hanna formal power series `W_r(X) = A_r(X) / (1 + r * A_r(X))`. -/
noncomputable def hannaConjSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  PowerSeries.mk (hannaConjCoeff r)

/-- Canonical series reversion `R_r(X)` of `hannaGenSeries r`, satisfying
`A_r(R_r(X)) = R_r(A_r(X)) = X`. -/
noncomputable def hannaRevSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  PowerSeries.mk (hannaRevCoeff r)

/-- Universal continued-fraction kernel `K_r(X)` of `hannaGenSeries r`, characterized by
`K_r(0) = 0` and `A_r = X + 2 * r * X * A_r + X * K_r * A_r`. -/
noncomputable def hannaKernelSeries {R : Type*} [CommRing R] (r : R) : PowerSeries R :=
  let a := hannaGenCoeff r
  let ks : ℕ → ℕ → R :=
    Nat.rec (fun _ => 0) (fun t prev =>
      let m := t + 1
      let km := a (m + 2) - 2 * r * a (m + 1) -
        (Finset.Icc 1 (m - 1)).sum (fun i => prev i * a (m + 1 - i))
      fun j => if j = m then km else prev j)
  PowerSeries.mk (fun n => ks n n)

/-- Universal deformation polynomial `P_n in Z[c]` whose evaluation at `r` yields `a_r(n)`. -/
noncomputable def hannaPoly (n : ℕ) : Polynomial ℤ :=
  hannaGenCoeff (Polynomial.X : Polynomial ℤ) n

/-- Universal reversion polynomial `Q_n in Z[c]` whose evaluation at `r` yields `q_r(n)`. -/
noncomputable def hannaRevPoly (n : ℕ) : Polynomial ℤ :=
  hannaRevCoeff (Polynomial.X : Polynomial ℤ) n

/-- The integer sequence `a(n)` of OEIS A372536 (`r = 3`), with `a(0) = 0` and `a(n)` for `n >= 1`
matching OEIS offset `1`. -/
def seqA (n : ℕ) : ℤ :=
  hannaGenCoeff (3 : ℤ) n

/-- Canonical generating function `A(X) = sum_{n >= 1} a(n) X^n` of OEIS A372536. -/
noncomputable def seriesA : PowerSeries ℤ :=
  hannaGenSeries (3 : ℤ)

/-- Coefficient sequence `r(n)` of the series reversion `R(X)` of OEIS A372536 (`A(R(X)) = X`). -/
def seqR (n : ℕ) : ℤ :=
  hannaRevCoeff (3 : ℤ) n

/-- Binary Hamming weight `s_2(m)`: the number of `1`-bits in the base-`2` expansion of `m`. -/
def popcount (m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ go x => x % 2 + go (x / 2)) m m

/-- Exact period-`6` residue table `[6, 12, 15, 3, 24, 21]` giving `a(2^j + 1) mod 27` for every
`j >= 0` (and `r(2^j + 1) mod 27` via the shifted argument `j + 5`). -/
def mod27Pow2 (j : ℕ) : ℤ :=
  match j % 6 with
  | 0 => 6
  | 1 => 12
  | 2 => 15
  | 3 => 3
  | 4 => 24
  | _ => 21

/-- Exact `(a mod 6, b mod 2)`-periodic residue table in `{0, 9, 18}` giving
`a(2^a + 2^b + 1) mod 27` for all integers `0 <= a < b`. -/
def mod27TwoBit (a b : ℕ) : ℤ :=
  match a % 6, b % 2 with
  | 0, 0 => 9
  | 1, 0 => 9
  | 1, _ => 18
  | 2, 0 => 18
  | 3, _ => 9
  | 5, 0 => 9
  | _, _ => 0

/-- Transition function of the `21`-state least-significant-bit-first deterministic finite
`2`-automaton computing `a(m + 1) mod 27` (states `0..5` track zero `1`-bits mod `6`; states
`6..17` track a single `1`-bit at `a mod 6` and next position parity; states `18, 19, 20` output
`0, 9, 18` for two or more `1`-bits). -/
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

/-- Output map `state |-> residue in {0, 1, 3, 6, 9, 12, 15, 18, 21, 24}` of the `21`-state
`2`-automaton for `a(m + 1) mod 27`. -/
def mod27AutoOutput (state : ℕ) : ℤ :=
  if state < 6 then 1
  else if state < 18 then mod27Pow2 ((state - 6) / 2)
  else if state = 19 then 9
  else if state = 20 then 18
  else 0

/-- Execution of the `21`-state deterministic finite `2`-automaton from initial state `0` on the
least-significant-bit-first binary digits of `m`, returning `a(m + 1) mod 27`. -/
def mod27AutoRun (m : ℕ) : ℤ :=
  mod27AutoOutput
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ st => st)
      (fun _ go x st => if x = 0 then st else go (x / 2) (mod27AutoStep st (x % 2))) m m 0)

/-! ## Section 1: Universal Existence, Uniqueness, Functoriality, and Initial Terms -/

private lemma coeff_zero_eq_const {R : Type*} [Semiring R] (f : PowerSeries R) :
    PowerSeries.coeff 0 f = PowerSeries.constantCoeff f :=
  congrFun PowerSeries.coeff_zero_eq_constantCoeff f

private lemma hasSubst_of_coeff_zero {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb : PowerSeries.coeff 0 b = 0) : PowerSeries.HasSubst b :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (coeff_zero_eq_const b ▸ hb)

private lemma coeff_mul_range {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      (Finset.range (n + 1)).sum
        (fun i => PowerSeries.coeff i f * PowerSeries.coeff (n - i) g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb : PowerSeries.coeff 0 b = 0) :
    ∀ {d n : ℕ}, n < d → PowerSeries.coeff n (b ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, n, h => by
    rw [pow_succ, coeff_mul_range]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hin : i = n
    · subst hin
      simp only [Nat.sub_self, hb, mul_zero]
    · have hid : i < d := by omega
      rw [coeff_pow_eq_zero_of_lt hb hid, zero_mul]

private lemma coeff_pow_eq_zero_of_lt_two_mul {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb0 : PowerSeries.coeff 0 b = 0) (hb1 : PowerSeries.coeff 1 b = 0) :
    ∀ {d n : ℕ}, n < 2 * d → PowerSeries.coeff n (b ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, n, h => by
    rw [pow_succ, coeff_mul_range]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hni : n - i = 0
    · rw [hni, hb0, mul_zero]
    · by_cases hni1 : n - i = 1
      · rw [hni1, hb1, mul_zero]
      · have hid : i < 2 * d := by omega
        rw [coeff_pow_eq_zero_of_lt_two_mul hb0 hb1 hid, zero_mul]

private lemma coeff_pow_diag {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb : PowerSeries.coeff 0 b = 0) :
    ∀ d : ℕ, PowerSeries.coeff d (b ^ d) = PowerSeries.coeff 1 b ^ d
  | 0 => by simp only [pow_zero, PowerSeries.coeff_one, if_true]
  | d + 1 => by
    rw [pow_succ, pow_succ, coeff_mul_range, Finset.sum_eq_single d]
    · rw [coeff_pow_diag hb d, show d + 1 - d = 1 from by omega]
    · intro i hi hid
      rw [Finset.mem_range] at hi
      by_cases hi' : i < d
      · rw [coeff_pow_eq_zero_of_lt hb hi', zero_mul]
      · have hieq : i = d + 1 := by omega
        rw [hieq, Nat.sub_self, hb, mul_zero]
    · intro hd
      exact absurd (Finset.mem_range.mpr (by omega)) hd

private lemma coeff_pow_two_diag {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb0 : PowerSeries.coeff 0 b = 0) (hb1 : PowerSeries.coeff 1 b = 0) :
    ∀ d : ℕ, PowerSeries.coeff (2 * d) (b ^ d) = PowerSeries.coeff 2 b ^ d
  | 0 => by simp only [Nat.mul_zero, pow_zero, PowerSeries.coeff_one, if_true]
  | d + 1 => by
    rw [pow_succ, pow_succ, show 2 * (d + 1) = 2 * d + 2 from by ring, coeff_mul_range,
      Finset.sum_eq_single (2 * d)]
    · rw [coeff_pow_two_diag hb0 hb1 d, show 2 * d + 2 - 2 * d = 2 from by omega]
    · intro i hi hid
      rw [Finset.mem_range] at hi
      by_cases hi' : i < 2 * d
      · rw [coeff_pow_eq_zero_of_lt_two_mul hb0 hb1 hi', zero_mul]
      · rcases (show 2 * d + 2 - i = 0 ∨ 2 * d + 2 - i = 1 from by omega) with h0 | h1
        · rw [h0, hb0, mul_zero]
        · rw [h1, hb1, mul_zero]
    · intro hd
      exact absurd (Finset.mem_range.mpr (by omega)) hd

private lemma isUnit_of_const_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) : IsUnit f := by
  let g : PowerSeries R := 1 - f
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    rw [coeff_zero_eq_const, map_sub, map_one, hf, sub_self]
  have hpow0 : ∀ {d n : ℕ}, n < d → PowerSeries.coeff n (g ^ d) = 0 := by
    intro d
    induction d with
    | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
    | succ q ih =>
      intro n h
      rw [pow_succ, coeff_mul_range]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      by_cases hin : i = n
      · rw [hin, Nat.sub_self, hg0, mul_zero]
      · rw [ih (by omega), zero_mul]
  let inv : PowerSeries R :=
    PowerSeries.mk (fun n => (Finset.range (n + 1)).sum (fun k => PowerSeries.coeff n (g ^ k)))
  have hmul : inv * f = 1 := by
    have hfg : inv * f = inv - inv * g := by
      calc
        inv * f = inv * (1 - g) := by simp only [g, sub_sub_cancel]
        _ = inv - inv * g := by ring
    rw [hfg]
    ext n
    rw [map_sub, PowerSeries.coeff_mk, coeff_mul_range, PowerSeries.coeff_one]
    have hconv : (Finset.range (n + 1)).sum
        (fun i => PowerSeries.coeff i inv * PowerSeries.coeff (n - i) g) =
        (Finset.range (n + 1)).sum (fun k => PowerSeries.coeff n (g ^ (k + 1))) := by
      calc
        (Finset.range (n + 1)).sum
            (fun i => PowerSeries.coeff i inv * PowerSeries.coeff (n - i) g)
            = (Finset.range (n + 1)).sum (fun i => (Finset.range (n + 1)).sum
                (fun k => PowerSeries.coeff i (g ^ k) * PowerSeries.coeff (n - i) g)) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              rw [Finset.mem_range] at hi
              rw [PowerSeries.coeff_mk, Finset.sum_mul]
              refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
                (by rw [Finset.mem_range] at hk; omega)) (fun k _ hnk => ?_)
              rw [Finset.mem_range] at hnk
              rw [hpow0 (by omega), zero_mul]
        _ = (Finset.range (n + 1)).sum (fun k => PowerSeries.coeff n (g ^ (k + 1))) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun k _ => by rw [pow_succ, coeff_mul_range])
    rw [hconv]
    have htele : (Finset.range (n + 1)).sum (fun k => PowerSeries.coeff n (g ^ k)) =
        PowerSeries.coeff n (g ^ 0) +
          (Finset.range n).sum (fun k => PowerSeries.coeff n (g ^ (k + 1))) := by
      rw [Finset.sum_range_succ', add_comm]
    have htail : (Finset.range (n + 1)).sum (fun k => PowerSeries.coeff n (g ^ (k + 1))) =
        (Finset.range n).sum (fun k => PowerSeries.coeff n (g ^ (k + 1))) := by
      rw [Finset.sum_range_succ, hpow0 (Nat.lt_succ_self n), add_zero]
    rw [htele, htail, add_sub_cancel_right, pow_zero, PowerSeries.coeff_one]
  exact isUnit_iff_exists_inv.mpr ⟨inv, (mul_comm f inv).trans hmul⟩

private lemma seqPowCoeff_zero {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    seqPowCoeff f 0 m = if m = 0 then 1 else 0 := rfl

private lemma seqPowCoeff_succ {R : Type*} [CommRing R] (f : ℕ → R) (p m : ℕ) :
    seqPowCoeff f (p + 1) m =
      (Finset.range (m + 1)).sum (fun i => seqPowCoeff f p i * f (m - i)) := rfl

private lemma seqPowCoeff_one {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    seqPowCoeff f 1 m = f m := by
  rw [seqPowCoeff_succ, Finset.sum_range_succ']
  simp only [seqPowCoeff_zero, Nat.add_one_ne_zero, if_false, zero_mul, Finset.sum_const_zero,
    if_true, Nat.sub_zero, one_mul, zero_add]

private lemma seqPowCoeff_eq_coeff_pow {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ p m : ℕ, seqPowCoeff f p m = PowerSeries.coeff m (PowerSeries.mk f ^ p)
  | 0, m => by rw [seqPowCoeff_zero, pow_zero, PowerSeries.coeff_one]
  | p + 1, m => by
    rw [seqPowCoeff_succ, pow_succ, coeff_mul_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [seqPowCoeff_eq_coeff_pow f p i, PowerSeries.coeff_mk]

private lemma seqPowCoeff_eq_zero_of_lt {R : Type*} [CommRing R] {f : ℕ → R} (hf : f 0 = 0)
    {p m : ℕ} (h : m < p) : seqPowCoeff f p m = 0 := by
  rw [seqPowCoeff_eq_coeff_pow]
  exact coeff_pow_eq_zero_of_lt (by simpa only [PowerSeries.coeff_mk] using hf) h

private lemma seqPowCoeff_congr_le {R : Type*} [CommRing R] {f g : ℕ → R} {M : ℕ}
    (hfg : ∀ j ≤ M, f j = g j) :
    ∀ p : ℕ, ∀ m ≤ M, seqPowCoeff f p m = seqPowCoeff g p m
  | 0, _, _ => rfl
  | p + 1, m, hm => by
    rw [seqPowCoeff_succ, seqPowCoeff_succ]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [seqPowCoeff_congr_le hfg p i (by omega), hfg (m - i) (by omega)]

private lemma seqPowCoeff_congr_lt {R : Type*} [CommRing R] {f g : ℕ → R} (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) {p m : ℕ} (hp : 2 ≤ p) (hfg : ∀ j < m, f j = g j) :
    seqPowCoeff f p m = seqPowCoeff g p m := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [seqPowCoeff_succ, seqPowCoeff_succ]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0
    rw [seqPowCoeff_eq_zero_of_lt hf0 (Nat.succ_pos q),
      seqPowCoeff_eq_zero_of_lt hg0 (Nat.succ_pos q), zero_mul, zero_mul]
  · by_cases him : i = m
    · subst him
      simp only [Nat.sub_self, hf0, hg0, mul_zero]
    · have him' : i ≤ m - 1 := by omega
      have hle : ∀ j ≤ m - 1, f j = g j := fun j hj => hfg j (by omega)
      rw [seqPowCoeff_congr_le hle (q + 1) i him', hfg (m - i) (by omega)]

private lemma coeff_subst_eq_sum {R : Type*} [CommRing R] {f b : PowerSeries R}
    (hb : PowerSeries.coeff 0 b = 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst b f) =
      (Finset.range (n + 1)).sum
        (fun d => PowerSeries.coeff d f * PowerSeries.coeff n (b ^ d)) := by
  rw [PowerSeries.coeff_subst' (hasSubst_of_coeff_zero hb),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support, smul_eq_mul] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnd
    exact hd (by rw [coeff_pow_eq_zero_of_lt hb (by omega), mul_zero])

private lemma coeff_subst_eq_sum_half {R : Type*} [CommRing R] {f b : PowerSeries R}
    (hf : PowerSeries.coeff 0 f = 0) (hb0 : PowerSeries.coeff 0 b = 0)
    (hb1 : PowerSeries.coeff 1 b = 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst b f) =
      (Finset.Icc 1 (n / 2)).sum
        (fun d => PowerSeries.coeff d f * PowerSeries.coeff n (b ^ d)) := by
  rw [coeff_subst_eq_sum hb0]
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnd => ?_)
  · rw [Finset.mem_Icc] at hd
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hd
    rw [Finset.mem_Icc] at hnd
    by_cases hd0 : d = 0
    · rw [hd0, hf, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt_two_mul hb0 hb1 (by omega), mul_zero]

private lemma hannaState_stable {R : Type*} [CommRing R] (r : R) :
    ∀ {n N : ℕ}, n ≤ N →
      (hannaState r N).1 n = hannaConjCoeff r n ∧
        (hannaState r N).2 n = hannaGenCoeff r n
  | n, 0, h => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    exact ⟨rfl, rfl⟩
  | 0, 1, _ => ⟨rfl, rfl⟩
  | 1, 1, _ => ⟨rfl, rfl⟩
  | n, 1, h => by
    rcases (show n = 0 ∨ n = 1 from by omega) with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | n, M + 2, h => by
    by_cases hne : n = M + 2
    · subst hne
      exact ⟨rfl, rfl⟩
    · have hlt : n ≤ M + 1 := by omega
      have ih := hannaState_stable r hlt
      change (hannaStep r (M + 2) (hannaState r (M + 1))).1 n = hannaConjCoeff r n ∧
        (hannaStep r (M + 2) (hannaState r (M + 1))).2 n = hannaGenCoeff r n
      simp only [hannaStep, hne, if_false]
      exact ih

private lemma hannaConjCoeff_zero {R : Type*} [CommRing R] (r : R) :
    hannaConjCoeff r 0 = 0 := by
  change (if (0 : ℕ) = 1 then (1 : R) else 0) = 0; exact if_neg (by omega)

private lemma hannaConjCoeff_one {R : Type*} [CommRing R] (r : R) :
    hannaConjCoeff r 1 = 1 := by
  change (if (1 : ℕ) = 1 then (1 : R) else 0) = 1; exact if_pos rfl

private lemma hannaGenCoeff_zero {R : Type*} [CommRing R] (r : R) :
    hannaGenCoeff r 0 = 0 := by
  change (if (0 : ℕ) = 1 then (1 : R) else 0) = 0; exact if_neg (by omega)

private lemma hannaGenCoeff_one {R : Type*} [CommRing R] (r : R) :
    hannaGenCoeff r 1 = 1 := by
  change (if (1 : ℕ) = 1 then (1 : R) else 0) = 1; exact if_pos rfl

private lemma coeff_X_mul_pos {p : Polynomial ℤ} {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X * p).coeff k = p.coeff (k - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  exact Polynomial.coeff_X_mul p t

private lemma coeff_hannaGen_zero {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 0 (hannaGenSeries r) = 0 := by
  rw [hannaGenSeries, PowerSeries.coeff_mk, hannaGenCoeff_zero]

private lemma coeff_hannaGen_one {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 1 (hannaGenSeries r) = 1 := by
  rw [hannaGenSeries, PowerSeries.coeff_mk, hannaGenCoeff_one]

private lemma coeff_hannaConj_zero {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 0 (hannaConjSeries r) = 0 := by
  rw [hannaConjSeries, PowerSeries.coeff_mk, hannaConjCoeff_zero]

private lemma coeff_hannaConj_one {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 1 (hannaConjSeries r) = 1 := by
  rw [hannaConjSeries, PowerSeries.coeff_mk, hannaConjCoeff_one]

private lemma coeff_unitSq_zero {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 0 (PowerSeries.mk (unitSqCoeff r)) = 0 := by
  rw [PowerSeries.coeff_mk]; exact if_pos (by omega)

private lemma coeff_unitSq_one {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 1 (PowerSeries.mk (unitSqCoeff r)) = 0 := by
  rw [PowerSeries.coeff_mk]; exact if_pos (by omega)

private lemma unitSqCoeff_zero {R : Type*} [CommRing R] (r : R) :
    unitSqCoeff r 0 = 0 := if_pos (by omega)

private lemma unitSqCoeff_one {R : Type*} [CommRing R] (r : R) :
    unitSqCoeff r 1 = 0 := if_pos (by omega)

private lemma unitSqCoeff_add_two {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    unitSqCoeff r (k + 2) = (-r) ^ k * ((k + 1 : ℕ) : R) := by
  simp only [unitSqCoeff, if_neg (by omega : ¬ k + 2 < 2), Nat.add_sub_cancel,
    show k + 2 - 1 = k + 1 from by omega]

private lemma hannaConjCoeff_rec {R : Type*} [CommRing R] (r : R) {m : ℕ} (hm : 2 ≤ m) :
    hannaConjCoeff r m =
      (Finset.Icc 1 (m / 2)).sum
          (fun k => r * hannaGenCoeff r k * seqPowCoeff (hannaConjCoeff r) (2 * k) m) -
        (Finset.Icc 2 ((m + 1) / 2)).sum
          (fun k => hannaGenCoeff r k * seqPowCoeff (hannaConjCoeff r) (2 * k - 1) m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hst : ∀ j < n + 2,
      (hannaState r (n + 1)).1 j = hannaConjCoeff r j ∧
        (hannaState r (n + 1)).2 j = hannaGenCoeff r j :=
    fun j hj => hannaState_stable r (by omega)
  have hw0 : (hannaState r (n + 1)).1 0 = 0 := (hst 0 (by omega)).1
  change (hannaStep r (n + 2) (hannaState r (n + 1))).1 (n + 2) = _
  simp only [hannaStep, if_true]
  refine congrArg₂ Sub.sub (Finset.sum_congr rfl (fun k hk => ?_))
    (Finset.sum_congr rfl (fun k hk => ?_))
  · rw [Finset.mem_Icc] at hk
    rw [(hst k (by omega)).2,
      seqPowCoeff_congr_lt hw0 (hannaConjCoeff_zero r) (by omega) (fun j hj => (hst j hj).1)]
  · rw [Finset.mem_Icc] at hk
    rw [(hst k (by omega)).2,
      seqPowCoeff_congr_lt hw0 (hannaConjCoeff_zero r) (by omega) (fun j hj => (hst j hj).1)]

private lemma hannaGenCoeff_rec {R : Type*} [CommRing R] (r : R) {m : ℕ} (hm : 2 ≤ m) :
    hannaGenCoeff r m = hannaConjCoeff r m +
      r * (Finset.Icc 1 (m - 1)).sum
        (fun i => hannaGenCoeff r i * hannaConjCoeff r (m - i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hst : ∀ j < n + 2,
      (hannaState r (n + 1)).1 j = hannaConjCoeff r j ∧
        (hannaState r (n + 1)).2 j = hannaGenCoeff r j :=
    fun j hj => hannaState_stable r (by omega)
  have hdef : hannaGenCoeff r (n + 2) = hannaConjCoeff r (n + 2) +
      r * (Finset.Icc 1 (n + 2 - 1)).sum
        (fun i => (hannaState r (n + 1)).2 i * (hannaState r (n + 1)).1 (n + 2 - i)) := by
    change (hannaStep r (n + 2) (hannaState r (n + 1))).2 (n + 2) =
      (hannaStep r (n + 2) (hannaState r (n + 1))).1 (n + 2) + _
    simp only [hannaStep, if_true]
  rw [hdef]
  refine congrArg (fun s => hannaConjCoeff r (n + 2) +
    r * s) (Finset.sum_congr rfl (fun i hi => ?_))
  rw [Finset.mem_Icc] at hi
  rw [(hst i (by omega)).2, (hst (n + 2 - i) (by omega)).1]

private lemma hannaGenSeries_eq_add_mul {R : Type*} [CommRing R] (r : R) :
    hannaGenSeries r =
      hannaConjSeries r + PowerSeries.C r * hannaGenSeries r * hannaConjSeries r := by
  ext m
  rw [map_add, mul_assoc, PowerSeries.coeff_C_mul]
  simp only [hannaGenSeries, hannaConjSeries, PowerSeries.coeff_mk]
  rcases m with _ | _ | n
  · rw [coeff_mul_range, Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_mk,
      hannaGenCoeff_zero, hannaConjCoeff_zero, zero_mul, mul_zero, add_zero]
  · rw [coeff_mul_range, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.sub_self]
    simp only [PowerSeries.coeff_mk, hannaGenCoeff_zero, hannaConjCoeff_zero, zero_mul, mul_zero,
      add_zero]
    rw [hannaGenCoeff_one, hannaConjCoeff_one]
  · rw [hannaGenCoeff_rec r (by omega), coeff_mul_range]
    refine congrArg (fun s => hannaConjCoeff r (n + 2) + r * s) ?_
    have hmk : (Finset.range (n + 3)).sum
        (fun i => (PowerSeries.coeff i) (PowerSeries.mk (hannaGenCoeff r)) *
          (PowerSeries.coeff (n + 2 - i)) (PowerSeries.mk (hannaConjCoeff r))) =
        (Finset.range (n + 3)).sum
          (fun i => hannaGenCoeff r i * hannaConjCoeff r (n + 2 - i)) :=
      Finset.sum_congr rfl (fun _ _ => by rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk])
    rw [hmk]
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi hni => ?_)
    · rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc] at hni
      rcases (show i = 0 ∨ i = n + 2 from by omega) with rfl | rfl
      · rw [hannaGenCoeff_zero, zero_mul]
      · rw [Nat.sub_self, hannaConjCoeff_zero, mul_zero]

/-- Conjugation relations linking `hannaGenSeries r` and `hannaConjSeries r` over any commutative
ring `R`: `W_r * (1 + r * A_r) = A_r`, `A_r * (1 - r * W_r) = W_r`, and
`(1 - r * W_r) * (1 + r * A_r) = 1`. -/
theorem hannaConjSeries_spec {R : Type*} [CommRing R] (r : R) :
    hannaConjSeries r * (1 + PowerSeries.C r * hannaGenSeries r) = hannaGenSeries r ∧
      hannaGenSeries r * (1 - PowerSeries.C r * hannaConjSeries r) = hannaConjSeries r ∧
      (1 - PowerSeries.C r * hannaConjSeries r) * (1 + PowerSeries.C r * hannaGenSeries r) =
        1 := by
  have h := hannaGenSeries_eq_add_mul r
  refine ⟨?_, ?_, ?_⟩
  · calc
      hannaConjSeries r * (1 + PowerSeries.C r * hannaGenSeries r)
          = hannaConjSeries r + PowerSeries.C r * hannaGenSeries r * hannaConjSeries r := by ring
      _ = hannaGenSeries r := h.symm
  · calc
      hannaGenSeries r * (1 - PowerSeries.C r * hannaConjSeries r)
          = hannaGenSeries r - PowerSeries.C r * hannaGenSeries r * hannaConjSeries r := by ring
      _ = (hannaConjSeries r + PowerSeries.C r * hannaGenSeries r * hannaConjSeries r) -
            PowerSeries.C r * hannaGenSeries r * hannaConjSeries r := by rw [← h]
      _ = hannaConjSeries r := by ring
  · have hsub : hannaGenSeries r - hannaConjSeries r -
        PowerSeries.C r * hannaGenSeries r * hannaConjSeries r = 0 := by
      calc
        hannaGenSeries r - hannaConjSeries r -
            PowerSeries.C r * hannaGenSeries r * hannaConjSeries r
            = (hannaConjSeries r + PowerSeries.C r * hannaGenSeries r * hannaConjSeries r) -
                hannaConjSeries r -
                PowerSeries.C r * hannaGenSeries r * hannaConjSeries r := by rw [← h]
        _ = 0 := by ring
    calc
      (1 - PowerSeries.C r * hannaConjSeries r) * (1 + PowerSeries.C r * hannaGenSeries r)
          = 1 + PowerSeries.C r * (hannaGenSeries r - hannaConjSeries r -
              PowerSeries.C r * hannaGenSeries r * hannaConjSeries r) := by ring
      _ = 1 := by rw [hsub, mul_zero, add_zero]

private lemma subst_conj_sq_hannaGenSeries {R : Type*} [CommRing R] (r : R) :
    PowerSeries.subst (hannaConjSeries r ^ 2) (hannaGenSeries r) =
      PowerSeries.X * hannaGenSeries r := by
  let W : PowerSeries R := hannaConjSeries r
  let A : PowerSeries R := hannaGenSeries r
  have hW0 : PowerSeries.coeff 0 W = 0 := coeff_hannaConj_zero r
  have hW1 : PowerSeries.coeff 1 W = 1 := coeff_hannaConj_one r
  have hA0 : PowerSeries.coeff 0 A = 0 := coeff_hannaGen_zero r
  have hA1 : PowerSeries.coeff 1 A = 1 := coeff_hannaGen_one r
  have hW20 : PowerSeries.coeff 0 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0 (by omega)
  have hW21 : PowerSeries.coeff 1 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0 (by omega)
  let T : PowerSeries R := PowerSeries.mk (fun m =>
    (Finset.Icc 2 ((m + 1) / 2)).sum
      (fun k => PowerSeries.coeff k A * PowerSeries.coeff m (W ^ (2 * k - 1))))
  have hWT : W * T = PowerSeries.subst (W ^ 2) A - W ^ 2 := by
    ext n
    rw [coeff_mul_range, map_sub, coeff_subst_eq_sum_half hA0 hW20 hW21]
    have hmul : (Finset.range (n + 1)).sum
        (fun i => PowerSeries.coeff i W * PowerSeries.coeff (n - i) T) =
        (Finset.Icc 2 (n / 2)).sum
          (fun k => PowerSeries.coeff k A * PowerSeries.coeff n (W ^ (2 * k))) := by
      calc
        (Finset.range (n + 1)).sum
            (fun i => PowerSeries.coeff i W * PowerSeries.coeff (n - i) T)
            = (Finset.range (n + 1)).sum (fun i => (Finset.Icc 2 (n / 2)).sum
                (fun k => PowerSeries.coeff k A *
                  (PowerSeries.coeff i W * PowerSeries.coeff (n - i) (W ^ (2 * k - 1))))) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              rw [Finset.mem_range] at hi
              by_cases hi0 : i = 0
              · subst hi0
                simp only [hW0, zero_mul, mul_zero, Finset.sum_const_zero]
              · rw [PowerSeries.coeff_mk, Finset.mul_sum]
                refine (Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)).trans
                  (Finset.sum_congr rfl (fun k _ => by ring))
                · rw [Finset.mem_Icc] at hk ⊢
                  exact ⟨hk.1, by omega⟩
                · rw [Finset.mem_Icc] at hk hnk
                  rw [coeff_pow_eq_zero_of_lt hW0 (by omega), mul_zero, mul_zero]
        _ = (Finset.Icc 2 (n / 2)).sum (fun k => PowerSeries.coeff k A *
              (Finset.range (n + 1)).sum
                (fun i => PowerSeries.coeff i W *
                  PowerSeries.coeff (n - i) (W ^ (2 * k - 1)))) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
        _ = (Finset.Icc 2 (n / 2)).sum
              (fun k => PowerSeries.coeff k A * PowerSeries.coeff n (W ^ (2 * k))) := by
              refine Finset.sum_congr rfl (fun k hk => ?_)
              rw [Finset.mem_Icc] at hk
              have hpow : W ^ (2 * k) = W * W ^ (2 * k - 1) := by
                rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k from by omega]
              rw [hpow, coeff_mul_range]
    rw [hmul]
    by_cases hn2 : n < 2
    · have he1 : Finset.Icc 2 (n / 2) = ∅ := Finset.Icc_eq_empty (by omega)
      have he2 : Finset.Icc 1 (n / 2) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [he1, he2, Finset.sum_empty, Finset.sum_empty,
        coeff_pow_eq_zero_of_lt hW0 hn2, sub_zero]
    · have hsplit : Finset.Icc 1 (n / 2) = insert 1 (Finset.Icc 2 (n / 2)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 (n / 2) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnot, pow_one, hA1, one_mul, add_sub_cancel_left]
      exact Finset.sum_congr rfl (fun _ _ => by rw [pow_mul])
  have hWeq : W = PowerSeries.X + PowerSeries.C r * PowerSeries.subst (W ^ 2) A - T := by
    ext m
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases m with _ | _ | n
    · rw [coeff_subst_eq_sum_half hA0 hW20 hW21]
      simp only [hW0, T, PowerSeries.coeff_mk, Nat.zero_ne_one, if_false, zero_add]
      have h1 : Finset.Icc 1 (0 / 2) = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : Finset.Icc 2 ((0 + 1) / 2) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, h2, Finset.sum_empty, Finset.sum_empty, mul_zero, sub_zero]
    · rw [coeff_subst_eq_sum_half hA0 hW20 hW21]
      simp only [hW1, T, PowerSeries.coeff_mk, if_true]
      have h1 : Finset.Icc 1 (1 / 2) = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : Finset.Icc 2 ((1 + 1) / 2) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, h2, Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero]
    · rw [if_neg (by omega), zero_add, coeff_subst_eq_sum_half hA0 hW20 hW21, Finset.mul_sum,
        show PowerSeries.coeff (n + 2) W = hannaConjCoeff r (n + 2) from PowerSeries.coeff_mk _ _]
      dsimp only [T]; rw [PowerSeries.coeff_mk, hannaConjCoeff_rec r (by omega)]
      refine congrArg₂ Sub.sub (Finset.sum_congr rfl (fun k _ => ?_))
        (Finset.sum_congr rfl (fun k _ => ?_))
      · dsimp only [W, hannaConjSeries]
        rw [seqPowCoeff_eq_coeff_pow, ← pow_mul,
          show PowerSeries.coeff k A = hannaGenCoeff r k from PowerSeries.coeff_mk _ _]
        ring
      · rw [seqPowCoeff_eq_coeff_pow,
          show PowerSeries.coeff k A = hannaGenCoeff r k from PowerSeries.coeff_mk _ _]
        rfl
  have hfac : PowerSeries.subst (W ^ 2) A * (1 - PowerSeries.C r * W) = PowerSeries.X * W := by
    have hmulW : W * W = W * (PowerSeries.X + PowerSeries.C r * PowerSeries.subst (W ^ 2) A - T) :=
      congrArg (W * ·) hWeq
    have h1 : W * W = PowerSeries.X * W + PowerSeries.C r * W * PowerSeries.subst (W ^ 2) A -
        W * T := by
      calc
        W * W = W * (PowerSeries.X + PowerSeries.C r * PowerSeries.subst (W ^ 2) A - T) := hmulW
        _ = PowerSeries.X * W + PowerSeries.C r * W * PowerSeries.subst (W ^ 2) A - W * T := by
          ring
    rw [hWT] at h1
    have h2 : PowerSeries.subst (W ^ 2) A * (1 - PowerSeries.C r * W) - PowerSeries.X * W =
        W * W - (PowerSeries.X * W + PowerSeries.C r * W * PowerSeries.subst (W ^ 2) A -
          (PowerSeries.subst (W ^ 2) A - W ^ 2)) := by ring
    rw [h1, sub_self] at h2
    exact sub_eq_zero.mp h2
  obtain ⟨hWA, _, hinv⟩ := hannaConjSeries_spec r
  calc
    PowerSeries.subst (W ^ 2) A
        = PowerSeries.subst (W ^ 2) A * ((1 - PowerSeries.C r * W) * (1 + PowerSeries.C r * A)) :=
          by rw [hinv, mul_one]
    _ = (PowerSeries.subst (W ^ 2) A * (1 - PowerSeries.C r * W)) * (1 + PowerSeries.C r * A) :=
          by ring
    _ = PowerSeries.X * (W * (1 + PowerSeries.C r * A)) := by
          rw [hfac]
          ring
    _ = PowerSeries.X * A := by rw [hWA]

/-- Existence theorem: `hannaGenSeries r` satisfies the universal Hanna functional equation
`IsHannaSeries r` over every commutative ring `R`. -/
theorem isHannaSeries_hannaGenSeries {R : Type*} [CommRing R] (r : R) :
    IsHannaSeries r (hannaGenSeries r) := by
  refine ⟨coeff_hannaGen_zero r, coeff_hannaGen_one r, fun U hU => ?_⟩
  obtain ⟨hWA, _, hinv⟩ := hannaConjSeries_spec r
  have hUeq : U = hannaConjSeries r ^ 2 := by
    calc
      U = U * ((1 - PowerSeries.C r * hannaConjSeries r) *
            (1 + PowerSeries.C r * hannaGenSeries r)) ^ 2 := by
            rw [hinv, one_pow, mul_one]
      _ = U * (1 + PowerSeries.C r * hannaGenSeries r) ^ 2 *
            (1 - PowerSeries.C r * hannaConjSeries r) ^ 2 := by ring
      _ = (hannaConjSeries r * (1 + PowerSeries.C r * hannaGenSeries r)) ^ 2 *
            (1 - PowerSeries.C r * hannaConjSeries r) ^ 2 := by rw [hU, hWA]
      _ = hannaConjSeries r ^ 2 *
            ((1 - PowerSeries.C r * hannaConjSeries r) *
              (1 + PowerSeries.C r * hannaGenSeries r)) ^ 2 := by ring
      _ = hannaConjSeries r ^ 2 := by rw [hinv, one_pow, mul_one]
  rw [hUeq, subst_conj_sq_hannaGenSeries]

private lemma exists_div_one_add_sq {R : Type*} [CommRing R] (r : R) {A : PowerSeries R}
    (hA0 : PowerSeries.coeff 0 A = 0) :
    ∃ U : PowerSeries R, U * (1 + PowerSeries.C r * A) ^ 2 = A ^ 2 ∧
      PowerSeries.coeff 0 U = 0 ∧ PowerSeries.coeff 1 U = 0 := by
  have hc : PowerSeries.constantCoeff ((1 + PowerSeries.C r * A) ^ 2) = 1 := by
    rw [map_pow, map_add, map_one, map_mul, PowerSeries.constantCoeff_C, ← coeff_zero_eq_const,
      hA0, mul_zero, add_zero, one_pow]
  have hu : IsUnit ((1 + PowerSeries.C r * A) ^ 2) := isUnit_of_const_one hc
  obtain ⟨u, hval⟩ := hu
  refine ⟨A ^ 2 * (↑u⁻¹ : PowerSeries R), ?_, ?_, ?_⟩
  · calc
      A ^ 2 * (↑u⁻¹ : PowerSeries R) * (1 + PowerSeries.C r * A) ^ 2
          = A ^ 2 * ((↑u⁻¹ : PowerSeries R) * (u : PowerSeries R)) := by rw [← hval, mul_assoc]
      _ = A ^ 2 := by rw [Units.inv_mul, mul_one]
  · rw [coeff_mul_range, Finset.range_one, Finset.sum_singleton,
      coeff_pow_eq_zero_of_lt hA0 (by omega), zero_mul]
  · rw [coeff_mul_range, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      coeff_pow_eq_zero_of_lt hA0 (by omega), coeff_pow_eq_zero_of_lt hA0 (by omega),
      zero_mul, zero_mul, add_zero]

private lemma coeff_pow_congr_two {R : Type*} [CommRing R] {u v : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u = 0)
    (hv0 : PowerSeries.coeff 0 v = 0) (hv1 : PowerSeries.coeff 1 v = 0) :
    ∀ {d n M : ℕ}, 1 ≤ d → n ≤ M + 2 * (d - 1) →
      (∀ j ≤ M, PowerSeries.coeff j u = PowerSeries.coeff j v) →
      PowerSeries.coeff n (u ^ d) = PowerSeries.coeff n (v ^ d)
  | 0, _, _, hd, _, _ => absurd hd (by omega)
  | 1, n, M, _, hn, h => by
    simp only [Nat.sub_self, Nat.mul_zero, add_zero] at hn
    simpa only [pow_one] using h n hn
  | d + 2, n, M, _, hn, h => by
    rw [pow_succ u (d + 1), pow_succ v (d + 1), coeff_mul_range, coeff_mul_range]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hni : n - i < 2
    · rcases (show n - i = 0 ∨ n - i = 1 from by omega) with h0 | h1
      · rw [h0, hu0, hv0, mul_zero, mul_zero]
      · rw [h1, hu1, hv1, mul_zero, mul_zero]
    · by_cases hi' : i < 2 * (d + 1)
      · rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 hi',
          coeff_pow_eq_zero_of_lt_two_mul hv0 hv1 hi', zero_mul, zero_mul]
      · rw [coeff_pow_congr_two hu0 hu1 hv0 hv1 (d := d + 1) (Nat.succ_pos d) (by omega) h,
          h (n - i) (by omega)]

private lemma isHannaSeries_coeff_eq {R : Type*} [CommRing R] (r : R) {A B : PowerSeries R}
    (hA : IsHannaSeries r A) (hB : IsHannaSeries r B) :
    ∀ n : ℕ, PowerSeries.coeff n A = PowerSeries.coeff n B := by
  rcases hA with ⟨hA0, hA1, hAf⟩
  rcases hB with ⟨hB0, hB1, hBf⟩
  obtain ⟨UA, hUA, hUA0, hUA1⟩ := exists_div_one_add_sq r hA0
  obtain ⟨UB, hUB, hUB0, hUB1⟩ := exists_div_one_add_sq r hB0
  have hsubA := hAf UA hUA
  have hsubB := hBf UB hUB
  let DA : PowerSeries R := (1 + PowerSeries.C r * A) ^ 2
  let DB : PowerSeries R := (1 + PowerSeries.C r * B) ^ 2
  have hD0 : PowerSeries.coeff 0 DA = 1 ∧ PowerSeries.coeff 0 DB = 1 := by
    refine ⟨?_, ?_⟩
    · have hAc0 : PowerSeries.constantCoeff A = 0 := by rwa [← coeff_zero_eq_const]
      rw [coeff_zero_eq_const]
      simp only [DA, map_pow, map_add, map_one, map_mul, hAc0, mul_zero, add_zero, one_pow]
    · have hBc0 : PowerSeries.constantCoeff B = 0 := by rwa [← coeff_zero_eq_const]
      rw [coeff_zero_eq_const]
      simp only [DB, map_pow, map_add, map_one, map_mul, hBc0, mul_zero, add_zero, one_pow]
  have hDcongr : ∀ {k j : ℕ}, (∀ t < k, PowerSeries.coeff t A = PowerSeries.coeff t B) →
      j < k → PowerSeries.coeff j DA = PowerSeries.coeff j DB := by
    intro k j ih hj
    have h1 : ∀ t < k, PowerSeries.coeff t (1 + PowerSeries.C r * A) =
        PowerSeries.coeff t (1 + PowerSeries.C r * B) := fun t ht => by
      simp only [map_add, PowerSeries.coeff_C_mul, ih t ht]
    simp only [DA, DB, sq, coeff_mul_range]
    exact Finset.sum_congr rfl (fun i hi => by
      rw [Finset.mem_range] at hi
      rw [h1 i (by omega), h1 (j - i) (by omega)])
  have hUcongr : ∀ {k : ℕ}, (∀ t < k, PowerSeries.coeff t A = PowerSeries.coeff t B) →
      ∀ j ≤ k, PowerSeries.coeff j UA = PowerSeries.coeff j UB := by
    intro k ih j
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      intro hjk
      rcases j with _ | _ | m
      · rw [hUA0, hUB0]
      · rw [hUA1, hUB1]
      · have hsq : PowerSeries.coeff (m + 2) (A ^ 2) = PowerSeries.coeff (m + 2) (B ^ 2) := by
          simp only [sq, coeff_mul_range]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mem_range] at hi
          by_cases hi0 : i = 0
          · rw [hi0, hA0, hB0, zero_mul, zero_mul]
          · by_cases him : i = m + 2
            · rw [him, Nat.sub_self, hA0, hB0, mul_zero, mul_zero]
            · rw [ih i (by omega), ih (m + 2 - i) (by omega)]
        have hlhsA : PowerSeries.coeff (m + 2) (UA * DA) = PowerSeries.coeff (m + 2) UA +
            (Finset.range (m + 2)).sum
              (fun i => PowerSeries.coeff i UA * PowerSeries.coeff (m + 2 - i) DA) := by
          rw [coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hD0.1, mul_one, add_comm]
        have hlhsB : PowerSeries.coeff (m + 2) (UB * DB) = PowerSeries.coeff (m + 2) UB +
            (Finset.range (m + 2)).sum
              (fun i => PowerSeries.coeff i UB * PowerSeries.coeff (m + 2 - i) DB) := by
          rw [coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hD0.2, mul_one, add_comm]
        have hsum : (Finset.range (m + 2)).sum
            (fun i => PowerSeries.coeff i UA * PowerSeries.coeff (m + 2 - i) DA) =
            (Finset.range (m + 2)).sum
              (fun i => PowerSeries.coeff i UB * PowerSeries.coeff (m + 2 - i) DB) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mem_range] at hi
          by_cases hi2 : i < 2
          · rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
            · rw [hUA0, hUB0, zero_mul, zero_mul]
            · rw [hUA1, hUB1, zero_mul, zero_mul]
          · rw [ihj i (by omega) (by omega), hDcongr ih (by omega)]
        have heq : PowerSeries.coeff (m + 2) (UA * DA) = PowerSeries.coeff (m + 2) (UB * DB) := by
          change PowerSeries.coeff (m + 2) (UA * (1 + PowerSeries.C r * A) ^ 2) =
            PowerSeries.coeff (m + 2) (UB * (1 + PowerSeries.C r * B) ^ 2)
          rw [hUA, hUB, hsq]
        rw [hlhsA, hlhsB, hsum] at heq
        exact add_right_cancel heq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · rw [hA0, hB0]
    · rw [hA1, hB1]
    · let k := m + 2
      have hk2 : 2 ≤ k := by omega
      have hUle : ∀ j ≤ k, PowerSeries.coeff j UA = PowerSeries.coeff j UB := hUcongr ih
      have hsqdiff : PowerSeries.coeff (k + 1) (A ^ 2) - PowerSeries.coeff (k + 1) (B ^ 2) =
          2 * (PowerSeries.coeff k A - PowerSeries.coeff k B) := by
        have hexp : ∀ F : PowerSeries R, PowerSeries.coeff 0 F = 0 → PowerSeries.coeff 1 F = 1 →
            PowerSeries.coeff (k + 1) (F ^ 2) = 2 * PowerSeries.coeff k F +
              (Finset.Icc 2 (k - 1)).sum
                (fun i => PowerSeries.coeff i F * PowerSeries.coeff (k + 1 - i) F) := by
          intro F hF0 hF1
          rw [sq, coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hF0, mul_zero, add_zero,
            Finset.sum_range_succ, show k + 1 - k = 1 from by omega, hF1, mul_one]
          have hrest : (Finset.range k).sum
              (fun i => PowerSeries.coeff i F * PowerSeries.coeff (k + 1 - i) F) =
              PowerSeries.coeff k F + (Finset.Icc 2 (k - 1)).sum
                (fun i => PowerSeries.coeff i F * PowerSeries.coeff (k + 1 - i) F) := by
            have hsub : insert 1 (Finset.Icc 2 (k - 1)) ⊆ Finset.range k := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_Icc] at hi
              exact Finset.mem_range.mpr (by omega)
            rw [← Finset.sum_subset hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
              hF1, one_mul, show k + 1 - 1 = k from by omega]
            intro i hi hni
            rw [Finset.mem_range] at hi
            simp only [Finset.mem_insert, Finset.mem_Icc] at hni
            have hi0 : i = 0 := by omega
            rw [hi0, hF0, zero_mul]
          rw [hrest]
          ring
        rw [hexp A hA0 hA1, hexp B hB0 hB1]
        have hmid : (Finset.Icc 2 (k - 1)).sum
            (fun i => PowerSeries.coeff i A * PowerSeries.coeff (k + 1 - i) A) =
            (Finset.Icc 2 (k - 1)).sum
              (fun i => PowerSeries.coeff i B * PowerSeries.coeff (k + 1 - i) B) :=
          Finset.sum_congr rfl (fun i hi => by
            rw [Finset.mem_Icc] at hi
            rw [ih i (by omega), ih (k + 1 - i) (by omega)])
        rw [hmid]
        ring
      have hUdiff : PowerSeries.coeff (k + 1) UA - PowerSeries.coeff (k + 1) UB =
          2 * (PowerSeries.coeff k A - PowerSeries.coeff k B) := by
        have hlA : PowerSeries.coeff (k + 1) (A ^ 2) = PowerSeries.coeff (k + 1) UA +
            (Finset.range (k + 1)).sum
              (fun i => PowerSeries.coeff i UA * PowerSeries.coeff (k + 1 - i) DA) := by
          rw [← hUA, coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hD0.1, mul_one,
            add_comm]
        have hlB : PowerSeries.coeff (k + 1) (B ^ 2) = PowerSeries.coeff (k + 1) UB +
            (Finset.range (k + 1)).sum
              (fun i => PowerSeries.coeff i UB * PowerSeries.coeff (k + 1 - i) DB) := by
          rw [← hUB, coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hD0.2, mul_one,
            add_comm]
        have htail : (Finset.range (k + 1)).sum
            (fun i => PowerSeries.coeff i UA * PowerSeries.coeff (k + 1 - i) DA) =
            (Finset.range (k + 1)).sum
              (fun i => PowerSeries.coeff i UB * PowerSeries.coeff (k + 1 - i) DB) :=
          Finset.sum_congr rfl (fun i hi => by
            rw [Finset.mem_range] at hi
            by_cases hi2 : i < 2
            · rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
              · rw [hUA0, hUB0, zero_mul, zero_mul]
              · rw [hUA1, hUB1, zero_mul, zero_mul]
            · rw [hUle i (by omega), hDcongr ih (by omega)])
        rw [← hsqdiff, hlA, hlB, htail]
        ring
      have hSdiff : PowerSeries.coeff (k + 1) (PowerSeries.subst UA A) -
          PowerSeries.coeff (k + 1) (PowerSeries.subst UB B) =
          PowerSeries.coeff (k + 1) UA - PowerSeries.coeff (k + 1) UB := by
        have hsplit : Finset.Icc 1 ((k + 1) / 2) = insert 1 (Finset.Icc 2 ((k + 1) / 2)) := by
          ext d
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : (1 : ℕ) ∉ Finset.Icc 2 ((k + 1) / 2) := by
          simp only [Finset.mem_Icc]
          omega
        rw [coeff_subst_eq_sum_half hA0 hUA0 hUA1, coeff_subst_eq_sum_half hB0 hUB0 hUB1,
          hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot, pow_one, hA1, hB1, one_mul,
          one_mul]
        have htail : (Finset.Icc 2 ((k + 1) / 2)).sum
            (fun d => PowerSeries.coeff d A * PowerSeries.coeff (k + 1) (UA ^ d)) =
            (Finset.Icc 2 ((k + 1) / 2)).sum
              (fun d => PowerSeries.coeff d B * PowerSeries.coeff (k + 1) (UB ^ d)) :=
          Finset.sum_congr rfl (fun d hd => by
            rw [Finset.mem_Icc] at hd
            rw [ih d (by omega),
              coeff_pow_congr_two hUA0 hUA1 hUB0 hUB1 (M := k) (by omega) (by omega) hUle])
        rw [htail, pow_one]; abel
      have hrhs : PowerSeries.coeff (k + 1) (PowerSeries.subst UA A) -
          PowerSeries.coeff (k + 1) (PowerSeries.subst UB B) =
          PowerSeries.coeff k A - PowerSeries.coeff k B := by
        rw [hsubA, hsubB, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      rw [hSdiff, hUdiff] at hrhs
      have hzero : PowerSeries.coeff k A - PowerSeries.coeff k B = 0 := by
        calc
          PowerSeries.coeff k A - PowerSeries.coeff k B
              = 2 * (PowerSeries.coeff k A - PowerSeries.coeff k B) -
                  (PowerSeries.coeff k A - PowerSeries.coeff k B) := by ring
          _ = 0 := by rw [hrhs, sub_self]
      exact sub_eq_zero.mp hzero

/-- Uniqueness theorem: over any commutative ring `R` and parameter `r : R`, every formal power
series satisfying `IsHannaSeries r` equals `hannaGenSeries r`. -/
theorem eq_hannaGenSeries_of_isHannaSeries {R : Type*} [CommRing R] (r : R) {A : PowerSeries R}
    (hA : IsHannaSeries r A) : A = hannaGenSeries r := by
  ext n
  exact isHannaSeries_coeff_eq r hA (isHannaSeries_hannaGenSeries r) n

/-- Unique existence of the universal Hanna series over every commutative ring `R` (valid in every
characteristic, including characteristics `2` and `3`). -/
theorem exists_unique_isHannaSeries {R : Type*} [CommRing R] (r : R) :
    ∃ A : PowerSeries R, IsHannaSeries r A ∧ ∀ B : PowerSeries R, IsHannaSeries r B → B = A :=
  ⟨hannaGenSeries r, isHannaSeries_hannaGenSeries r,
    fun _ hB => eq_hannaGenSeries_of_isHannaSeries r hB⟩

/-- Functoriality of the universal Hanna series under any ring homomorphism `f : R →+* S`. -/
theorem map_hannaGenSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    PowerSeries.map f (hannaGenSeries r) = hannaGenSeries (f r) := by
  refine eq_hannaGenSeries_of_isHannaSeries (f r) ⟨?_, ?_, fun U hU => ?_⟩
  · simp only [PowerSeries.coeff_map, hannaGenSeries, PowerSeries.coeff_mk, hannaGenCoeff_zero,
      map_zero]
  · simp only [PowerSeries.coeff_map, hannaGenSeries, PowerSeries.coeff_mk, hannaGenCoeff_one,
      map_one]
  · let Wf : PowerSeries S := PowerSeries.map f (hannaConjSeries r)
    let Af : PowerSeries S := PowerSeries.map f (hannaGenSeries r)
    obtain ⟨hWA, _, hinv⟩ := hannaConjSeries_spec r
    have hWAf : Wf * (1 + PowerSeries.C (f r) * Af) = Af := by
      simpa only [Wf, Af, map_mul, map_add, map_one, PowerSeries.map_C] using
        congrArg (PowerSeries.map f) hWA
    have hinvf : (1 - PowerSeries.C (f r) * Wf) * (1 + PowerSeries.C (f r) * Af) = 1 := by
      simpa only [Wf, Af, map_mul, map_sub, map_add, map_one, PowerSeries.map_C] using
        congrArg (PowerSeries.map f) hinv
    have hUeq : U = Wf ^ 2 := by
      calc
        U = U * ((1 - PowerSeries.C (f r) * Wf) * (1 + PowerSeries.C (f r) * Af)) ^ 2 := by
              rw [hinvf, one_pow, mul_one]
        _ = U * (1 + PowerSeries.C (f r) * Af) ^ 2 * (1 - PowerSeries.C (f r) * Wf) ^ 2 := by ring
        _ = (Wf * (1 + PowerSeries.C (f r) * Af)) ^ 2 * (1 - PowerSeries.C (f r) * Wf) ^ 2 := by
              rw [hU, hWAf]
        _ = Wf ^ 2 * ((1 - PowerSeries.C (f r) * Wf) * (1 + PowerSeries.C (f r) * Af)) ^ 2 := by
              ring
        _ = Wf ^ 2 := by rw [hinvf, one_pow, mul_one]
    have hsubW2 : PowerSeries.HasSubst (hannaConjSeries r ^ 2) :=
      hasSubst_of_coeff_zero (coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega))
    have hmapped := congrArg (PowerSeries.map f) (subst_conj_sq_hannaGenSeries r)
    rw [map_mul, PowerSeries.map_X] at hmapped
    rw [show (PowerSeries.map f) (PowerSeries.subst (hannaConjSeries r ^ 2) (hannaGenSeries r)) =
      PowerSeries.subst ((PowerSeries.map f) (hannaConjSeries r ^ 2))
        ((PowerSeries.map f) (hannaGenSeries r)) from
          PowerSeries.map_subst hsubW2 (hannaGenSeries r),
      map_pow] at hmapped
    simpa only [hUeq, Wf, Af] using hmapped

private lemma map_hannaConjSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    PowerSeries.map f (hannaConjSeries r) = hannaConjSeries (f r) := by
  obtain ⟨hWA, _, _⟩ := hannaConjSeries_spec r
  obtain ⟨_, hAW', hinv'⟩ := hannaConjSeries_spec (f r)
  have hWAf : PowerSeries.map f (hannaConjSeries r) *
      (1 + PowerSeries.C (f r) * hannaGenSeries (f r)) = hannaGenSeries (f r) := by
    simpa only [map_mul, map_add, map_one, PowerSeries.map_C, map_hannaGenSeries] using
      congrArg (PowerSeries.map f) hWA
  calc
    PowerSeries.map f (hannaConjSeries r)
        = PowerSeries.map f (hannaConjSeries r) *
            ((1 - PowerSeries.C (f r) * hannaConjSeries (f r)) *
              (1 + PowerSeries.C (f r) * hannaGenSeries (f r))) := by rw [hinv', mul_one]
    _ = PowerSeries.map f (hannaConjSeries r) *
          (1 + PowerSeries.C (f r) * hannaGenSeries (f r)) *
          (1 - PowerSeries.C (f r) * hannaConjSeries (f r)) := by ring
    _ = hannaConjSeries (f r) := by rw [hWAf, hAW']

/-- Universal polynomial specialization: over every commutative ring `R`, `hannaGenCoeff r n` is
obtained by evaluating the integer polynomial `hannaPoly n` at `r` (so `seqA n = (hannaPoly n).eval
3`). -/
theorem hannaGenCoeff_eq_eval_hannaPoly {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    hannaGenCoeff r n = Polynomial.eval₂ (Int.castRingHom R) r (hannaPoly n) := by
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) r
  have hφX : φ Polynomial.X = r := Polynomial.eval₂_X (Int.castRingHom R) r
  have hm := congrArg (PowerSeries.coeff n) (map_hannaGenSeries φ Polynomial.X)
  rw [hφX, PowerSeries.coeff_map] at hm
  simpa only [hannaGenSeries, PowerSeries.coeff_mk, hannaPoly, φ,
    Polynomial.coe_eval₂RingHom] using hm.symm

private lemma hannaGenCoeff_int_eq_eval (c : ℤ) (n : ℕ) :
    hannaGenCoeff c n = Polynomial.eval c (hannaPoly n) := by
  rw [hannaGenCoeff_eq_eval_hannaPoly,
    show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]; rfl

private lemma seqA_eq_eval (n : ℕ) : seqA n = Polynomial.eval 3 (hannaPoly n) :=
  hannaGenCoeff_int_eq_eval 3 n

/-- Canonical generating-function characterization of OEIS A372536: `seriesA` is the unique
solution of `IsHannaSeries 3` in `PowerSeries ℤ`, and its coefficients are `seqA n`. -/
theorem seriesA_spec :
    IsHannaSeries (3 : ℤ) seriesA ∧
      (∀ n : ℕ, PowerSeries.coeff n seriesA = seqA n) ∧
      ∀ B : PowerSeries ℤ, IsHannaSeries (3 : ℤ) B → B = seriesA :=
  ⟨isHannaSeries_hannaGenSeries 3, fun _ => PowerSeries.coeff_mk _ _,
    fun _ hB => eq_hannaGenSeries_of_isHannaSeries 3 hB⟩

private lemma hannaConjAndGen_small {R : Type*} [CommRing R] (r : R) :
    hannaConjCoeff r 2 = r ∧
      hannaGenCoeff r 2 = 2 * r ∧
      hannaConjCoeff r 3 = 2 * r ^ 2 - 2 * r ∧
      hannaGenCoeff r 3 = 5 * r ^ 2 - 2 * r ∧
      hannaConjCoeff r 4 = 5 * r ^ 3 - 8 * r ^ 2 ∧
      hannaGenCoeff r 4 = 14 * r ^ 3 - 12 * r ^ 2 ∧
      hannaConjCoeff r 5 = 14 * r ^ 4 - 30 * r ^ 3 + 7 * r ^ 2 + 2 * r ∧
      hannaGenCoeff r 5 = 42 * r ^ 4 - 56 * r ^ 3 + 7 * r ^ 2 + 2 * r ∧
      hannaConjCoeff r 6 = 42 * r ^ 5 - 112 * r ^ 4 + 54 * r ^ 3 + 12 * r ^ 2 ∧
      hannaGenCoeff r 6 = 132 * r ^ 5 - 240 * r ^ 4 + 72 * r ^ 3 + 16 * r ^ 2 := by
  let w := hannaConjCoeff r
  let a := hannaGenCoeff r
  have hw0 : w 0 = 0 := hannaConjCoeff_zero _
  have hw1 : w 1 = 1 := hannaConjCoeff_one _
  have ha1 : a 1 = 1 := hannaGenCoeff_one _
  have sp2 : ∀ m : ℕ, 1 ≤ m →
      seqPowCoeff w 2 m = (Finset.Icc 1 (m - 1)).sum (fun i => w i * w (m - i)) := by
    intro m _
    rw [seqPowCoeff_succ]
    symm
    have h1 : (Finset.range (m + 1)).sum (fun i => seqPowCoeff w 1 i * w (m - i)) =
        (Finset.range (m + 1)).sum (fun i => w i * w (m - i)) :=
      Finset.sum_congr rfl (fun i _ => by rw [seqPowCoeff_one])
    rw [h1]
    refine Finset.sum_subset
      (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i hi hni => ?_)
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hni
    rcases (show i = 0 ∨ i = m from by omega) with rfl | rfl
    · rw [hw0, zero_mul]
    · rw [Nat.sub_self, hw0, mul_zero]
  have spS : ∀ p m : ℕ, 1 ≤ p → seqPowCoeff w (p + 1) m =
      (Finset.Icc p (m - 1)).sum (fun i => seqPowCoeff w p i * w (m - i)) := by
    intro p m hp
    rw [seqPowCoeff_succ]
    symm
    refine Finset.sum_subset
      (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i hi hni => ?_)
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hni
    by_cases hip : i < p
    · rw [seqPowCoeff_eq_zero_of_lt hw0 hip, zero_mul]
    · have him : i = m := by omega
      rw [him, Nat.sub_self, hw0, mul_zero]
  have icc_step : ∀ (f : ℕ → R) (lo hi : ℕ), lo ≤ hi →
      (Finset.Icc lo hi).sum f = f lo + (Finset.Icc (lo + 1) hi).sum f := by
    intro f lo hi _
    have heq : Finset.Icc lo hi = insert lo (Finset.Icc (lo + 1) hi) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [heq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have w2_2 : seqPowCoeff w 2 2 = 1 := by
    rw [sp2 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, hw1, mul_one]
  have hw2 : w 2 = r := by
    change hannaConjCoeff r 2 = r
    rw [hannaConjCoeff_rec r (by omega)]
    simp only [show 2 / 2 = 1 from rfl, Finset.Icc_self,
      Finset.sum_singleton, show Finset.Icc 2 1 = ∅ from Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
    change r * a 1 * seqPowCoeff w 2 2 - 0 = r
    rw [ha1, w2_2]
    ring
  have ha2 : a 2 = 2 * r := by
    change hannaGenCoeff r 2 = 2 * r
    rw [hannaGenCoeff_rec r (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 2 + r * (a 1 * w 1) = 2 * r
    rw [hw2, ha1, hw1]
    ring
  have w2_3 : seqPowCoeff w 2 3 = 2 * r := by
    rw [sp2 3 (by omega), icc_step _ 1 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, hw1, hw2]
    ring
  have w3_3 : seqPowCoeff w 3 3 = 1 := by
    rw [spS 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w2_2, hw1, mul_one]
  have hw3 : w 3 = 2 * r ^ 2 - 2 * r := by
    change hannaConjCoeff r 3 = _
    rw [hannaConjCoeff_rec r (by omega)]
    simp only [show 3 / 2 = 1 from rfl, show (3 + 1) / 2 = 2 from rfl, Finset.Icc_self,
      Finset.sum_singleton]
    change r * a 1 * seqPowCoeff w 2 3 - a 2 * seqPowCoeff w 3 3 = _
    rw [ha1, ha2, w2_3, w3_3]
    ring
  have ha3 : a 3 = 5 * r ^ 2 - 2 * r := by
    change hannaGenCoeff r 3 = _
    rw [hannaGenCoeff_rec r (by omega), icc_step _ 1 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 3 + r * (a 1 * w 2 + a 2 * w 1) = _
    rw [hw3, ha1, ha2, hw1, hw2]
    ring
  have w2_4 : seqPowCoeff w 2 4 = 5 * r ^ 2 - 4 * r := by
    rw [sp2 4 (by omega), icc_step _ 1 3 (by omega), icc_step _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, hw1, hw2, hw3]
    ring
  have w3_4 : seqPowCoeff w 3 4 = 3 * r := by
    rw [spS 2 4 (by omega), icc_step _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w2_2, w2_3, hw1, hw2]
    ring
  have w4_4 : seqPowCoeff w 4 4 = 1 := by
    rw [spS 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w3_3, hw1, mul_one]
  have hw4 : w 4 = 5 * r ^ 3 - 8 * r ^ 2 := by
    change hannaConjCoeff r 4 = _
    rw [hannaConjCoeff_rec r (by omega), icc_step _ 1 2 (by omega)]
    simp only [Finset.Icc_self,
      Finset.sum_singleton]
    change (r * a 1 * seqPowCoeff w 2 4 + r * a 2 * seqPowCoeff w 4 4) -
      a 2 * seqPowCoeff w 3 4 = _
    rw [ha1, ha2, w2_4, w4_4, w3_4]
    ring
  have ha4 : a 4 = 14 * r ^ 3 - 12 * r ^ 2 := by
    change hannaGenCoeff r 4 = _
    rw [hannaGenCoeff_rec r (by omega), icc_step _ 1 3 (by omega), icc_step _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 4 + r * (a 1 * w 3 + (a 2 * w 2 + a 3 * w 1)) = _
    rw [hw4, ha1, ha2, ha3, hw1, hw2, hw3]
    ring
  have w2_5 : seqPowCoeff w 2 5 = 14 * r ^ 3 - 20 * r ^ 2 := by
    rw [sp2 5 (by omega), icc_step _ 1 4 (by omega), icc_step _ 2 4 (by omega),
      icc_step _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, hw1, hw2, hw3, hw4]
    ring
  have w3_5 : seqPowCoeff w 3 5 = 9 * r ^ 2 - 6 * r := by
    rw [spS 2 5 (by omega), icc_step _ 2 4 (by omega), icc_step _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w2_2, w2_3, w2_4, hw1, hw2, hw3]
    ring
  have w4_5 : seqPowCoeff w 4 5 = 4 * r := by
    rw [spS 3 5 (by omega), icc_step _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w3_3, w3_4, hw1, hw2]
    ring
  have w5_5 : seqPowCoeff w 5 5 = 1 := by
    rw [spS 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w4_4, hw1, mul_one]
  have hw5 : w 5 = 14 * r ^ 4 - 30 * r ^ 3 + 7 * r ^ 2 + 2 * r := by
    change hannaConjCoeff r 5 = _
    rw [hannaConjCoeff_rec r (by omega), icc_step _ 1 2 (by omega), icc_step _ 2 3 (by omega)]
    simp only [Finset.Icc_self,
      Finset.sum_singleton]
    change (r * a 1 * seqPowCoeff w 2 5 + r * a 2 * seqPowCoeff w 4 5) -
      (a 2 * seqPowCoeff w 3 5 + a 3 * seqPowCoeff w 5 5) = _
    rw [ha1, ha2, ha3, w2_5, w4_5, w3_5, w5_5]
    ring
  have ha5 : a 5 = 42 * r ^ 4 - 56 * r ^ 3 + 7 * r ^ 2 + 2 * r := by
    change hannaGenCoeff r 5 = _
    rw [hannaGenCoeff_rec r (by omega), icc_step _ 1 4 (by omega), icc_step _ 2 4 (by omega),
      icc_step _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 5 + r * (a 1 * w 4 + (a 2 * w 3 + (a 3 * w 2 + a 4 * w 1))) = _
    rw [hw5, ha1, ha2, ha3, ha4, hw1, hw2, hw3, hw4]
    ring
  have w2_6 : seqPowCoeff w 2 6 = 42 * r ^ 4 - 84 * r ^ 3 + 18 * r ^ 2 + 4 * r := by
    rw [sp2 6 (by omega), icc_step _ 1 5 (by omega), icc_step _ 2 5 (by omega),
      icc_step _ 3 5 (by omega),
      icc_step _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, hw1, hw2, hw3, hw4, hw5]
    ring
  have w3_6 : seqPowCoeff w 3 6 = 28 * r ^ 3 - 36 * r ^ 2 := by
    rw [spS 2 6 (by omega), icc_step _ 2 5 (by omega), icc_step _ 3 5 (by omega),
      icc_step _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w2_2, w2_3, w2_4, w2_5, hw1, hw2, hw3, hw4]
    ring
  have w4_6 : seqPowCoeff w 4 6 = 14 * r ^ 2 - 8 * r := by
    rw [spS 3 6 (by omega), icc_step _ 3 5 (by omega), icc_step _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w3_3, w3_4, w3_5, hw1, hw2, hw3]
    ring
  have w5_6 : seqPowCoeff w 5 6 = 5 * r := by
    rw [spS 4 6 (by omega), icc_step _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w4_4, w4_5, hw1, hw2]
    ring
  have w6_6 : seqPowCoeff w 6 6 = 1 := by
    rw [spS 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, w5_5, hw1, mul_one]
  have hw6 : w 6 = 42 * r ^ 5 - 112 * r ^ 4 + 54 * r ^ 3 + 12 * r ^ 2 := by
    change hannaConjCoeff r 6 = _
    rw [hannaConjCoeff_rec r (by omega), icc_step _ 1 3 (by omega), icc_step _ 2 3 (by omega),
      icc_step _ 2 3 (by omega)]
    simp only [Finset.Icc_self,
      Finset.sum_singleton]
    change (r * a 1 * seqPowCoeff w 2 6 + (r * a 2 * seqPowCoeff w 4 6 +
      r * a 3 * seqPowCoeff w 6 6)) -
      (a 2 * seqPowCoeff w 3 6 + a 3 * seqPowCoeff w 5 6) = _
    rw [ha1, ha2, ha3, w2_6, w4_6, w6_6, w3_6, w5_6]
    ring
  have ha6 : a 6 = 132 * r ^ 5 - 240 * r ^ 4 + 72 * r ^ 3 + 16 * r ^ 2 := by
    change hannaGenCoeff r 6 = _
    rw [hannaGenCoeff_rec r (by omega), icc_step _ 1 5 (by omega), icc_step _ 2 5 (by omega),
      icc_step _ 3 5 (by omega), icc_step _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 6 + r * (a 1 * w 5 + (a 2 * w 4 + (a 3 * w 3 + (a 4 * w 2 + a 5 * w 1)))) = _
    rw [hw6, ha1, ha2, ha3, ha4, ha5, hw1, hw2, hw3, hw4, hw5]
    ring
  exact ⟨hw2, ha2, hw3, ha3, hw4, ha4, hw5, ha5, hw6, ha6⟩

/-- Exact closed forms of the first six universal deformation polynomials `P_1, ..., P_6` in
`Polynomial ℤ`. -/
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
  obtain ⟨_, h2, _, h3, _, h4, _, h5, _, h6⟩ :=
    hannaConjAndGen_small (Polynomial.X : Polynomial ℤ)
  exact ⟨hannaGenCoeff_one _, h2, h3, h4, h5, h6⟩

/-- Exact initial terms `a(1), ..., a(10)` of OEIS A372536 (with `a(0) = 0`), matching
`1, 6, 39, 270, 1959, 14724, 113706, 896994, 7198257, 58580766`. -/
theorem seqA_initial :
    seqA 0 = 0 ∧ seqA 1 = 1 ∧ seqA 2 = 6 ∧ seqA 3 = 39 ∧ seqA 4 = 270 ∧ seqA 5 = 1959 ∧
      seqA 6 = 14724 ∧ seqA 7 = 113706 ∧ seqA 8 = 896994 ∧ seqA 9 = 7198257 ∧
      seqA 10 = 58580766 := by
  obtain ⟨hw2, ha2, hw3, ha3, hw4, ha4, hw5, ha5, hw6, ha6⟩ := hannaConjAndGen_small (3 : ℤ)
  let w := hannaConjCoeff (3 : ℤ)
  let a := hannaGenCoeff (3 : ℤ)
  have hw0 : w 0 = 0 := hannaConjCoeff_zero _
  have hw1 : w 1 = 1 := hannaConjCoeff_one _
  have ha1 : a 1 = 1 := hannaGenCoeff_one _
  have vw2 : w 2 = 3 := by simpa only [w] using hw2
  have va2 : a 2 = 6 := by norm_num [a, ha2]
  have vw3 : w 3 = 12 := by norm_num [w, hw3]
  have va3 : a 3 = 39 := by norm_num [a, ha3]
  have vw4 : w 4 = 63 := by norm_num [w, hw4]
  have va4 : a 4 = 270 := by norm_num [a, ha4]
  have vw5 : w 5 = 393 := by norm_num [w, hw5]
  have va5 : a 5 = 1959 := by norm_num [a, ha5]
  have vw6 : w 6 = 2700 := by norm_num [w, hw6]
  have va6 : a 6 = 14724 := by norm_num [a, ha6]
  have icc_s : ∀ (f : ℕ → ℤ) (lo hi : ℕ), lo ≤ hi →
      (Finset.Icc lo hi).sum f = f lo + (Finset.Icc (lo + 1) hi).sum f := by
    intro f lo hi hle
    rw [show Finset.Icc lo hi = insert lo (Finset.Icc (lo + 1) hi) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have spS : ∀ p m : ℕ, 1 ≤ p → seqPowCoeff w (p + 1) m =
      (Finset.Icc p (m - 1)).sum (fun i => seqPowCoeff w p i * w (m - i)) := by
    intro p m _
    rw [seqPowCoeff_succ]
    symm
    refine Finset.sum_subset
      (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i hi hni => ?_)
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hni
    by_cases hip : i < p
    · rw [seqPowCoeff_eq_zero_of_lt hw0 hip, zero_mul]
    · rw [show i = m from by omega, Nat.sub_self, hw0, mul_zero]
  have sp1 : ∀ m : ℕ, 1 ≤ m → seqPowCoeff w 1 m = w m := fun m _ => seqPowCoeff_one w m
  -- Evaluate seqPowCoeff w p m for 2 <= p <= 10, p <= m <= 10 incrementally
  have p2_2 : seqPowCoeff w 2 2 = 1 := by
    rw [spS 1 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), hw1]; norm_num
  have p2_3 : seqPowCoeff w 2 3 = 6 := by
    rw [spS 1 3 (by omega), icc_s _ 1 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega), hw1,
      vw2]; norm_num
  have p2_4 : seqPowCoeff w 2 4 = 33 := by
    rw [spS 1 4 (by omega), icc_s _ 1 3 (by omega), icc_s _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), hw1, vw2, vw3]; norm_num
  have p2_5 : seqPowCoeff w 2 5 = 198 := by
    rw [spS 1 5 (by omega), icc_s _ 1 4 (by omega), icc_s _ 2 4 (by omega),
      icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), sp1 4 (by omega), hw1, vw2, vw3, vw4]; norm_num
  have p2_6 : seqPowCoeff w 2 6 = 1308 := by
    rw [spS 1 6 (by omega), icc_s _ 1 5 (by omega), icc_s _ 2 5 (by omega),
      icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), sp1 4 (by omega), sp1 5 (by omega), hw1, vw2, vw3, vw4, vw5]; norm_num
  have p2_7 : seqPowCoeff w 2 7 = 9270 := by
    rw [spS 1 7 (by omega), icc_s _ 1 6 (by omega), icc_s _ 2 6 (by omega),
      icc_s _ 3 6 (by omega), icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), sp1 4 (by omega), sp1 5 (by omega), sp1 6 (by omega), hw1, vw2, vw3, vw4,
      vw5, vw6]; norm_num
  have p3_3 : seqPowCoeff w 3 3 = 1 := by
    rw [spS 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, hw1]
    norm_num
  have p3_4 : seqPowCoeff w 3 4 = 9 := by
    rw [spS 2 4 (by omega), icc_s _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, hw1, vw2]
    norm_num
  have p3_5 : seqPowCoeff w 3 5 = 63 := by
    rw [spS 2 5 (by omega), icc_s _ 2 4 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, p2_4, hw1, vw2, vw3]
    norm_num
  have p3_6 : seqPowCoeff w 3 6 = 432 := by
    rw [spS 2 6 (by omega), icc_s _ 2 5 (by omega), icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, p2_4, p2_5, hw1, vw2, vw3, vw4]
    norm_num
  have p3_7 : seqPowCoeff w 3 7 = 3069 := by
    rw [spS 2 7 (by omega), icc_s _ 2 6 (by omega), icc_s _ 3 6 (by omega),
      icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, p2_4, p2_5, p2_6, hw1, vw2, vw3,
      vw4, vw5]
    norm_num
  have p4_4 : seqPowCoeff w 4 4 = 1 := by
    rw [spS 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, hw1]
    norm_num
  have p4_5 : seqPowCoeff w 4 5 = 12 := by
    rw [spS 3 5 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, p3_4, hw1, vw2]
    norm_num
  have p4_6 : seqPowCoeff w 4 6 = 102 := by
    rw [spS 3 6 (by omega), icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, p3_4, p3_5, hw1, vw2, vw3]
    norm_num
  have p4_7 : seqPowCoeff w 4 7 = 792 := by
    rw [spS 3 7 (by omega), icc_s _ 3 6 (by omega), icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, p3_4, p3_5, p3_6, hw1, vw2, vw3, vw4]
    norm_num
  have p5_5 : seqPowCoeff w 5 5 = 1 := by
    rw [spS 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p4_4, hw1]
    norm_num
  have p5_6 : seqPowCoeff w 5 6 = 15 := by
    rw [spS 4 6 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p4_4, p4_5, hw1, vw2]
    norm_num
  have p5_7 : seqPowCoeff w 5 7 = 150 := by
    rw [spS 4 7 (by omega), icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p4_4, p4_5, p4_6, hw1, vw2, vw3]
    norm_num
  have p6_6 : seqPowCoeff w 6 6 = 1 := by
    rw [spS 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p5_5, hw1]
    norm_num
  have p6_7 : seqPowCoeff w 6 7 = 18 := by
    rw [spS 5 7 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p5_5, p5_6, hw1, vw2]
    norm_num
  have p7_7 : seqPowCoeff w 7 7 = 1 := by
    rw [spS 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p6_6, hw1]
    norm_num
  have vw7 : w 7 = 19638 := by
    change hannaConjCoeff 3 7 = _
    rw [hannaConjCoeff_rec 3 (by omega), icc_s _ 1 3 (by omega), icc_s _ 2 3 (by omega),
      icc_s _ 2 4 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change (3 * a 1 * seqPowCoeff w 2 7 + (3 * a 2 * seqPowCoeff w 4 7 +
      3 * a 3 * seqPowCoeff w 6 7)) -
      (a 2 * seqPowCoeff w 3 7 + (a 3 * seqPowCoeff w 5 7 + a 4 * seqPowCoeff w 7 7)) = _
    norm_num [ha1, va2, va3, va4, p2_7, p4_7, p6_7, p3_7, p5_7, p7_7]
  have va7 : a 7 = 113706 := by
    change hannaGenCoeff 3 7 = _
    rw [hannaGenCoeff_rec 3 (by omega), icc_s _ 1 6 (by omega), icc_s _ 2 6 (by omega),
      icc_s _ 3 6 (by omega), icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 7 + 3 * (a 1 * w 6 + (a 2 * w 5 + (a 3 * w 4 + (a 4 * w 3 + (a 5 * w 2 +
      a 6 * w 1))))) = _
    norm_num [vw7, ha1, va2, va3, va4, va5, va6, hw1, vw2, vw3, vw4, vw5, vw6]
  have p2_8 : seqPowCoeff w 2 8 = 68877 := by
    rw [spS 1 8 (by omega), icc_s _ 1 7 (by omega), icc_s _ 2 7 (by omega),
      icc_s _ 3 7 (by omega), icc_s _ 4 7 (by omega), icc_s _ 5 7 (by omega),
      icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), sp1 4 (by omega), sp1 5 (by omega), sp1 6 (by omega), sp1 7 (by omega),
      hw1, vw2, vw3, vw4, vw5, vw6, vw7]; norm_num
  have p3_8 : seqPowCoeff w 3 8 = 22707 := by
    rw [spS 2 8 (by omega), icc_s _ 2 7 (by omega), icc_s _ 3 7 (by omega),
      icc_s _ 4 7 (by omega), icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, hw1,
      vw2, vw3, vw4, vw5, vw6]; norm_num
  have p4_8 : seqPowCoeff w 4 8 = 6081 := by
    rw [spS 3 8 (by omega), icc_s _ 3 7 (by omega), icc_s _ 4 7 (by omega),
      icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, p3_4, p3_5, p3_6, p3_7, hw1, vw2, vw3,
      vw4, vw5]; norm_num
  have p5_8 : seqPowCoeff w 5 8 = 1305 := by
    rw [spS 4 8 (by omega), icc_s _ 4 7 (by omega), icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p4_4, p4_5, p4_6, p4_7, hw1, vw2, vw3, vw4]
    norm_num
  have p6_8 : seqPowCoeff w 6 8 = 207 := by
    rw [spS 5 8 (by omega), icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p5_5, p5_6, p5_7, hw1, vw2, vw3]; norm_num
  have p7_8 : seqPowCoeff w 7 8 = 21 := by
    rw [spS 6 8 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p6_6, p6_7, hw1, vw2]; norm_num
  have p8_8 : seqPowCoeff w 8 8 = 1 := by
    rw [spS 7 8 (by omega)]; simp only [Finset.Icc_self, Finset.sum_singleton, p7_7, hw1]; norm_num
  have vw8 : w 8 = 148311 := by
    change hannaConjCoeff 3 8 = _
    rw [hannaConjCoeff_rec 3 (by omega), icc_s _ 1 4 (by omega), icc_s _ 2 4 (by omega),
      icc_s _ 3 4 (by omega),
      icc_s _ 2 4 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change (3 * a 1 * seqPowCoeff w 2 8 + (3 * a 2 * seqPowCoeff w 4 8 +
      (3 * a 3 * seqPowCoeff w 6 8 + 3 * a 4 * seqPowCoeff w 8 8))) -
      (a 2 * seqPowCoeff w 3 8 + (a 3 * seqPowCoeff w 5 8 + a 4 * seqPowCoeff w 7 8)) = _
    norm_num [ha1, va2, va3, va4, p2_8, p4_8, p6_8, p8_8, p3_8, p5_8, p7_8]
  have va8 : a 8 = 896994 := by
    change hannaGenCoeff 3 8 = _
    rw [hannaGenCoeff_rec 3 (by omega), icc_s _ 1 7 (by omega), icc_s _ 2 7 (by omega),
      icc_s _ 3 7 (by omega),
      icc_s _ 4 7 (by omega), icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 8 + 3 * (a 1 * w 7 + (a 2 * w 6 + (a 3 * w 5 + (a 4 * w 4 + (a 5 * w 3 + (a 6 * w 2 +
      a 7 * w 1)))))) = _
    norm_num [vw8, ha1, va2, va3, va4, va5, va6, va7, hw1, vw2, vw3, vw4, vw5, vw6, vw7]
  have p2_9 : seqPowCoeff w 2 9 = 528768 := by
    rw [spS 1 9 (by omega), icc_s _ 1 8 (by omega), icc_s _ 2 8 (by omega),
      icc_s _ 3 8 (by omega), icc_s _ 4 8 (by omega), icc_s _ 5 8 (by omega),
      icc_s _ 6 8 (by omega), icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), sp1 4 (by omega), sp1 5 (by omega), sp1 6 (by omega), sp1 7 (by omega),
      sp1 8 (by omega), hw1, vw2, vw3, vw4, vw5, vw6, vw7, vw8]; norm_num
  have p3_9 : seqPowCoeff w 3 9 = 173664 := by
    rw [spS 2 9 (by omega), icc_s _ 2 8 (by omega), icc_s _ 3 8 (by omega),
      icc_s _ 4 8 (by omega), icc_s _ 5 8 (by omega), icc_s _ 6 8 (by omega),
      icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8,
      hw1, vw2, vw3, vw4, vw5, vw6, vw7]; norm_num
  have p4_9 : seqPowCoeff w 4 9 = 47304 := by
    rw [spS 3 9 (by omega), icc_s _ 3 8 (by omega), icc_s _ 4 8 (by omega),
      icc_s _ 5 8 (by omega), icc_s _ 6 8 (by omega), icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, hw1,
      vw2, vw3, vw4, vw5, vw6]; norm_num
  have p5_9 : seqPowCoeff w 5 9 = 10830 := by
    rw [spS 4 9 (by omega), icc_s _ 4 8 (by omega), icc_s _ 5 8 (by omega),
      icc_s _ 6 8 (by omega), icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p4_4, p4_5, p4_6, p4_7, p4_8, hw1, vw2, vw3,
      vw4, vw5]; norm_num
  have p6_9 : seqPowCoeff w 6 9 = 1998 := by
    rw [spS 5 9 (by omega), icc_s _ 5 8 (by omega), icc_s _ 6 8 (by omega), icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p5_5, p5_6, p5_7, p5_8, hw1, vw2, vw3, vw4]
    norm_num
  have p7_9 : seqPowCoeff w 7 9 = 273 := by
    rw [spS 6 9 (by omega), icc_s _ 6 8 (by omega), icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p6_6, p6_7, p6_8, hw1, vw2, vw3]; norm_num
  have p8_9 : seqPowCoeff w 8 9 = 24 := by
    rw [spS 7 9 (by omega), icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p7_7, p7_8, hw1, vw2]; norm_num
  have p9_9 : seqPowCoeff w 9 9 = 1 := by
    rw [spS 8 9 (by omega)]; simp only [Finset.Icc_self, Finset.sum_singleton, p8_8, hw1]; norm_num
  have vw9 : w 9 = 1150959 := by
    change hannaConjCoeff 3 9 = _
    rw [hannaConjCoeff_rec 3 (by omega), icc_s _ 1 4 (by omega), icc_s _ 2 4 (by omega),
      icc_s _ 3 4 (by omega),
      icc_s _ 2 5 (by omega), icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change (3 * a 1 * seqPowCoeff w 2 9 + (3 * a 2 * seqPowCoeff w 4 9 +
      (3 * a 3 * seqPowCoeff w 6 9 + 3 * a 4 * seqPowCoeff w 8 9))) -
      (a 2 * seqPowCoeff w 3 9 + (a 3 * seqPowCoeff w 5 9 + (a 4 * seqPowCoeff w 7 9 +
        a 5 * seqPowCoeff w 9 9))) = _
    norm_num [ha1, va2, va3, va4, va5, p2_9, p4_9, p6_9, p8_9, p3_9, p5_9, p7_9, p9_9]
  have va9 : a 9 = 7198257 := by
    change hannaGenCoeff 3 9 = _
    rw [hannaGenCoeff_rec 3 (by omega), icc_s _ 1 8 (by omega), icc_s _ 2 8 (by omega),
      icc_s _ 3 8 (by omega),
      icc_s _ 4 8 (by omega), icc_s _ 5 8 (by omega), icc_s _ 6 8 (by omega),
        icc_s _ 7 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 9 + 3 * (a 1 * w 8 + (a 2 * w 7 + (a 3 * w 6 + (a 4 * w 5 + (a 5 * w 4 + (a 6 * w 3 +
      (a 7 * w 2 + a 8 * w 1))))))) = _
    norm_num [vw9, ha1, va2, va3, va4, va5, va6, va7, va8, hw1, vw2, vw3, vw4, vw5, vw6, vw7, vw8]
  have p2_10 : seqPowCoeff w 2 10 = 4157745 := by
    rw [spS 1 10 (by omega), icc_s _ 1 9 (by omega), icc_s _ 2 9 (by omega),
      icc_s _ 3 9 (by omega), icc_s _ 4 9 (by omega), icc_s _ 5 9 (by omega),
      icc_s _ 6 9 (by omega), icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, sp1 1 (by omega), sp1 2 (by omega),
      sp1 3 (by omega), sp1 4 (by omega), sp1 5 (by omega), sp1 6 (by omega), sp1 7 (by omega),
      sp1 8 (by omega), sp1 9 (by omega), hw1, vw2, vw3, vw4, vw5, vw6, vw7, vw8, vw9]; norm_num
  have p3_10 : seqPowCoeff w 3 10 = 1362096 := by
    rw [spS 2 10 (by omega), icc_s _ 2 9 (by omega), icc_s _ 3 9 (by omega),
      icc_s _ 4 9 (by omega), icc_s _ 5 9 (by omega), icc_s _ 6 9 (by omega),
      icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8,
      p2_9, hw1, vw2, vw3, vw4, vw5, vw6, vw7, vw8]; norm_num
  have p4_10 : seqPowCoeff w 4 10 = 374526 := by
    rw [spS 3 10 (by omega), icc_s _ 3 9 (by omega), icc_s _ 4 9 (by omega),
      icc_s _ 5 9 (by omega), icc_s _ 6 9 (by omega), icc_s _ 7 9 (by omega),
      icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9,
      hw1, vw2, vw3, vw4, vw5, vw6, vw7]; norm_num
  have p5_10 : seqPowCoeff w 5 10 = 88893 := by
    rw [spS 4 10 (by omega), icc_s _ 4 9 (by omega), icc_s _ 5 9 (by omega),
      icc_s _ 6 9 (by omega), icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p4_4, p4_5, p4_6, p4_7, p4_8, p4_9, hw1,
      vw2, vw3, vw4, vw5, vw6]; norm_num
  have p6_10 : seqPowCoeff w 6 10 = 17883 := by
    rw [spS 5 10 (by omega), icc_s _ 5 9 (by omega), icc_s _ 6 9 (by omega),
      icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p5_5, p5_6, p5_7, p5_8, p5_9, hw1, vw2, vw3,
      vw4, vw5]; norm_num
  have p7_10 : seqPowCoeff w 7 10 = 2898 := by
    rw [spS 6 10 (by omega), icc_s _ 6 9 (by omega), icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p6_6, p6_7, p6_8, p6_9, hw1, vw2, vw3, vw4]
    norm_num
  have p8_10 : seqPowCoeff w 8 10 = 348 := by
    rw [spS 7 10 (by omega), icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p7_7, p7_8, p7_9, hw1, vw2, vw3]; norm_num
  have p9_10 : seqPowCoeff w 9 10 = 27 := by
    rw [spS 8 10 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, p8_8, p8_9, hw1, vw2]; norm_num
  have p10_10 : seqPowCoeff w 10 10 = 1 := by
    rw [spS 9 10 (by omega)]; simp only [Finset.Icc_self, Finset.sum_singleton, p9_9, hw1]; norm_num
  have vw10 : w 10 = 9120015 := by
    change hannaConjCoeff 3 10 = _
    rw [hannaConjCoeff_rec 3 (by omega), icc_s _ 1 5 (by omega), icc_s _ 2 5 (by omega),
      icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega),
      icc_s _ 2 5 (by omega), icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change (3 * a 1 * seqPowCoeff w 2 10 + (3 * a 2 * seqPowCoeff w 4 10 +
      (3 * a 3 * seqPowCoeff w 6 10 + (3 * a 4 * seqPowCoeff w 8 10 +
      3 * a 5 * seqPowCoeff w 10 10)))) -
      (a 2 * seqPowCoeff w 3 10 + (a 3 * seqPowCoeff w 5 10 + (a 4 * seqPowCoeff w 7 10 +
        a 5 * seqPowCoeff w 9 10))) = _
    norm_num [ha1, va2, va3, va4, va5, p2_10, p4_10, p6_10, p8_10, p10_10, p3_10, p5_10, p7_10,
      p9_10]
  have va10 : a 10 = 58580766 := by
    change hannaGenCoeff 3 10 = _
    rw [hannaGenCoeff_rec 3 (by omega), icc_s _ 1 9 (by omega), icc_s _ 2 9 (by omega),
      icc_s _ 3 9 (by omega),
      icc_s _ 4 9 (by omega), icc_s _ 5 9 (by omega), icc_s _ 6 9 (by omega),
        icc_s _ 7 9 (by omega), icc_s _ 8 9 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    change w 10 + 3 * (a 1 * w 9 + (a 2 * w 8 + (a 3 * w 7 + (a 4 * w 6 + (a 5 * w 5 +
      (a 6 * w 4 + (a 7 * w 3 + (a 8 * w 2 + a 9 * w 1)))))))) = _
    norm_num [vw10, ha1, va2, va3, va4, va5, va6, va7, va8, va9, hw1, vw2, vw3, vw4, vw5, vw6,
      vw7, vw8, vw9]
  exact ⟨hannaGenCoeff_zero _, hannaGenCoeff_one _, va2, va3, va4, va5, va6, va7, va8, va9, va10⟩

/-! ## Section 2: Series Reversion and All Five Functional Equations of Paul D. Hanna -/

private lemma unitSqSeries_mul {R : Type*} [CommRing R] (r : R) :
    PowerSeries.mk (unitSqCoeff r) * (1 + PowerSeries.C r * PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 2 := by
  have hexp : (1 + PowerSeries.C r * PowerSeries.X) ^ 2 =
      1 + PowerSeries.C (2 * r) * PowerSeries.X + PowerSeries.C (r ^ 2) * PowerSeries.X ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  ext n
  simp only [mul_add, mul_one, map_add, PowerSeries.coeff_X_pow]
  have h1 : ∀ f : PowerSeries R, ∀ c : R, ∀ m : ℕ,
      PowerSeries.coeff (m + 1) (f * (PowerSeries.C c * PowerSeries.X)) =
        c * PowerSeries.coeff m f := fun f c m => by
    rw [show f * (PowerSeries.C c * PowerSeries.X) = PowerSeries.C c * (PowerSeries.X * f) from
      by ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have h2 : ∀ f : PowerSeries R, ∀ c : R, ∀ m : ℕ,
      PowerSeries.coeff (m + 2) (f * (PowerSeries.C c * PowerSeries.X ^ 2)) =
        c * PowerSeries.coeff m f := fun f c m => by
    rw [show f * (PowerSeries.C c * PowerSeries.X ^ 2) =
      PowerSeries.C c * (PowerSeries.X * (PowerSeries.X * f)) from by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  rcases n with _ | _ | _ | _ | k
  · rw [if_neg (by omega), PowerSeries.coeff_mk, unitSqCoeff_zero, zero_add,
      coeff_zero_eq_const, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, mul_zero,
      zero_add, coeff_zero_eq_const, map_mul, map_mul,
      map_pow (PowerSeries.constantCoeff) PowerSeries.X 2, PowerSeries.constantCoeff_X,
      zero_pow (by omega : 2 ≠ 0), mul_zero, mul_zero]
  · rw [if_neg (by omega), h1, PowerSeries.coeff_mk, PowerSeries.coeff_mk, unitSqCoeff_one,
      unitSqCoeff_zero, mul_zero, add_zero, zero_add,
      show PowerSeries.mk (unitSqCoeff r) * (PowerSeries.C (r ^ 2) * PowerSeries.X ^ 2) =
        PowerSeries.X * (PowerSeries.X * (PowerSeries.C (r ^ 2) * PowerSeries.mk (unitSqCoeff r)))
        from by ring, PowerSeries.coeff_succ_X_mul, coeff_zero_eq_const, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  · rw [if_pos rfl, h1, h2, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      unitSqCoeff_add_two r 0, unitSqCoeff_one, unitSqCoeff_zero]
    push_cast; ring
  · rw [if_neg (by omega), h1, h2, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, unitSqCoeff_add_two r 1, unitSqCoeff_add_two r 0, unitSqCoeff_one]
    push_cast; ring
  · rw [if_neg (by omega), h1, h2, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, unitSqCoeff_add_two r (k + 2), unitSqCoeff_add_two r (k + 1),
      unitSqCoeff_add_two r k]
    push_cast; ring

private lemma unitSqSeries_unique {R : Type*} [CommRing R] (r : R) {U : PowerSeries R}
    (hU : U * (1 + PowerSeries.C r * PowerSeries.X) ^ 2 = PowerSeries.X ^ 2) :
    U = PowerSeries.mk (unitSqCoeff r) := by
  have hc : PowerSeries.constantCoeff ((1 + PowerSeries.C r * PowerSeries.X) ^ 2) = 1 := by
    simp only [map_pow, map_add, map_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, add_zero, one_pow]
  have hu : IsUnit ((1 + PowerSeries.C r * PowerSeries.X) ^ 2) := isUnit_of_const_one hc
  exact hu.mul_right_cancel (hU.trans (unitSqSeries_mul r).symm)

private lemma X_mul_cancel {R : Type*} [Semiring R] {f g : PowerSeries R}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hn

private lemma subst_unitSq_eq_X_mul_rev {R : Type*} [CommRing R] (r : R) :
    PowerSeries.subst (PowerSeries.mk (unitSqCoeff r)) (hannaGenSeries r) =
      PowerSeries.X * hannaRevSeries r := by
  have hA0 : PowerSeries.coeff 0 (hannaGenSeries r) = 0 := coeff_hannaGen_zero r
  have hU0 : PowerSeries.coeff 0 (PowerSeries.mk (unitSqCoeff r)) = 0 := coeff_unitSq_zero r
  have hU1 : PowerSeries.coeff 1 (PowerSeries.mk (unitSqCoeff r)) = 0 := coeff_unitSq_one r
  ext m
  rw [coeff_subst_eq_sum_half hA0 hU0 hU1]
  rcases m with _ | _ | n
  · have he : Finset.Icc 1 (0 / 2) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he, Finset.sum_empty, coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  · have he : Finset.Icc 1 (1 / 2) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he, Finset.sum_empty, PowerSeries.coeff_succ_X_mul, hannaRevSeries, PowerSeries.coeff_mk]
    rfl
  · rw [PowerSeries.coeff_succ_X_mul, hannaRevSeries, PowerSeries.coeff_mk, hannaRevCoeff]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hannaGenSeries, PowerSeries.coeff_mk, ← seqPowCoeff_eq_coeff_pow (unitSqCoeff r) k (n + 2)]
    rfl

/-- Unique two-sided series reversion theorem: `hannaRevSeries r` is the unique compositional
inverse of `hannaGenSeries r` over every commutative ring `R`. -/
theorem isSeriesReversion_hannaRevSeries {R : Type*} [CommRing R] (r : R) :
    IsSeriesReversion (hannaGenSeries r) (hannaRevSeries r) ∧
      ∀ B : PowerSeries R, IsSeriesReversion (hannaGenSeries r) B → B = hannaRevSeries r := by
  let A : PowerSeries R := hannaGenSeries r
  let U0 : PowerSeries R := PowerSeries.mk (unitSqCoeff r)
  have hAc0 : PowerSeries.constantCoeff A = 0 := coeff_zero_eq_const A ▸ coeff_hannaGen_zero r
  have hA1 : IsUnit (PowerSeries.coeff 1 A) := (coeff_hannaGen_one r).symm ▸ isUnit_one
  let B0 : PowerSeries R := A.substInvOfIsUnit hA1
  have hB0c : PowerSeries.constantCoeff B0 = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit A hA1
  have hB0s : PowerSeries.HasSubst B0 := PowerSeries.HasSubst.substInvOfIsUnit A hA1
  have hAB0 : PowerSeries.subst B0 A = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right A hAc0 hA1
  have hB0A : PowerSeries.subst A B0 = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left A hAc0 hA1
  have hW2s : PowerSeries.HasSubst (hannaConjSeries r ^ 2) :=
    hasSubst_of_coeff_zero (coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega))
  have hsubU : PowerSeries.subst B0 (hannaConjSeries r ^ 2) = U0 := by
    refine unitSqSeries_unique r ?_
    obtain ⟨hWA, _, _⟩ := hannaConjSeries_spec r
    have hmul : hannaConjSeries r ^ 2 * (1 + PowerSeries.C r * A) ^ 2 = A ^ 2 := by
      rw [← mul_pow, hWA]
    have hs := congrArg (PowerSeries.subst B0) hmul
    rw [PowerSeries.subst_mul hB0s, PowerSeries.subst_pow hB0s, PowerSeries.subst_pow hB0s,
      PowerSeries.subst_pow hB0s, PowerSeries.subst_add hB0s,
      show (1 : PowerSeries R) = PowerSeries.C 1 from rfl,
      PowerSeries.subst_C, show (MvPowerSeries.C (1 : R) : PowerSeries R) = 1 from rfl,
      PowerSeries.subst_mul hB0s, PowerSeries.subst_C,
      show (MvPowerSeries.C r : PowerSeries R) = PowerSeries.C r from rfl, hAB0,
      ← PowerSeries.subst_pow hB0s] at hs
    exact hs
  have hB0eq : B0 = hannaRevSeries r := by
    refine X_mul_cancel ?_
    have hs := congrArg (PowerSeries.subst B0) (subst_conj_sq_hannaGenSeries r)
    rw [PowerSeries.subst_comp_subst_apply hW2s hB0s, hsubU, subst_unitSq_eq_X_mul_rev,
      PowerSeries.subst_mul hB0s, PowerSeries.subst_X hB0s, hAB0, mul_comm B0] at hs
    exact hs.symm
  have hrev : IsSeriesReversion A (hannaRevSeries r) := by
    rw [← hB0eq]
    exact ⟨coeff_zero_eq_const B0 ▸ hB0c, hAB0, hB0A⟩
  refine ⟨hrev, fun B hB => ?_⟩
  rcases hB with ⟨hBc0, hAB, _⟩
  have hBs : PowerSeries.HasSubst B := hasSubst_of_coeff_zero hBc0
  have hAs : PowerSeries.HasSubst A := hasSubst_of_coeff_zero (coeff_hannaGen_zero _)
  have hRs : PowerSeries.HasSubst (hannaRevSeries r) := hasSubst_of_coeff_zero hrev.1
  calc
    B = PowerSeries.subst B PowerSeries.X := (PowerSeries.subst_X hBs).symm
    _ = PowerSeries.subst B (PowerSeries.subst A (hannaRevSeries r)) := by rw [hrev.2.2]
    _ = PowerSeries.subst (PowerSeries.subst B A) (hannaRevSeries r) :=
          PowerSeries.subst_comp_subst_apply hAs hBs (hannaRevSeries r)
    _ = PowerSeries.subst PowerSeries.X (hannaRevSeries r) := by rw [hAB]
    _ = hannaRevSeries r := PowerSeries.X_subst (hannaRevSeries r)

/-- Universal polynomial specialization for the reversion sequence: over every commutative ring
`R`, `hannaRevCoeff r n` equals the evaluation of `hannaRevPoly n` at `r`. -/
theorem hannaRevCoeff_eq_eval_hannaRevPoly {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    hannaRevCoeff r n = Polynomial.eval₂ (Int.castRingHom R) r (hannaRevPoly n) := by
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) r
  have hφX : φ Polynomial.X = r := Polynomial.eval₂_X (Int.castRingHom R) r
  obtain ⟨⟨hR0, hAR, hRA⟩, _⟩ := isSeriesReversion_hannaRevSeries (Polynomial.X : Polynomial ℤ)
  obtain ⟨_, huniq⟩ := isSeriesReversion_hannaRevSeries r
  have hRs : PowerSeries.HasSubst (hannaRevSeries (Polynomial.X : Polynomial ℤ)) :=
    hasSubst_of_coeff_zero hR0
  have hAs : PowerSeries.HasSubst (hannaGenSeries (Polynomial.X : Polynomial ℤ)) :=
    hasSubst_of_coeff_zero (coeff_hannaGen_zero _)
  have hmap : PowerSeries.map φ (hannaRevSeries Polynomial.X) = hannaRevSeries r := by
    refine huniq _ ⟨?_, ?_, ?_⟩
    · simp only [PowerSeries.coeff_map, hR0, map_zero]
    · have h1 := congrArg (PowerSeries.map φ) hAR
      rw [PowerSeries.map_X, show (PowerSeries.map φ)
          (PowerSeries.subst (hannaRevSeries Polynomial.X) (hannaGenSeries Polynomial.X)) =
        PowerSeries.subst ((PowerSeries.map φ) (hannaRevSeries Polynomial.X))
          ((PowerSeries.map φ) (hannaGenSeries Polynomial.X)) from
            PowerSeries.map_subst hRs (hannaGenSeries Polynomial.X),
        map_hannaGenSeries, hφX] at h1
      exact h1
    · have h2 := congrArg (PowerSeries.map φ) hRA
      rw [PowerSeries.map_X, show (PowerSeries.map φ)
          (PowerSeries.subst (hannaGenSeries Polynomial.X) (hannaRevSeries Polynomial.X)) =
        PowerSeries.subst ((PowerSeries.map φ) (hannaGenSeries Polynomial.X))
          ((PowerSeries.map φ) (hannaRevSeries Polynomial.X)) from
            PowerSeries.map_subst hAs (hannaRevSeries Polynomial.X),
        map_hannaGenSeries, hφX] at h2
      exact h2
  have hc := congrArg (PowerSeries.coeff n) hmap
  rw [PowerSeries.coeff_map] at hc
  simpa only [hannaRevSeries, PowerSeries.coeff_mk, hannaRevPoly, φ,
    Polynomial.coe_eval₂RingHom] using hc.symm

private lemma hannaRevCoeff_int_eq_eval (c : ℤ) (n : ℕ) :
    hannaRevCoeff c n = Polynomial.eval c (hannaRevPoly n) := by
  rw [hannaRevCoeff_eq_eval_hannaRevPoly,
    show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]; rfl

/-- All five functional equations (1)--(5) of Paul D. Hanna linking the Hanna series
`A = hannaGenSeries r` and its series reversion `R = hannaRevSeries r`, proved uniformly over
every commutative ring `R` and parameter `r : R`. -/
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
  obtain ⟨⟨hR0, hAR, hRA⟩, _⟩ := isSeriesReversion_hannaRevSeries r
  have hf3 : ∀ U : PowerSeries R,
      U * (1 + PowerSeries.C r * PowerSeries.X) ^ 2 = PowerSeries.X ^ 2 →
      PowerSeries.subst U (hannaGenSeries r) = PowerSeries.X * hannaRevSeries r := by
    intro U hU
    rw [unitSqSeries_unique r hU, subst_unitSq_eq_X_mul_rev]
  refine ⟨(isHannaSeries_hannaGenSeries r).2.2, ?_, hf3, ?_, ?_⟩
  · intro U Q hU hQ
    have hQR : Q = hannaRevSeries r := X_mul_cancel (hQ.trans (hf3 U hU))
    rw [hQR, hAR]
  · intro V hV
    have hV0 : PowerSeries.coeff 0 V = 0 := by
      have hc := congrArg PowerSeries.constantCoeff hV
      simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero, mul_one] at hc
      exact coeff_zero_eq_const V ▸ hc
    have hVs : PowerSeries.HasSubst V := hasSubst_of_coeff_zero hV0
    let U0 : PowerSeries R := PowerSeries.mk (unitSqCoeff r)
    have hU0s : PowerSeries.HasSubst U0 := hasSubst_of_coeff_zero (coeff_unitSq_zero r)
    have h1V : (1 + PowerSeries.C r * V) * (1 - PowerSeries.C r * PowerSeries.X) = 1 := by
      calc
        (1 + PowerSeries.C r * V) * (1 - PowerSeries.C r * PowerSeries.X)
            = 1 + PowerSeries.C r * (V * (1 - PowerSeries.C r * PowerSeries.X) - PowerSeries.X) :=
              by ring
        _ = 1 := by rw [hV, sub_self, mul_zero, add_zero]
    have hsubU0 : PowerSeries.subst V U0 = PowerSeries.X ^ 2 := by
      have hm := congrArg (PowerSeries.subst V) (unitSqSeries_mul r)
      rw [PowerSeries.subst_mul hVs, PowerSeries.subst_pow hVs, PowerSeries.subst_pow hVs,
        PowerSeries.subst_add hVs,
        show (1 : PowerSeries R) = PowerSeries.C 1 from rfl,
        PowerSeries.subst_C, show (MvPowerSeries.C (1 : R) : PowerSeries R) = 1 from rfl,
        PowerSeries.subst_mul hVs, PowerSeries.subst_C,
        show (MvPowerSeries.C r : PowerSeries R) = PowerSeries.C r from rfl,
        PowerSeries.subst_X hVs] at hm
      calc
        PowerSeries.subst V U0
            = PowerSeries.subst V U0 *
                ((1 + PowerSeries.C r * V) * (1 - PowerSeries.C r * PowerSeries.X)) ^ 2 := by
                rw [h1V, one_pow, mul_one]
        _ = PowerSeries.subst V U0 * (1 + PowerSeries.C r * V) ^ 2 *
              (1 - PowerSeries.C r * PowerSeries.X) ^ 2 := by ring
        _ = (V * (1 - PowerSeries.C r * PowerSeries.X)) ^ 2 := by
              rw [hm]
              ring
        _ = PowerSeries.X ^ 2 := by rw [hV]
    have hs := congrArg (PowerSeries.subst V) (subst_unitSq_eq_X_mul_rev r)
    rw [PowerSeries.subst_comp_subst_apply hU0s hVs, hsubU0, PowerSeries.subst_mul hVs,
      PowerSeries.subst_X hVs] at hs
    exact hs
  · let U0 : PowerSeries R := PowerSeries.mk (unitSqCoeff r)
    have hU0s : PowerSeries.HasSubst U0 := hasSubst_of_coeff_zero (coeff_unitSq_zero r)
    have hAs : PowerSeries.HasSubst (hannaGenSeries r) :=
      hasSubst_of_coeff_zero (coeff_hannaGen_zero r)
    have heq : PowerSeries.subst (PowerSeries.X * hannaRevSeries r) (hannaRevSeries r) = U0 := by
      rw [← subst_unitSq_eq_X_mul_rev, ← PowerSeries.subst_comp_subst_apply hAs hU0s, hRA,
        PowerSeries.subst_X hU0s]
    rw [heq, unitSqSeries_mul]

/-- Exact initial reversion terms `r(1), ..., r(8)` of OEIS A372536 (`A(R(X)) = R(A(X)) = X`),
matching `1, -6, 33, -180, 984, -5400, 29754, -164592`. -/
theorem seqR_initial :
    seqR 0 = 0 ∧ seqR 1 = 1 ∧ seqR 2 = -6 ∧ seqR 3 = 33 ∧ seqR 4 = -180 ∧ seqR 5 = 984 ∧
      seqR 6 = -5400 ∧ seqR 7 = 29754 ∧ seqR 8 = -164592 := by
  obtain ⟨_, ha1, ha2, ha3, ha4, _, _, _, _, _, _⟩ := seqA_initial
  let u : ℕ → ℤ := unitSqCoeff 3
  have hu : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1 ∧ u 3 = -6 ∧ u 4 = 27 ∧ u 5 = -108 ∧ u 6 = 405 ∧
      u 7 = -1458 ∧ u 8 = 5103 ∧ u 9 = -17496 := by
    refine ⟨unitSqCoeff_zero _, unitSqCoeff_one _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [u, unitSqCoeff] <;> norm_num
  have hu0 : u 0 = 0 := unitSqCoeff_zero _
  have hu1 : u 1 = 0 := unitSqCoeff_one _
  have icc_s : ∀ (f : ℕ → ℤ) (lo hi : ℕ), lo ≤ hi →
      (Finset.Icc lo hi).sum f = f lo + (Finset.Icc (lo + 1) hi).sum f := by
    intro f lo hi _
    rw [show Finset.Icc lo hi = insert lo (Finset.Icc (lo + 1) hi) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have up1 : ∀ m : ℕ, seqPowCoeff u 1 m = u m := seqPowCoeff_one u
  have upS : ∀ k m : ℕ, 1 ≤ k → seqPowCoeff u (k + 1) m =
      (Finset.Icc (2 * k) (m - 2)).sum (fun i => seqPowCoeff u k i * u (m - i)) := by
    intro k m _
    rw [seqPowCoeff_succ]
    symm
    refine Finset.sum_subset
      (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i hi hni => ?_)
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hni
    by_cases hik : i < 2 * k
    · rw [seqPowCoeff_eq_coeff_pow,
        coeff_pow_eq_zero_of_lt_two_mul (b :=
          PowerSeries.mk u) (coeff_unitSq_zero _) (coeff_unitSq_one _) hik, zero_mul]
    · rcases (show m - i = 0 ∨ m - i = 1 from by omega) with h0 | h1
      · rw [h0, hu0, mul_zero]
      · rw [h1, hu1, mul_zero]
  have u2_4 : seqPowCoeff u 2 4 = 1 := by
    rw [upS 1 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [hu]
  have u2_5 : seqPowCoeff u 2 5 = -12 := by
    rw [upS 1 5 (by omega), icc_s _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [hu]
  have u2_6 : seqPowCoeff u 2 6 = 90 := by
    rw [upS 1 6 (by omega), icc_s _ 2 4 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [hu]
  have u2_7 : seqPowCoeff u 2 7 = -540 := by
    rw [upS 1 7 (by omega), icc_s _ 2 5 (by omega), icc_s _ 3 5 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [hu]
  have u2_8 : seqPowCoeff u 2 8 = 2835 := by
    rw [upS 1 8 (by omega), icc_s _ 2 6 (by omega), icc_s _ 3 6 (by omega),
      icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [hu]
  have u2_9 : seqPowCoeff u 2 9 = -13608 := by
    rw [upS 1 9 (by omega), icc_s _ 2 7 (by omega), icc_s _ 3 7 (by omega),
      icc_s _ 4 7 (by omega), icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [hu]
  have u3_6 : seqPowCoeff u 3 6 = 1 := by
    rw [upS 2 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, u2_4]
    norm_num [hu]
  have u3_7 : seqPowCoeff u 3 7 = -18 := by
    rw [upS 2 7 (by omega), icc_s _ 4 5 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, u2_4, u2_5]
    norm_num [hu]
  have u3_8 : seqPowCoeff u 3 8 = 189 := by
    rw [upS 2 8 (by omega), icc_s _ 4 6 (by omega), icc_s _ 5 6 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, u2_4, u2_5, u2_6]
    norm_num [hu]
  have u3_9 : seqPowCoeff u 3 9 = -1512 := by
    rw [upS 2 9 (by omega), icc_s _ 4 7 (by omega), icc_s _ 5 7 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, u2_4, u2_5, u2_6, u2_7]
    norm_num [hu]
  have u4_8 : seqPowCoeff u 4 8 = 1 := by
    rw [upS 3 8 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, u3_6]
    norm_num [hu]
  have u4_9 : seqPowCoeff u 4 9 = -24 := by
    rw [upS 3 9 (by omega), icc_s _ 6 7 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, u3_6, u3_7]
    norm_num [hu]
  change seqR 0 = 0 ∧ seqR 1 = 1 ∧ seqR 2 = -6 ∧ seqR 3 = 33 ∧ seqR 4 = -180 ∧ seqR 5 = 984 ∧
    seqR 6 = -5400 ∧ seqR 7 = 29754 ∧ seqR 8 = -164592
  have hr : ∀ n : ℕ, seqR (n + 1) =
      (Finset.Icc 1 ((n + 2) / 2)).sum (fun k => seqA k * seqPowCoeff u k (n + 2)) :=
    fun _ => rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr 0]
    simp only [show 2 / 2 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [ha1, hu]
  · rw [hr 1]
    simp only [show 3 / 2 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton, up1]
    norm_num [ha1, hu]
  · rw [hr 2, icc_s _ 1 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1, u2_4]
    norm_num [ha1, ha2, hu]
  · rw [hr 3, icc_s _ 1 2 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1, u2_5]
    norm_num [ha1, ha2, hu]
  · rw [hr 4, icc_s _ 1 3 (by omega), icc_s _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1, u2_6, u3_6]
    norm_num [ha1, ha2, ha3, hu]
  · rw [hr 5, icc_s _ 1 3 (by omega), icc_s _ 2 3 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1, u2_7, u3_7]
    norm_num [ha1, ha2, ha3, hu]
  · rw [hr 6, icc_s _ 1 4 (by omega), icc_s _ 2 4 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1, u2_8, u3_8, u4_8]
    norm_num [ha1, ha2, ha3, ha4, hu]
  · rw [hr 7, icc_s _ 1 4 (by omega), icc_s _ 2 4 (by omega), icc_s _ 3 4 (by omega)]
    simp only [Finset.Icc_self, Finset.sum_singleton, up1, u2_9, u3_9, u4_9]
    norm_num [ha1, ha2, ha3, ha4, hu]

/-! ## Section 3: Continued-Fraction Kernel, Specializations, Positivity, and Catalan Degrees -/

private lemma kernelState_stable {R : Type*} [CommRing R] (r : R) (a : ℕ → R) :
    ∀ {n N : ℕ}, n ≤ N → kernelState r a N n = kernelState r a n n
  | n, 0, h => by rw [Nat.eq_zero_of_le_zero h]
  | n, M + 1, h => by
    by_cases hne : n = M + 1
    · rw [hne]
    · simp only [kernelState, kernelStep, hne, if_false]
      exact kernelState_stable r a (by omega)

private lemma coeff_hannaKernel_eq {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    PowerSeries.coeff n (hannaKernelSeries r) = kernelState r (hannaGenCoeff r) n n := by
  have hks : ∀ t : ℕ,
      Nat.rec (motive := fun _ => ℕ → R) (fun _ => 0)
        (fun k prev =>
          let m := k + 1
          let km := hannaGenCoeff r (m + 2) - 2 * r * hannaGenCoeff r (m + 1) -
            (Finset.Icc 1 (m - 1)).sum (fun i => prev i * hannaGenCoeff r (m + 1 - i))
          fun j => if j = m then km else prev j) t =
      kernelState r (hannaGenCoeff r) t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => exact congrArg (kernelStep r (hannaGenCoeff r) (k + 1)) ih
  simpa only [hannaKernelSeries, PowerSeries.coeff_mk] using congrFun (hks n) n

private lemma coeff_hannaKernel_zero {R : Type*} [CommRing R] (r : R) :
    PowerSeries.coeff 0 (hannaKernelSeries r) = 0 :=
  coeff_hannaKernel_eq r 0

private lemma coeff_hannaKernel_rec {R : Type*} [CommRing R] (r : R) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (hannaKernelSeries r) =
      hannaGenCoeff r (m + 2) - 2 * r * hannaGenCoeff r (m + 1) -
        (Finset.Icc 1 (m - 1)).sum
          (fun i => PowerSeries.coeff i (hannaKernelSeries r) *
            hannaGenCoeff r (m + 1 - i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_hannaKernel_eq]
  change kernelStep r (hannaGenCoeff r) (k + 1) (kernelState r (hannaGenCoeff r) k) (k + 1) = _
  simp only [kernelStep, if_true, Nat.add_sub_cancel]
  refine congrArg (fun s => _ - s) (Finset.sum_congr rfl (fun i hi => ?_))
  rw [Finset.mem_Icc] at hi
  rw [coeff_hannaKernel_eq, kernelState_stable r (hannaGenCoeff r) (by omega)]

private lemma series_mul_cancel_of_coeff_one {R : Type*} [CommRing R] {A f g : PowerSeries R}
    (hA0 : PowerSeries.coeff 0 A = 0) (hA1 : PowerSeries.coeff 1 A = 1) (h : A * f = A * g) :
    f = g := by
  let Q : PowerSeries R := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) A)
  have hAQ : A = PowerSeries.X * Q := by
    ext n
    rcases n with _ | m
    · rw [hA0, coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hQu : IsUnit Q := isUnit_of_const_one (by rw [← coeff_zero_eq_const, PowerSeries.coeff_mk,
    hA1])
  rw [hAQ, mul_assoc, mul_assoc] at h
  exact hQu.mul_left_cancel (X_mul_cancel h)

/-- Universal continued-fraction kernel theorem: over every commutative ring `R` and parameter
`r : R`, the kernel `K_r = hannaKernelSeries r` satisfies `K_r(0) = 0`,
`A_r = X + 2 * r * X * A_r + X * K_r * A_r`, `W_r = X + r * X * W_r + X * K_r * W_r`, and the
exact nonlinear equation `K_r = r * (r - 2) * A_r - A_r * K_r(W_r^2)`. -/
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
  let A := hannaGenSeries r
  let W := hannaConjSeries r
  let K := hannaKernelSeries r
  have hK0 : PowerSeries.coeff 0 K = 0 := coeff_hannaKernel_zero r
  have hAeq : A = PowerSeries.X + PowerSeries.C (2 * r) * PowerSeries.X * A +
      PowerSeries.X * K * A := by
    ext n
    simp only [map_add, PowerSeries.coeff_X]
    have hX1 : ∀ m : ℕ, PowerSeries.coeff (m + 1) (PowerSeries.C (2 * r) * PowerSeries.X * A) =
        2 * r * hannaGenCoeff r m := fun m => by
      rw [show PowerSeries.C (2 * r) * PowerSeries.X * A =
        PowerSeries.C (2 * r) * (PowerSeries.X * A) from by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      exact congrArg (2 * r * ·) (PowerSeries.coeff_mk _ _)
    rcases n with _ | _ | _ | k
    · rw [if_neg (by omega), zero_add]
      simp only [coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul,
        add_zero]
      rw [← coeff_zero_eq_const]
      exact coeff_hannaGen_zero r
    · rw [hX1 0, show PowerSeries.X * K * A = PowerSeries.X * (K * A) from by ring,
        PowerSeries.coeff_succ_X_mul, coeff_mul_range, Finset.range_one, Finset.sum_singleton,
        hK0, zero_mul, hannaGenCoeff_zero, mul_zero, if_pos rfl, add_zero, add_zero]
      exact coeff_hannaGen_one r
    · rw [hX1 1, show PowerSeries.X * K * A = PowerSeries.X * (K * A) from by ring,
        PowerSeries.coeff_succ_X_mul, coeff_mul_range, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton, hK0, zero_mul, Nat.sub_self,
        show PowerSeries.coeff 0 A = 0 from coeff_hannaGen_zero _,
        mul_zero, add_zero, add_zero, if_neg (by omega), zero_add, hannaGenCoeff_one, mul_one,
        zero_add]
      exact (PowerSeries.coeff_mk 2 (hannaGenCoeff r)).trans (hannaConjAndGen_small r).2.1
    · rw [if_neg (by omega), zero_add, hX1 (k + 2),
        show PowerSeries.X * K * A = PowerSeries.X * (K * A) from by ring,
        PowerSeries.coeff_succ_X_mul, coeff_mul_range]
      have hkm := coeff_hannaKernel_rec r (m := k + 1) (by omega)
      have hsplit : (Finset.range (k + 3)).sum
          (fun i => PowerSeries.coeff i K * PowerSeries.coeff (k + 2 - i) A) =
          PowerSeries.coeff (k + 1) K +
            (Finset.Icc 1 k).sum
              (fun i => PowerSeries.coeff i K * hannaGenCoeff r (k + 2 - i)) := by
        rw [Finset.sum_range_succ, Nat.sub_self,
          show PowerSeries.coeff 0 A = 0 from coeff_hannaGen_zero _, mul_zero,
          add_zero, Finset.sum_range_succ, show k + 2 - (k + 1) = 1 from by omega,
          show PowerSeries.coeff 1 A = 1 from coeff_hannaGen_one _, mul_one, add_comm]
        refine congrArg (PowerSeries.coeff (k + 1) K + ·) ?_
        refine (Finset.sum_subset
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i hi hni => ?_)).symm.trans (Finset.sum_congr rfl (fun i _ =>
            congrArg (PowerSeries.coeff i K * ·)
              (PowerSeries.coeff_mk (k + 2 - i) (hannaGenCoeff r))))
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc] at hni
        rw [show i = 0 from by omega, hK0, zero_mul]
      rw [hsplit, hkm,
        show PowerSeries.coeff (k + 3) A = hannaGenCoeff r (k + 3) from PowerSeries.coeff_mk _ _]
      simp only [show k + 1 - 1 = k from by omega, show k + 1 + 2 = k + 3 from rfl,
        show k + 1 + 1 = k + 2 from rfl]
      ring
  obtain ⟨hWA, hAW, hinv⟩ := hannaConjSeries_spec r
  have hWeq : W = PowerSeries.X + PowerSeries.C r * PowerSeries.X * W + PowerSeries.X * K * W := by
    have hmul : (W - (PowerSeries.X + PowerSeries.C r * PowerSeries.X * W +
        PowerSeries.X * K * W)) * (1 + PowerSeries.C r * A) = 0 := by
      have h1 : W * (1 + PowerSeries.C r * A) = A := hWA
      have hC2 : PowerSeries.C (2 * r) = 2 * PowerSeries.C r := by
        simp only [map_mul, map_ofNat]
      calc
        (W - (PowerSeries.X + PowerSeries.C r * PowerSeries.X * W + PowerSeries.X * K * W)) *
            (1 + PowerSeries.C r * A)
            = W * (1 + PowerSeries.C r * A) - PowerSeries.X -
                PowerSeries.C r * PowerSeries.X * A -
                PowerSeries.C r * PowerSeries.X * (W * (1 + PowerSeries.C r * A)) -
                PowerSeries.X * K * (W * (1 + PowerSeries.C r * A)) := by ring
        _ = A - (PowerSeries.X + PowerSeries.C (2 * r) * PowerSeries.X * A +
              PowerSeries.X * K * A) := by
              rw [h1, hC2]
              ring
        _ = 0 := sub_eq_zero.mpr hAeq
    refine sub_eq_zero.mp ?_
    calc
      W - (PowerSeries.X + PowerSeries.C r * PowerSeries.X * W + PowerSeries.X * K * W)
          = (W - (PowerSeries.X + PowerSeries.C r * PowerSeries.X * W + PowerSeries.X * K * W)) *
              ((1 - PowerSeries.C r * W) * (1 + PowerSeries.C r * A)) := by rw [hinv, mul_one]
      _ = (W - (PowerSeries.X + PowerSeries.C r * PowerSeries.X * W + PowerSeries.X * K * W)) *
            (1 + PowerSeries.C r * A) * (1 - PowerSeries.C r * W) := by ring
      _ = 0 := by rw [hmul, zero_mul]
  have hKeq : K = PowerSeries.C (r * (r - 2)) * A - A * PowerSeries.subst (W ^ 2) K := by
    have hW2s : PowerSeries.HasSubst (W ^ 2) :=
      hasSubst_of_coeff_zero (coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega))
    have hs := congrArg (PowerSeries.subst (W ^ 2)) hAeq
    rw [subst_conj_sq_hannaGenSeries, PowerSeries.subst_add hW2s, PowerSeries.subst_add hW2s,
      PowerSeries.subst_mul hW2s, PowerSeries.subst_mul hW2s, PowerSeries.subst_mul hW2s,
      PowerSeries.subst_mul hW2s, PowerSeries.subst_X hW2s, PowerSeries.subst_C,
      show (MvPowerSeries.C (2 * r) : PowerSeries R) = PowerSeries.C (2 * r) from rfl,
      subst_conj_sq_hannaGenSeries] at hs
    have hW2A : W ^ 2 * (1 + PowerSeries.C r * A) ^ 2 = A ^ 2 := by rw [← mul_pow, hWA]
    have hmul := congrArg (· * (1 + PowerSeries.C r * A) ^ 2) hs
    have hsim : PowerSeries.X * A * (1 + PowerSeries.C r * A) ^ 2 =
        A ^ 2 + PowerSeries.C (2 * r) * PowerSeries.X * A ^ 3 +
          PowerSeries.X * A ^ 3 * PowerSeries.subst (W ^ 2) K := by
      calc
        PowerSeries.X * A * (1 + PowerSeries.C r * A) ^ 2
            = (W ^ 2 + PowerSeries.C (2 * r) * W ^ 2 * (PowerSeries.X * A) +
                W ^ 2 * PowerSeries.subst (W ^ 2) K * (PowerSeries.X * A)) *
                (1 + PowerSeries.C r * A) ^ 2 := hmul
        _ = W ^ 2 * (1 + PowerSeries.C r * A) ^ 2 *
              (1 + PowerSeries.C (2 * r) * PowerSeries.X * A +
                PowerSeries.X * A * PowerSeries.subst (W ^ 2) K) := by ring
        _ = A ^ 2 + PowerSeries.C (2 * r) * PowerSeries.X * A ^ 3 +
              PowerSeries.X * A ^ 3 * PowerSeries.subst (W ^ 2) K := by
              rw [hW2A]
              ring
    have h1 : A * (PowerSeries.X * (1 + PowerSeries.C r * A) ^ 2) =
        A * (A + PowerSeries.C (2 * r) * PowerSeries.X * A ^ 2 +
          PowerSeries.X * A ^ 2 * PowerSeries.subst (W ^ 2) K) := by
      calc
        A * (PowerSeries.X * (1 + PowerSeries.C r * A) ^ 2)
            = PowerSeries.X * A * (1 + PowerSeries.C r * A) ^ 2 := by ring
        _ = A ^ 2 + PowerSeries.C (2 * r) * PowerSeries.X * A ^ 3 +
              PowerSeries.X * A ^ 3 * PowerSeries.subst (W ^ 2) K := hsim
        _ = A * (A + PowerSeries.C (2 * r) * PowerSeries.X * A ^ 2 +
              PowerSeries.X * A ^ 2 * PowerSeries.subst (W ^ 2) K) := by ring
    have h2 := series_mul_cancel_of_coeff_one (coeff_hannaGen_zero _) (coeff_hannaGen_one _) h1
    have hCrr : PowerSeries.C (r * (r - 2)) =
        PowerSeries.C r ^ 2 - PowerSeries.C (2 * r) := by
      simp only [map_mul, map_sub, map_ofNat]; ring
    have hC2 : PowerSeries.C (2 * r) = 2 * PowerSeries.C r := by
      simp only [map_mul, map_ofNat]
    have h4 : PowerSeries.X * K * A -
        PowerSeries.X * (PowerSeries.C (r * (r - 2)) * A -
          A * PowerSeries.subst (W ^ 2) K) * A =
        (PowerSeries.X * K * A + PowerSeries.C (2 * r) * PowerSeries.X * A +
          PowerSeries.X - A) +
        (A + PowerSeries.C (2 * r) * PowerSeries.X * A ^ 2 +
          PowerSeries.X * A ^ 2 * PowerSeries.subst (W ^ 2) K -
          PowerSeries.X * (1 + PowerSeries.C r * A) ^ 2) := by
      rw [hCrr, hC2]; ring
    have h5 : A * (PowerSeries.X * K) =
        A * (PowerSeries.X * (PowerSeries.C (r * (r - 2)) * A -
          A * PowerSeries.subst (W ^ 2) K)) := by
      have h0 : PowerSeries.X * K * A =
          PowerSeries.X * A * (PowerSeries.C (r * (r - 2)) * A -
            A * PowerSeries.subst (W ^ 2) K) := by
        have h40 : PowerSeries.X * K * A -
            PowerSeries.X * (PowerSeries.C (r * (r - 2)) * A -
              A * PowerSeries.subst (W ^ 2) K) * A = 0 := by
          rw [h4]
          have ha0 : PowerSeries.X * K * A + PowerSeries.C (2 * r) * PowerSeries.X * A +
              PowerSeries.X - A = 0 := by
            conv_rhs at hAeq =>
              rw [show PowerSeries.X + PowerSeries.C (2 * r) * PowerSeries.X * A +
              PowerSeries.X * K * A = PowerSeries.X * K * A +
              PowerSeries.C (2 * r) * PowerSeries.X * A + PowerSeries.X from by ring]
            exact sub_eq_zero.mpr hAeq.symm
          rw [ha0, zero_add, sub_eq_zero.mpr h2.symm]
        calc
          PowerSeries.X * K * A = PowerSeries.X * (PowerSeries.C (r * (r - 2)) * A -
              A * PowerSeries.subst (W ^ 2) K) * A := sub_eq_zero.mp h40
          _ = PowerSeries.X * A * (PowerSeries.C (r * (r - 2)) * A -
              A * PowerSeries.subst (W ^ 2) K) := by ring
      calc
        A * (PowerSeries.X * K) = PowerSeries.X * K * A := by ring
        _ = PowerSeries.X * A * (PowerSeries.C (r * (r - 2)) * A -
              A * PowerSeries.subst (W ^ 2) K) := h0
        _ = A * (PowerSeries.X * (PowerSeries.C (r * (r - 2)) * A -
              A * PowerSeries.subst (W ^ 2) K)) := by ring
    exact X_mul_cancel
      (series_mul_cancel_of_coeff_one (coeff_hannaGen_zero _) (coeff_hannaGen_one _) h5)
  exact ⟨hK0, hAeq, hWeq, hKeq⟩

/-- Degenerate specialization `r = 0`: `hannaGenSeries 0 = X`, `hannaRevSeries 0 = X`, and
`P_n(0) = 0` for every `n >= 2`. -/
theorem hannaGenSeries_zero {R : Type*} [CommRing R] :
    hannaGenSeries (0 : R) = PowerSeries.X ∧
      hannaRevSeries (0 : R) = PowerSeries.X ∧
      ∀ n : ℕ, 2 ≤ n → Polynomial.eval 0 (hannaPoly n) = 0 := by
  have hAZ : hannaGenSeries (0 : ℤ) = PowerSeries.X := by
    symm
    refine eq_hannaGenSeries_of_isHannaSeries 0 ⟨?_, ?_, fun U hU => ?_⟩
    · rw [PowerSeries.coeff_X, if_neg (by omega)]
    · rw [PowerSeries.coeff_X, if_pos rfl]
    · simp only [map_zero, zero_mul, add_zero, one_pow, mul_one] at hU
      rw [hU, PowerSeries.subst_X (hasSubst_of_coeff_zero (by
        simp only [sq, coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, mul_zero])), sq]
  have hAR : hannaGenSeries (0 : R) = PowerSeries.X := by
    have hm := map_hannaGenSeries (Int.castRingHom R) 0
    rw [map_zero, hAZ, PowerSeries.map_X] at hm
    exact hm.symm
  have hX0 : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) :=
    hasSubst_of_coeff_zero (by rw [PowerSeries.coeff_X, if_neg (by omega)])
  have hR : hannaRevSeries (0 : R) = PowerSeries.X := by
    symm
    refine (isSeriesReversion_hannaRevSeries (0 : R)).2 PowerSeries.X ⟨?_, ?_, ?_⟩
    · rw [PowerSeries.coeff_X, if_neg (by omega)]
    · rw [hAR, PowerSeries.subst_X hX0]
    · rw [hAR, PowerSeries.subst_X hX0]
  refine ⟨hAR, hR, fun n hn => ?_⟩
  rw [← hannaGenCoeff_int_eq_eval]
  have hc := congrArg (PowerSeries.coeff n) hAZ
  simpa only [hannaGenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X,
    if_neg (by omega : n ≠ 1)] using hc

/-- Paul D. Hanna's rational comparison specialization `r = 2`: `A_2(X) = X / (1 - 4 * X)`,
`K_2(X) = 0`, `a_2(n) = 4^(n - 1)` (hence `P_n(2) = 4^(n - 1)`), and `q_2(n) = (-4)^(n - 1)` for
every `n >= 1`. -/
theorem hannaGenSeries_two {R : Type*} [CommRing R] :
    hannaKernelSeries (2 : R) = 0 ∧
      hannaGenSeries (2 : R) * (1 - PowerSeries.C (4 : R) * PowerSeries.X) = PowerSeries.X ∧
      (∀ n : ℕ, 1 ≤ n → hannaGenCoeff (2 : R) n = (4 : R) ^ (n - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → hannaRevCoeff (2 : R) n = (-4 : R) ^ (n - 1)) := by
  obtain ⟨hK0, hAeq, _, hKeq⟩ := hannaKernelSeries_spec (2 : R)
  have h2z : (2 : R) * ((2 : R) - 2) = 0 := by ring
  rw [h2z, map_zero, zero_mul, zero_sub] at hKeq
  let W := hannaConjSeries (2 : R)
  have hW20 : PowerSeries.coeff 0 (W ^ 2) = 0 :=
    coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega)
  have hW21 : PowerSeries.coeff 1 (W ^ 2) = 0 :=
    coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega)
  have hKzero : ∀ n : ℕ, PowerSeries.coeff n (hannaKernelSeries (2 : R)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | m
      · exact hK0
      · rw [hKeq, map_neg, coeff_mul_range]
        refine neg_eq_zero.mpr (Finset.sum_eq_zero (fun i hi => ?_))
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · rw [hi0, coeff_hannaGen_zero _, zero_mul]
        · rw [coeff_subst_eq_sum_half hK0 hW20 hW21, Finset.sum_eq_zero (fun d hd => ?_), mul_zero]
          rw [Finset.mem_Icc] at hd
          rw [ih d (by omega), zero_mul]
  have hK : hannaKernelSeries (2 : R) = 0 := by ext n; exact hKzero n
  have hrat : hannaGenSeries (2 : R) * (1 - PowerSeries.C (4 : R) * PowerSeries.X) =
      PowerSeries.X := by
    rw [hK, mul_zero, zero_mul, add_zero, show (2 : R) * 2 = 4 from by ring] at hAeq
    calc
      hannaGenSeries (2 : R) * (1 - PowerSeries.C (4 : R) * PowerSeries.X)
          = hannaGenSeries (2 : R) -
              PowerSeries.C (4 : R) * PowerSeries.X * hannaGenSeries (2 : R) := by ring
      _ = PowerSeries.X := by
            calc
              hannaGenSeries (2 : R) -
                  PowerSeries.C (4 : R) * PowerSeries.X * hannaGenSeries (2 : R)
                  = (PowerSeries.X +
                      PowerSeries.C (4 : R) * PowerSeries.X * hannaGenSeries (2 : R)) -
                      PowerSeries.C (4 : R) * PowerSeries.X * hannaGenSeries (2 : R) :=
                    by rw [← hAeq]
              _ = PowerSeries.X := by ring
  have hAcoeff : ∀ k : ℕ, hannaGenCoeff (2 : R) (k + 1) = (4 : R) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact hannaGenCoeff_one _
    | succ m ih =>
      have hc := congrArg (PowerSeries.coeff (m + 2)) hrat
      rw [mul_sub, mul_one, map_sub,
        show hannaGenSeries (2 : R) * (PowerSeries.C (4 : R) * PowerSeries.X) =
          PowerSeries.C (4 : R) * (PowerSeries.X * hannaGenSeries (2 : R)) from by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
        if_neg (by omega)] at hc
      simp only [hannaGenSeries, PowerSeries.coeff_mk] at hc
      rw [sub_eq_zero.mp hc, ih, pow_succ']
  have hA : hannaGenSeries (2 : R) =
      PowerSeries.mk (fun n => if n = 0 then 0 else (4 : R) ^ (n - 1)) := by
    ext n
    rcases n with _ | k
    · rw [PowerSeries.coeff_mk, if_pos rfl]; exact coeff_hannaGen_zero _
    · rw [hannaGenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero k),
        Nat.add_sub_cancel]
      exact hAcoeff k
  let R2 : PowerSeries R := PowerSeries.mk (fun n => if n = 0 then 0 else (-4 : R) ^ (n - 1))
  have hR2mul : R2 * (1 + PowerSeries.C (4 : R) * PowerSeries.X) = PowerSeries.X := by
    ext n
    rw [mul_add, mul_one, map_add,
      show R2 * (PowerSeries.C (4 : R) * PowerSeries.X) =
        PowerSeries.C (4 : R) * (PowerSeries.X * R2) from by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases n with _ | _ | k
    · rw [if_neg (by omega), PowerSeries.coeff_mk, if_pos rfl, zero_add, coeff_zero_eq_const,
        map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero]
    · rw [if_pos rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        if_pos rfl, if_neg (by omega), mul_zero, add_zero, Nat.sub_self, pow_zero]
    · rw [if_neg (by omega), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, if_neg (by omega), if_neg (by omega),
        show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel, pow_succ']
      ring
  have hR2eq : R2 = hannaRevSeries (2 : R) := by
    have hR20 : PowerSeries.coeff 0 R2 = 0 := by simp only [R2, PowerSeries.coeff_mk, if_true]
    have hR2s : PowerSeries.HasSubst R2 := hasSubst_of_coeff_zero hR20
    have hAs : PowerSeries.HasSubst (hannaGenSeries (2 : R)) :=
      hasSubst_of_coeff_zero (coeff_hannaGen_zero _)
    have h1R2 : (1 - PowerSeries.C (4 : R) * R2) * (1 + PowerSeries.C (4 : R) * PowerSeries.X) =
        1 := by
      calc
        (1 - PowerSeries.C (4 : R) * R2) * (1 + PowerSeries.C (4 : R) * PowerSeries.X)
            = 1 - PowerSeries.C (4 : R) *
                (R2 * (1 + PowerSeries.C (4 : R) * PowerSeries.X) - PowerSeries.X) := by ring
        _ = 1 := by rw [hR2mul, sub_self, mul_zero, sub_zero]
    have h1A : (1 + PowerSeries.C (4 : R) * hannaGenSeries (2 : R)) *
        (1 - PowerSeries.C (4 : R) * PowerSeries.X) = 1 := by
      calc
        (1 + PowerSeries.C (4 : R) * hannaGenSeries (2 : R)) *
            (1 - PowerSeries.C (4 : R) * PowerSeries.X)
            = 1 + PowerSeries.C (4 : R) *
                (hannaGenSeries (2 : R) * (1 - PowerSeries.C (4 : R) * PowerSeries.X) -
                  PowerSeries.X) := by ring
        _ = 1 := by rw [hrat, sub_self, mul_zero, add_zero]
    refine (isSeriesReversion_hannaRevSeries (2 : R)).2 R2 ⟨hR20, ?_, ?_⟩
    · have hs := congrArg (PowerSeries.subst R2) hrat
      rw [PowerSeries.subst_mul hR2s, PowerSeries.subst_sub hR2s,
        show (1 : PowerSeries R) = PowerSeries.C 1 from rfl, PowerSeries.subst_C,
        show (MvPowerSeries.C (1 : R) : PowerSeries R) = 1 from rfl,
        PowerSeries.subst_mul hR2s, PowerSeries.subst_C,
        show (MvPowerSeries.C (4 : R) : PowerSeries R) = PowerSeries.C (4 : R) from rfl,
        PowerSeries.subst_X hR2s] at hs
      calc
        PowerSeries.subst R2 (hannaGenSeries (2 : R))
            = PowerSeries.subst R2 (hannaGenSeries (2 : R)) *
                ((1 - PowerSeries.C (4 : R) * R2) *
                  (1 + PowerSeries.C (4 : R) * PowerSeries.X)) := by rw [h1R2, mul_one]
        _ = PowerSeries.subst R2 (hannaGenSeries (2 : R)) * (1 - PowerSeries.C (4 : R) * R2) *
              (1 + PowerSeries.C (4 : R) * PowerSeries.X) := by ring
        _ = PowerSeries.X := by rw [hs, hR2mul]
    · have hs := congrArg (PowerSeries.subst (hannaGenSeries (2 : R))) hR2mul
      rw [PowerSeries.subst_mul hAs, PowerSeries.subst_add hAs,
        show (1 : PowerSeries R) = PowerSeries.C 1 from rfl, PowerSeries.subst_C,
        show (MvPowerSeries.C (1 : R) : PowerSeries R) = 1 from rfl,
        PowerSeries.subst_mul hAs, PowerSeries.subst_C,
        show (MvPowerSeries.C (4 : R) : PowerSeries R) = PowerSeries.C (4 : R) from rfl,
        PowerSeries.subst_X hAs] at hs
      calc
        PowerSeries.subst (hannaGenSeries (2 : R)) R2
            = PowerSeries.subst (hannaGenSeries (2 : R)) R2 *
                ((1 + PowerSeries.C (4 : R) * hannaGenSeries (2 : R)) *
                  (1 - PowerSeries.C (4 : R) * PowerSeries.X)) := by rw [h1A, mul_one]
        _ = PowerSeries.subst (hannaGenSeries (2 : R)) R2 *
              (1 + PowerSeries.C (4 : R) * hannaGenSeries (2 : R)) *
              (1 - PowerSeries.C (4 : R) * PowerSeries.X) := by ring
        _ = PowerSeries.X := by rw [hs, hrat]
  refine ⟨hK, hrat, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hAcoeff k
  · have hc := congrArg (PowerSeries.coeff n) hR2eq.symm
    have hne : n ≠ 0 := by omega
    simpa only [hannaRevSeries, R2, PowerSeries.coeff_mk, hne, if_false] using hc

/-- Sharpness of the positivity regime: at parameter `c = 1`, the sequence `a_1(n)` begins
`1, 2, 3, 2, -5, -20` and changes sign at `n = 5`. -/
theorem hannaGenCoeff_one_sign_change :
    hannaGenCoeff (1 : ℤ) 1 = 1 ∧ hannaGenCoeff (1 : ℤ) 2 = 2 ∧
      hannaGenCoeff (1 : ℤ) 3 = 3 ∧ hannaGenCoeff (1 : ℤ) 4 = 2 ∧
      hannaGenCoeff (1 : ℤ) 5 = -5 ∧ hannaGenCoeff (1 : ℤ) 6 = -20 := by
  obtain ⟨_, h2, _, h3, _, h4, _, h5, _, h6⟩ := hannaConjAndGen_small (1 : ℤ)
  refine ⟨hannaGenCoeff_one _, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h2, h3, h4, h5, h6]

-- Self-contained Catalan generating function for upper bounds and leading/subleading degrees
private def catStep (s : ℕ → ℤ) (m : ℕ) : ℕ → ℤ :=
  let sm := (Finset.range m).sum (fun i => s i * s (m - 1 - i))
  fun j => if j = m then sm else s j

private def catState : ℕ → ℕ → ℤ
  | 0 => fun j => if j = 0 then 1 else 0
  | m + 1 => catStep (catState m) (m + 1)

private def catSeq (n : ℕ) : ℤ := catState n n

private lemma catState_stable : ∀ {n N : ℕ}, n ≤ N → catState N n = catSeq n
  | n, 0, h => by rw [Nat.eq_zero_of_le_zero h]; rfl
  | n, M + 1, h => by
    by_cases hne : n = M + 1
    · rw [hne]; rfl
    · simp only [catState, catStep, hne, if_false]
      exact catState_stable (by omega)

private lemma catSeq_zero : catSeq 0 = 1 := rfl

private lemma catSeq_succ (n : ℕ) :
    catSeq (n + 1) = (Finset.range (n + 1)).sum (fun i => catSeq i * catSeq (n - i)) := by
  change catStep (catState n) (n + 1) (n + 1) = _
  simp only [catStep, if_true, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl (fun i hi => by
    rw [Finset.mem_range] at hi
    rw [catState_stable (by omega), catState_stable (by omega)])

private lemma catSeq_one : catSeq 1 = 1 := by
  rw [catSeq_succ 0, Finset.range_one, Finset.sum_singleton, catSeq_zero, mul_one]

private lemma catPS_eq :
    PowerSeries.mk catSeq = 1 + PowerSeries.X * PowerSeries.mk catSeq ^ 2 := by
  ext n
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases n with _ | m
  · rw [if_pos rfl, coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero,
      catSeq_zero]
  · rw [if_neg (Nat.succ_ne_zero m), zero_add, PowerSeries.coeff_succ_X_mul, sq, coeff_mul_range,
      catSeq_succ]
    simp only [PowerSeries.coeff_mk]

private lemma catSeq_shifted_rec {n : ℕ} (hn : 2 ≤ n) :
    catSeq n = 2 * catSeq (n - 1) +
      (Finset.Icc 1 (n - 2)).sum (fun i => catSeq i * catSeq (n - 1 - i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl]
  rw [catSeq_succ (k + 1), Finset.sum_range_succ, Nat.sub_self, catSeq_zero, mul_one,
    Finset.sum_range_succ', Nat.sub_zero, catSeq_zero, one_mul]
  have hmid : (Finset.range k).sum (fun j => catSeq (j + 1) * catSeq (k + 1 - (j + 1))) =
      (Finset.Icc 1 k).sum (fun i => catSeq i * catSeq (k + 1 - i)) := by
    refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun _ _ _ _ h => by omega)
      (fun i hi => ⟨i - 1, ?_, by rw [Finset.mem_Icc] at hi; omega⟩) (fun _ _ => rfl)
    · rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
  rw [hmid]
  ring

private noncomputable def pderivZ (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) f)

private lemma pderivZ_add (f g : PowerSeries ℤ) :
    pderivZ (f + g) = pderivZ f + pderivZ g := by
  ext n
  simp only [pderivZ, map_add, PowerSeries.coeff_mk, mul_add]

private lemma pderivZ_mul (f g : PowerSeries ℤ) :
    pderivZ (f * g) = pderivZ f * g + f * pderivZ g := by
  ext n
  simp only [pderivZ, map_add, PowerSeries.coeff_mk, coeff_mul_range]
  rw [Finset.mul_sum]
  have h1 : (Finset.range (n + 1)).sum
      (fun i => ((i + 1 : ℕ) : ℤ) * PowerSeries.coeff (i + 1) f *
        PowerSeries.coeff (n - i) g) =
      (Finset.range (n + 1)).sum
        (fun i => ((i + 1 : ℕ) : ℤ) *
          (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n + 1 - (i + 1)) g)) :=
    Finset.sum_congr rfl (fun i _ => by rw [Nat.succ_sub_succ]; ring)
  have h2 : (Finset.range (n + 1)).sum
      (fun i => PowerSeries.coeff i f *
        (((n - i + 1 : ℕ) : ℤ) * PowerSeries.coeff (n - i + 1) g)) =
      ((n + 1 : ℕ) : ℤ) * (PowerSeries.coeff 0 f * PowerSeries.coeff (n + 1) g) +
        (Finset.range n).sum (fun i => ((n - i : ℕ) : ℤ) *
          (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n + 1 - (i + 1)) g)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, add_comm]
    refine congrArg₂ Add.add (by ring) (Finset.sum_congr rfl (fun i hi => ?_))
    rw [Finset.mem_range] at hi
    rw [show 1 + (n - (i + 1)) = n - i from by omega, Nat.succ_sub_succ]
    ring
  rw [h1, h2,
    Finset.sum_range_succ (f := fun i => ((i + 1 : ℕ) : ℤ) *
      (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n + 1 - (i + 1)) g)),
    Finset.sum_range_succ (f := fun i => ((n + 1 : ℕ) : ℤ) *
      (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g)),
    Nat.sub_self,
    Finset.sum_range_succ' (f := fun i => ((n + 1 : ℕ) : ℤ) *
      (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g))]
  have hcomb : (Finset.range n).sum
      (fun i => ((i + 1 : ℕ) : ℤ) *
        (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n + 1 - (i + 1)) g)) +
      (Finset.range n).sum
      (fun i => ((n - i : ℕ) : ℤ) *
        (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n + 1 - (i + 1)) g)) =
      (Finset.range n).sum
      (fun i => ((n + 1 : ℕ) : ℤ) *
        (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n + 1 - (i + 1)) g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hnat : ((i + 1 : ℕ) : ℤ) + ((n - i : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast (show i + 1 + (n - i) = n + 1 from by omega)
    rw [← add_mul, hnat]
  rw [show n + 1 - 0 = n + 1 from rfl]
  linarith [hcomb]

private lemma pderivZ_C (c : ℤ) : pderivZ (PowerSeries.C c) = 0 := by
  ext n
  simp only [pderivZ, PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.add_one_ne_zero, if_false,
    mul_zero, map_zero]

private lemma pderivZ_X : pderivZ PowerSeries.X = 1 := by
  ext n
  simp only [pderivZ, PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases n with _ | k
  · rw [if_pos rfl, if_pos rfl]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), mul_zero]

private lemma central_binom_step (n : ℕ) :
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 : Nat.choose (2 * n + 2) (n + 1) * (n + 1) =
      Nat.choose (2 * n + 1) n * (2 * n + 2) := by
    linarith [Nat.add_one_mul_choose_eq (2 * n + 1) n]
  have h2 : Nat.choose (2 * n + 1) n * (n + 1) = Nat.choose (2 * n) n * (2 * n + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * n) n
    have hs : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
      simpa only [show 2 * n + 1 - n = n + 1 from by omega] using
        Nat.choose_symm (by omega : n ≤ 2 * n + 1)
    rw [hs] at h; linarith
  have h3 : (n + 1) * ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 from by ring]
    linarith [show Nat.choose (2 * n + 2) (n + 1) * (n + 1) * (n + 1) =
      Nat.choose (2 * n + 1) n * (n + 1) * (2 * n + 2) from by
        calc
          Nat.choose (2 * n + 2) (n + 1) * (n + 1) * (n + 1)
              = Nat.choose (2 * n + 1) n * (2 * n + 2) * (n + 1) := by rw [h1]
          _ = Nat.choose (2 * n + 1) n * (n + 1) * (2 * n + 2) := by ring,
      show Nat.choose (2 * n + 1) n * (n + 1) * (2 * n + 2) =
        Nat.choose (2 * n) n * (2 * n + 1) * (2 * n + 2) from by rw [h2],
      show Nat.choose (2 * n) n * (2 * n + 1) * (2 * n + 2) =
        (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) from by ring]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h3

private lemma binPS_and_catSeq_identities :
    (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X * PowerSeries.mk catSeq) *
        PowerSeries.mk (fun n => (Nat.choose (2 * n) n : ℤ)) = 1 ∧
      ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) * catSeq n = (Nat.choose (2 * n) n : ℤ) := by
  let S : PowerSeries ℤ := PowerSeries.mk catSeq
  let B : PowerSeries ℤ := PowerSeries.mk (fun n => (Nat.choose (2 * n) n : ℤ))
  let F : PowerSeries ℤ := 1 - PowerSeries.C (4 : ℤ) * PowerSeries.X
  have hdF : pderivZ F = PowerSeries.C (-4 : ℤ) := by
    have h1 : F = PowerSeries.C (1 : ℤ) + PowerSeries.C (-4 : ℤ) * PowerSeries.X := by
      simp only [F, map_one, map_neg, map_ofNat]
      ring
    rw [h1, pderivZ_add, pderivZ_C, zero_add, pderivZ_mul, pderivZ_C, zero_mul, zero_add,
      pderivZ_X, mul_one]
  have hdB : F * pderivZ B = PowerSeries.C (2 : ℤ) * B := by
    ext n
    rw [show F * pderivZ B = pderivZ B - PowerSeries.C (4 : ℤ) * (PowerSeries.X * pderivZ B) from
      by simp only [F]; ring, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hst : ((n + 1 : ℕ) : ℤ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) =
        2 * (2 * (n : ℤ) + 1) * (Nat.choose (2 * n) n : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) (central_binom_step n)
      push_cast at this
      exact this
    rcases n with _ | k
    · simp only [pderivZ, B, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul,
        PowerSeries.constantCoeff_X, zero_mul, mul_zero, sub_zero]
      have h0 := hst
      norm_num at h0 ⊢
    · simp only [pderivZ, B, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      push_cast at hst ⊢
      linarith
  have hFB2 : F * B ^ 2 = 1 := by
    have hd : pderivZ (F * B ^ 2) = 0 := by
      rw [sq, pderivZ_mul, pderivZ_mul, hdF]
      calc
        PowerSeries.C (-4 : ℤ) * (B * B) + F * (pderivZ B * B + B * pderivZ B)
            = PowerSeries.C (-4 : ℤ) * (B * B) + PowerSeries.C (2 : ℤ) * B * (F * pderivZ B) := by
              simp only [map_ofNat]; ring
        _ = PowerSeries.C (-4 : ℤ) * (B * B) +
              PowerSeries.C (2 : ℤ) * B * (PowerSeries.C (2 : ℤ) * B) := by rw [hdB]
        _ = 0 := by simp only [map_neg, map_ofNat]; ring
    ext n
    rw [PowerSeries.coeff_one]
    rcases n with _ | k
    · rw [if_pos rfl, coeff_zero_eq_const, map_mul, map_pow]
      have hF0 : PowerSeries.constantCoeff F = 1 := by
        simp only [F, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero]
      have hB0 : PowerSeries.constantCoeff B = 1 := by
        rw [← coeff_zero_eq_const, PowerSeries.coeff_mk]; norm_num
      rw [hF0, hB0, one_pow, mul_one]
    · rw [if_neg (Nat.succ_ne_zero k)]
      have hk := congrArg (PowerSeries.coeff k) hd
      simp only [pderivZ, PowerSeries.coeff_mk, map_zero, mul_eq_zero] at hk
      exact hk.resolve_left (by exact_mod_cast Nat.succ_ne_zero k)
  let G : PowerSeries ℤ := 1 - PowerSeries.C (2 : ℤ) * PowerSeries.X * S
  have hG2 : G ^ 2 = F := by
    have hXS2 : PowerSeries.X * S ^ 2 = S - 1 := eq_sub_of_add_eq' catPS_eq.symm
    calc
      G ^ 2 = 1 - PowerSeries.C (4 : ℤ) * PowerSeries.X * S +
                PowerSeries.C (4 : ℤ) * PowerSeries.X * (PowerSeries.X * S ^ 2) := by
              simp only [G, map_ofNat]; ring
      _ = F := by rw [hXS2]; simp only [F, map_ofNat]; ring
  have hGBsq : (G * B) ^ 2 = 1 := by rw [mul_pow, hG2, hFB2]
  have hGB0 : PowerSeries.coeff 0 (G * B) = 1 := by
    rw [coeff_zero_eq_const, map_mul]
    have hG0 : PowerSeries.constantCoeff G = 1 := by
      simp only [G, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul,
        sub_zero]
    have hB0 : PowerSeries.constantCoeff B = 1 := by
      rw [← coeff_zero_eq_const, PowerSeries.coeff_mk]; norm_num
    rw [hG0, hB0, mul_one]
  have hGB : G * B = 1 := by
    have hfac : (G * B - 1) * (G * B + 1) = 0 := by
      calc
        (G * B - 1) * (G * B + 1) = (G * B) ^ 2 - 1 := by ring
        _ = 0 := by rw [hGBsq, sub_self]
    have hzero : G * B - 1 = 0 := by
      ext n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [map_zero]
        have hc := congrArg (PowerSeries.coeff n) hfac
        rw [map_zero, coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, map_add, hGB0,
          PowerSeries.coeff_one, if_pos rfl] at hc
        have hrest : (Finset.range n).sum (fun i =>
            PowerSeries.coeff i (G * B - 1) * PowerSeries.coeff (n - i) (G * B + 1)) = 0 :=
          Finset.sum_eq_zero (fun i hi => by
            rw [ih i (Finset.mem_range.mp hi), map_zero, zero_mul])
        rw [hrest, zero_add] at hc
        linarith
    exact sub_eq_zero.mp hzero
  have hdG : pderivZ G = PowerSeries.C (-2 : ℤ) * B := by
    have hd2 : PowerSeries.C (2 : ℤ) * G * pderivZ G = PowerSeries.C (-4 : ℤ) := by
      have h := congrArg pderivZ hG2
      rw [sq, pderivZ_mul, hdF] at h
      calc
        PowerSeries.C (2 : ℤ) * G * pderivZ G = pderivZ G * G + G * pderivZ G := by
          simp only [map_ofNat]; ring
        _ = PowerSeries.C (-4 : ℤ) := h
    have hmul := congrArg (· * B) hd2
    have h2eq : PowerSeries.C (2 : ℤ) * pderivZ G = PowerSeries.C (-4 : ℤ) * B := by
      calc
        PowerSeries.C (2 : ℤ) * pderivZ G
            = PowerSeries.C (2 : ℤ) * pderivZ G * (G * B) := by rw [hGB, mul_one]
        _ = PowerSeries.C (2 : ℤ) * G * pderivZ G * B := by ring
        _ = PowerSeries.C (-4 : ℤ) * B := hmul
    ext n
    have hn := congrArg (PowerSeries.coeff n) h2eq
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
    rw [PowerSeries.coeff_C_mul]
    linarith
  refine ⟨hGB, fun n => ?_⟩
  have hn := congrArg (PowerSeries.coeff n) hdG
  have hGn : PowerSeries.coeff n (pderivZ G) = -2 * (((n + 1 : ℕ) : ℤ) * catSeq n) := by
    simp only [pderivZ, G, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
      Nat.add_one_ne_zero, if_false, zero_sub]
    rw [show PowerSeries.C (2 : ℤ) * PowerSeries.X * S =
      PowerSeries.C (2 : ℤ) * (PowerSeries.X * S) from by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [S, PowerSeries.coeff_mk]
    ring
  rw [hGn, PowerSeries.coeff_C_mul] at hn
  simp only [B, PowerSeries.coeff_mk] at hn
  linarith

/-- Universal strict positivity and sharp exponential-to-Catalan sandwich for `c >= 4`: for every
integer `c >= 4` and every `n >= 1`, `(2 * c)^(n - 1) <= a_c(n)` (hence `0 < a_c(n)`),
`(n + 1) * a_c(n) <= choose(2 * n, n) * c^(n - 1)`, `c^(n - 1) <= w_c(n)`, and the
continued-fraction
kernel satisfies `(c - 1) * (c - 2) * a_c(n) <= [X^n] K_c <= c * (c - 2) * a_c(n)`. -/
theorem hannaGenCoeff_pos_and_bounds_of_four_le (c : ℤ) (hc : 4 ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    (2 * c) ^ (n - 1) ≤ hannaGenCoeff c n ∧
      0 < hannaGenCoeff c n ∧
      ((n + 1 : ℕ) : ℤ) * hannaGenCoeff c n ≤ (Nat.choose (2 * n) n : ℤ) * c ^ (n - 1) ∧
      c ^ (n - 1) ≤ hannaConjCoeff c n ∧
      (c - 1) * (c - 2) * hannaGenCoeff c n ≤ PowerSeries.coeff n (hannaKernelSeries c) ∧
      PowerSeries.coeff n (hannaKernelSeries c) ≤ c * (c - 2) * hannaGenCoeff c n := by
  let A := hannaGenSeries c
  let W := hannaConjSeries c
  let K := hannaKernelSeries c
  obtain ⟨hK0, hAeq, hWeq, hKeq⟩ := hannaKernelSeries_spec c
  have hA0 : PowerSeries.coeff 0 A = 0 := coeff_hannaGen_zero _
  have hW0 : PowerSeries.coeff 0 W = 0 := coeff_hannaConj_zero _
  have hW20 : PowerSeries.coeff 0 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0 (by omega)
  have hW21 : PowerSeries.coeff 1 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0 (by omega)
  have hWpow_nonneg : ∀ {M : ℕ}, (∀ j, 1 ≤ j → j ≤ M → 0 ≤ hannaConjCoeff c j) →
      ∀ p r : ℕ, r ≤ M → 0 ≤ PowerSeries.coeff r (W ^ p) := by
    intro M hW p
    induction p with
    | zero =>
      intro r _
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs <;> omega
    | succ q ih =>
      intro r hr
      rw [pow_succ, coeff_mul_range]
      refine Finset.sum_nonneg (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      by_cases hri : r - i = 0
      · rw [hri, hW0, mul_zero]
      · rw [show PowerSeries.coeff (r - i) W = hannaConjCoeff c (r - i) from
            PowerSeries.coeff_mk _ _]
        exact mul_nonneg (ih i (by omega)) (hW (r - i) (by omega) (by omega))
  have hall : ∀ m : ℕ, 1 ≤ m →
      (2 * c) ^ (m - 1) ≤ hannaGenCoeff c m ∧
        hannaGenCoeff c m ≤ catSeq m * c ^ (m - 1) ∧
        c ^ (m - 1) ≤ hannaConjCoeff c m ∧
        (c - 1) * (c - 2) * hannaGenCoeff c m ≤ PowerSeries.coeff m K ∧
        PowerSeries.coeff m K ≤ c * (c - 2) * hannaGenCoeff c m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hArec : 2 ≤ m → hannaGenCoeff c m = 2 * c * hannaGenCoeff c (m - 1) +
          (Finset.Icc 1 (m - 2)).sum
            (fun i => PowerSeries.coeff i K * hannaGenCoeff c (m - 1 - i)) := by
        intro hm2
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
        have h1 := congrArg (PowerSeries.coeff (t + 2)) hAeq
        rw [map_add, map_add, PowerSeries.coeff_X, if_neg (by omega), zero_add,
          show PowerSeries.C (2 * c) * PowerSeries.X * A =
            PowerSeries.C (2 * c) * (PowerSeries.X * A) from by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          show PowerSeries.X * K * A = PowerSeries.X * (K * A) from by ring,
          PowerSeries.coeff_succ_X_mul, coeff_mul_range] at h1
        rw [show PowerSeries.coeff (t + 2) A = hannaGenCoeff c (t + 2) from
            PowerSeries.coeff_mk _ _,
          show PowerSeries.coeff (t + 1) A = hannaGenCoeff c (t + 1) from
            PowerSeries.coeff_mk _ _] at h1
        refine h1.trans (congrArg (2 * c * hannaGenCoeff c (t + 1) + ·) ?_)
        have hmk : (Finset.range (t + 2)).sum
            (fun i => PowerSeries.coeff i K * PowerSeries.coeff (t + 1 - i) A) =
            (Finset.range (t + 2)).sum
              (fun i => PowerSeries.coeff i K * hannaGenCoeff c (t + 1 - i)) :=
          Finset.sum_congr rfl (fun _ _ => by rw [show PowerSeries.coeff _ A = _ from
            PowerSeries.coeff_mk _ _])
        rw [hmk]
        symm
        refine Finset.sum_subset
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i hi hni => ?_)
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc] at hni
        rcases (show i = 0 ∨ i = t + 1 from by omega) with rfl | rfl
        · rw [hK0, zero_mul]
        · rw [show t + 2 - 1 - (t + 1) = 0 from by omega, hannaGenCoeff_zero, mul_zero]
      have hWrec : 2 ≤ m → hannaConjCoeff c m = c * hannaConjCoeff c (m - 1) +
          (Finset.Icc 1 (m - 2)).sum
            (fun i => PowerSeries.coeff i K * hannaConjCoeff c (m - 1 - i)) := by
        intro hm2
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
        have h1 := congrArg (PowerSeries.coeff (t + 2)) hWeq
        rw [map_add, map_add, PowerSeries.coeff_X, if_neg (by omega), zero_add,
          show PowerSeries.C c * PowerSeries.X * W = PowerSeries.C c * (PowerSeries.X * W) from
            by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          show PowerSeries.X * K * W = PowerSeries.X * (K * W) from by ring,
          PowerSeries.coeff_succ_X_mul, coeff_mul_range] at h1
        rw [show PowerSeries.coeff (t + 2) W = hannaConjCoeff c (t + 2) from
            PowerSeries.coeff_mk _ _,
          show PowerSeries.coeff (t + 1) W = hannaConjCoeff c (t + 1) from
            PowerSeries.coeff_mk _ _] at h1
        refine h1.trans (congrArg (c * hannaConjCoeff c (t + 1) + ·) ?_)
        have hmk : (Finset.range (t + 2)).sum
            (fun i => PowerSeries.coeff i K * PowerSeries.coeff (t + 1 - i) W) =
            (Finset.range (t + 2)).sum
              (fun i => PowerSeries.coeff i K * hannaConjCoeff c (t + 1 - i)) :=
          Finset.sum_congr rfl (fun _ _ => by rw [show PowerSeries.coeff _ W = _ from
            PowerSeries.coeff_mk _ _])
        rw [hmk]
        symm
        refine Finset.sum_subset
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i hi hni => ?_)
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc] at hni
        rcases (show i = 0 ∨ i = t + 1 from by omega) with rfl | rfl
        · rw [hK0, zero_mul]
        · rw [show t + 2 - 1 - (t + 1) = 0 from by omega, hannaConjCoeff_zero, mul_zero]
      have hAnonneg : ∀ j, 1 ≤ j → j < m → 0 ≤ hannaGenCoeff c j := fun j hj1 hjm =>
        le_trans (pow_nonneg (by omega) _) (ih j hjm hj1).1
      have hWnonneg : ∀ j, 1 ≤ j → j < m → 0 ≤ hannaConjCoeff c j := fun j hj1 hjm =>
        le_trans (pow_nonneg (by omega) _) (ih j hjm hj1).2.2.1
      have hKnonneg : ∀ j, 1 ≤ j → j < m → 0 ≤ PowerSeries.coeff j K := fun j hj1 hjm =>
        le_trans (mul_nonneg (by nlinarith) (hAnonneg j hj1 hjm)) (ih j hjm hj1).2.2.2.1
      have hAlo : (2 * c) ^ (m - 1) ≤ hannaGenCoeff c m := by
        by_cases hm1 : m = 1
        · subst hm1; simp only [Nat.sub_self, pow_zero, hannaGenCoeff_one, le_refl]
        · rw [hArec (by omega)]
          have hsum : 0 ≤ (Finset.Icc 1 (m - 2)).sum
              (fun i => PowerSeries.coeff i K * hannaGenCoeff c (m - 1 - i)) :=
            Finset.sum_nonneg (fun i hi => by
              rw [Finset.mem_Icc] at hi
              exact mul_nonneg (hKnonneg i hi.1 (by omega))
                (hAnonneg (m - 1 - i) (by omega) (by omega)))
          have hprev : (2 * c) ^ (m - 1) ≤ 2 * c * hannaGenCoeff c (m - 1) := by
            rw [show m - 1 = (m - 2) + 1 from by omega, pow_succ',
              show m - 2 + 1 = m - 1 from by omega]
            have hih := (ih (m - 1) (by omega) (by omega)).1
            rw [show m - 1 - 1 = m - 2 from by omega] at hih
            exact mul_le_mul_of_nonneg_left hih (by omega)
          linarith
      have hAhi : hannaGenCoeff c m ≤ catSeq m * c ^ (m - 1) := by
        by_cases hm1 : m = 1
        · subst hm1
          simp only [Nat.sub_self, pow_zero, mul_one, hannaGenCoeff_one, catSeq_one, le_refl]
        · rw [hArec (by omega), catSeq_shifted_rec (by omega), add_mul, Finset.sum_mul]
          have h1 : 2 * c * hannaGenCoeff c (m - 1) ≤ 2 * catSeq (m - 1) * c ^ (m - 1) := by
            have hih := (ih (m - 1) (by omega) (by omega)).2.1
            rw [show m - 1 - 1 = m - 2 from by omega] at hih
            have hp := mul_le_mul_of_nonneg_left hih (show (0 : ℤ) ≤ 2 * c from by omega)
            have heq : 2 * c * (catSeq (m - 1) * c ^ (m - 2)) =
                2 * catSeq (m - 1) * c ^ (m - 1) := by
              rw [show m - 1 = (m - 2) + 1 from by omega, pow_succ']
              ring
            linarith
          have h2 : (Finset.Icc 1 (m - 2)).sum
              (fun i => PowerSeries.coeff i K * hannaGenCoeff c (m - 1 - i)) ≤
              (Finset.Icc 1 (m - 2)).sum
                (fun i => catSeq i * catSeq (m - 1 - i) * c ^ (m - 1)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [Finset.mem_Icc] at hi
            have hki : PowerSeries.coeff i K ≤ c ^ 2 * hannaGenCoeff c i :=
              le_trans (ih i (by omega) hi.1).2.2.2.2
                (mul_le_mul_of_nonneg_right (by nlinarith) (hAnonneg i hi.1 (by omega)))
            have hci := (ih i (by omega) hi.1).2.1
            have hcj := (ih (m - 1 - i) (by omega) (by omega)).2.1
            have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
            have hprod : PowerSeries.coeff i K * hannaGenCoeff c (m - 1 - i) ≤
                c ^ 2 * (catSeq i * c ^ (i - 1)) * (catSeq (m - 1 - i) * c ^ (m - 2 - i)) := by
              have ha := mul_le_mul_of_nonneg_right hki
                (hAnonneg (m - 1 - i) (by omega) (by omega))
              have hb := mul_le_mul (mul_le_mul_of_nonneg_left hci hc2) hcj
                (hAnonneg (m - 1 - i) (by omega) (by omega))
                (mul_nonneg hc2 (le_trans (hAnonneg i hi.1 (by omega)) hci))
              have hsub : m - 1 - i - 1 = m - 2 - i := by omega
              rw [hsub] at hb
              exact le_trans ha hb
            have hpow : c ^ 2 * (catSeq i * c ^ (i - 1)) *
                (catSeq (m - 1 - i) * c ^ (m - 2 - i)) =
                catSeq i * catSeq (m - 1 - i) * c ^ (m - 1) := by
              calc
                c ^ 2 * (catSeq i * c ^ (i - 1)) * (catSeq (m - 1 - i) * c ^ (m - 2 - i))
                    = catSeq i * catSeq (m - 1 - i) *
                        (c ^ 2 * c ^ (i - 1) * c ^ (m - 2 - i)) := by ring
                _ = catSeq i * catSeq (m - 1 - i) * c ^ (m - 1) := by
                    rw [← pow_add, ← pow_add, show 2 + (i - 1) + (m - 2 - i) = m - 1 from by omega]
            linarith
          linarith
      have hWlo : c ^ (m - 1) ≤ hannaConjCoeff c m := by
        by_cases hm1 : m = 1
        · subst hm1; simp only [Nat.sub_self, pow_zero, hannaConjCoeff_one, le_refl]
        · rw [hWrec (by omega)]
          have hsum : 0 ≤ (Finset.Icc 1 (m - 2)).sum
              (fun i => PowerSeries.coeff i K * hannaConjCoeff c (m - 1 - i)) :=
            Finset.sum_nonneg (fun i hi => by
              rw [Finset.mem_Icc] at hi
              exact mul_nonneg (hKnonneg i hi.1 (by omega))
                (hWnonneg (m - 1 - i) (by omega) (by omega)))
          have hprev : c ^ (m - 1) ≤ c * hannaConjCoeff c (m - 1) := by
            rw [show m - 1 = (m - 2) + 1 from by omega, pow_succ',
              show m - 2 + 1 = m - 1 from by omega]
            have hih := (ih (m - 1) (by omega) (by omega)).2.2.1
            rw [show m - 1 - 1 = m - 2 from by omega] at hih
            exact mul_le_mul_of_nonneg_left hih (by omega)
          linarith
      have hA2bound : c * PowerSeries.coeff (m - 1) (A ^ 2) ≤ hannaGenCoeff c m := by
        by_cases hm2 : m < 2
        · have hm1 : m = 1 := by omega
          subst hm1
          rw [Nat.sub_self, coeff_pow_eq_zero_of_lt hA0 (by omega), mul_zero]
          exact le_trans (by norm_num) hAlo
        · have hA2eq : PowerSeries.coeff (m - 1) (A ^ 2) =
              (Finset.Icc 1 (m - 2)).sum
                (fun i => hannaGenCoeff c i * hannaGenCoeff c (m - 1 - i)) := by
            rw [sq, coeff_mul_range]
            refine (Finset.sum_subset
              (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
              (fun i hi hni => ?_)).symm.trans (Finset.sum_congr rfl (fun i _ => by
                dsimp only [A, hannaGenSeries]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]))
            rw [Finset.mem_range] at hi
            rw [Finset.mem_Icc] at hni
            rcases (show i = 0 ∨ i = m - 1 from by omega) with rfl | rfl
            · rw [hA0, zero_mul]
            · rw [Nat.sub_self, hA0, mul_zero]
          have hcc : c ≤ (c - 1) * (c - 2) := by nlinarith
          rw [hA2eq, hArec (by omega), Finset.mul_sum]
          have hsum : (Finset.Icc 1 (m - 2)).sum
              (fun i => c * (hannaGenCoeff c i * hannaGenCoeff c (m - 1 - i))) ≤
              (Finset.Icc 1 (m - 2)).sum
                (fun i => PowerSeries.coeff i K * hannaGenCoeff c (m - 1 - i)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [Finset.mem_Icc] at hi
            have h1 : c * hannaGenCoeff c i ≤ PowerSeries.coeff i K :=
              le_trans (mul_le_mul_of_nonneg_right hcc (hAnonneg i hi.1 (by omega)))
                (ih i (by omega) hi.1).2.2.2.1
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right h1 (hAnonneg (m - 1 - i) (by omega) (by omega))
          have hfirst : 0 ≤ 2 * c * hannaGenCoeff c (m - 1) :=
            mul_nonneg (by omega) (hAnonneg (m - 1) (by omega) (by omega))
          linarith
      have hKm_eq : PowerSeries.coeff m K = c * (c - 2) * hannaGenCoeff c m -
          PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K) := by
        have h1 := congrArg (PowerSeries.coeff m) hKeq
        rwa [map_sub, PowerSeries.coeff_C_mul,
          show PowerSeries.coeff m A = hannaGenCoeff c m from PowerSeries.coeff_mk _ _] at h1
      have hAK_bounds : 0 ≤ PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K) ∧
          PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K) ≤
            c * (c - 2) * PowerSeries.coeff (m - 1) (A ^ 2) := by
        have hrhs : PowerSeries.coeff (m - 1) (A ^ 2) =
            PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) A) := by
          conv_rhs => rw [show m = (m - 1) + 1 from by omega]
          rw [subst_conj_sq_hannaGenSeries, show A * (PowerSeries.X * A) = PowerSeries.X * A ^ 2
            from by ring, PowerSeries.coeff_succ_X_mul]
        rw [hrhs, coeff_mul_range, coeff_mul_range, Finset.mul_sum]
        have hterm : ∀ i ∈ Finset.range (m + 1),
            0 ≤ PowerSeries.coeff i A * PowerSeries.coeff (m - i) (PowerSeries.subst (W ^ 2) K) ∧
              PowerSeries.coeff i A * PowerSeries.coeff (m - i) (PowerSeries.subst (W ^ 2) K) ≤
                c * (c - 2) * (PowerSeries.coeff i A *
                  PowerSeries.coeff (m - i) (PowerSeries.subst (W ^ 2) A)) := by
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hi0 : i = 0
          · rw [hi0, hA0, zero_mul, zero_mul, mul_zero]; exact ⟨le_refl _, le_refl _⟩
          · by_cases hmi : m - i < 2
            · rw [coeff_subst_eq_sum_half hK0 hW20 hW21, coeff_subst_eq_sum_half hA0 hW20 hW21,
                show Finset.Icc 1 ((m - i) / 2) = ∅ from Finset.Icc_eq_empty (by omega),
                Finset.sum_empty]
              norm_num
            · have hai : 0 ≤ PowerSeries.coeff i A := by
                rw [show PowerSeries.coeff i A = hannaGenCoeff c i from PowerSeries.coeff_mk _ _]
                exact hAnonneg i (by omega) (by omega)
              have hwle : ∀ j, 1 ≤ j → j ≤ m - i → 0 ≤ hannaConjCoeff c j :=
                fun j hj1 hjm => hWnonneg j hj1 (by omega)
              rw [coeff_subst_eq_sum_half hK0 hW20 hW21, coeff_subst_eq_sum_half hA0 hW20 hW21]
              have hs0 : 0 ≤ (Finset.Icc 1 ((m - i) / 2)).sum
                  (fun d => PowerSeries.coeff d K * PowerSeries.coeff (m - i) ((W ^ 2) ^ d)) :=
                Finset.sum_nonneg (fun d hd => by
                  rw [Finset.mem_Icc] at hd
                  rw [← pow_mul]
                  exact mul_nonneg (hKnonneg d hd.1 (by omega))
                    (hWpow_nonneg hwle (2 * d) (m - i) (le_refl _)))
              have hs1 : (Finset.Icc 1 ((m - i) / 2)).sum
                  (fun d => PowerSeries.coeff d K * PowerSeries.coeff (m - i) ((W ^ 2) ^ d)) ≤
                  c * (c - 2) * (Finset.Icc 1 ((m - i) / 2)).sum
                    (fun d => PowerSeries.coeff d A * PowerSeries.coeff (m - i) ((W ^ 2) ^ d)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum (fun d hd => ?_)
                rw [Finset.mem_Icc] at hd
                rw [← pow_mul, ← mul_assoc]
                rw [show PowerSeries.coeff d A = hannaGenCoeff c d from PowerSeries.coeff_mk _ _]
                exact mul_le_mul_of_nonneg_right (ih d (by omega) hd.1).2.2.2.2
                  (hWpow_nonneg hwle (2 * d) (m - i) (le_refl _))
              exact ⟨mul_nonneg hai hs0, by
                have := mul_le_mul_of_nonneg_left hs1 hai
                linarith [show PowerSeries.coeff i A * (c * (c - 2) *
                  (Finset.Icc 1 ((m - i) / 2)).sum
                    (fun d => PowerSeries.coeff d A * PowerSeries.coeff (m - i) ((W ^ 2) ^ d))) =
                  c * (c - 2) * (PowerSeries.coeff i A *
                    (Finset.Icc 1 ((m - i) / 2)).sum
                      (fun d => PowerSeries.coeff d A * PowerSeries.coeff (m - i) ((W ^ 2) ^ d)))
                  from by ring]⟩
        exact ⟨Finset.sum_nonneg (fun i hi => (hterm i hi).1),
          Finset.sum_le_sum (fun i hi => (hterm i hi).2)⟩
      have hKhi : PowerSeries.coeff m K ≤ c * (c - 2) * hannaGenCoeff c m := by
        linarith [hKm_eq, hAK_bounds.1]
      have hKlo : (c - 1) * (c - 2) * hannaGenCoeff c m ≤ PowerSeries.coeff m K := by
        have hstep : c * (c - 2) * PowerSeries.coeff (m - 1) (A ^ 2) ≤
            (c - 2) * hannaGenCoeff c m := by
          have := mul_le_mul_of_nonneg_left hA2bound (show (0 : ℤ) ≤ c - 2 from by omega)
          linarith [show (c - 2) * (c * PowerSeries.coeff (m - 1) (A ^ 2)) =
            c * (c - 2) * PowerSeries.coeff (m - 1) (A ^ 2) from by ring]
        have hsub : c * (c - 2) * hannaGenCoeff c m - (c - 2) * hannaGenCoeff c m =
            (c - 1) * (c - 2) * hannaGenCoeff c m := by ring
        linarith [hKm_eq, hAK_bounds.2, hstep, hsub]
      exact ⟨hAlo, hAhi, hWlo, hKlo, hKhi⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall n hn
  have hpos : 0 < hannaGenCoeff c n := lt_of_lt_of_le (pow_pos (by omega) _) h1
  have hcat : ((n + 1 : ℕ) : ℤ) * hannaGenCoeff c n ≤
      (Nat.choose (2 * n) n : ℤ) * c ^ (n - 1) := by
    have hm := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) from by positivity)
    rw [← mul_assoc, binPS_and_catSeq_identities.2 n] at hm
    exact hm
  exact ⟨h1, hpos, hcat, h3, h4, h5⟩

-- Degree bounds and Catalan leading + subleading coefficients of P_n and Q_n
private noncomputable def hannaConjPoly (n : ℕ) : Polynomial ℤ :=
  hannaConjCoeff (Polynomial.X : Polynomial ℤ) n

private noncomputable def hannaKernelPoly (n : ℕ) : Polynomial ℤ :=
  PowerSeries.coeff n (hannaKernelSeries (Polynomial.X : Polynomial ℤ))

private lemma poly_coeff_zero_of_deg_bound {p : Polynomial ℤ} {D d : ℕ}
    (h : ∀ k, D < k → p.coeff k = 0) (hd : D < d) : p.coeff d = 0 := h d hd

private lemma seqPow_poly_deg {f : ℕ → Polynomial ℤ} (hf0 : f 0 = 0)
    (hdeg : ∀ j k, 1 ≤ j → j - 1 < k → (f j).coeff k = 0) :
    ∀ p m k : ℕ, 1 ≤ p → m - p < k → (seqPowCoeff f p m).coeff k = 0
  | 0, _, _, hp, _ => absurd hp (by omega)
  | 1, m, k, _, hk => by
    rw [seqPowCoeff_one]
    by_cases hm0 : m = 0
    · rw [hm0, hf0, Polynomial.coeff_zero _]
    · exact hdeg m k (by omega) hk
  | p + 2, m, k, _, hk => by
    rw [seqPowCoeff_succ, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hip : i < p + 1
    · rw [seqPowCoeff_eq_zero_of_lt hf0 hip, zero_mul, Polynomial.coeff_zero _]
    · by_cases hmi : m - i = 0
      · rw [hmi, hf0, mul_zero, Polynomial.coeff_zero _]
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero (fun ab hab => ?_)
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : i - (p + 1) < ab.1
        · rw [seqPow_poly_deg hf0 hdeg (p + 1) i ab.1 (by omega) ha, zero_mul]
        · rw [hdeg (m - i) ab.2 (by omega) (by omega), mul_zero]

private lemma hannaPoly_deg_vanish :
    ∀ n : ℕ, 1 ≤ n →
      (∀ k, n - 1 < k → (hannaConjPoly n).coeff k = 0) ∧
        (∀ k, n - 1 < k → (hannaPoly n).coeff k = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
        exact Polynomial.coeff_one.trans (if_neg (by omega))
    · have hwlt : ∀ j k, 1 ≤ j → j < n → j - 1 < k → (hannaConjPoly j).coeff k = 0 :=
        fun j k hj1 hjn hjk => (ih j hjn hj1).1 k hjk
      let f : ℕ → Polynomial ℤ := fun j => if j < n then hannaConjPoly j else 0
      have hf0 : f 0 = 0 := by
        simp only [f, show 0 < n from by omega, if_true]
        exact hannaConjCoeff_zero _
      have hfdeg : ∀ j k, 1 ≤ j → j - 1 < k → (f j).coeff k = 0 := by
        intro j k hj1 hjk
        simp only [f]
        split_ifs with hjn
        · exact hwlt j k hj1 hjn hjk
        · exact Polynomial.coeff_zero _
      have hfeq : ∀ j < n, hannaConjCoeff (Polynomial.X : Polynomial ℤ) j = f j := by
        intro j hj
        simp only [f, hj, if_true, hannaConjPoly]
      have hw : ∀ k, n - 1 < k → (hannaConjPoly n).coeff k = 0 := by
        intro k hk
        change (hannaConjCoeff (Polynomial.X : Polynomial ℤ) n).coeff k = 0
        rw [hannaConjCoeff_rec Polynomial.X (by omega), Polynomial.coeff_sub,
          Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        have hs1 : (Finset.Icc 1 (n / 2)).sum (fun d =>
            (Polynomial.X * hannaPoly d *
              seqPowCoeff (hannaConjCoeff Polynomial.X) (2 * d) n).coeff k) = 0 := by
          refine Finset.sum_eq_zero (fun d hd => ?_)
          rw [Finset.mem_Icc] at hd
          rw [seqPowCoeff_congr_lt (hannaConjCoeff_zero _) hf0 (by omega) hfeq, mul_assoc,
            coeff_X_mul_pos (by omega),
            Polynomial.coeff_mul]
          refine Finset.sum_eq_zero (fun ab hab => ?_)
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : d - 1 < ab.1
          · rw [(ih d (by omega) hd.1).2 ab.1 ha, zero_mul]
          · rw [seqPow_poly_deg hf0 hfdeg (2 * d) n ab.2 (by omega) (by omega), mul_zero]
        have hs2 : (Finset.Icc 2 ((n + 1) / 2)).sum (fun d =>
            (hannaPoly d *
              seqPowCoeff (hannaConjCoeff Polynomial.X) (2 * d - 1) n).coeff k) = 0 := by
          refine Finset.sum_eq_zero (fun d hd => ?_)
          rw [Finset.mem_Icc] at hd
          rw [seqPowCoeff_congr_lt (hannaConjCoeff_zero _) hf0 (by omega) hfeq,
            Polynomial.coeff_mul]
          refine Finset.sum_eq_zero (fun ab hab => ?_)
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : d - 1 < ab.1
          · rw [(ih d (by omega) (by omega)).2 ab.1 ha, zero_mul]
          · rw [seqPow_poly_deg hf0 hfdeg (2 * d - 1) n ab.2 (by omega) (by omega), mul_zero]
        change (Finset.Icc 1 (n / 2)).sum (fun d =>
              (Polynomial.X * hannaPoly d *
                seqPowCoeff (hannaConjCoeff Polynomial.X) (2 * d) n).coeff k) -
            (Finset.Icc 2 ((n + 1) / 2)).sum (fun d =>
              (hannaPoly d *
                seqPowCoeff (hannaConjCoeff Polynomial.X) (2 * d - 1) n).coeff k) = 0
        rw [hs1, hs2, sub_self]
      have ha : ∀ k, n - 1 < k → (hannaPoly n).coeff k = 0 := by
        intro k hk
        change (hannaGenCoeff (Polynomial.X : Polynomial ℤ) n).coeff k = 0
        rw [hannaGenCoeff_rec Polynomial.X (by omega), Polynomial.coeff_add,
          show (hannaConjCoeff (Polynomial.X : Polynomial ℤ) n).coeff k = 0 from hw k hk,
          zero_add,
          coeff_X_mul_pos (by omega), Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_Icc] at hi
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero (fun ab hab => ?_)
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha1 : i - 1 < ab.1
        · have h0 : (hannaGenCoeff (Polynomial.X : Polynomial ℤ) i).coeff ab.1 = 0 :=
            (ih i (by omega) hi.1).2 ab.1 ha1
          rw [h0, zero_mul]
        · have h0 : (hannaConjCoeff (Polynomial.X : Polynomial ℤ) (n - i)).coeff ab.2 = 0 :=
            (ih (n - i) (by omega) (by omega)).1 ab.2 (by omega)
          rw [h0, mul_zero]
      exact ⟨hw, ha⟩

private lemma hannaKernelPoly_top_two :
    (∀ m k : ℕ, 1 ≤ m → m + 1 < k → (hannaKernelPoly m).coeff k = 0) ∧
      (∀ m : ℕ, 1 ≤ m → (hannaKernelPoly m).coeff (m + 1) = (hannaPoly m).coeff (m - 1)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (hannaKernelPoly m).coeff m =
          (if 2 ≤ m then (hannaPoly m).coeff (m - 2) else 0) -
            2 * (hannaPoly m).coeff (m - 1)) := by
  let X : Polynomial ℤ := Polynomial.X
  let A := hannaGenSeries X
  let W := hannaConjSeries X
  let K := hannaKernelSeries X
  obtain ⟨hK0, _, _, hKeq⟩ := hannaKernelSeries_spec X
  have hA0 : PowerSeries.coeff 0 A = 0 := coeff_hannaGen_zero _
  have hW0 : PowerSeries.coeff 0 W = 0 := coeff_hannaConj_zero _
  have hW20 : PowerSeries.coeff 0 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0 (by omega)
  have hW21 : PowerSeries.coeff 1 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0 (by omega)
  have hwdeg : ∀ j k, 1 ≤ j → j - 1 < k → (hannaConjPoly j).coeff k = 0 :=
    fun j k hj hk => (hannaPoly_deg_vanish j hj).1 k hk
  have hKdeg : ∀ m : ℕ, 1 ≤ m → ∀ k, m + 1 < k → (hannaKernelPoly m).coeff k = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm k hk
      have h1 := congrArg (fun S => (PowerSeries.coeff m S).coeff k) hKeq
      rw [map_sub, PowerSeries.coeff_C_mul, Polynomial.coeff_sub,
        show PowerSeries.coeff m A = hannaPoly m from PowerSeries.coeff_mk _ _] at h1
      have hfirst : (X * (X - 2) * hannaPoly m).coeff k = 0 := by
        rw [show X * (X - 2) * hannaPoly m =
          X * (X * hannaPoly m) - Polynomial.C 2 * (X * hannaPoly m) from by
            simp only [map_ofNat]; ring,
          Polynomial.coeff_sub, coeff_X_mul_pos (by omega), coeff_X_mul_pos (by omega),
          Polynomial.coeff_C_mul, coeff_X_mul_pos (by omega),
          show k - 1 - 1 = k - 2 from by omega,
          (hannaPoly_deg_vanish m hm).2 (k - 2) (by omega),
          (hannaPoly_deg_vanish m hm).2 (k - 1) (by omega)]
        ring
      have hsec : (PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K)).coeff k = 0 := by
        rw [coeff_mul_range, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hA0, zero_mul, Polynomial.coeff_zero _]
        · rw [coeff_subst_eq_sum_half hK0 hW20 hW21, Finset.mul_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero (fun d hd => ?_)
          rw [Finset.mem_Icc] at hd
          dsimp only [W, hannaConjSeries]
          rw [← pow_mul, ← seqPowCoeff_eq_coeff_pow (hannaConjCoeff X), Polynomial.coeff_mul]
          refine Finset.sum_eq_zero (fun ab hab => ?_)
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : i - 1 < ab.1
          · rw [show PowerSeries.coeff i A = hannaPoly i from PowerSeries.coeff_mk _ _,
              (hannaPoly_deg_vanish i (by omega)).2 ab.1 ha, zero_mul]
          · refine mul_eq_zero_of_right _ ?_
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero (fun cd hcd => ?_)
            rw [Finset.mem_antidiagonal] at hcd
            by_cases hc : d + 1 < cd.1
            · have h0 : (PowerSeries.coeff d (hannaKernelSeries X)).coeff cd.1 = 0 :=
                ih d (by omega) hd.1 cd.1 hc
              rw [h0, zero_mul]
            · rw [seqPow_poly_deg (hannaConjCoeff_zero _) hwdeg (2 * d) (m -
              i) cd.2 (by omega) (by omega), mul_zero]
      change (hannaKernelPoly m).coeff k =
        (X * (X - 2) * hannaPoly m).coeff k -
          (PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K)).coeff k at h1
      rw [h1, hfirst, hsec, sub_zero]
  have hAKlow : ∀ m k : ℕ, 1 ≤ m → m ≤ k →
      (PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K)).coeff k = 0 := by
    intro m k _ hk
    rw [coeff_mul_range, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · rw [hi0, hA0, zero_mul, Polynomial.coeff_zero _]
    · rw [coeff_subst_eq_sum_half hK0 hW20 hW21, Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero (fun d hd => ?_)
      rw [Finset.mem_Icc] at hd
      dsimp only [W, hannaConjSeries]
      rw [← pow_mul, ← seqPowCoeff_eq_coeff_pow (hannaConjCoeff X), Polynomial.coeff_mul]
      refine Finset.sum_eq_zero (fun ab hab => ?_)
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : i - 1 < ab.1
      · rw [show PowerSeries.coeff i A = hannaPoly i from PowerSeries.coeff_mk _ _,
          (hannaPoly_deg_vanish i (by omega)).2 ab.1 ha, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero (fun cd hcd => ?_)
        rw [Finset.mem_antidiagonal] at hcd
        by_cases hc : d + 1 < cd.1
        · have h0 : (PowerSeries.coeff d (hannaKernelSeries X)).coeff cd.1 = 0 :=
            hKdeg d hd.1 cd.1 hc
          rw [h0, zero_mul]
        · rw [seqPow_poly_deg (hannaConjCoeff_zero _) hwdeg (2 * d) (m -
          i) cd.2 (by omega) (by omega), mul_zero]
  refine ⟨fun m k hm hk => hKdeg m hm k hk, fun m hm => ?_, fun m hm => ?_⟩
  · have h1 := congrArg (fun S => (PowerSeries.coeff m S).coeff (m + 1)) hKeq
    rw [map_sub, PowerSeries.coeff_C_mul, Polynomial.coeff_sub,
      show PowerSeries.coeff m A = hannaPoly m from PowerSeries.coeff_mk _ _] at h1
    change (hannaKernelPoly m).coeff (m + 1) =
      (X * (X - 2) * hannaPoly m).coeff (m + 1) -
        (PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K)).coeff (m + 1) at h1
    rw [h1, hAKlow m (m + 1) hm (by omega), sub_zero,
      show X * (X - 2) * hannaPoly m =
        X * (X * hannaPoly m) - Polynomial.C 2 * (X * hannaPoly m) from by
          simp only [map_ofNat]; ring,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul, coeff_X_mul_pos hm,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      (hannaPoly_deg_vanish m hm).2 m (by omega), mul_zero, sub_zero]
  · have h1 := congrArg (fun S => (PowerSeries.coeff m S).coeff m) hKeq
    rw [map_sub, PowerSeries.coeff_C_mul, Polynomial.coeff_sub,
      show PowerSeries.coeff m A = hannaPoly m from PowerSeries.coeff_mk _ _] at h1
    change (hannaKernelPoly m).coeff m =
      (X * (X - 2) * hannaPoly m).coeff m -
        (PowerSeries.coeff m (A * PowerSeries.subst (W ^ 2) K)).coeff m at h1
    rw [h1, hAKlow m m hm (le_refl _), sub_zero,
      show X * (X - 2) * hannaPoly m =
        X * (X * hannaPoly m) - Polynomial.C 2 * (X * hannaPoly m) from by
          simp only [map_ofNat]; ring,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases m with _ | _ | t
    · omega
    · simp only [X, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul,
        if_neg (by omega : ¬ 2 ≤ 1)]
    · rw [if_pos (by omega : 2 ≤ t + 2), Nat.add_sub_cancel]
      simp only [X, Polynomial.coeff_X_mul]
      rfl

private lemma hannaPoly_coeff_top_eq_catSeq :
    ∀ n : ℕ, 1 ≤ n → (hannaPoly n).coeff (n - 1) = catSeq n := by
  obtain ⟨hKdeg, hKtop, _⟩ := hannaKernelPoly_top_two
  obtain ⟨hK0, hAeq, _, _⟩ := hannaKernelSeries_spec (Polynomial.X : Polynomial ℤ)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.sub_self, catSeq_one]
      exact Polynomial.coeff_one_zero
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
      have hc := congrArg (fun S => (PowerSeries.coeff (t + 2) S).coeff (t + 1)) hAeq
      rw [map_add (PowerSeries.coeff (t + 2)), map_add (PowerSeries.coeff (t + 2)),
        PowerSeries.coeff_X, if_neg (by omega), zero_add,
        show PowerSeries.C (2 * (Polynomial.X : Polynomial ℤ)) * PowerSeries.X *
          hannaGenSeries Polynomial.X =
          PowerSeries.C (2 * Polynomial.X) * (PowerSeries.X * hannaGenSeries Polynomial.X) from
          by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        show PowerSeries.X * hannaKernelSeries (Polynomial.X : Polynomial ℤ) *
          hannaGenSeries Polynomial.X =
          PowerSeries.X * (hannaKernelSeries Polynomial.X * hannaGenSeries Polynomial.X) from
          by ring,
        PowerSeries.coeff_succ_X_mul, coeff_mul_range, Polynomial.coeff_add,
        show 2 * (Polynomial.X : Polynomial ℤ) *
          PowerSeries.coeff (t + 1) (hannaGenSeries Polynomial.X) =
          Polynomial.C 2 * (Polynomial.X * hannaPoly (t + 1)) from by
            simp only [hannaPoly, hannaGenSeries, PowerSeries.coeff_mk, map_ofNat]; ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        show (hannaPoly (t + 1)).coeff t = catSeq (t + 1) from ih (t + 1) (by omega) (by omega),
        Polynomial.finsetSum_coeff] at hc
      have hsum : (Finset.range (t + 2)).sum (fun i =>
          (PowerSeries.coeff i (hannaKernelSeries (Polynomial.X : Polynomial ℤ)) *
            PowerSeries.coeff (t + 1 - i) (hannaGenSeries Polynomial.X)).coeff (t + 1)) =
          (Finset.Icc 1 t).sum (fun i => catSeq i * catSeq (t + 1 - i)) := by
        refine (Finset.sum_subset
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i hi hni => ?_)).symm.trans (Finset.sum_congr rfl (fun i hi => ?_))
        · rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc] at hni
          rcases (show i = 0 ∨ i = t + 1 from by omega) with rfl | rfl
          · rw [hK0, zero_mul, Polynomial.coeff_zero _]
          · rw [Nat.sub_self, coeff_hannaGen_zero _,
              mul_zero, Polynomial.coeff_zero _]
        · rw [Finset.mem_Icc] at hi
          rw [show PowerSeries.coeff (t + 1 - i) (hannaGenSeries Polynomial.X) =
            hannaPoly (t + 1 - i) from PowerSeries.coeff_mk _ _]
          change (hannaKernelPoly i * hannaPoly (t + 1 - i)).coeff (t + 1) = _
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (i + 1, t - i)]
          · rw [hKtop i hi.1, ih i (by omega) hi.1,
              show t - i = (t + 1 - i) - 1 from by omega, ih (t + 1 - i) (by omega) (by omega)]
          · intro ab hab hne
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : i + 1 < ab.1
            · rw [hKdeg i ab.1 hi.1 ha, zero_mul]
            · have hb : (t + 1 - i) - 1 < ab.2 := by
                have hne1 : ab.1 ≠ i + 1 := fun h => hne (Prod.ext h (by omega))
                omega
              rw [(hannaPoly_deg_vanish (t + 1 - i) (by omega)).2 ab.2 hb, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      rw [hsum] at hc
      have hcr := catSeq_shifted_rec (n := t + 2) (by omega)
      simp only [show t + 2 - 1 = t + 1 from rfl, show t + 2 - 2 = t from rfl] at hcr
      exact (congrArg (fun p : Polynomial ℤ => p.coeff (t + 1))
        (PowerSeries.coeff_mk (t + 2) (hannaGenCoeff Polynomial.X))).symm.trans
        (hc.trans hcr.symm)

/-- Exact degree and Catalan leading coefficient of the universal deformation polynomials `P_n`:
for every `n >= 1`, `P_n` has degree `n - 1` and `(n + 1) * [c^(n - 1)] P_n = choose(2 * n, n)`. -/
theorem hannaPoly_leading_catalan (n : ℕ) (hn : 1 ≤ n) :
    (hannaPoly n).natDegree = n - 1 ∧
      ((n + 1 : ℕ) : ℤ) * (hannaPoly n).coeff (n - 1) = (Nat.choose (2 * n) n : ℤ) := by
  have hid : ((n + 1 : ℕ) : ℤ) * (hannaPoly n).coeff (n - 1) = (Nat.choose (2 * n) n : ℤ) := by
    rw [hannaPoly_coeff_top_eq_catSeq n hn, binPS_and_catSeq_identities.2 n]
  have hne : (hannaPoly n).coeff (n - 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    have hpos : (0 : ℤ) < (Nat.choose (2 * n) n : ℤ) := by
      exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
    linarith
  have hle : (hannaPoly n).natDegree ≤ n - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hannaPoly_deg_vanish n hn).2
  have hge : n - 1 ≤ (hannaPoly n).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  exact ⟨le_antisymm hle hge, hid⟩

private lemma choose_subleading_identity (n : ℕ) (hn : 3 ≤ n) :
    (Nat.choose (2 * n + 1) n : ℤ) - 2 * (Nat.choose (2 * n) n : ℤ) +
      (Nat.choose (2 * (n - 1)) (n - 1) : ℤ) = (Nat.choose (2 * n - 2) (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (m + 3) - 2 = 2 * m + 4 from by omega,
    show m + 3 - 1 = m + 2 from rfl, show 2 * (m + 2) = 2 * m + 4 from by ring,
    show 2 * (m + 3) = 2 * m + 6 from by ring]
  let c : ℤ := (Nat.choose (2 * m + 4) (m + 2) : ℤ)
  have h1 : ((m + 3 : ℕ) : ℤ) * (Nat.choose (2 * m + 6) (m + 3) : ℤ) =
      2 * (2 * (m : ℤ) + 5) * c := by
    have := congrArg (fun x : ℕ => (x : ℤ)) (central_binom_step (m + 2))
    simp only [show 2 * (m + 2 + 1) = 2 * m + 6 from by ring,
      show 2 * (m + 2) = 2 * m + 4 from by ring, show m + 2 + 1 = m + 3 from rfl,
      show 2 * m + 4 + 1 = 2 * m + 5 from rfl] at this
    push_cast at this ⊢
    simpa only [c] using this
  have h2 : 2 * (Nat.choose (2 * m + 6 + 1) (m + 3) : ℤ) =
      (Nat.choose (2 * m + 8) (m + 4) : ℤ) := by
    have := Nat.add_one_mul_choose_eq (2 * m + 7) (m + 3)
    have hq : (m + 4) * Nat.choose (2 * m + 8) (m + 4) =
        (m + 4) * (2 * Nat.choose (2 * m + 7) (m + 3)) := by linarith
    have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 4) hq
    exact_mod_cast heq.symm
  have h3 : ((m + 4 : ℕ) : ℤ) * (Nat.choose (2 * m + 8) (m + 4) : ℤ) =
      2 * (2 * (m : ℤ) + 7) * (Nat.choose (2 * m + 6) (m + 3) : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) (central_binom_step (m + 3))
    simp only [show 2 * (m + 3 + 1) = 2 * m + 8 from by ring,
      show 2 * (m + 3) = 2 * m + 6 from by ring, show m + 3 + 1 = m + 4 from rfl,
      show 2 * m + 6 + 1 = 2 * m + 7 from rfl] at this
    push_cast at this ⊢
    exact this
  have h4 : ((m + 3 : ℕ) : ℤ) * ((m + 4 : ℕ) : ℤ) * (Nat.choose (2 * m + 4) m : ℤ) =
      ((m + 1 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ) * c := by
    have ha := Nat.choose_succ_right_eq (2 * m + 4) m
    have hb := Nat.choose_succ_right_eq (2 * m + 4) (m + 1)
    simp only [show 2 * m + 4 - m = m + 4 from by omega,
      show 2 * m + 4 - (m + 1) = m + 3 from by omega] at ha hb
    have hnat : Nat.choose (2 * m + 4) m * (m + 4) * (m + 3) =
        Nat.choose (2 * m + 4) (m + 2) * (m + 2) * (m + 1) := by
      calc
        Nat.choose (2 * m + 4) m * (m + 4) * (m + 3)
            = Nat.choose (2 * m + 4) (m + 1) * (m + 1) * (m + 3) := by rw [ha]
        _ = Nat.choose (2 * m + 4) (m + 1) * (m + 3) * (m + 1) := by ring
        _ = Nat.choose (2 * m + 4) (m + 2) * (m + 2) * (m + 1) := by rw [hb]
    have hz := congrArg (fun x : ℕ => (x : ℤ)) hnat
    dsimp only [c]
    push_cast at hz ⊢
    linarith
  have hmul : ((m + 3 : ℕ) : ℤ) * ((m + 4 : ℕ) : ℤ) *
      ((Nat.choose (2 * m + 6 + 1) (m + 3) : ℤ) - 2 * (Nat.choose (2 * m + 6) (m + 3) : ℤ) + c) =
      ((m + 3 : ℕ) : ℤ) * ((m + 4 : ℕ) : ℤ) * (Nat.choose (2 * m + 4) m : ℤ) := by
    have h23 : ((m + 3 : ℕ) : ℤ) * (2 * (((m + 4 : ℕ) : ℤ) *
        (Nat.choose (2 * m + 6 + 1) (m + 3) : ℤ))) =
        2 * (2 * (m : ℤ) + 7) * (2 * (2 * (m : ℤ) + 5) * c) := by
      calc
        ((m + 3 : ℕ) : ℤ) * (2 * (((m + 4 : ℕ) : ℤ) *
            (Nat.choose (2 * m + 6 + 1) (m + 3) : ℤ)))
            = ((m + 3 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) *
                (2 * (Nat.choose (2 * m + 6 + 1) (m + 3) : ℤ))) := by ring
        _ = ((m + 3 : ℕ) : ℤ) * (2 * (2 * (m : ℤ) + 7) *
              (Nat.choose (2 * m + 6) (m + 3) : ℤ)) := by rw [h2, h3]
        _ = 2 * (2 * (m : ℤ) + 7) *
              (((m + 3 : ℕ) : ℤ) * (Nat.choose (2 * m + 6) (m + 3) : ℤ)) := by ring
        _ = 2 * (2 * (m : ℤ) + 7) * (2 * (2 * (m : ℤ) + 5) * c) := by rw [h1]
    rw [h4]
    push_cast at h1 h23 ⊢
    nlinarith
  have hpos : (0 : ℤ) < ((m + 3 : ℕ) : ℤ) * ((m + 4 : ℕ) : ℤ) := by positivity
  exact mul_left_cancel₀ (ne_of_gt hpos) hmul

/-- Exact subleading coefficient of the universal deformation polynomials `P_n`: `[c^0] P_2 = 0`,
and for every `n >= 3`, `[c^(n - 2)] P_n = -2 * choose(2 * n - 2, n - 3)`. -/
theorem hannaPoly_subleading :
    (hannaPoly 2).coeff 0 = 0 ∧
      ∀ n : ℕ, 3 ≤ n →
        (hannaPoly n).coeff (n - 2) = -2 * (Nat.choose (2 * n - 2) (n - 3) : ℤ) := by
  have hp2 : (hannaPoly 2).coeff 0 = 0 := by
    rw [hannaPoly_initial.2.1, show 2 * (Polynomial.X : Polynomial ℤ) =
      Polynomial.C 2 * Polynomial.X from by simp only [map_ofNat],
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
  let b1 : ℕ → ℤ := fun n => if 2 ≤ n then (hannaPoly n).coeff (n - 2) else 0
  let B1 : PowerSeries ℤ := PowerSeries.mk b1
  let S : PowerSeries ℤ := PowerSeries.mk catSeq
  let B : PowerSeries ℤ := PowerSeries.mk (fun n => (Nat.choose (2 * n) n : ℤ))
  let G : PowerSeries ℤ := 1 - PowerSeries.C (2 : ℤ) * PowerSeries.X * S
  obtain ⟨hKdeg, hKtop, hKsub⟩ := hannaKernelPoly_top_two
  obtain ⟨hK0, hAeq, _, _⟩ := hannaKernelSeries_spec (Polynomial.X : Polynomial ℤ)
  have hB1eq : G * B1 = PowerSeries.C (-2 : ℤ) * PowerSeries.X * (S - 1) ^ 2 := by
    ext n
    rcases n with _ | _ | t
    · have hB10 : PowerSeries.constantCoeff B1 = 0 := by
        rw [← coeff_zero_eq_const]; simp only [B1, b1, PowerSeries.coeff_mk]; norm_num
      simp only [coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, hB10, mul_zero,
        zero_mul]
    · have hB10 : PowerSeries.coeff 0 B1 = 0 := by
        simp only [B1, b1, PowerSeries.coeff_mk]; norm_num
      have hB11 : PowerSeries.coeff 1 B1 = 0 := by
        simp only [B1, b1, PowerSeries.coeff_mk]; norm_num
      have hS10 : PowerSeries.coeff 0 ((S - 1) ^ 2) = 0 := by
        rw [coeff_zero_eq_const, map_pow, map_sub, map_one, ← coeff_zero_eq_const]
        simp only [S, PowerSeries.coeff_mk, catSeq_zero]; norm_num
      rw [show G * B1 = B1 - PowerSeries.C (2 : ℤ) * (PowerSeries.X * (S * B1)) from by
          simp only [G]; ring,
        map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        coeff_mul_range, Finset.range_one, Finset.sum_singleton, hB10, hB11, mul_zero, mul_zero,
        sub_zero,
        show PowerSeries.C (-2 : ℤ) * PowerSeries.X * (S - 1) ^ 2 =
          PowerSeries.C (-2 : ℤ) * (PowerSeries.X * (S - 1) ^ 2) from by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hS10, mul_zero]
    · have hb1_rec : b1 (t + 2) = 2 * b1 (t + 1) +
          (Finset.Icc 1 t).sum
            (fun i => b1 i * catSeq (t + 1 - i) + catSeq i * b1 (t + 1 - i) -
              2 * (catSeq i * catSeq (t + 1 - i))) := by
        rcases t with _ | u
        · simp only [b1, if_pos (by omega : 2 ≤ 2), if_neg (by omega : ¬ 2 ≤ 1), hp2,
            show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty,
            mul_zero, add_zero]
        · have hc := congrArg (fun F => (PowerSeries.coeff (u + 3) F).coeff (u + 1)) hAeq
          rw [map_add (PowerSeries.coeff (u + 3)), map_add (PowerSeries.coeff (u + 3)),
            PowerSeries.coeff_X, if_neg (by omega), zero_add,
            show PowerSeries.C (2 * (Polynomial.X : Polynomial ℤ)) * PowerSeries.X *
              hannaGenSeries Polynomial.X =
              PowerSeries.C (2 * Polynomial.X) * (PowerSeries.X * hannaGenSeries Polynomial.X) from
              by ring,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            show 2 * (Polynomial.X : Polynomial ℤ) *
              PowerSeries.coeff (u + 2) (hannaGenSeries Polynomial.X) =
              Polynomial.C 2 * (Polynomial.X * hannaPoly (u + 2)) from by
                simp only [hannaPoly, hannaGenSeries, PowerSeries.coeff_mk, map_ofNat]; ring,
            show PowerSeries.X * hannaKernelSeries (Polynomial.X : Polynomial ℤ) *
              hannaGenSeries Polynomial.X =
              PowerSeries.X * (hannaKernelSeries Polynomial.X * hannaGenSeries Polynomial.X) from
              by ring,
            PowerSeries.coeff_succ_X_mul, coeff_mul_range, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hc
          simp only [b1, if_pos (by omega : 2 ≤ u + 3), if_pos (by omega : 2 ≤ u + 2),
            show u + 3 - 2 = u + 1 from rfl, show u + 2 - 2 = u from rfl]
          have hc' : (hannaPoly (u + 3)).coeff (u + 1) = _ :=
            (congrArg (fun p : Polynomial ℤ => p.coeff (u + 1))
              (PowerSeries.coeff_mk (u + 3) (hannaGenCoeff Polynomial.X))).symm.trans hc
          refine hc'.trans (congrArg (2 * (hannaPoly (u + 2)).coeff u + ·) ?_)
          have htrim : (Finset.range (u + 3)).sum (fun i =>
              (PowerSeries.coeff i (hannaKernelSeries (Polynomial.X : Polynomial ℤ)) *
                PowerSeries.coeff (u + 2 - i) (hannaGenSeries Polynomial.X)).coeff (u + 1)) =
              (Finset.Icc 1 (u + 1)).sum
                (fun i => (hannaKernelPoly i * hannaPoly (u + 2 - i)).coeff (u + 1)) := by
            refine (Finset.sum_subset
              (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
              (fun i hi hni => ?_)).symm.trans (Finset.sum_congr rfl (fun i _ => by
                rw [show PowerSeries.coeff (u + 2 - i) (hannaGenSeries Polynomial.X) =
                  hannaPoly (u + 2 - i) from PowerSeries.coeff_mk _ _]
                rfl))
            rw [Finset.mem_range] at hi
            rw [Finset.mem_Icc] at hni
            rcases (show i = 0 ∨ i = u + 2 from by omega) with rfl | rfl
            · rw [hK0, zero_mul, Polynomial.coeff_zero _]
            · rw [Nat.sub_self, coeff_hannaGen_zero _,
                mul_zero, Polynomial.coeff_zero _]
          rw [htrim]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mem_Icc] at hi
          rw [Polynomial.coeff_mul]
          by_cases hiu : i = u + 1
          · subst hiu
            rw [Finset.sum_eq_single (u + 1, 0)]
            · rw [hKsub (u + 1) (by omega), hannaPoly_coeff_top_eq_catSeq (u + 1) (by omega),
                show u + 2 - (u + 1) = 1 from by omega,
                hannaPoly_coeff_top_eq_catSeq 1 (by omega),
                if_neg (by omega : ¬ 2 ≤ 1)]
              ring
            · intro ab hab hne
              rw [Finset.mem_antidiagonal] at hab
              have hb : 0 < ab.2 := by
                by_cases h0 : ab.2 = 0
                · exact absurd (Prod.ext (by omega) h0) hne
                · omega
              rw [show u + 2 - (u + 1) = 1 from by omega,
                (hannaPoly_deg_vanish 1 (by omega)).2 ab.2 (by omega), mul_zero]
            · intro hn0; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hn0
          · have hpair : (Finset.antidiagonal (u + 1)).sum
                (fun ab => (hannaKernelPoly i).coeff ab.1 * (hannaPoly (u + 2 - i)).coeff ab.2) =
                (hannaKernelPoly i).coeff i * (hannaPoly (u + 2 - i)).coeff (u + 1 - i) +
                  (hannaKernelPoly i).coeff (i + 1) * (hannaPoly (u + 2 - i)).coeff (u - i) := by
              have hsub : ({(i, u + 1 - i), (i + 1, u - i)} : Finset (ℕ × ℕ)) ⊆
                  Finset.antidiagonal (u + 1) := by
                intro ab hab
                simp only [Finset.mem_insert, Finset.mem_singleton] at hab
                rw [Finset.mem_antidiagonal]
                rcases hab with rfl | rfl <;> omega
              have hne_pair : (i, u + 1 - i) ≠ (i + 1, u - i) := by
                intro h; have := congrArg Prod.fst h; omega
              rw [← Finset.sum_subset hsub, Finset.sum_pair hne_pair]
              intro ab hab hnab
              rw [Finset.mem_antidiagonal] at hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnab
              by_cases ha : i + 1 < ab.1
              · rw [hKdeg i ab.1 hi.1 ha, zero_mul]
              · have hb : u + 1 - i < ab.2 := by
                  have h1 : ab.1 ≠ i := fun h => hnab (Or.inl (Prod.ext h (by omega)))
                  have h2 : ab.1 ≠ i + 1 := fun h => hnab (Or.inr (Prod.ext h (by omega)))
                  omega
                rw [(hannaPoly_deg_vanish (u + 2 - i) (by omega)).2 ab.2 (by omega), mul_zero]
            rw [hpair, hKsub i hi.1, hKtop i hi.1, hannaPoly_coeff_top_eq_catSeq i hi.1,
              show u + 1 - i = (u + 2 - i) - 1 from by omega,
              hannaPoly_coeff_top_eq_catSeq (u + 2 - i) (by omega),
              if_pos (by omega : 2 ≤ u + 2 - i), show u + 2 - i - 2 = u - i from by omega]
            ring
      have hlhs : PowerSeries.coeff (t + 2) (G * B1) = b1 (t + 2) - 2 * b1 (t + 1) -
          2 * (Finset.Icc 1 t).sum (fun i => catSeq i * b1 (t + 1 - i)) := by
        rw [show G * B1 = B1 - PowerSeries.C (2 : ℤ) * (PowerSeries.X * (S * B1)) from by
            simp only [G]; ring,
          map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_mul_range]
        simp only [B1, S, PowerSeries.coeff_mk]
        rw [Finset.sum_range_succ', Nat.sub_zero, catSeq_zero, one_mul]
        have hrest : (Finset.range (t + 1)).sum
            (fun j => catSeq (j + 1) * b1 (t + 1 - (j + 1))) =
            (Finset.Icc 1 t).sum (fun i => catSeq i * b1 (t + 1 - i)) := by
          rw [Finset.sum_range_succ, Nat.sub_self, show b1 0 = 0 from rfl, mul_zero, add_zero]
          refine Finset.sum_bij (fun j _ => j + 1)
            (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun i hi => ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
              by rw [Finset.mem_Icc] at hi; omega⟩)
            (fun _ _ => rfl)
        rw [hrest]
        ring
      have hsym : (Finset.Icc 1 t).sum (fun i => b1 i * catSeq (t + 1 - i)) =
          (Finset.Icc 1 t).sum (fun i => catSeq i * b1 (t + 1 - i)) := by
        refine Finset.sum_bij (fun i _ => t + 1 - i)
          (fun i hi => by rw [Finset.mem_Icc] at hi ⊢; omega)
          (fun i hi j hj h => by rw [Finset.mem_Icc] at hi hj; omega)
          (fun i hi => ⟨t + 1 - i, by rw [Finset.mem_Icc] at hi ⊢; omega,
            by rw [Finset.mem_Icc] at hi; omega⟩)
          (fun i hi => by
            rw [Finset.mem_Icc] at hi
            rw [show t + 1 - (t + 1 - i) = i from by omega, mul_comm])
      have hrhs : PowerSeries.coeff (t + 2) (PowerSeries.C (-2 : ℤ) * PowerSeries.X * (S - 1) ^ 2) =
          -2 * (Finset.Icc 1 t).sum (fun i => catSeq i * catSeq (t + 1 - i)) := by
        rw [show PowerSeries.C (-2 : ℤ) * PowerSeries.X * (S - 1) ^ 2 =
          PowerSeries.C (-2 : ℤ) * (PowerSeries.X * ((S - 1) * (S - 1))) from by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_mul_range]
        refine congrArg (-2 * ·) ?_
        have hs0 : PowerSeries.coeff 0 (S - 1) = 0 := by
          simp only [S, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_true, catSeq_zero,
            sub_self]
        refine (Finset.sum_subset
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i hi hni => ?_)).symm.trans (Finset.sum_congr rfl (fun i hi => ?_))
        · rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc] at hni
          rcases (show i = 0 ∨ i = t + 1 from by omega) with rfl | rfl
          · rw [hs0, zero_mul]
          · rw [Nat.sub_self, hs0, mul_zero]
        · rw [Finset.mem_Icc] at hi
          simp only [S, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
            if_neg (by omega : i ≠ 0), if_neg (by omega : t + 1 - i ≠ 0), sub_zero]
      rw [hlhs, hrhs, hb1_rec]
      have hsplit : (Finset.Icc 1 t).sum
          (fun i => b1 i * catSeq (t + 1 - i) + catSeq i * b1 (t + 1 - i) -
            2 * (catSeq i * catSeq (t + 1 - i))) =
          (Finset.Icc 1 t).sum (fun i => b1 i * catSeq (t + 1 - i)) +
            (Finset.Icc 1 t).sum (fun i => catSeq i * b1 (t + 1 - i)) -
            2 * (Finset.Icc 1 t).sum (fun i => catSeq i * catSeq (t + 1 - i)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsplit, hsym]
      ring
  -- Solve G * E = X * (S - 1)^2 via H = mk (fun n => choose(2n + 1, n)) and E = H - 2 B + 1 + X B
  obtain ⟨hGB, _⟩ := binPS_and_catSeq_identities
  let H : PowerSeries ℤ := PowerSeries.mk (fun n => (Nat.choose (2 * n + 1) n : ℤ))
  have h2XH : PowerSeries.C (2 : ℤ) * PowerSeries.X * H = B - 1 := by
    ext n
    rw [show PowerSeries.C (2 : ℤ) * PowerSeries.X * H =
      PowerSeries.C (2 : ℤ) * (PowerSeries.X * H) from by ring,
      PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one]
    rcases n with _ | k
    · rw [if_pos rfl, coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      simp only [B, PowerSeries.coeff_mk, Nat.choose_self, Nat.cast_one, sub_self, mul_zero]
    · simp only [B, H, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        if_neg (Nat.succ_ne_zero k), sub_zero]
      have hch := Nat.add_one_mul_choose_eq (2 * k + 1) k
      have hq : (k + 1) * (2 * Nat.choose (2 * k + 1) k) =
          (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
        rw [show 2 * (k + 1) = 2 * k + 2 from by ring]
        linarith
      exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hq
  have hGH : G * H = S := by
    have hmul : PowerSeries.C (2 : ℤ) * (PowerSeries.X * (G * H)) =
        PowerSeries.C (2 : ℤ) * (PowerSeries.X * S) := by
      calc
        PowerSeries.C (2 : ℤ) * (PowerSeries.X * (G * H))
            = G * (PowerSeries.C (2 : ℤ) * PowerSeries.X * H) := by ring
        _ = G * B - G := by rw [h2XH]; ring
        _ = 1 - (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X * S) := by rw [hGB]
        _ = PowerSeries.C (2 : ℤ) * (PowerSeries.X * S) := by ring
    refine X_mul_cancel ?_
    ext n
    have hn := congrArg (PowerSeries.coeff n) hmul
    simp only [PowerSeries.coeff_C_mul] at hn
    linarith
  let E : PowerSeries ℤ := H - PowerSeries.C (2 : ℤ) * B + 1 + PowerSeries.X * B
  have hGE : G * E = PowerSeries.X * (S - 1) ^ 2 := by
    have hXS2 : PowerSeries.X * S ^ 2 = S - 1 := eq_sub_of_add_eq' catPS_eq.symm
    calc
      G * E = G * H - PowerSeries.C (2 : ℤ) * (G * B) + G + PowerSeries.X * (G * B) := by ring
      _ = S - PowerSeries.C (2 : ℤ) * 1 + (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X * S) +
            PowerSeries.X * 1 := by rw [hGH, hGB]
      _ = (S - 1) - PowerSeries.C (2 : ℤ) * PowerSeries.X * S + PowerSeries.X := by
            simp only [map_ofNat]; ring
      _ = PowerSeries.X * S ^ 2 - PowerSeries.C (2 : ℤ) * PowerSeries.X * S + PowerSeries.X := by
            rw [← hXS2]
      _ = PowerSeries.X * (S - 1) ^ 2 := by simp only [map_ofNat]; ring
  have hB1sol : B1 = PowerSeries.C (-2 : ℤ) * E := by
    calc
      B1 = B1 * (G * B) := by rw [hGB, mul_one]
      _ = (G * B1) * B := by ring
      _ = PowerSeries.C (-2 : ℤ) * (G * E) * B := by rw [hB1eq, hGE]; ring
      _ = PowerSeries.C (-2 : ℤ) * E * (G * B) := by ring
      _ = PowerSeries.C (-2 : ℤ) * E := by rw [hGB, mul_one]
  refine ⟨hp2, fun n hn => ?_⟩
  have hc := congrArg (PowerSeries.coeff n) hB1sol
  simp only [B1, b1, E, H, B, if_pos (by omega : 2 ≤ n), PowerSeries.coeff_C_mul, map_add,
    map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (by omega : n ≠ 0), add_zero] at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at hc
  have hid := choose_subleading_identity (k + 1) hn
  simp only [Nat.add_sub_cancel] at hid
  rw [hc, hid]

/-- Exact degree, leading coefficient, and subleading coefficient of the universal reversion
polynomials `Q_n = hannaRevPoly n`: for every `n >= 1`, `Q_n` has degree `n - 1` with
`[c^(n - 1)] Q_n = (-1)^(n - 1) * n`, and for every `n >= 2`,
`[c^(n - 2)] Q_n = (-1)^(n - 1) * 2 * choose(n, 3)`. -/
theorem hannaRevPoly_leading_and_subleading :
    (∀ n : ℕ, 1 ≤ n →
      (hannaRevPoly n).natDegree = n - 1 ∧
        (hannaRevPoly n).coeff (n - 1) = (-1 : ℤ) ^ (n - 1) * (n : ℤ)) ∧
      ∀ n : ℕ, 2 ≤ n →
        (hannaRevPoly n).coeff (n - 2) = (-1 : ℤ) ^ (n - 1) * 2 * (Nat.choose n 3 : ℤ) := by
  let u : ℕ → Polynomial ℤ := unitSqCoeff Polynomial.X
  have hu0 : u 0 = 0 := unitSqCoeff_zero _
  have hu1 : u 1 = 0 := unitSqCoeff_one _
  have hucoeff : ∀ j d : ℕ, (u (j + 2)).coeff d =
      if d = j then (-1 : ℤ) ^ j * ((j + 1 : ℕ) : ℤ) else 0 := by
    intro j d
    change (unitSqCoeff (Polynomial.X : Polynomial ℤ) (j + 2)).coeff d = _
    rw [unitSqCoeff_add_two]
    rw [show (-Polynomial.X : Polynomial ℤ) ^ j * ((j + 1 : ℕ) : Polynomial ℤ) =
      Polynomial.C ((-1 : ℤ) ^ j * ((j + 1 : ℕ) : ℤ)) * Polynomial.X ^ j from by
        rw [show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1 : ℤ) * Polynomial.X from by
          simp only [map_neg, map_one, neg_one_mul], mul_pow, ← map_pow]
        simp only [map_mul, map_natCast]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero]
  have hupow_deg : ∀ k m d : ℕ, 1 ≤ k → m - 2 * k < d → (seqPowCoeff u k m).coeff d = 0 := by
    intro k
    induction k with
    | zero => intro _ _ hk; exact absurd hk (by omega)
    | succ q ih =>
      intro m d _ hd
      rcases q with _ | r
      · rw [seqPowCoeff_one]
        rcases m with _ | _ | j
        · dsimp only [u]; rw [unitSqCoeff_zero, Polynomial.coeff_zero _]
        · dsimp only [u]; rw [unitSqCoeff_one, Polynomial.coeff_zero _]
        · rw [hucoeff j d, if_neg (by omega)]
      · rw [seqPowCoeff_succ, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        by_cases hi2 : i < 2 * (r + 1)
        · rw [seqPowCoeff_eq_coeff_pow,
            coeff_pow_eq_zero_of_lt_two_mul (b :=
              PowerSeries.mk u) (coeff_unitSq_zero _) (coeff_unitSq_one _) hi2, zero_mul,
            Polynomial.coeff_zero]
        · by_cases hmi : m - i < 2
          · rcases (show m - i = 0 ∨ m - i = 1 from by omega) with h0 | h1
            · rw [h0, hu0, mul_zero, Polynomial.coeff_zero _]
            · rw [h1, hu1, mul_zero, Polynomial.coeff_zero _]
          · obtain ⟨j, hj⟩ : ∃ j, m - i = j + 2 := ⟨m - i - 2, by omega⟩
            rw [hj, Polynomial.coeff_mul]
            refine Finset.sum_eq_zero (fun ab hab => ?_)
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : i - 2 * (r + 1) < ab.1
            · rw [ih i ab.1 (by omega) ha, zero_mul]
            · rw [hucoeff j ab.2, if_neg (by omega), mul_zero]
  have hup1 : ∀ j : ℕ, seqPowCoeff u 1 (j + 2) = u (j + 2) := fun j => seqPowCoeff_one u (j + 2)
  have hup2_top : ∀ s : ℕ, (seqPowCoeff u 2 (s + 4)).coeff s =
      (-1 : ℤ) ^ s * (Nat.choose (s + 3) 3 : ℤ) := by
    intro s
    induction s with
    | zero =>
      rw [seqPowCoeff_succ, Polynomial.finsetSum_coeff, Finset.sum_eq_single 2]
      · rw [hup1 0, show 4 - 2 = 0 + 2 from rfl, Polynomial.coeff_mul,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hucoeff 0 0, if_pos rfl]
        norm_num
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 from by omega) with rfl | rfl | rfl | rfl
        · rw [seqPowCoeff_eq_zero_of_lt hu0 (by omega), zero_mul, Polynomial.coeff_zero _]
        · rw [seqPowCoeff_eq_coeff_pow,
            coeff_pow_eq_zero_of_lt_two_mul (b :=
              PowerSeries.mk u) (coeff_unitSq_zero _) (coeff_unitSq_one _) (by omega),
            zero_mul, Polynomial.coeff_zero _]
        · simp only [hu1, mul_zero, Polynomial.coeff_zero _]
        · simp only [hu0, mul_zero, Polynomial.coeff_zero _]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    | succ t ih =>
      have hsum : (seqPowCoeff u 2 (t + 5)).coeff (t + 1) =
          (-1 : ℤ) ^ (t + 1) * (Finset.range (t + 2)).sum
            (fun j => ((j + 1 : ℕ) : ℤ) * ((t + 2 - j : ℕ) : ℤ)) := by
        rw [seqPowCoeff_succ, Polynomial.finsetSum_coeff]
        have h1 : (Finset.range (t + 6)).sum
            (fun i => (seqPowCoeff u 1 i * u (t + 5 - i)).coeff (t + 1)) =
            (Finset.Icc 2 (t + 3)).sum
              (fun i => (seqPowCoeff u 1 i * u (t + 5 - i)).coeff (t + 1)) := by
          symm
          refine Finset.sum_subset
            (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
            (fun i hi hni => ?_)
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc] at hni
          rcases (show i = 0 ∨ i = 1 ∨ i = t + 4 ∨ i = t + 5 from by omega) with
            rfl | rfl | rfl | rfl
          · rw [seqPowCoeff_eq_zero_of_lt hu0 (by omega), zero_mul, Polynomial.coeff_zero _]
          · rw [seqPowCoeff_eq_coeff_pow,
              coeff_pow_eq_zero_of_lt_two_mul (b :=
                PowerSeries.mk u) (coeff_unitSq_zero _) (coeff_unitSq_one _) (by omega),
              zero_mul, Polynomial.coeff_zero _]
          · rw [show t + 5 - (t + 4) = 1 from by omega, hu1, mul_zero, Polynomial.coeff_zero _]
          · rw [Nat.sub_self, hu0, mul_zero, Polynomial.coeff_zero _]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - 2)
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i hi j hj h => by rw [Finset.mem_Icc] at hi hj; omega)
          (fun j hj => ⟨j + 2, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega),
            by omega⟩)
          (fun i hi => ?_)
        rw [Finset.mem_Icc] at hi
        let j := i - 2
        rw [show i = j + 2 from by omega, hup1 j,
          show t + 5 - (j + 2) = (t + 1 - j) + 2 from by omega,
          Polynomial.coeff_mul, Finset.sum_eq_single (j, t + 1 - j)]
        · dsimp only; rw [hucoeff j j, if_pos rfl, hucoeff (t + 1 - j) (t + 1 - j), if_pos rfl]
          have hp : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (t + 1 - j) = (-1 : ℤ) ^ (t + 1) := by
            rw [← pow_add, show j + (t + 1 - j) = t + 1 from by omega]
          have hcast : ((t + 1 - j + 1 : ℕ) : ℤ) = ((t + 2 - j : ℕ) : ℤ) := by
            exact_mod_cast (show t + 1 - j + 1 = t + 2 - j from by omega)
          rw [hcast]
          calc
            (-1 : ℤ) ^ j * ((j + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (t + 1 - j) * ((t + 2 - j : ℕ) : ℤ))
                = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (t + 1 - j)) *
                    (((j + 1 : ℕ) : ℤ) * ((t + 2 - j : ℕ) : ℤ)) := by ring
            _ = (-1 : ℤ) ^ (t + 1) * (((j + 1 : ℕ) : ℤ) * ((t + 2 - j : ℕ) : ℤ)) := by rw [hp]
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          have hnej : ab.1 ≠ j := fun h => hne (Prod.ext h (by omega))
          rw [hucoeff j ab.1, if_neg hnej, zero_mul]
        · intro hn; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hn
      have _ := ih
      have hchoose : ∀ m : ℕ, (Finset.range (m + 1)).sum
          (fun j => ((j + 1 : ℕ) : ℤ) * ((m + 1 - j : ℕ) : ℤ)) =
          (Nat.choose (m + 3) 3 : ℤ) := by
        intro m
        induction m with
        | zero => norm_num
        | succ q ihq =>
          have hdiff : (Finset.range (q + 2)).sum
              (fun j => ((j + 1 : ℕ) : ℤ) * ((q + 2 - j : ℕ) : ℤ)) =
              (Finset.range (q + 1)).sum
                (fun j => ((j + 1 : ℕ) : ℤ) * ((q + 1 - j : ℕ) : ℤ)) +
              (Finset.range (q + 2)).sum (fun j => ((j + 1 : ℕ) : ℤ)) := by
            rw [Finset.sum_range_succ (n := q + 1), Finset.sum_range_succ (n := q + 1),
              show q + 2 - (q + 1) = 1 from by omega]
            have h1 : (Finset.range (q + 1)).sum
                (fun j => ((j + 1 : ℕ) : ℤ) * ((q + 2 - j : ℕ) : ℤ)) =
                (Finset.range (q + 1)).sum
                  (fun j => ((j + 1 : ℕ) : ℤ) * ((q + 1 - j : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) :=
              Finset.sum_congr rfl (fun j hj => by
                rw [Finset.mem_range] at hj
                have hc : ((q + 2 - j : ℕ) : ℤ) = ((q + 1 - j : ℕ) : ℤ) + 1 := by
                  exact_mod_cast (show q + 2 - j = q + 1 - j + 1 from by omega)
                rw [hc]; ring)
            rw [h1, Finset.sum_add_distrib]
            ring
          have htri : ∀ r : ℕ, (Finset.range (r + 1)).sum (fun j => ((j + 1 : ℕ) : ℤ)) =
              (Nat.choose (r + 2) 2 : ℤ) := by
            intro r
            induction r with
            | zero => norm_num
            | succ v ihv =>
              rw [Finset.sum_range_succ, ihv, show v + 1 + 2 = (v + 2) + 1 from by omega,
                Nat.choose_succ_succ (v + 2) 1, Nat.choose_one_right]
              push_cast; ring
          rw [hdiff, ihq, htri (q + 1), show q + 1 + 3 = (q + 3) + 1 from by omega,
            Nat.choose_succ_succ (q + 3) 2]
          push_cast; ring
      rw [hsum, hchoose (t + 1), show t + 1 + 3 = t + 4 from by omega]
  have hterm_deg : ∀ n k d : ℕ, 1 ≤ k → k ≤ (n + 2) / 2 → n + 1 - k < d →
      (hannaPoly k * seqPowCoeff u k (n + 2)).coeff d = 0 := by
    intro n k d hk hkn hd
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero (fun ab hab => ?_)
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : k - 1 < ab.1
    · rw [(hannaPoly_deg_vanish k hk).2 ab.1 ha, zero_mul]
    · rw [hupow_deg k (n + 2) ab.2 hk (by omega), mul_zero]
  have hQdeg : ∀ m d : ℕ, m < d → (hannaRevPoly (m + 1)).coeff d = 0 := by
    intro m d hd
    change ((Finset.Icc 1 ((m + 2) / 2)).sum
      (fun k => hannaPoly k * seqPowCoeff u k (m + 2))).coeff d = 0
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero (fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact hterm_deg m k d hk.1 hk.2 (by omega))
  have hQtop : ∀ m : ℕ, (hannaRevPoly (m + 1)).coeff m = (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) := by
    intro m
    change ((Finset.Icc 1 ((m + 2) / 2)).sum
      (fun k => hannaPoly k * seqPowCoeff u k (m + 2))).coeff m = _
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [show hannaPoly 1 = 1 from hannaGenCoeff_one _, one_mul, hup1 m, hucoeff m m, if_pos rfl]
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      exact hterm_deg m k m hk.1 hk.2 (by omega)
    · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have ht := hQtop m
    have hne : (hannaRevPoly (m + 1)).coeff m ≠ 0 := by
      rw [ht]
      refine mul_ne_zero (pow_ne_zero m (by norm_num)) (by exact_mod_cast Nat.succ_ne_zero m)
    exact ⟨le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hQdeg m))
      (Polynomial.le_natDegree_of_ne_zero hne), by push_cast at ht ⊢; exact ht⟩
  · rcases n with _ | _ | m
    · omega
    · omega
    · rcases m with _ | m
      · have h0 : (-1 : ℤ) ^ (2 - 1) * 2 * (Nat.choose 2 3 : ℤ) = 0 := by norm_num
        rw [h0]
        change ((Finset.Icc 1 (3 / 2)).sum (fun k => hannaPoly k * seqPowCoeff u k 3)).coeff 0 = 0
        rw [show 3 / 2 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
          show hannaPoly 1 = 1 from hannaGenCoeff_one _, one_mul, hup1 1, hucoeff 1 0,
          if_neg (by omega)]
      · simp only [show m + 3 - 2 = m + 1 from by omega, show m + 3 - 1 = m + 2 from by omega]
        change ((Finset.Icc 1 ((m + 4) / 2)).sum
          (fun k => hannaPoly k * seqPowCoeff u k (m + 4))).coeff (m + 1) = _
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 2]
        · rw [hannaPoly_initial.2.1, show 2 * (Polynomial.X : Polynomial ℤ) *
              seqPowCoeff u 2 (m + 4) =
              Polynomial.C 2 * (Polynomial.X * seqPowCoeff u 2 (m + 4)) from by
                simp only [map_ofNat]; ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hup2_top m]
          have hp : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by rw [pow_add]; norm_num
          rw [hp]
          ring
        · intro k hk hne
          rw [Finset.mem_Icc] at hk
          by_cases hk1 : k = 1
          · subst hk1
            rw [show hannaPoly 1 = 1 from hannaGenCoeff_one _, one_mul, hup1 (m + 2),
              hucoeff (m + 2) (m + 1), if_neg (by omega)]
          · exact hterm_deg (m + 2) k (m + 1) hk.1 hk.2 (by omega)
        · intro hn0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn0

/-! ## Section 4: Binary Hamming-Weight Divisibility and Hanna's Conjecture (1) -/

private lemma popcountAux_eq : ∀ {f1 f2 m : ℕ}, m ≤ f1 → m ≤ f2 →
    popcountAux f1 m = popcountAux f2 m
  | 0, f2, m, h1, _ => by
    rw [Nat.eq_zero_of_le_zero h1]
    have hz : ∀ t : ℕ, popcountAux t 0 = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih =>
        change 0 % 2 + popcountAux k (0 / 2) = 0
        rw [Nat.zero_mod, Nat.zero_div, zero_add, ih]
    exact (hz 0).trans (hz f2).symm
  | _ + 1, 0, m, h1, h2 => (popcountAux_eq h2 h1).symm
  | k1 + 1, k2 + 1, m, h1, h2 => by
    by_cases hm0 : m = 0
    · subst hm0
      exact (popcountAux_eq (f1 := 0) (le_refl 0) h1).symm.trans
        (popcountAux_eq (f1 := 0) (le_refl 0) h2)
    · simp only [popcountAux]
      exact congrArg (m % 2 + ·) (popcountAux_eq (by omega) (by omega))

private lemma popcount_step (m : ℕ) : popcount m = m % 2 + popcount (m / 2) := by
  rcases m with _ | k
  · rfl
  · change popcountAux (k + 1) (k + 1) = (k + 1) % 2 + popcountAux ((k + 1) / 2) ((k + 1) / 2)
    rw [popcountAux]
    exact congrArg ((k + 1) % 2 + ·) (popcountAux_eq (by omega) (le_refl _))

/-- Fundamental identities for the binary Hamming weight `popcount`: zero value, parity recurrence,
subadditivity `popcount (a + b) <= popcount a + popcount b`, upper bound `popcount m <= m`, exact
value `popcount (2^k - 1) = k`, and positivity for `m >= 1`. -/
theorem popcount_properties :
    popcount 0 = 0 ∧
      (∀ m : ℕ, popcount (2 * m) = popcount m) ∧
      (∀ m : ℕ, popcount (2 * m + 1) = popcount m + 1) ∧
      (∀ a b : ℕ, popcount (a + b) ≤ popcount a + popcount b) ∧
      (∀ m : ℕ, popcount m ≤ m) ∧
      (∀ k : ℕ, popcount (2 ^ k - 1) = k) ∧
      (∀ m : ℕ, 1 ≤ m → 1 ≤ popcount m) := by
  have h0 : popcount 0 = 0 := rfl
  have heven : ∀ m : ℕ, popcount (2 * m) = popcount m := fun m => by
    rw [popcount_step (2 * m), Nat.mul_mod_right, zero_add,
      Nat.mul_div_cancel_left m (by omega : 0 < 2)]
  have hodd : ∀ m : ℕ, popcount (2 * m + 1) = popcount m + 1 := fun m => by
    rw [popcount_step (2 * m + 1), show (2 * m + 1) % 2 = 1 from by omega,
      show (2 * m + 1) / 2 = m from by omega, add_comm]
  have hpos : ∀ m : ℕ, 1 ≤ m → 1 ≤ popcount m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rw [popcount_step]
      by_cases hp : m % 2 = 1
      · omega
      · have := ih (m / 2) (by omega) (by omega)
        omega
  have hsucc : ∀ m : ℕ, popcount (m + 1) ≤ popcount m + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hp : m % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        rw [hodd, heven]
      · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        rw [show 2 * q + 1 + 1 = 2 * (q + 1) from by omega, heven, hodd]
        linarith [ih q (by omega)]
  have hsub : ∀ a b : ℕ, popcount (a + b) ≤ popcount a + popcount b := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro b
      by_cases ha0 : a = 0
      · rw [ha0, zero_add, h0, zero_add]
      · rw [popcount_step a, popcount_step b]
        rcases (show a % 2 = 0 ∨ a % 2 = 1 from by omega) with ha | ha <;>
          rcases (show b % 2 = 0 ∨ b % 2 = 1 from by omega) with hb | hb
        · rw [show a + b = 2 * (a / 2 + b / 2) from by omega, heven]
          have := ih (a / 2) (by omega) (b / 2)
          omega
        · rw [show a + b = 2 * (a / 2 + b / 2) + 1 from by omega, hodd]
          have := ih (a / 2) (by omega) (b / 2)
          omega
        · rw [show a + b = 2 * (a / 2 + b / 2) + 1 from by omega, hodd]
          have := ih (a / 2) (by omega) (b / 2)
          omega
        · rw [show a + b = 2 * (a / 2 + b / 2 + 1) from by omega, heven]
          have h1 := hsucc (a / 2 + b / 2)
          have h2 := ih (a / 2) (by omega) (b / 2)
          omega
  have hle : ∀ m : ℕ, popcount m ≤ m := by
    intro m
    induction m with
    | zero => exact le_refl 0
    | succ k ih => exact le_trans (hsucc k) (Nat.succ_le_succ ih)
  have hmers : ∀ k : ℕ, popcount (2 ^ k - 1) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      have hpos2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      rw [show 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 from by rw [pow_succ']; omega, hodd, ih]
  exact ⟨h0, heven, hodd, hsub, hle, hmers, hpos⟩

/-- Exact characterization of weight-`0`, weight-`1`, and weight-`2` binary expansions:
`popcount m = 0 <-> m = 0`, `popcount m = 1 <-> exists j, m = 2^j`, and
`popcount m = 2 <-> exists a b, a < b /\ m = 2^a + 2^b`. -/
theorem popcount_small_iff (m : ℕ) :
    (popcount m = 0 ↔ m = 0) ∧
      (popcount m = 1 ↔ ∃ j : ℕ, m = 2 ^ j) ∧
      (popcount m = 2 ↔ ∃ a b : ℕ, a < b ∧ m = 2 ^ a + 2 ^ b) := by
  obtain ⟨h0, heven, hodd, _, _, _, hpos⟩ := popcount_properties
  have hzero : ∀ x : ℕ, popcount x = 0 ↔ x = 0 := fun x =>
    ⟨fun hx => by by_contra hne; have := hpos x (by omega); omega, fun hx => hx ▸ h0⟩
  have hpow2 : ∀ j : ℕ, popcount (2 ^ j) = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ k ih => rw [pow_succ', heven, ih]
  have hone : ∀ x : ℕ, popcount x = 1 ↔ ∃ j : ℕ, x = 2 ^ j := by
    intro x
    refine ⟨?_, fun ⟨j, hj⟩ => hj ▸ hpow2 j⟩
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hx0 : x = 0
      · rw [hx0, h0] at hx; omega
      · rcases (show x % 2 = 0 ∨ x % 2 = 1 from by omega) with hp | hp
        · have heq : x = 2 * (x / 2) := by omega
          rw [heq, heven] at hx
          obtain ⟨j, hj⟩ := ih (x / 2) (by omega) hx
          exact ⟨j + 1, by rw [heq, hj, pow_succ']⟩
        · have heq : x = 2 * (x / 2) + 1 := by omega
          rw [heq, hodd] at hx
          have hq : x / 2 = 0 := (hzero (x / 2)).mp (by omega)
          exact ⟨0, by rw [heq, hq]; norm_num⟩
  have htwobit : ∀ a b : ℕ, a < b → popcount (2 ^ a + 2 ^ b) = 2 := by
    intro a
    induction a with
    | zero =>
      intro b hb
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      rw [pow_zero, pow_succ', add_comm, hodd, hpow2]
    | succ c ih =>
      intro b hb
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      rw [pow_succ', pow_succ', ← mul_add, heven]
      exact ih k (by omega)
  have htwo : ∀ x : ℕ, popcount x = 2 ↔ ∃ a b : ℕ, a < b ∧ x = 2 ^ a + 2 ^ b := by
    intro x
    refine ⟨?_, fun ⟨a, b, hab, hx⟩ => hx ▸ htwobit a b hab⟩
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hx0 : x = 0
      · rw [hx0, h0] at hx; omega
      · rcases (show x % 2 = 0 ∨ x % 2 = 1 from by omega) with hp | hp
        · have heq : x = 2 * (x / 2) := by omega
          rw [heq, heven] at hx
          obtain ⟨a, b, hab, hq⟩ := ih (x / 2) (by omega) hx
          exact ⟨a + 1, b + 1, by omega, by rw [heq, hq, mul_add, ← pow_succ', ← pow_succ']⟩
        · have heq : x = 2 * (x / 2) + 1 := by omega
          rw [heq, hodd] at hx
          obtain ⟨j, hj⟩ := (hone (x / 2)).mp (by omega)
          exact ⟨0, j + 1, by omega, by rw [heq, hj, pow_zero, pow_succ', add_comm]⟩
  exact ⟨hzero m, hone m, htwo m⟩

private lemma two_bit_unique {a1 b1 a2 b2 : ℕ} (h1 : a1 < b1) (h2 : a2 < b2)
    (heq : 2 ^ a1 + 2 ^ b1 = 2 ^ a2 + 2 ^ b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing b1 a2 b2 with
  | zero =>
    obtain ⟨k1, rfl⟩ : ∃ k1, b1 = k1 + 1 := ⟨b1 - 1, by omega⟩
    cases a2 with
    | zero =>
      refine ⟨rfl, ?_⟩
      have hpow : (2 : ℕ) ^ (k1 + 1) = 2 ^ b2 := by omega
      exact Nat.pow_right_injective (by omega : 1 < 2) hpow
    | succ c2 =>
      obtain ⟨k2, rfl⟩ : ∃ k2, b2 = k2 + 1 := ⟨b2 - 1, by omega⟩
      simp only [pow_zero, pow_succ'] at heq
      omega
  | succ c1 ih =>
    obtain ⟨k1, rfl⟩ : ∃ k1, b1 = k1 + 1 := ⟨b1 - 1, by omega⟩
    cases a2 with
    | zero =>
      obtain ⟨k2, rfl⟩ : ∃ k2, b2 = k2 + 1 := ⟨b2 - 1, by omega⟩
      simp only [pow_zero, pow_succ'] at heq
      omega
    | succ c2 =>
      obtain ⟨k2, rfl⟩ : ∃ k2, b2 = k2 + 1 := ⟨b2 - 1, by omega⟩
      simp only [pow_succ'] at heq
      obtain ⟨ha, hb⟩ := ih (by omega : c1 < k1) (by omega : c2 < k2) (by omega)
      exact ⟨by omega, by omega⟩

private lemma seqPow_popcount_dvd {f : ℕ → Polynomial ℤ} (hf0 : f 0 = 0)
    (hdvd : ∀ j, 1 ≤ j → (Polynomial.X : Polynomial ℤ) ^ popcount (j - 1) ∣ f j) :
    ∀ p m : ℕ, 1 ≤ p → p ≤ m →
      (Polynomial.X : Polynomial ℤ) ^ popcount (m - p) ∣ seqPowCoeff f p m
  | 0, _, hp, _ => absurd hp (by omega)
  | 1, m, _, hpm => by
    rw [seqPowCoeff_one]
    exact hdvd m hpm
  | p + 2, m, _, hpm => by
    rw [seqPowCoeff_succ]
    refine Finset.dvd_sum (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hip : i < p + 1
    · rw [seqPowCoeff_eq_zero_of_lt hf0 hip, zero_mul]
      exact dvd_zero _
    · by_cases hmi : m - i = 0
      · rw [hmi, hf0, mul_zero]
        exact dvd_zero _
      · have h1 := seqPow_popcount_dvd hf0 hdvd (p + 1) i (by omega) (by omega)
        have h2 := hdvd (m - i) (by omega)
        have hle : popcount (m - (p + 2)) ≤ popcount (i - (p + 1)) + popcount (m - i - 1) := by
          rw [show m - (p + 2) = (i - (p + 1)) + (m - i - 1) from by omega]
          exact popcount_properties.2.2.2.1 _ _
        exact dvd_trans (pow_dvd_pow Polynomial.X hle)
          (by rw [pow_add]; exact mul_dvd_mul h1 h2)

/-- Universal binary Hamming-weight divisibility theorem for the Hanna polynomials and their
reversion polynomials: for every `n >= 1`, `X^(popcount(n - 1))` divides both `hannaPoly n` and
`hannaRevPoly n` (as well as `hannaConjCoeff X n`) in `Polynomial ℤ`. -/
theorem pow_popcount_dvd_hannaPoly_and_rev (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣ hannaPoly n ∧
      (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣ hannaRevPoly n ∧
      (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣
        hannaConjCoeff (Polynomial.X : Polynomial ℤ) n := by
  obtain ⟨_, heven, hodd, hsub, hle_id, _, _⟩ := popcount_properties
  have hwa : ∀ m : ℕ, 1 ≤ m →
      (Polynomial.X : Polynomial ℤ) ^ popcount (m - 1) ∣ hannaConjPoly m ∧
        (Polynomial.X : Polynomial ℤ) ^ popcount (m - 1) ∣ hannaPoly m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1
        simp only [Nat.sub_self, popcount_properties.1, pow_zero, one_dvd, and_self]
      · let f : ℕ → Polynomial ℤ := fun j => if j < m then hannaConjPoly j else 0
        have hf0 : f 0 = 0 := by
          simp only [f, show 0 < m from by omega, if_true]
          exact hannaConjCoeff_zero _
        have hfdvd : ∀ j, 1 ≤ j → (Polynomial.X : Polynomial ℤ) ^ popcount (j - 1) ∣ f j := by
          intro j hj
          simp only [f]
          split_ifs with hjm
          · exact (ih j hjm hj).1
          · exact dvd_zero _
        have hfeq : ∀ j < m, hannaConjCoeff (Polynomial.X : Polynomial ℤ) j = f j := by
          intro j hj; simp only [f, hj, if_true, hannaConjPoly]
        have hw : (Polynomial.X : Polynomial ℤ) ^ popcount (m - 1) ∣ hannaConjPoly m := by
          change Polynomial.X ^ popcount (m - 1) ∣ hannaConjCoeff Polynomial.X m
          rw [hannaConjCoeff_rec Polynomial.X (by omega)]
          refine dvd_sub (Finset.dvd_sum (fun k hk => ?_)) (Finset.dvd_sum (fun k hk => ?_))
          · rw [Finset.mem_Icc] at hk
            rw [seqPowCoeff_congr_lt (hannaConjCoeff_zero _) hf0 (by omega) hfeq]
            have h1 := (ih k (by omega) hk.1).2
            have h2 := seqPow_popcount_dvd hf0 hfdvd (2 * k) m (by omega) (by omega)
            have hmul : (Polynomial.X : Polynomial ℤ) ^
                (1 + popcount (k - 1) + popcount (m - 2 * k)) ∣
                Polynomial.X * hannaPoly k * seqPowCoeff f (2 * k) m := by
              rw [pow_add, pow_add, pow_one]
              exact mul_dvd_mul (mul_dvd_mul dvd_rfl h1) h2
            have hexp : popcount (m - 1) ≤ 1 + popcount (k - 1) + popcount (m - 2 * k) := by
              calc
                popcount (m - 1) = popcount ((2 * (k - 1) + 1) + (m - 2 * k)) := by
                      exact congrArg popcount (by omega)
                _ ≤ popcount (2 * (k - 1) + 1) + popcount (m - 2 * k) := hsub _ _
                _ = 1 + popcount (k - 1) + popcount (m - 2 * k) := by rw [hodd]; omega
            exact dvd_trans (pow_dvd_pow Polynomial.X hexp) hmul
          · rw [Finset.mem_Icc] at hk
            rw [seqPowCoeff_congr_lt (hannaConjCoeff_zero _) hf0 (by omega) hfeq]
            have h1 := (ih k (by omega) (by omega)).2
            have h2 := seqPow_popcount_dvd hf0 hfdvd (2 * k - 1) m (by omega) (by omega)
            have hmul : (Polynomial.X : Polynomial ℤ) ^
                (popcount (k - 1) + popcount (m - (2 * k - 1))) ∣
                hannaPoly k * seqPowCoeff f (2 * k - 1) m := by
              rw [pow_add]; exact mul_dvd_mul h1 h2
            have hexp : popcount (m - 1) ≤ popcount (k - 1) + popcount (m - (2 * k - 1)) := by
              calc
                popcount (m - 1) = popcount (2 * (k - 1) + (m - (2 * k - 1))) :=
                      congrArg popcount (by omega)
                _ ≤ popcount (2 * (k - 1)) + popcount (m - (2 * k - 1)) := hsub _ _
                _ = popcount (k - 1) + popcount (m - (2 * k - 1)) := by rw [heven]
            exact dvd_trans (pow_dvd_pow Polynomial.X hexp) hmul
        have ha : (Polynomial.X : Polynomial ℤ) ^ popcount (m - 1) ∣ hannaPoly m := by
          change Polynomial.X ^ popcount (m - 1) ∣ hannaGenCoeff Polynomial.X m
          rw [hannaGenCoeff_rec Polynomial.X (by omega)]
          refine dvd_add hw ?_
          have hsd : (Finset.Icc 1 (m - 1)).sum
              (fun i => hannaPoly i * hannaConjPoly (m - i)) =
              (Finset.Icc 1 (m - 1)).sum
                (fun i => hannaGenCoeff Polynomial.X i *
                  hannaConjCoeff Polynomial.X (m - i)) := rfl
          rw [← hsd, Finset.mul_sum]
          refine Finset.dvd_sum (fun i hi => ?_)
          rw [Finset.mem_Icc] at hi
          have h1 := (ih i (by omega) hi.1).2
          have h2 := (ih (m - i) (by omega) (by omega)).1
          have hmul : (Polynomial.X : Polynomial ℤ) ^
              (1 + popcount (i - 1) + popcount (m - i - 1)) ∣
              Polynomial.X * (hannaPoly i * hannaConjPoly (m - i)) := by
            rw [show 1 + popcount (i - 1) + popcount (m - i - 1) =
              1 + (popcount (i - 1) + popcount (m - i - 1)) from by omega,
              pow_add, pow_add, pow_one]
            exact mul_dvd_mul dvd_rfl (mul_dvd_mul h1 h2)
          have hexp : popcount (m - 1) ≤ 1 + popcount (i - 1) + popcount (m - i - 1) := by
            calc
              popcount (m - 1) = popcount (1 + ((i - 1) + (m - i - 1))) :=
                    congrArg popcount (by omega)
              _ ≤ popcount 1 + popcount ((i - 1) + (m - i - 1)) := hsub _ _
              _ ≤ 1 + (popcount (i - 1) + popcount (m - i - 1)) :=
                    Nat.add_le_add (le_refl 1) (hsub _ _)
              _ = 1 + popcount (i - 1) + popcount (m - i - 1) := by omega
          exact dvd_trans (pow_dvd_pow Polynomial.X hexp) hmul
        exact ⟨hw, ha⟩
  -- Reversion divisibility: X^(m - 2*k) | seqPowCoeff u k m, and popcount(m - 2*k) <= m - 2*k
  let u : ℕ → Polynomial ℤ := unitSqCoeff Polynomial.X
  have hudvd : ∀ k m : ℕ, 1 ≤ k → 2 * k ≤ m →
      (Polynomial.X : Polynomial ℤ) ^ (m - 2 * k) ∣ seqPowCoeff u k m := by
    intro k
    induction k with
    | zero => intro _ hk; exact absurd hk (by omega)
    | succ q ih =>
      rcases q with _ | t
      · intro m _ hkm
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        dsimp only [u]
        rw [seqPowCoeff_one, Nat.add_sub_cancel, unitSqCoeff_add_two]
        refine ⟨(-1 : Polynomial ℤ) ^ j * ((j + 1 : ℕ) : Polynomial ℤ), ?_⟩
        rw [show (-Polynomial.X : Polynomial ℤ) = (-1 : Polynomial ℤ) * Polynomial.X from by ring,
          mul_pow]
        ring
      · intro m _ hkm
        rw [seqPowCoeff_succ]
        refine Finset.dvd_sum (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        by_cases hi2 : i < 2 * (t + 1)
        · rw [seqPowCoeff_eq_coeff_pow,
            coeff_pow_eq_zero_of_lt_two_mul (b :=
              PowerSeries.mk u) (coeff_unitSq_zero _) (coeff_unitSq_one _) hi2, zero_mul]
          exact dvd_zero _
        · by_cases hmi : m - i < 2
          · rcases (show m - i = 0 ∨ m - i = 1 from by omega) with h0 | h1
            · dsimp only [u]; rw [h0, unitSqCoeff_zero, mul_zero]; exact dvd_zero _
            · dsimp only [u]; rw [h1, unitSqCoeff_one, mul_zero]; exact dvd_zero _
          · obtain ⟨j, hj⟩ : ∃ j, m - i = j + 2 := ⟨m - i - 2, by omega⟩
            rw [hj]
            have h1 := ih i (by omega)
            have h2 : (Polynomial.X : Polynomial ℤ) ^ j ∣ u (j + 2) := by
              rw [show u (j + 2) = unitSqCoeff Polynomial.X (j + 2) from rfl, unitSqCoeff_add_two]
              refine ⟨(-1 : Polynomial ℤ) ^ j * ((j + 1 : ℕ) : Polynomial ℤ), ?_⟩
              rw [show (-Polynomial.X : Polynomial ℤ) = (-1) * Polynomial.X from by ring, mul_pow]
              ring
            rw [show m - 2 * (t + 1 + 1) = (i - 2 * (t + 1)) + j from by omega, pow_add]
            exact mul_dvd_mul (h1 (by omega)) h2
  have hrev : (Polynomial.X : Polynomial ℤ) ^ popcount (n - 1) ∣ hannaRevPoly n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    change Polynomial.X ^ popcount m ∣
      (Finset.Icc 1 ((m + 2) / 2)).sum (fun k => hannaPoly k * seqPowCoeff u k (m + 2))
    refine Finset.dvd_sum (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    have h1 := (hwa k hk.1).2
    have h2 := dvd_trans (pow_dvd_pow Polynomial.X (hle_id (m + 2 - 2 * k)))
      (hudvd k (m + 2) hk.1 (by omega))
    have hexp : popcount m ≤ popcount (k - 1) + popcount (m + 2 - 2 * k) := by
      calc
        popcount m = popcount (2 * (k - 1) + (m + 2 - 2 * k)) := congrArg popcount (by omega)
        _ ≤ popcount (2 * (k - 1)) + popcount (m + 2 - 2 * k) := hsub _ _
        _ = popcount (k - 1) + popcount (m + 2 - 2 * k) := by rw [heven]
    exact dvd_trans (pow_dvd_pow Polynomial.X hexp) (by rw [pow_add]; exact mul_dvd_mul h1 h2)
  exact ⟨(hwa n hn).2, hrev, (hwa n hn).1⟩

/-- Ring-universal binary Hamming-weight divisibility: over every commutative ring `R`, parameter
`r : R`, and index `n >= 1`, `r^(popcount(n - 1))` divides both `hannaGenCoeff r n` and
`hannaRevCoeff r n`. -/
theorem pow_popcount_dvd_hannaGenCoeff {R : Type*} [CommRing R] (r : R) (n : ℕ) (hn : 1 ≤ n) :
    r ^ popcount (n - 1) ∣ hannaGenCoeff r n ∧ r ^ popcount (n - 1) ∣ hannaRevCoeff r n := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, _⟩ := pow_popcount_dvd_hannaPoly_and_rev n hn
  refine ⟨⟨Polynomial.eval₂ (Int.castRingHom R) r p, ?_⟩,
    ⟨Polynomial.eval₂ (Int.castRingHom R) r q, ?_⟩⟩
  · rw [hannaGenCoeff_eq_eval_hannaPoly, hp, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  · rw [hannaRevCoeff_eq_eval_hannaRevPoly, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]

/-- Exact `3`-adic Hamming-weight divisibility for OEIS A372536 and its series reversion: for every
`n >= 1`, `3^(popcount(n - 1))` divides both `a(n)` and `r(n)`. -/
theorem three_pow_popcount_dvd_seqA (n : ℕ) (hn : 1 ≤ n) :
    (3 : ℤ) ^ popcount (n - 1) ∣ seqA n ∧ (3 : ℤ) ^ popcount (n - 1) ∣ seqR n :=
  pow_popcount_dvd_hannaGenCoeff (3 : ℤ) n hn

/-- Resolution of Paul D. Hanna's Conjecture (1) on OEIS A372536: `3` divides `a(n)` (and `r(n)`)
for every `n >= 2`, and `3 | a(n) <-> 2 <= n` for all `n >= 1`. -/
theorem hanna_conjecture_one :
    (∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqA n) ∧
      (∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqR n) ∧
      (∀ n : ℕ, 1 ≤ n → ((3 : ℤ) ∣ seqA n ↔ 2 ≤ n)) := by
  have hdA : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqA n := fun n hn => by
    have h1 : 1 ≤ popcount (n - 1) := popcount_properties.2.2.2.2.2.2 (n - 1) (by omega)
    exact dvd_trans (by simpa only [pow_one] using pow_dvd_pow (3 : ℤ) h1)
      (three_pow_popcount_dvd_seqA n (by omega)).1
  have hdR : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ seqR n := fun n hn => by
    have h1 : 1 ≤ popcount (n - 1) := popcount_properties.2.2.2.2.2.2 (n - 1) (by omega)
    exact dvd_trans (by simpa only [pow_one] using pow_dvd_pow (3 : ℤ) h1)
      (three_pow_popcount_dvd_seqA n (by omega)).2
  refine ⟨hdA, hdR, fun n hn => ⟨fun hd => ?_, hdA n⟩⟩
  by_contra hlt
  have hn1 : n = 1 := by omega
  rw [hn1, seqA_initial.2.1] at hd
  norm_num at hd

/-- Unbounded `3`-adic divisibility along powers of `2`: for every `k >= 0`, `3^k` divides both
`a(2^k)` and `r(2^k)`. -/
theorem three_pow_dvd_seqA_pow_two (k : ℕ) :
    (3 : ℤ) ^ k ∣ seqA (2 ^ k) ∧ (3 : ℤ) ^ k ∣ seqR (2 ^ k) := by
  have h := three_pow_popcount_dvd_seqA (2 ^ k) (Nat.one_le_pow k 2 (by omega))
  rwa [popcount_properties.2.2.2.2.2.1 k] at h

/-! ## Section 5: Linear Mahler Equation, Hanna's Conjecture (2), and All-Index Mod-9 Laws -/

private lemma hannaPoly_coeff_zero (m : ℕ) :
    (hannaPoly (m + 1)).coeff 0 = if m = 0 then 1 else 0 := by
  rcases m with _ | k
  · rw [show hannaPoly 1 = 1 from hannaGenCoeff_one _]; exact Polynomial.coeff_one_zero
  · obtain ⟨q, hq⟩ := (pow_popcount_dvd_hannaPoly_and_rev (k + 2) (by omega)).1
    have hpos : 1 ≤ popcount (k + 1) := popcount_properties.2.2.2.2.2.2 (k + 1) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, popcount (k + 1) = t + 1 := ⟨popcount (k + 1) - 1, by omega⟩
    simp only [Nat.add_one_ne_zero, if_false]
    rw [hq, show k + 2 - 1 = k + 1 from rfl, ht, pow_succ', mul_assoc,
      Polynomial.coeff_X_mul_zero]

private lemma hannaConjPoly_coeff_zero (m : ℕ) :
    (hannaConjPoly (m + 1)).coeff 0 = if m = 0 then 1 else 0 := by
  rcases m with _ | k
  · rw [show hannaConjPoly 1 = 1 from hannaConjCoeff_one _]; exact Polynomial.coeff_one_zero
  · obtain ⟨_, _, q, hq⟩ := pow_popcount_dvd_hannaPoly_and_rev (k + 2) (by omega)
    have hpos : 1 ≤ popcount (k + 1) := popcount_properties.2.2.2.2.2.2 (k + 1) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, popcount (k + 1) = t + 1 := ⟨popcount (k + 1) - 1, by omega⟩
    simp only [Nat.add_one_ne_zero, if_false]
    change (hannaConjCoeff Polynomial.X (k + 2)).coeff 0 = 0
    rw [hq, show k + 2 - 1 = k + 1 from rfl, ht, pow_succ', mul_assoc,
      Polynomial.coeff_X_mul_zero]

private noncomputable def polyCoeffHom (d : ℕ) (S : PowerSeries (Polynomial ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (PowerSeries.coeff n S).coeff d)

private lemma polyCoeff_zero_mul (F G : PowerSeries (Polynomial ℤ)) :
    polyCoeffHom 0 (F * G) = polyCoeffHom 0 F * polyCoeffHom 0 G := by
  ext n
  simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_mul_range, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton])

private lemma polyCoeff_one_mul (F G : PowerSeries (Polynomial ℤ)) :
    polyCoeffHom 1 (F * G) =
      polyCoeffHom 0 F * polyCoeffHom 1 G + polyCoeffHom 1 F * polyCoeffHom 0 G := by
  ext n
  simp only [polyCoeffHom, map_add, PowerSeries.coeff_mk, coeff_mul_range,
    Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [Polynomial.coeff_mul, hant, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]

private lemma polyCoeff_two_mul (F G : PowerSeries (Polynomial ℤ)) :
    polyCoeffHom 2 (F * G) =
      polyCoeffHom 0 F * polyCoeffHom 2 G + polyCoeffHom 1 F * polyCoeffHom 1 G +
        polyCoeffHom 2 F * polyCoeffHom 0 G := by
  ext n
  simp only [polyCoeffHom, map_add, PowerSeries.coeff_mk, coeff_mul_range,
    Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by
    ext ab
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  rw [Polynomial.coeff_mul, hant,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega),
    Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega), add_assoc]

private lemma polyCoeff_pow_zero (F : PowerSeries (Polynomial ℤ)) :
    ∀ d : ℕ, polyCoeffHom 0 (F ^ d) = polyCoeffHom 0 F ^ d
  | 0 => by
    ext n
    simp only [polyCoeffHom, pow_zero, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs <;> simp only [Polynomial.coeff_one_zero, Polynomial.coeff_zero _]
  | d + 1 => by rw [pow_succ, polyCoeff_zero_mul, polyCoeff_pow_zero F d, pow_succ]

private lemma polyCoeff_pow_one (F : PowerSeries (Polynomial ℤ)) :
    ∀ d : ℕ, 1 ≤ d →
      polyCoeffHom 1 (F ^ d) =
        PowerSeries.C (d : ℤ) * polyCoeffHom 0 F ^ (d - 1) * polyCoeffHom 1 F
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, map_one, one_mul]
  | d + 2, _ => by
    rw [pow_succ F (d + 1), polyCoeff_one_mul, polyCoeff_pow_zero,
      polyCoeff_pow_one F (d + 1) (by omega)]
    simp only [Nat.add_sub_cancel, show d + 2 - 1 = d + 1 from rfl, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, map_add, map_one, map_ofNat]
    rw [show polyCoeffHom 0 F ^ (d + 1) = polyCoeffHom 0 F ^ d * polyCoeffHom 0 F from
      pow_succ _ d]
    ring

private lemma coeff_polyCoeffHom (d n : ℕ) (F : PowerSeries (Polynomial ℤ)) :
    (PowerSeries.coeff n F).coeff d = PowerSeries.coeff n (polyCoeffHom d F) :=
  (PowerSeries.coeff_mk n (fun k => (PowerSeries.coeff k F).coeff d)).symm

private lemma polyCoeff_C_X_mul (F : PowerSeries (Polynomial ℤ)) (d : ℕ) :
    polyCoeffHom (d + 1) (PowerSeries.C Polynomial.X * F) = polyCoeffHom d F := by
  ext n
  simp only [polyCoeffHom, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul]

private noncomputable def linG : PowerSeries ℤ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (hannaPoly (m + 1)).coeff 1)

private noncomputable def quadH : PowerSeries ℤ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (hannaPoly (m + 1)).coeff 2)

private noncomputable def linWG : PowerSeries ℤ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (hannaConjPoly (m + 1)).coeff 1)

private noncomputable def quadWH : PowerSeries ℤ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (hannaConjPoly (m + 1)).coeff 2)

private lemma polyCoeff_hanna_base :
    polyCoeffHom 0 (hannaGenSeries Polynomial.X) = PowerSeries.X ∧
      polyCoeffHom 0 (hannaConjSeries Polynomial.X) = PowerSeries.X ∧
      polyCoeffHom 1 (hannaGenSeries Polynomial.X) = PowerSeries.X * linG ∧
      polyCoeffHom 1 (hannaConjSeries Polynomial.X) = PowerSeries.X * linWG ∧
      polyCoeffHom 2 (hannaGenSeries Polynomial.X) = PowerSeries.X * quadH ∧
      polyCoeffHom 2 (hannaConjSeries Polynomial.X) = PowerSeries.X * quadWH := by
  have h1c : ∀ d : ℕ, 1 ≤ d → ((1 : Polynomial ℤ)).coeff d = 0 := fun d hd =>
    Polynomial.coeff_one.trans (if_neg (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext n
    rcases n with _ | m
    · rw [PowerSeries.coeff_X, if_neg (by omega)]
      simp only [polyCoeffHom, PowerSeries.coeff_mk]
      exact (congrArg (fun p : Polynomial ℤ => p.coeff 0) (coeff_hannaGen_zero _)).trans
        (Polynomial.coeff_zero 0)
    · simp only [polyCoeffHom, hannaGenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      change (hannaPoly (m + 1)).coeff 0 = _
      rw [hannaPoly_coeff_zero]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
  · ext n
    rcases n with _ | m
    · rw [PowerSeries.coeff_X, if_neg (by omega)]
      simp only [polyCoeffHom, PowerSeries.coeff_mk]
      exact (congrArg (fun p : Polynomial ℤ => p.coeff 0) (coeff_hannaConj_zero _)).trans
        (Polynomial.coeff_zero 0)
    · simp only [polyCoeffHom, hannaConjSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      change (hannaConjPoly (m + 1)).coeff 0 = _
      rw [hannaConjPoly_coeff_zero]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
  · ext n
    rcases n with _ | _ | k
    · simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]; rfl
    · simp only [polyCoeffHom, linG, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_true]
      exact (congrArg (fun p : Polynomial ℤ => p.coeff 1) (coeff_hannaGen_one _)).trans
        (h1c 1 (by omega))
    · simp only [polyCoeffHom, linG, hannaGenSeries, hannaPoly, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false]
  · ext n
    rcases n with _ | _ | k
    · simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]; rfl
    · simp only [polyCoeffHom, linWG, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_true]
      exact (congrArg (fun p : Polynomial ℤ => p.coeff 1) (coeff_hannaConj_one _)).trans
        (h1c 1 (by omega))
    · simp only [polyCoeffHom, linWG, hannaConjSeries, hannaConjPoly, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false]
  · ext n
    rcases n with _ | _ | k
    · simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]; rfl
    · simp only [polyCoeffHom, quadH, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_true]
      exact (congrArg (fun p : Polynomial ℤ => p.coeff 2) (coeff_hannaGen_one _)).trans
        (h1c 2 (by omega))
    · simp only [polyCoeffHom, quadH, hannaGenSeries, hannaPoly, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false]
  · ext n
    rcases n with _ | _ | k
    · simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]; rfl
    · simp only [polyCoeffHom, quadWH, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_true]
      exact (congrArg (fun p : Polynomial ℤ => p.coeff 2) (coeff_hannaConj_one _)).trans
        (h1c 2 (by omega))
    · simp only [polyCoeffHom, quadWH, hannaConjSeries, hannaConjPoly, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false]

private lemma linWG_and_quadWH_eq :
    linWG = linG - PowerSeries.X ∧
      quadWH = quadH - PowerSeries.C (2 : ℤ) * PowerSeries.X * linG + PowerSeries.X ^ 2 := by
  obtain ⟨hA0, hW0, hA1, hW1, hA2, hW2⟩ := polyCoeff_hanna_base
  have heq := hannaGenSeries_eq_add_mul (Polynomial.X : Polynomial ℤ)
  have hadd : ∀ d F G, polyCoeffHom d (F + G) = polyCoeffHom d F + polyCoeffHom d G :=
    fun d F G => by ext n; simp only [polyCoeffHom, map_add, PowerSeries.coeff_mk,
      Polynomial.coeff_add]
  have h1 := congrArg (polyCoeffHom 1) heq
  rw [hadd, mul_assoc, polyCoeff_C_X_mul _ 0, polyCoeff_zero_mul, hA0, hW0, hA1, hW1] at h1
  have hwg : linWG = linG - PowerSeries.X := by
    refine X_mul_cancel ?_
    calc
      PowerSeries.X * linWG = PowerSeries.X * linG - PowerSeries.X * PowerSeries.X :=
            eq_sub_of_add_eq h1.symm
      _ = PowerSeries.X * (linG - PowerSeries.X) := by ring
  have h2 := congrArg (polyCoeffHom 2) heq
  rw [hadd, mul_assoc, polyCoeff_C_X_mul _ 1, polyCoeff_one_mul, hA0, hW0, hA1, hW1, hA2, hW2,
    hwg] at h2
  have hwh : quadWH = quadH - PowerSeries.C (2 : ℤ) * PowerSeries.X * linG + PowerSeries.X ^ 2 := by
    refine X_mul_cancel ?_
    have hsub : PowerSeries.X * quadWH = PowerSeries.X * quadH -
        (PowerSeries.X * (PowerSeries.X * (linG - PowerSeries.X)) +
          PowerSeries.X * linG * PowerSeries.X) := eq_sub_of_add_eq h2.symm
    rw [hsub]
    simp only [map_ofNat]
    ring
  exact ⟨hwg, hwh⟩

private lemma coeff_subst_X_sq (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (PowerSeries.X ^ 2) f) =
      if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  have h0 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 : PowerSeries ℤ) = 0 := by
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  rw [coeff_subst_eq_sum h0]
  by_cases hp : n % 2 = 0
  · rw [if_pos hp, Finset.sum_eq_single (n / 2)]
    · rw [← pow_mul, PowerSeries.coeff_X_pow, if_pos (by omega), mul_one]
    · intro d _ hne
      rw [← pow_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · rw [if_neg hp]
    refine Finset.sum_eq_zero (fun d _ => ?_)
    rw [← pow_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma linG_mahler :
    linG + PowerSeries.subst (PowerSeries.X ^ 2) linG = PowerSeries.C (2 : ℤ) * PowerSeries.X := by
  let XP : Polynomial ℤ := Polynomial.X
  let A := hannaGenSeries XP
  let W := hannaConjSeries XP
  obtain ⟨_, hW0, hA1, hW1, _, _⟩ := polyCoeff_hanna_base
  have hA0c : PowerSeries.coeff 0 A = 0 := coeff_hannaGen_zero _
  have hW0c : PowerSeries.coeff 0 W = 0 := coeff_hannaConj_zero _
  have hW20 : PowerSeries.coeff 0 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0c (by omega)
  have hW21 : PowerSeries.coeff 1 (W ^ 2) = 0 := coeff_pow_eq_zero_of_lt hW0c (by omega)
  have hsub1 : polyCoeffHom 1 (PowerSeries.subst (W ^ 2) A) =
      PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * linWG +
        PowerSeries.X ^ 2 * PowerSeries.subst (PowerSeries.X ^ 2) linG := by
    have hW2_0 : polyCoeffHom 0 (W ^ 2) = PowerSeries.X ^ 2 := by
      rw [polyCoeff_pow_zero, hW0]
    have hW2_1 : polyCoeffHom 1 (W ^ 2) = PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * linWG := by
      rw [polyCoeff_pow_one W 2 (by omega), hW0, hW1]
      simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
      ring
    ext n
    simp only [polyCoeffHom, PowerSeries.coeff_mk]
    rw [coeff_subst_eq_sum_half hA0c hW20 hW21, Polynomial.finsetSum_coeff]
    by_cases hn2 : n < 2
    · rw [show Finset.Icc 1 (n / 2) = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rcases (show n = 0 ∨ n = 1 from by omega) with rfl | rfl
      · simp only [map_add, coeff_zero_eq_const, map_mul, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul, add_zero]
      · rw [map_add,
          show PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * linWG =
            PowerSeries.X * (PowerSeries.X * (PowerSeries.C (2 : ℤ) * linWG)) from by ring,
          show PowerSeries.X ^ 2 * PowerSeries.subst (PowerSeries.X ^ 2) linG =
            PowerSeries.X * (PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2) linG) from
            by ring,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        simp only [coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    · have hsplit : Finset.Icc 1 (n / 2) = insert 1 (Finset.Icc 2 (n / 2)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one,
        show PowerSeries.coeff 1 A = 1 from coeff_hannaGen_one _, one_mul,
        coeff_polyCoeffHom 1 n (W ^ 2),
        hW2_1, map_add]
      refine congrArg (PowerSeries.coeff n (PowerSeries.C 2 * PowerSeries.X ^ 2 * linWG) + ·) ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [show PowerSeries.X ^ 2 * PowerSeries.subst (PowerSeries.X ^ 2) linG =
        PowerSeries.X * (PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2) linG) from by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_subst_X_sq]
      have hterm : ∀ d ∈ Finset.Icc 2 ((m + 2) / 2),
          (PowerSeries.coeff d A * PowerSeries.coeff (m + 2) ((W ^ 2) ^ d)).coeff 1 =
            (hannaPoly d).coeff 1 * (if m + 2 = 2 * d then 1 else 0) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
        rw [show PowerSeries.coeff d A = hannaPoly d from PowerSeries.coeff_mk _ _]
        rw [Polynomial.coeff_mul, hant,
          Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
          show d = (d - 1) + 1 from by omega, hannaPoly_coeff_zero (d - 1),
          if_neg (by omega), zero_mul, zero_add, show d - 1 + 1 = d from by omega,
          coeff_polyCoeffHom 0 (m + 2) ((W ^ 2) ^ d),
          polyCoeff_pow_zero, hW2_0, ← pow_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [show Finset.Icc 2 1 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty,
          Nat.zero_mod, Nat.zero_div, if_true, linG, PowerSeries.coeff_mk]
      · by_cases hmp : m % 2 = 0
        · rw [if_pos hmp, Finset.sum_eq_single (m / 2 + 1)]
          · simp only [linG, PowerSeries.coeff_mk, if_neg (by omega : m / 2 ≠ 0),
              if_pos (by omega : m + 2 = 2 * (m / 2 + 1)), mul_one]
          · intro d _ hne; rw [if_neg (by omega), mul_zero]
          · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn
        · rw [if_neg hmp]
          exact Finset.sum_eq_zero (fun d _ => by rw [if_neg (by omega), mul_zero])
  have heq := congrArg (polyCoeffHom 1) (subst_conj_sq_hannaGenSeries XP)
  have hrhs : polyCoeffHom 1 (PowerSeries.X * A) = PowerSeries.X ^ 2 * linG := by
    ext n
    rcases n with _ | m
    · simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : 2 ≠ 0), zero_mul,
        Polynomial.coeff_zero]
    · rw [show PowerSeries.X ^ 2 * linG = PowerSeries.X * (PowerSeries.X * linG) from by ring,
        PowerSeries.coeff_succ_X_mul, ← hA1]
      simp only [A, XP, polyCoeffHom, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
  rw [hsub1, hrhs, linWG_and_quadWH_eq.1] at heq
  refine X_mul_cancel (X_mul_cancel ?_)
  calc
    PowerSeries.X * (PowerSeries.X * (linG + PowerSeries.subst (PowerSeries.X ^ 2) linG))
        = (PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * (linG - PowerSeries.X) +
            PowerSeries.X ^ 2 * PowerSeries.subst (PowerSeries.X ^ 2) linG) -
          PowerSeries.X ^ 2 * linG +
          PowerSeries.X * (PowerSeries.X * (PowerSeries.C (2 : ℤ) * PowerSeries.X)) := by
            simp only [map_ofNat]; ring
    _ = PowerSeries.X * (PowerSeries.X * (PowerSeries.C (2 : ℤ) * PowerSeries.X)) := by
          rw [heq, sub_self, zero_add]

/-- Exact linear deformation coefficients `[c^1] P_{m + 1}` and `[c^1] Q_{m + 1}` for all `m >= 0`:
for every `j >= 0`, `[c^1] P_{2^j + 1} = 2 * (-1)^j` (in particular nonzero) and
`[c^1] Q_{2^j + 1} = -2 * (-1)^j`, while `[c^1] P_{m + 1} = [c^1] Q_{m + 1} = 0` whenever
`m` is not a power of `2`. -/
theorem hannaPoly_and_rev_coeff_one :
    (∀ j : ℕ, (hannaPoly (2 ^ j + 1)).coeff 1 = 2 * (-1 : ℤ) ^ j) ∧
      (∀ m : ℕ, (∀ j : ℕ, m ≠ 2 ^ j) → (hannaPoly (m + 1)).coeff 1 = 0) ∧
      (∀ j : ℕ, (hannaRevPoly (2 ^ j + 1)).coeff 1 = -2 * (-1 : ℤ) ^ j) ∧
      (∀ m : ℕ, (∀ j : ℕ, m ≠ 2 ^ j) → (hannaRevPoly (m + 1)).coeff 1 = 0) := by
  have hgrec : ∀ m : ℕ, PowerSeries.coeff m linG +
      (if m % 2 = 0 then PowerSeries.coeff (m / 2) linG else 0) =
      if m = 1 then 2 else 0 := fun m => by
    have hm := congrArg (PowerSeries.coeff m) linG_mahler
    rw [map_add, coeff_subst_X_sq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X] at hm
    refine hm.trans ?_
    split_ifs <;> norm_num
  have hp1 : ∀ j : ℕ, (hannaPoly (2 ^ j + 1)).coeff 1 = 2 * (-1 : ℤ) ^ j := by
    intro j
    induction j with
    | zero =>
      have h := hgrec 1
      simp only [show 1 % 2 = 1 from rfl, Nat.one_ne_zero, if_false, add_zero, if_true, linG,
        PowerSeries.coeff_mk, pow_zero, mul_one] at h ⊢
      exact h
    | succ k ih =>
      have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
      have h := hgrec (2 ^ (k + 1))
      rw [pow_succ', Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
        if_neg (by omega : 2 * 2 ^ k ≠ 1)] at h
      simp only [linG, PowerSeries.coeff_mk, if_neg (by omega : 2 * 2 ^ k ≠ 0),
        if_neg (by omega : 2 ^ k ≠ 0)] at h
      rw [pow_succ', pow_succ]
      linarith [h, ih]
  have hp0 : ∀ m : ℕ, (∀ j : ℕ, m ≠ 2 ^ j) → (hannaPoly (m + 1)).coeff 1 = 0 := by
    intro m hnot
    by_cases hm0 : m = 0
    · subst hm0; exact Polynomial.coeff_one.trans (if_neg (by omega))
    · have hs : 2 ≤ popcount m := by
        have h1 : 1 ≤ popcount m := popcount_properties.2.2.2.2.2.2 m (by omega)
        have hne1 : popcount m ≠ 1 := fun h => by
          obtain ⟨j, hj⟩ := (popcount_small_iff m).2.1.mp h
          exact hnot j hj
        omega
      obtain ⟨q, hq⟩ := (pow_popcount_dvd_hannaPoly_and_rev (m + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at hq
      obtain ⟨t, ht⟩ : ∃ t, popcount m = t + 2 := ⟨popcount m - 2, by omega⟩
      rw [hq, ht, pow_succ', pow_succ', mul_assoc, mul_assoc, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul_zero]
  -- Reversion [c^1] from X * R = A(U0)
  let XP : Polynomial ℤ := Polynomial.X
  let U0 : PowerSeries (Polynomial ℤ) := PowerSeries.mk (unitSqCoeff XP)
  have hU0_0 : polyCoeffHom 0 U0 = PowerSeries.X ^ 2 := by
    ext n
    simp only [polyCoeffHom, U0, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    rcases n with _ | _ | k
    · rw [unitSqCoeff_zero, Polynomial.coeff_zero _, if_neg (by omega)]
    · rw [unitSqCoeff_one, Polynomial.coeff_zero _, if_neg (by omega)]
    · rw [unitSqCoeff_add_two]
      rcases k with _ | t
      · rw [if_pos rfl]
        simpa only [pow_zero, one_mul, zero_add, Nat.cast_one] using
          (Polynomial.coeff_one_zero (R := ℤ))
      · rw [if_neg (by omega), pow_succ', show -XP * (-XP) ^ t * ((t + 1 + 1 : ℕ) : Polynomial ℤ) =
          XP * (-((-XP) ^ t * ((t + 1 + 1 : ℕ) : Polynomial ℤ))) from by ring,
          Polynomial.coeff_X_mul_zero]
  have hU0_1 : polyCoeffHom 1 U0 = PowerSeries.C (-2 : ℤ) * PowerSeries.X ^ 3 := by
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp only [polyCoeffHom, U0, PowerSeries.coeff_mk]
    rcases n with _ | _ | _ | _ | t
    · rw [if_neg (by omega), mul_zero, unitSqCoeff_zero, Polynomial.coeff_zero _]
    · rw [if_neg (by omega), mul_zero, unitSqCoeff_one, Polynomial.coeff_zero _]
    · rw [unitSqCoeff_add_two]
      rw [if_neg (by omega), mul_zero]
      have h11 : ((1 : Polynomial ℤ)).coeff 1 = 0 :=
        Polynomial.coeff_one.trans (if_neg (by omega))
      simpa only [pow_zero, one_mul, zero_add, Nat.cast_one] using h11
    · rw [unitSqCoeff_add_two]
      simp only [pow_one, if_true, mul_one]
      rw [show -XP * ((1 + 1 : ℕ) : Polynomial ℤ) = Polynomial.C (-2 : ℤ) * XP from by
        simp only [Nat.cast_add, Nat.cast_one, map_neg, map_ofNat]; ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    · rw [unitSqCoeff_add_two, if_neg (by omega), mul_zero]
      rw [pow_succ', pow_succ',
        show -XP * (-XP * (-XP) ^ t) * ((t + 2 + 1 : ℕ) : Polynomial ℤ) =
          XP * (XP * ((-XP) ^ t * ((t + 2 + 1 : ℕ) : Polynomial ℤ))) from by ring,
        Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
  have hrev1 : ∀ m : ℕ, 1 ≤ m → (hannaRevPoly (m + 1)).coeff 1 = -(hannaPoly (m + 1)).coeff 1 := by
    intro m hm
    have hc := congrArg (fun S => (PowerSeries.coeff (m + 2) S).coeff 1)
      (subst_unitSq_eq_X_mul_rev XP)
    rw [PowerSeries.coeff_succ_X_mul,
      coeff_subst_eq_sum_half (coeff_hannaGen_zero _) (coeff_unitSq_zero _) (coeff_unitSq_one _),
      Polynomial.finsetSum_coeff] at hc
    rw [show PowerSeries.coeff (m + 1) (hannaRevSeries XP) = hannaRevPoly (m + 1) from
      PowerSeries.coeff_mk _ _] at hc
    rw [← hc]
    have hsplit : Finset.Icc 1 ((m + 2) / 2) = insert 1 (Finset.Icc 2 ((m + 2) / 2)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one,
      coeff_hannaGen_one _, one_mul,
      show (PowerSeries.coeff (m + 2) U0).coeff 1 =
        PowerSeries.coeff (m + 2) (polyCoeffHom 1 U0) from
          (PowerSeries.coeff_mk (m + 2) (fun k => (PowerSeries.coeff k U0).coeff 1)).symm,
      hU0_1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have htail : (Finset.Icc 2 ((m + 2) / 2)).sum
        (fun d => (PowerSeries.coeff d (hannaGenSeries XP) *
          PowerSeries.coeff (m + 2) (U0 ^ d)).coeff 1) =
        if m % 2 = 0 then PowerSeries.coeff (m / 2) linG else 0 := by
      have hterm : ∀ d ∈ Finset.Icc 2 ((m + 2) / 2),
          (PowerSeries.coeff d (hannaGenSeries XP) * PowerSeries.coeff (m + 2) (U0 ^ d)).coeff 1 =
            (hannaPoly d).coeff 1 * (if m + 2 = 2 * d then 1 else 0) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
        rw [show PowerSeries.coeff d (hannaGenSeries XP) = hannaPoly d from
          PowerSeries.coeff_mk _ _]
        rw [Polynomial.coeff_mul, hant,
          Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
          show d = (d - 1) + 1 from by omega, hannaPoly_coeff_zero (d - 1),
          if_neg (by omega), zero_mul, zero_add, show d - 1 + 1 = d from by omega,
          coeff_polyCoeffHom 0 (m + 2) (U0 ^ d),
          polyCoeff_pow_zero, hU0_0, ← pow_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmp : m % 2 = 0
      · rw [if_pos hmp, Finset.sum_eq_single (m / 2 + 1)]
        · simp only [linG, PowerSeries.coeff_mk, if_neg (by omega : m / 2 ≠ 0),
            if_pos (by omega : m + 2 = 2 * (m / 2 + 1)), mul_one]
        · intro d _ hne; rw [if_neg (by omega), mul_zero]
        · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn
      · rw [if_neg hmp]
        exact Finset.sum_eq_zero (fun d _ => by rw [if_neg (by omega), mul_zero])
    rw [htail]
    have hgm := hgrec m
    simp only [linG, PowerSeries.coeff_mk, if_neg (by omega : m ≠ 0)] at hgm
    by_cases hm1 : m = 1
    · subst hm1
      rw [if_pos rfl, mul_one, if_neg (by omega : 1 % 2 ≠ 0)]
      rw [if_neg (by omega : 1 % 2 ≠ 0), add_zero, if_pos rfl] at hgm
      linarith
    · rw [if_neg (by omega : m + 2 ≠ 3), mul_zero]
      rw [if_neg hm1] at hgm
      by_cases hmp : m % 2 = 0
      · have hmd0 : m / 2 ≠ 0 := by omega
        rw [if_pos hmp, if_neg hmd0] at hgm
        rw [if_pos hmp]
        simp only [linG, PowerSeries.coeff_mk, if_neg hmd0]
        linarith
      · rw [if_neg hmp] at hgm
        rw [if_neg hmp]
        linarith
  refine ⟨hp1, hp0, fun j => ?_, fun m hnot => ?_⟩
  · rw [hrev1 (2 ^ j) (Nat.one_le_pow j 2 (by omega)), hp1 j]; ring
  · by_cases hm0 : m = 0
    · subst hm0
      change (hannaRevPoly 1).coeff 1 = 0
      have h1 : hannaRevPoly 1 = 1 := by
        change (Finset.Icc 1 (2 / 2)).sum
          (fun k => hannaPoly k * seqPowCoeff (unitSqCoeff XP) k 2) = 1
        rw [show 2 / 2 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
          show hannaPoly 1 = 1 from hannaGenCoeff_one _, one_mul, seqPowCoeff_one,
          unitSqCoeff_add_two XP 0]
        simp only [pow_zero, one_mul, zero_add, Nat.cast_one]
      rw [h1]
      exact Polynomial.coeff_one.trans (if_neg (by omega))
    · rw [hrev1 m (by omega), hp0 m hnot, neg_zero]

private lemma poly_eval_mod_sq (p : Polynomial ℤ) (h0 : p.coeff 0 = 0) (c : ℤ) :
    c ^ 2 ∣ p.eval c - p.coeff 1 * c := by
  let N := p.natDegree + 2
  have hev : p.eval c = (Finset.range N).sum (fun i => p.coeff i * c ^ i) :=
    Polynomial.eval_eq_sum_range' (by omega : p.natDegree < N) c
  have hpeel : (Finset.range (p.natDegree + 2)).sum (fun i => p.coeff i * c ^ i) =
      p.coeff 0 * c ^ 0 + p.coeff 1 * c ^ 1 +
        (Finset.range p.natDegree).sum (fun i => p.coeff (i + 2) * c ^ (i + 2)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    ring
  rw [hev, show N = p.natDegree + 2 from rfl, hpeel, h0, zero_mul, zero_add, pow_one,
    add_sub_cancel_left]
  exact Finset.dvd_sum (fun i _ => ⟨p.coeff (i + 2) * c ^ i, by ring⟩)

private lemma poly_eval_mod_cube (p : Polynomial ℤ) (h0 : p.coeff 0 = 0) (c : ℤ) :
    c ^ 3 ∣ p.eval c - (p.coeff 1 * c + p.coeff 2 * c ^ 2) := by
  let N := p.natDegree + 3
  have hev : p.eval c = (Finset.range N).sum (fun i => p.coeff i * c ^ i) :=
    Polynomial.eval_eq_sum_range' (by omega : p.natDegree < N) c
  have hpeel : (Finset.range (p.natDegree + 3)).sum (fun i => p.coeff i * c ^ i) =
      p.coeff 0 * c ^ 0 + p.coeff 1 * c ^ 1 + p.coeff 2 * c ^ 2 +
        (Finset.range p.natDegree).sum (fun i => p.coeff (i + 3) * c ^ (i + 3)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    ring
  change c ^ 3 ∣ p.eval c - (p.coeff 1 * c + p.coeff 2 * c ^ 2)
  rw [hev, show N = p.natDegree + 3 from rfl, hpeel, h0, zero_mul, zero_add, pow_one,
    add_sub_cancel_left]
  exact Finset.dvd_sum (fun i _ => ⟨p.coeff (i + 3) * c ^ i, by ring⟩)

/-- Universal modulo-`c^2` congruence law across every integer parameter `c`: for all `k >= 0`,
`a_c(4^k + 1) == 2 * c (mod c^2)` and `a_c(2 * 4^k + 1) == -2 * c (mod c^2)` (with signs negated
for the series reversion `q_c`), while `c^2 | a_c(n)` and `c^2 | q_c(n)` whenever
`2 <= popcount(n - 1)`. -/
theorem hannaGenCoeff_mod_sq (c : ℤ) :
    (∀ k : ℕ, c ^ 2 ∣ hannaGenCoeff c (4 ^ k + 1) - 2 * c ∧
      c ^ 2 ∣ hannaGenCoeff c (2 * 4 ^ k + 1) + 2 * c) ∧
      (∀ k : ℕ, c ^ 2 ∣ hannaRevCoeff c (4 ^ k + 1) + 2 * c ∧
        c ^ 2 ∣ hannaRevCoeff c (2 * 4 ^ k + 1) - 2 * c) ∧
      (∀ n : ℕ, 1 ≤ n → 2 ≤ popcount (n - 1) →
        c ^ 2 ∣ hannaGenCoeff c n ∧ c ^ 2 ∣ hannaRevCoeff c n) := by
  obtain ⟨hp1, _, hq1, _⟩ := hannaPoly_and_rev_coeff_one
  have h4 : ∀ k : ℕ, (4 : ℕ) ^ k = 2 ^ (2 * k) := fun k => by
    rw [pow_mul]; rfl
  have h24 : ∀ k : ℕ, 2 * (4 : ℕ) ^ k = 2 ^ (2 * k + 1) := fun k => by
    rw [h4, pow_succ']
  have hrev0 : ∀ m : ℕ, 1 ≤ m → (hannaRevPoly (m + 1)).coeff 0 = 0 := fun m hm => by
    obtain ⟨_, ⟨q, hq⟩, _⟩ := pow_popcount_dvd_hannaPoly_and_rev (m + 1) (by omega)
    have h1 : 1 ≤ popcount m := popcount_properties.2.2.2.2.2.2 m hm
    obtain ⟨t, ht⟩ : ∃ t, popcount m = t + 1 := ⟨popcount m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hq
    rw [hq, ht, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  refine ⟨fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, fun n hn hs => ?_⟩
  · rw [hannaGenCoeff_int_eq_eval, h4 k]
    have h := poly_eval_mod_sq (hannaPoly (2 ^ (2 * k) + 1))
      (by rw [hannaPoly_coeff_zero, if_neg (by positivity)]) c
    rwa [hp1 (2 * k), pow_mul (-1 : ℤ), show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
      mul_one] at h
  · rw [hannaGenCoeff_int_eq_eval, h24 k]
    have h := poly_eval_mod_sq (hannaPoly (2 ^ (2 * k + 1) + 1))
      (by rw [hannaPoly_coeff_zero, if_neg (by positivity)]) c
    rw [hp1 (2 * k + 1), pow_succ (-1 : ℤ), pow_mul (-1 : ℤ),
      show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
      one_mul] at h
    simpa only [show (-2 : ℤ) * c = -(2 * c) from by ring,
      show 2 * (-1 : ℤ) * c = -(2 * c) from by ring, sub_neg_eq_add] using h
  · rw [hannaRevCoeff_int_eq_eval, h4 k]
    have h := poly_eval_mod_sq (hannaRevPoly (2 ^ (2 * k) + 1))
      (hrev0 _ (Nat.one_le_pow _ 2 (by omega))) c
    rw [hq1 (2 * k), pow_mul (-1 : ℤ), show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
      mul_one] at h
    simpa only [show (-2 : ℤ) * c = -(2 * c) from by ring, sub_neg_eq_add] using h
  · rw [hannaRevCoeff_int_eq_eval, h24 k]
    have h := poly_eval_mod_sq (hannaRevPoly (2 ^ (2 * k + 1) + 1))
      (hrev0 _ (Nat.one_le_pow _ 2 (by omega))) c
    rw [hq1 (2 * k + 1), pow_succ (-1 : ℤ), pow_mul (-1 : ℤ),
      show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
      one_mul] at h
    simpa only [show (-2 : ℤ) * (-1 : ℤ) * c = 2 * c from by ring] using h
  · obtain ⟨hA, hR⟩ := pow_popcount_dvd_hannaGenCoeff c n hn
    exact ⟨dvd_trans (pow_dvd_pow c hs) hA, dvd_trans (pow_dvd_pow c hs) hR⟩

private lemma emod_eq_of_dvd_sub {x r m : ℤ} (_ : 0 < m) (hr0 : 0 ≤ r) (hrm : r < m)
    (hd : m ∣ x - r) : x % m = r := by
  obtain ⟨q, hq⟩ := hd
  have hx : x = r + m * q := by linarith
  rw [hx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrm]

/-- Resolution of Paul D. Hanna's Conjecture (2) on OEIS A372536: for every `n >= 0`,
`a(4^n + 1) % 9 = 6` and `a(2 * 4^n + 1) % 9 = 3`. -/
theorem hanna_conjecture_two (n : ℕ) :
    seqA (4 ^ n + 1) % 9 = 6 ∧ seqA (2 * 4 ^ n + 1) % 9 = 3 := by
  obtain ⟨h1, h2⟩ := (hannaGenCoeff_mod_sq 3).1 n
  refine ⟨emod_eq_of_dvd_sub (by omega) (by omega) (by omega) ?_,
    emod_eq_of_dvd_sub (by omega) (by omega) (by omega) ?_⟩
  · simpa only [seqA, show (3 : ℤ) ^ 2 = 9 from by norm_num,
      show (2 : ℤ) * 3 = 6 from by norm_num] using h1
  · obtain ⟨q, hq⟩ := h2
    exact ⟨q - 1, by change hannaGenCoeff 3 (2 * 4 ^ n + 1) - 3 = 9 * (q - 1); linarith⟩

/-- Sharp all-index modulo-`9` `iff` classification of OEIS A372536 (strengthening Conjecture (2)
to an exact biconditional on every `n >= 1`), together with the exact `3`-adic valuation
`v_3(a(2^j + 1)) = 1` for every `j >= 0`. -/
theorem seqA_mod_nine_classification :
    (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 6 ↔ ∃ k : ℕ, n = 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 3 ↔ ∃ k : ℕ, n = 2 * 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqA n % 9 = 0 ↔ 2 ≤ popcount (n - 1))) ∧
      (∀ j : ℕ, (3 : ℤ) ∣ seqA (2 ^ j + 1) ∧ ¬ (9 : ℤ) ∣ seqA (2 ^ j + 1)) := by
  have hcase : ∀ n : ℕ, 1 ≤ n →
      (n = 1 ∧ seqA n % 9 = 1) ∨
        ((∃ k, n = 4 ^ k + 1) ∧ seqA n % 9 = 6) ∨
        ((∃ k, n = 2 * 4 ^ k + 1) ∧ seqA n % 9 = 3) ∨
        (2 ≤ popcount (n - 1) ∧ seqA n % 9 = 0) := by
    intro n hn
    by_cases hs0 : popcount (n - 1) = 0
    · have hm0 := (popcount_small_iff (n - 1)).1.mp hs0
      have hn1 : n = 1 := by omega
      exact Or.inl ⟨hn1, by rw [hn1, seqA_initial.2.1]; norm_num⟩
    · by_cases hs1 : popcount (n - 1) = 1
      · obtain ⟨j, hj⟩ := (popcount_small_iff (n - 1)).2.1.mp hs1
        rcases (show j % 2 = 0 ∨ j % 2 = 1 from by omega) with hp | hp
        · let k := j / 2
          have hnk : n = 4 ^ k + 1 := by
            have h24 : 2 ^ j = 4 ^ k := by rw [show j = 2 * k from by omega, pow_mul]; norm_num
            omega
          exact Or.inr (Or.inl ⟨⟨k, hnk⟩, hnk ▸ (hanna_conjecture_two k).1⟩)
        · let k := j / 2
          have hnk : n = 2 * 4 ^ k + 1 := by
            have h24 : 2 ^ j = 2 * 4 ^ k := by
              rw [show j = 2 * k + 1 from by omega, pow_succ', pow_mul]; norm_num
            omega
          exact Or.inr (Or.inr (Or.inl ⟨⟨k, hnk⟩, hnk ▸ (hanna_conjecture_two k).2⟩))
      · have hs2 : 2 ≤ popcount (n - 1) := by omega
        have hd := ((hannaGenCoeff_mod_sq 3).2.2 n hn hs2).1
        rw [show (3 : ℤ) ^ 2 = 9 from by norm_num] at hd
        exact Or.inr (Or.inr (Or.inr ⟨hs2, Int.emod_eq_zero_of_dvd hd⟩))
  refine ⟨fun n hn => ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ (hanna_conjecture_two k).1⟩,
    fun n hn => ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ (hanna_conjecture_two k).2⟩,
    fun n hn => ⟨fun h => ?_, fun hs => ?_⟩,
    fun j => ⟨hanna_conjecture_one.1 (2 ^ j + 1) (by linarith [Nat.one_le_pow j 2 (by omega)]),
      fun hd => ?_⟩⟩
  · rcases hcase n hn with ⟨_, hc⟩ | ⟨hk, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
    · omega
    · exact hk
    · omega
    · omega
  · rcases hcase n hn with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hk, _⟩ | ⟨_, hc⟩
    · omega
    · omega
    · exact hk
    · omega
  · rcases hcase n hn with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hs, _⟩
    · omega
    · omega
    · omega
    · exact hs
  · have hd := ((hannaGenCoeff_mod_sq 3).2.2 n hn hs).1
    rw [show (3 : ℤ) ^ 2 = 9 from by norm_num] at hd
    exact Int.emod_eq_zero_of_dvd hd
  · have h0 : seqA (2 ^ j + 1) % 9 = 0 := Int.emod_eq_zero_of_dvd hd
    rcases (show j % 2 = 0 ∨ j % 2 = 1 from by omega) with hp | hp
    · have heq : 2 ^ j + 1 = 4 ^ (j / 2) + 1 := by
        have : 2 ^ j = 4 ^ (j / 2) := by
          rw [show j = 2 * (j / 2) from by omega, pow_mul]; norm_num
        omega
      have h6 := (hanna_conjecture_two (j / 2)).1
      rw [← heq] at h6; omega
    · have heq : 2 ^ j + 1 = 2 * 4 ^ (j / 2) + 1 := by
        let k := j / 2
        have hk : 2 ^ j = 2 * 4 ^ k := by
          rw [show j = 2 * k + 1 from by omega, pow_succ', pow_mul (2 : ℕ) 2 k]
          norm_num
        exact congrArg (· + 1) hk
      have h3 := (hanna_conjecture_two (j / 2)).2
      rw [← heq] at h3; omega

/-- Flipped dual all-index modulo-`9` `iff` classification for the series reversion `r(n)` of
OEIS A372536: for every `n >= 1`, `r(n) % 9 = 3 <-> exists k, n = 4^k + 1`,
`r(n) % 9 = 6 <-> exists k, n = 2 * 4^k + 1`, and `r(n) % 9 = 0 <-> 2 <= popcount(n - 1)`. -/
theorem seqR_mod_nine_classification :
    (∀ n : ℕ, 1 ≤ n → (seqR n % 9 = 3 ↔ ∃ k : ℕ, n = 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqR n % 9 = 6 ↔ ∃ k : ℕ, n = 2 * 4 ^ k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (seqR n % 9 = 0 ↔ 2 ≤ popcount (n - 1))) := by
  have hr4 : ∀ k : ℕ, seqR (4 ^ k + 1) % 9 = 3 ∧ seqR (2 * 4 ^ k + 1) % 9 = 6 := fun k => by
    obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := (hannaGenCoeff_mod_sq 3).2.1 k
    refine ⟨emod_eq_of_dvd_sub (by omega) (by omega) (by omega) ⟨q1 - 1, ?_⟩,
      emod_eq_of_dvd_sub (by omega) (by omega) (by omega) ⟨q2, ?_⟩⟩
    · change hannaRevCoeff 3 (4 ^ k + 1) - 3 = 9 * (q1 - 1); linarith
    · change hannaRevCoeff 3 (2 * 4 ^ k + 1) - 6 = 9 * q2; linarith
  have hr0 : ∀ n : ℕ, 1 ≤ n → 2 ≤ popcount (n - 1) → seqR n % 9 = 0 := fun n hn hs => by
    have hd := ((hannaGenCoeff_mod_sq 3).2.2 n hn hs).2
    rw [show (3 : ℤ) ^ 2 = 9 from by norm_num] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hcase : ∀ n : ℕ, 1 ≤ n →
      (n = 1 ∧ seqR n % 9 = 1) ∨
        ((∃ k, n = 4 ^ k + 1) ∧ seqR n % 9 = 3) ∨
        ((∃ k, n = 2 * 4 ^ k + 1) ∧ seqR n % 9 = 6) ∨
        (2 ≤ popcount (n - 1) ∧ seqR n % 9 = 0) := by
    intro n hn
    by_cases hs0 : popcount (n - 1) = 0
    · have hn1 : n = 1 := by have := (popcount_small_iff (n - 1)).1.mp hs0; omega
      exact Or.inl ⟨hn1, by rw [hn1, seqR_initial.2.1]; norm_num⟩
    · by_cases hs1 : popcount (n - 1) = 1
      · obtain ⟨j, hj⟩ := (popcount_small_iff (n - 1)).2.1.mp hs1
        rcases (show j % 2 = 0 ∨ j % 2 = 1 from by omega) with hp | hp
        · let k := j / 2
          have hnk : n = 4 ^ k + 1 := by
            have : 2 ^ j = 4 ^ k := by rw [show j = 2 * k from by omega, pow_mul]; norm_num
            omega
          exact Or.inr (Or.inl ⟨⟨k, hnk⟩, hnk ▸ (hr4 k).1⟩)
        · let k := j / 2
          have hnk : n = 2 * 4 ^ k + 1 := by
            have : 2 ^ j = 2 * 4 ^ k := by
              rw [show j = 2 * k + 1 from by omega, pow_succ', pow_mul]; norm_num
            omega
          exact Or.inr (Or.inr (Or.inl ⟨⟨k, hnk⟩, hnk ▸ (hr4 k).2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hr0 n hn (by omega)⟩))
  refine ⟨fun n hn => ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ (hr4 k).1⟩,
    fun n hn => ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ (hr4 k).2⟩,
    fun n hn => ⟨fun h => ?_, hr0 n hn⟩⟩
  · rcases hcase n hn with ⟨_, c⟩ | ⟨hk, _⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> first | exact hk | omega
  · rcases hcase n hn with ⟨_, c⟩ | ⟨_, c⟩ | ⟨hk, _⟩ | ⟨_, c⟩ <;> first | exact hk | omega
  · rcases hcase n hn with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨hs, _⟩ <;> first | exact hs | omega

/-! ## Section 6: Quadratic Mahler Equation and Exact Closed Form of `[c^2] P_n` and `[c^2] Q_n` -/

private noncomputable def linGDerivSq : PowerSeries ℤ :=
  PowerSeries.mk (fun m =>
    if m % 2 = 0 ∧ 2 ≤ m then ((m / 2 : ℕ) : ℤ) * PowerSeries.coeff (m / 2) linG else 0)

private lemma coeff_linG_eq (m : ℕ) :
    PowerSeries.coeff m linG =
      if popcount m = 1 then
        (Finset.range (m + 1)).sum (fun j => if m = 2 ^ j then 2 * (-1 : ℤ) ^ j else 0)
      else 0 := by
  by_cases hs : popcount m = 1
  · rw [if_pos hs]
    obtain ⟨j, hj⟩ := (popcount_small_iff m).2.1.mp hs
    have hjlt : j < m + 1 := by
      have : j < 2 ^ j := Nat.lt_two_pow_self
      omega
    rw [Finset.sum_eq_single j]
    · have hm0 : m ≠ 0 := by rw [hj]; positivity
      simp only [linG, PowerSeries.coeff_mk, if_neg hm0, if_pos hj]
      rw [hj, hannaPoly_and_rev_coeff_one.1 j]
    · intro i _ hne
      rw [if_neg (fun h => hne (Nat.pow_right_injective (by omega : 1 < 2) (h.symm.trans hj)))]
    · intro hn; exact absurd (Finset.mem_range.mpr hjlt) hn
  · rw [if_neg hs]
    by_cases hm0 : m = 0
    · subst hm0; simp only [linG, PowerSeries.coeff_mk, if_true]
    · simp only [linG, PowerSeries.coeff_mk, if_neg hm0]
      exact hannaPoly_and_rev_coeff_one.2.1 m
        (fun j hj => hs ((popcount_small_iff m).2.1.mpr ⟨j, hj⟩))

private lemma coeff_linG_pow_two (j : ℕ) :
    PowerSeries.coeff (2 ^ j) linG = 2 * (-1 : ℤ) ^ j := by
  simp only [linG, PowerSeries.coeff_mk, if_neg (by positivity : (2 : ℕ) ^ j ≠ 0),
    hannaPoly_and_rev_coeff_one.1 j]

private lemma coeff_linG_of_ne_one {m : ℕ} (hs : popcount m ≠ 1) :
    PowerSeries.coeff m linG = 0 := by
  rw [coeff_linG_eq, if_neg hs]

private lemma coeff_linGDerivSq_pow_two (j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff (2 ^ j) linGDerivSq = -((-1 : ℤ) ^ j * (2 : ℤ) ^ j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  simp only [linGDerivSq, PowerSeries.coeff_mk, pow_succ', Nat.mul_mod_right,
    show 2 ≤ 2 * 2 ^ k from by omega, and_self, if_true,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2), coeff_linG_pow_two k, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

private lemma coeff_linGDerivSq_zero_of_other {m : ℕ} (h : m = 1 ∨ popcount m ≠ 1) :
    PowerSeries.coeff m linGDerivSq = 0 := by
  simp only [linGDerivSq, PowerSeries.coeff_mk]
  split_ifs with hc
  · rcases h with rfl | hne
    · omega
    · have hs : popcount (m / 2) ≠ 1 := by
        intro h1
        exact hne (by rw [show m = 2 * (m / 2) from by omega, popcount_properties.2.1, h1])
      rw [coeff_linG_of_ne_one hs, mul_zero]
  · rfl

private lemma quadH_mahler :
    quadH + PowerSeries.subst (PowerSeries.X ^ 2) quadH =
      PowerSeries.X ^ 2 + linG ^ 2 -
        PowerSeries.C (2 : ℤ) * (linG - PowerSeries.X) * linGDerivSq := by
  let XP : Polynomial ℤ := Polynomial.X
  let A := hannaGenSeries XP
  let W := hannaConjSeries XP
  obtain ⟨_, hW0, _, hW1, hA2, hW2⟩ := polyCoeff_hanna_base
  obtain ⟨hwg, hwh⟩ := linWG_and_quadWH_eq
  have hW2_0 : polyCoeffHom 0 (W ^ 2) = PowerSeries.X ^ 2 := by
    rw [polyCoeff_pow_zero, hW0]
  have hW2_1 : polyCoeffHom 1 (W ^ 2) = PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * linWG := by
    rw [polyCoeff_pow_one W 2 (by omega), hW0, hW1]
    simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]; ring
  have hW2_2 : polyCoeffHom 2 (W ^ 2) =
      PowerSeries.X ^ 2 * (PowerSeries.C (2 : ℤ) * quadWH + linWG ^ 2) := by
    rw [sq, polyCoeff_two_mul, hW0, hW1, hW2]
    simp only [map_ofNat]; ring
  have hA0c : PowerSeries.coeff 0 A = 0 := coeff_hannaGen_zero _
  have hW20 : PowerSeries.coeff 0 (W ^ 2) = 0 :=
    coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega)
  have hW21 : PowerSeries.coeff 1 (W ^ 2) = 0 :=
    coeff_pow_eq_zero_of_lt (coeff_hannaConj_zero _) (by omega)
  let M : PowerSeries ℤ := PowerSeries.subst (PowerSeries.X ^ 2) linG + linGDerivSq
  have hsub2 : polyCoeffHom 2 (PowerSeries.subst (W ^ 2) A) =
      PowerSeries.X ^ 2 *
        (PowerSeries.C (2 : ℤ) * quadWH + linWG ^ 2 + PowerSeries.C (2 : ℤ) * linWG * M +
          PowerSeries.subst (PowerSeries.X ^ 2) quadH) := by
    ext n
    simp only [polyCoeffHom, PowerSeries.coeff_mk]
    rw [coeff_subst_eq_sum_half hA0c hW20 hW21, Polynomial.finsetSum_coeff]
    rcases n with _ | _ | m
    · simp only [show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        coeff_zero_eq_const, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (by omega : 2 ≠ 0), zero_mul]
    · simp only [show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [show PowerSeries.X ^ 2 * (PowerSeries.C 2 * quadWH + linWG ^ 2 +
          PowerSeries.C 2 * linWG * M + PowerSeries.subst (PowerSeries.X ^ 2) quadH) =
        PowerSeries.X * (PowerSeries.X * (PowerSeries.C 2 * quadWH + linWG ^ 2 +
          PowerSeries.C 2 * linWG * M + PowerSeries.subst (PowerSeries.X ^ 2) quadH)) from by ring,
        PowerSeries.coeff_succ_X_mul, coeff_zero_eq_const, map_mul, PowerSeries.constantCoeff_X,
        zero_mul]
    · have hsplit : Finset.Icc 1 ((m + 2) / 2) = insert 1 (Finset.Icc 2 ((m + 2) / 2)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one,
        show PowerSeries.coeff 1 A = 1 from coeff_hannaGen_one _, one_mul,
        coeff_polyCoeffHom 2 (m + 2) (W ^ 2),
        hW2_2]
      have hX2 : ∀ F : PowerSeries ℤ, PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * F) =
          PowerSeries.coeff m F := fun F => by
        rw [show PowerSeries.X ^ 2 * F = PowerSeries.X * (PowerSeries.X * F) from by ring,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      rw [hX2, hX2, map_add, map_add,
        map_add (PowerSeries.coeff m) (PowerSeries.C 2 * quadWH + linWG ^ 2),
        map_add (PowerSeries.coeff m) (PowerSeries.C 2 * quadWH),
        add_assoc, add_assoc, add_assoc, add_assoc]
      refine congrArg (fun x => PowerSeries.coeff m (PowerSeries.C 2 * quadWH) +
        (PowerSeries.coeff m (linWG ^ 2) + x)) ?_
      have hterm : ∀ d ∈ Finset.Icc 2 ((m + 2) / 2),
          (PowerSeries.coeff d A * PowerSeries.coeff (m + 2) ((W ^ 2) ^ d)).coeff 2 =
            (hannaPoly d).coeff 1 * ((d : ℤ) *
              PowerSeries.coeff (m + 2)
                (PowerSeries.C (2 : ℤ) * linWG * PowerSeries.X ^ (2 * d))) +
            (hannaPoly d).coeff 2 * (if m + 2 = 2 * d then 1 else 0) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by
          ext ab
          simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
          omega
        rw [show PowerSeries.coeff d A = hannaPoly d from PowerSeries.coeff_mk _ _,
          Polynomial.coeff_mul, hant,
          Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega),
          Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
          show d = (d - 1) + 1 from by omega, hannaPoly_coeff_zero (d - 1),
          if_neg (by omega), zero_mul, zero_add, show d - 1 + 1 = d from by omega,
          coeff_polyCoeffHom 1 (m + 2) ((W ^ 2) ^ d),
          coeff_polyCoeffHom 0 (m + 2) ((W ^ 2) ^ d),
          polyCoeff_pow_one (W ^ 2) d (by omega), hW2_0, hW2_1,
          polyCoeff_pow_zero, hW2_0, ← pow_mul, ← pow_mul, PowerSeries.coeff_X_pow]
        have hpow : PowerSeries.C (d : ℤ) * PowerSeries.X ^ (2 * (d - 1)) *
            (PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * linWG) =
            PowerSeries.C (d : ℤ) *
              (PowerSeries.C (2 : ℤ) * linWG * PowerSeries.X ^ (2 * d)) := by
          rw [show PowerSeries.C (d : ℤ) * PowerSeries.X ^ (2 * (d - 1)) *
              (PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * linWG) =
            PowerSeries.C (d : ℤ) * (PowerSeries.C (2 : ℤ) * linWG *
              (PowerSeries.X ^ (2 * (d - 1)) * PowerSeries.X ^ 2)) from by ring,
            ← pow_add, show 2 * (d - 1) + 2 = 2 * d from by omega]
        rw [hpow, PowerSeries.coeff_C_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine congrArg₂ Add.add ?_ ?_
      · rw [show PowerSeries.C (2 : ℤ) * linWG * M = PowerSeries.C (2 : ℤ) * (M * linWG) from
            by ring,
          PowerSeries.coeff_C_mul, coeff_mul_range, Finset.mul_sum]
        have hcoeffX : ∀ (F : PowerSeries ℤ) (k t : ℕ),
            PowerSeries.coeff t (F * PowerSeries.X ^ k) =
              if k ≤ t then PowerSeries.coeff (t - k) F else 0 := by
          intro F k t
          rw [mul_comm, coeff_mul_range]
          by_cases hkt : k ≤ t
          · rw [if_pos hkt, Finset.sum_eq_single k]
            · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
            · intro i _ hne; rw [PowerSeries.coeff_X_pow, if_neg hne, zero_mul]
            · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
          · rw [if_neg hkt]
            exact Finset.sum_eq_zero (fun i hi => by
              rw [Finset.mem_range] at hi
              rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul])
        have hMcoeff : ∀ i : ℕ, PowerSeries.coeff i M =
            if i % 2 = 0 ∧ 2 ≤ i then
              ((i / 2 + 1 : ℕ) : ℤ) * (hannaPoly (i / 2 + 1)).coeff 1
            else 0 := by
          intro i
          simp only [M, linGDerivSq, map_add, coeff_subst_X_sq, PowerSeries.coeff_mk]
          by_cases hi : i % 2 = 0 ∧ 2 ≤ i
          · rw [if_pos hi.1, if_pos hi, if_pos hi]
            simp only [linG, PowerSeries.coeff_mk, if_neg (by omega : i / 2 ≠ 0)]
            push_cast; ring
          · rw [if_neg hi, if_neg hi, add_zero]
            by_cases hip : i % 2 = 0
            · rw [if_pos hip, show i / 2 = 0 from by omega]
              simp only [linG, PowerSeries.coeff_mk, if_true]
            · rw [if_neg hip]
        symm
        calc
          (Finset.range (m + 1)).sum
              (fun i => 2 * (PowerSeries.coeff i M * PowerSeries.coeff (m - i) linWG))
              = (Finset.Icc 2 ((m + 2) / 2)).sum
                  (fun d => 2 * (PowerSeries.coeff (2 * (d - 1)) M *
                    PowerSeries.coeff (m - 2 * (d - 1)) linWG)) := by
                have hinj : (Finset.Icc 2 ((m + 2) / 2)).image (fun d => 2 * (d - 1)) ⊆
                    Finset.range (m + 1) := by
                  intro i hi
                  rcases Finset.mem_image.mp hi with ⟨d, hd, rfl⟩
                  rw [Finset.mem_Icc] at hd
                  exact Finset.mem_range.mpr (by omega)
                rw [← Finset.sum_subset hinj, Finset.sum_image (fun d1 hd1 d2 hd2 h => by
                  simp only [Finset.mem_coe, Finset.mem_Icc] at hd1 hd2
                  omega)]
                -- fix injectivity using mem_Icc
                intro i hi hni
                rw [Finset.mem_range] at hi
                rw [hMcoeff i, if_neg ?_, zero_mul, mul_zero]
                intro hc
                exact hni (Finset.mem_image.mpr ⟨i / 2 + 1,
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          _ = (Finset.Icc 2 ((m + 2) / 2)).sum
                (fun d => (hannaPoly d).coeff 1 * ((d : ℤ) *
                  PowerSeries.coeff (m + 2)
                    (PowerSeries.C (2 : ℤ) * linWG * PowerSeries.X ^ (2 * d)))) := by
                refine Finset.sum_congr rfl (fun d hd => ?_)
                rw [Finset.mem_Icc] at hd
                rw [hcoeffX, if_pos (by omega), PowerSeries.coeff_C_mul,
                  show m + 2 - 2 * d = m - 2 * (d - 1) from by omega, hMcoeff (2 * (d - 1)),
                  if_pos ⟨Nat.mul_mod_right 2 _, by omega⟩,
                  Nat.mul_div_cancel_left _ (by omega : 0 < 2),
                  show d - 1 + 1 = d from by omega]
                ring
      · rw [coeff_subst_X_sq]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [show Finset.Icc 2 1 = ∅ from Finset.Icc_eq_empty (by omega),
            Finset.sum_empty, Nat.zero_mod, Nat.zero_div, if_true, quadH, PowerSeries.coeff_mk]
        · by_cases hmp : m % 2 = 0
          · rw [if_pos hmp, Finset.sum_eq_single (m / 2 + 1)]
            · simp only [quadH, PowerSeries.coeff_mk, if_neg (by omega : m / 2 ≠ 0),
                if_pos (by omega : m + 2 = 2 * (m / 2 + 1)), mul_one]
            · intro d _ hne; rw [if_neg (by omega), mul_zero]
            · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn
          · rw [if_neg hmp]
            exact Finset.sum_eq_zero (fun d _ => by rw [if_neg (by omega), mul_zero])
  have heq := congrArg (polyCoeffHom 2) (subst_conj_sq_hannaGenSeries XP)
  have hrhs : polyCoeffHom 2 (PowerSeries.X * A) = PowerSeries.X ^ 2 * quadH := by
    ext n
    rcases n with _ | m
    · simp only [polyCoeffHom, PowerSeries.coeff_mk, coeff_zero_eq_const, map_mul, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : 2 ≠ 0), zero_mul,
        Polynomial.coeff_zero]
    · rw [show PowerSeries.X ^ 2 * quadH = PowerSeries.X * (PowerSeries.X * quadH) from by ring,
        PowerSeries.coeff_succ_X_mul, ← hA2]
      simp only [A, XP, polyCoeffHom, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
  rw [hsub2, hrhs] at heq
  have hcore : PowerSeries.C (2 : ℤ) * quadWH + linWG ^ 2 + PowerSeries.C (2 : ℤ) * linWG * M +
      PowerSeries.subst (PowerSeries.X ^ 2) quadH = quadH :=
    X_mul_cancel (X_mul_cancel (by
      calc
        PowerSeries.X * (PowerSeries.X * (PowerSeries.C 2 * quadWH + linWG ^ 2 +
            PowerSeries.C 2 * linWG * M + PowerSeries.subst (PowerSeries.X ^ 2) quadH))
            = PowerSeries.X ^ 2 * (PowerSeries.C 2 * quadWH + linWG ^ 2 +
                PowerSeries.C 2 * linWG * M + PowerSeries.subst (PowerSeries.X ^ 2) quadH) := by
              ring
        _ = PowerSeries.X ^ 2 * quadH := heq
        _ = PowerSeries.X * (PowerSeries.X * quadH) := by ring))
  have hgsub : PowerSeries.subst (PowerSeries.X ^ 2) linG =
      PowerSeries.C (2 : ℤ) * PowerSeries.X - linG := eq_sub_of_add_eq' linG_mahler
  simp only [M, hwg, hwh, hgsub] at hcore
  have hdiff : quadH + PowerSeries.subst (PowerSeries.X ^ 2) quadH -
      (PowerSeries.X ^ 2 + linG ^ 2 -
        PowerSeries.C (2 : ℤ) * (linG - PowerSeries.X) * linGDerivSq) =
      (PowerSeries.C (2 : ℤ) *
        (quadH - PowerSeries.C (2 : ℤ) * PowerSeries.X * linG + PowerSeries.X ^ 2) +
        (linG - PowerSeries.X) ^ 2 +
        PowerSeries.C (2 : ℤ) * (linG - PowerSeries.X) *
          (PowerSeries.C (2 : ℤ) * PowerSeries.X - linG + linGDerivSq) +
        PowerSeries.subst (PowerSeries.X ^ 2) quadH) - quadH := by
    simp only [map_ofNat]; ring
  exact sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr hcore))

private lemma pow_two_sum_eq_pow_two {i k j : ℕ} (h : 2 ^ i + 2 ^ k = 2 ^ j) :
    1 ≤ j ∧ i = j - 1 ∧ k = j - 1 := by
  rcases Nat.lt_trichotomy i k with hik | rfl | hki
  · have hs : popcount (2 ^ i + 2 ^ k) = 2 :=
      (popcount_small_iff _).2.2.mpr ⟨i, k, hik, rfl⟩
    have hs1 : popcount (2 ^ j) = 1 := (popcount_small_iff _).2.1.mpr ⟨j, rfl⟩
    rw [h] at hs; omega
  · have h2 : (2 : ℕ) ^ (i + 1) = 2 ^ j := by rw [pow_succ']; omega
    have hij : i + 1 = j := Nat.pow_right_injective (by omega : 1 < 2) h2
    omega
  · have hs : popcount (2 ^ k + 2 ^ i) = 2 :=
      (popcount_small_iff _).2.2.mpr ⟨k, i, hki, rfl⟩
    have hs1 : popcount (2 ^ j) = 1 := (popcount_small_iff _).2.1.mpr ⟨j, rfl⟩
    rw [add_comm, h] at hs; omega

private lemma quadH_rhs_coeff_eval :
    let R := PowerSeries.X ^ 2 + linG ^ 2 -
      PowerSeries.C (2 : ℤ) * (linG - PowerSeries.X) * linGDerivSq
    PowerSeries.coeff 1 R = 0 ∧
      PowerSeries.coeff 2 R = 5 ∧
      (∀ j : ℕ, 2 ≤ j → PowerSeries.coeff (2 ^ j) R = (2 : ℤ) ^ (j + 1) + 4) ∧
      (∀ b : ℕ, 1 ≤ b → PowerSeries.coeff (1 + 2 ^ b) R = (-1 : ℤ) ^ b * ((2 : ℤ) ^ (b + 1) + 8)) ∧
      (∀ a b : ℕ, 1 ≤ a → a < b →
        PowerSeries.coeff (2 ^ a + 2 ^ b) R =
          (-1 : ℤ) ^ (a + b) * (4 * ((2 : ℤ) ^ b + (2 : ℤ) ^ a) + 8)) := by
  intro R
  let L : PowerSeries ℤ := linG - PowerSeries.X
  have hLpow : ∀ k : ℕ, PowerSeries.coeff (2 ^ k) L =
      if k = 0 then 1 else 2 * (-1 : ℤ) ^ k := fun k => by
    simp only [L, map_sub, coeff_linG_pow_two k, PowerSeries.coeff_X]
    rcases k with _ | t
    · norm_num
    · have hgt : 1 < 2 ^ (t + 1) := Nat.one_lt_two_pow (by omega)
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
  have hLother : ∀ m : ℕ, popcount m ≠ 1 → PowerSeries.coeff m L = 0 := fun m hm => by
    have hm1 : m ≠ 1 := fun h => hm (by subst h; rfl)
    simp only [L, map_sub, coeff_linG_of_ne_one hm, PowerSeries.coeff_X, if_neg hm1, sub_zero]
  have hRcoeff : ∀ m : ℕ, PowerSeries.coeff m R =
      (if m = 2 then 1 else 0) + PowerSeries.coeff m (linG ^ 2) -
        2 * PowerSeries.coeff m (L * linGDerivSq) := fun m => by
    simp only [R, L, map_sub, map_add, PowerSeries.coeff_X_pow, mul_assoc, PowerSeries.coeff_C_mul]
  have hpc0 : popcount 0 ≠ 1 := by rw [popcount_properties.1]; omega
  have h1 : PowerSeries.coeff 1 R = 0 := by
    rw [hRcoeff 1, if_neg (by omega), sq, coeff_mul_range, coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      coeff_linG_of_ne_one hpc0, hLother 0 hpc0,
      coeff_linGDerivSq_zero_of_other (m := 0) (Or.inr hpc0),
      coeff_linGDerivSq_zero_of_other (m := 1) (Or.inl rfl), mul_zero, zero_mul, add_zero]
    norm_num
  have h2 : PowerSeries.coeff 2 R = 5 := by
    rw [hRcoeff 2, if_pos rfl, sq, coeff_mul_range, coeff_mul_range]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have hg0 : PowerSeries.coeff 0 linG = 0 := coeff_linG_of_ne_one hpc0
    have hg1 : PowerSeries.coeff 1 linG = 2 := by simpa using coeff_linG_pow_two 0
    have hl0 : PowerSeries.coeff 0 L = 0 := hLother 0 hpc0
    have hd0 : PowerSeries.coeff 0 linGDerivSq = 0 := coeff_linGDerivSq_zero_of_other (Or.inr hpc0)
    have hd1 : PowerSeries.coeff 1 linGDerivSq = 0 := coeff_linGDerivSq_zero_of_other (Or.inl rfl)
    simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, hg0, hg1, hl0, hd0, hd1]
    norm_num
  have hpow : ∀ j : ℕ, 2 ≤ j → PowerSeries.coeff (2 ^ j) R = (2 : ℤ) ^ (j + 1) + 4 := by
    intro j hj
    have hgt2 : 2 < 2 ^ j := by
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
      have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
      rw [pow_succ', pow_succ']; omega
    have hhalf : 2 ^ j - 2 ^ (j - 1) = 2 ^ (j - 1) := by
      have : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 from by omega, pow_succ']
      omega
    rw [hRcoeff (2 ^ j), if_neg (by omega), zero_add, sq, coeff_mul_range, coeff_mul_range,
      Finset.sum_eq_single (2 ^ (j - 1)), Finset.sum_eq_single (2 ^ (j - 1))]
    · rw [hhalf, coeff_linG_pow_two (j - 1), hLpow (j - 1), if_neg (by omega),
        coeff_linGDerivSq_pow_two (j - 1) (by omega)]
      have hsign : (-1 : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (j - 1) = 1 := by
        rw [← mul_pow, show (-1 : ℤ) * (-1) = 1 from by norm_num, one_pow]
      have h2j : (4 : ℤ) * (2 : ℤ) ^ (j - 1) = (2 : ℤ) ^ (j + 1) := by
        rw [show j + 1 = (j - 1) + 2 from by omega, pow_add]; ring
      calc
        2 * (-1 : ℤ) ^ (j - 1) * (2 * (-1 : ℤ) ^ (j - 1)) -
            2 * (2 * (-1 : ℤ) ^ (j - 1) * -((-1 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (j - 1)))
            = 4 * ((-1 : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (j - 1)) +
                ((-1 : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (j - 1)) * (4 * (2 : ℤ) ^ (j - 1)) := by ring
        _ = (2 : ℤ) ^ (j + 1) + 4 := by rw [hsign, h2j]; ring
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases hpi : popcount i = 1
      · by_cases hpk : popcount (2 ^ j - i) = 1
        · obtain ⟨u, rfl⟩ := (popcount_small_iff i).2.1.mp hpi
          obtain ⟨v, hv⟩ := (popcount_small_iff (2 ^ j - 2 ^ u)).2.1.mp hpk
          obtain ⟨_, hu, _⟩ := pow_two_sum_eq_pow_two (j := j) (i := u) (k := v) (by omega)
          exact absurd (hu ▸ rfl) hne
        · rw [coeff_linGDerivSq_zero_of_other (Or.inr hpk), mul_zero]
      · rw [hLother i hpi, zero_mul]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases hpi : popcount i = 1
      · by_cases hpk : popcount (2 ^ j - i) = 1
        · obtain ⟨u, rfl⟩ := (popcount_small_iff i).2.1.mp hpi
          obtain ⟨v, hv⟩ := (popcount_small_iff (2 ^ j - 2 ^ u)).2.1.mp hpk
          obtain ⟨_, hu, _⟩ := pow_two_sum_eq_pow_two (j := j) (i := u) (k := v) (by omega)
          exact absurd (hu ▸ rfl) hne
        · rw [coeff_linG_of_ne_one hpk, mul_zero]
      · rw [coeff_linG_of_ne_one hpi, zero_mul]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  have htwobit : ∀ a b : ℕ, a < b →
      PowerSeries.coeff (2 ^ a + 2 ^ b) (linG ^ 2) = 8 * (-1 : ℤ) ^ (a + b) ∧
        PowerSeries.coeff (2 ^ a + 2 ^ b) (L * linGDerivSq) =
          PowerSeries.coeff (2 ^ a) L * PowerSeries.coeff (2 ^ b) linGDerivSq +
            PowerSeries.coeff (2 ^ b) L * PowerSeries.coeff (2 ^ a) linGDerivSq := by
    intro a b hab
    have hlt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega : 1 < 2) hab
    have hsub : ({2 ^ a, 2 ^ b} : Finset ℕ) ⊆ Finset.range (2 ^ a + 2 ^ b + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      have ha1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hmiss : ∀ i ∈ Finset.range (2 ^ a + 2 ^ b + 1), i ∉ ({2 ^ a, 2 ^ b} : Finset ℕ) →
        popcount i ≠ 1 ∨ popcount (2 ^ a + 2 ^ b - i) ≠ 1 := by
      intro i hi hni
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hni
      by_contra hboth
      have hpi : popcount i = 1 := by
        by_cases h : popcount i = 1
        · exact h
        · exact absurd (Or.inl h) hboth
      have hpk : popcount (2 ^ a + 2 ^ b - i) = 1 := by
        by_cases h : popcount (2 ^ a + 2 ^ b - i) = 1
        · exact h
        · exact absurd (Or.inr h) hboth
      obtain ⟨u, rfl⟩ := (popcount_small_iff i).2.1.mp hpi
      obtain ⟨v, hv⟩ := (popcount_small_iff (2 ^ a + 2 ^ b - 2 ^ u)).2.1.mp hpk
      have hsum : 2 ^ u + 2 ^ v = 2 ^ a + 2 ^ b := by omega
      rcases Nat.lt_trichotomy u v with huv | rfl | hvu
      · obtain ⟨rfl, _⟩ := two_bit_unique huv hab hsum; exact hni (Or.inl rfl)
      · have hs1 : popcount (2 ^ (u + 1)) = 1 := (popcount_small_iff _).2.1.mpr ⟨u + 1, rfl⟩
        have hs2 : popcount (2 ^ a + 2 ^ b) = 2 := (popcount_small_iff _).2.2.mpr ⟨a, b, hab, rfl⟩
        rw [show 2 ^ (u + 1) = 2 ^ u + 2 ^ u from by rw [pow_succ']; omega, hsum] at hs1
        omega
      · obtain ⟨rfl, rfl⟩ := two_bit_unique hvu hab (by omega); exact hni (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · rw [sq, coeff_mul_range, ← Finset.sum_subset hsub, Finset.sum_pair (by omega),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel, coeff_linG_pow_two a, coeff_linG_pow_two b,
        pow_add]
      · ring
      · intro i hi hni
        rcases hmiss i hi hni with h | h
        · rw [coeff_linG_of_ne_one h, zero_mul]
        · rw [coeff_linG_of_ne_one h, mul_zero]
    · rw [coeff_mul_range, ← Finset.sum_subset hsub, Finset.sum_pair (by omega),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      intro i hi hni
      rcases hmiss i hi hni with h | h
      · rw [hLother i h, zero_mul]
      · rw [coeff_linGDerivSq_zero_of_other (Or.inr h), mul_zero]
  refine ⟨h1, h2, hpow, fun b hb => ?_, fun a b ha hab => ?_⟩
  · have hgt : 2 ≤ 2 ^ b := by
      obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
      have := Nat.one_le_pow t 2 (by omega)
      rw [pow_succ']; omega
    obtain ⟨hg2, hLd⟩ := htwobit 0 b (by omega)
    rw [pow_zero] at hg2 hLd
    rw [hRcoeff (1 + 2 ^ b), if_neg (by omega), zero_add, hg2, hLd,
      show (1 : ℕ) = 2 ^ 0 from rfl, hLpow 0, if_pos rfl,
      coeff_linGDerivSq_pow_two b hb,
      coeff_linGDerivSq_zero_of_other (m := 2 ^ 0) (Or.inl rfl), mul_zero, add_zero, zero_add,
      show (2 : ℕ) ^ 0 = 1 from rfl, pow_succ (2 : ℤ) b]
    ring
  · have hgt : 2 < 2 ^ a + 2 ^ b := by
      have h1 : 2 ≤ 2 ^ a := by
        obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
        have := Nat.one_le_pow t 2 (by omega); rw [pow_succ']; omega
      have h2' : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega : 1 < 2) hab
      omega
    obtain ⟨hg2, hLd⟩ := htwobit a b hab
    rw [hRcoeff (2 ^ a + 2 ^ b), if_neg (by omega), zero_add, hg2, hLd, hLpow a,
      if_neg (by omega), hLpow b, if_neg (by omega), coeff_linGDerivSq_pow_two b (by omega),
      coeff_linGDerivSq_pow_two a ha, pow_add]
    ring

/-- Exact closed form of the quadratic deformation coefficient `[c^2] P_n` for every `n >= 1`:
`[c^2] P_1 = [c^2] P_2 = 0`; for every `j >= 1`,
`3 * [c^2] P_{2^j + 1} = 4 * 2^j + 6 - (-1)^j`; for all `0 <= a < b`,
`3 * [c^2] P_{2^a + 2^b + 1} = (-1)^(a + b) * 2 * (4 * (2^b + 2^a) + 6 - (-1)^a * (2^(b - a) - 2))`
with strict sign `(-1)^(a + b) * [c^2] P_{2^a + 2^b + 1} > 0` (in particular `[c^2] P_n != 0` on
every two-bit index); and `[c^2] P_n = 0` whenever `3 <= popcount(n - 1)`. -/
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
  obtain ⟨hr1, hr2, hrpow, hra0, hrab⟩ := quadH_rhs_coeff_eval
  let R := PowerSeries.X ^ 2 + linG ^ 2 -
    PowerSeries.C (2 : ℤ) * (linG - PowerSeries.X) * linGDerivSq
  have hhrec : ∀ m : ℕ, PowerSeries.coeff m quadH +
      (if m % 2 = 0 then PowerSeries.coeff (m / 2) quadH else 0) = PowerSeries.coeff m R :=
    fun m => by
      have hm := congrArg (PowerSeries.coeff m) quadH_mahler
      rwa [map_add, coeff_subst_X_sq] at hm
  have hp1 : (hannaPoly 1).coeff 2 = 0 := Polynomial.coeff_one.trans (if_neg (by omega))
  have hp2 : (hannaPoly 2).coeff 2 = 0 := by
    have h := hhrec 1
    rw [if_neg (by omega), add_zero, hr1] at h
    simpa only [quadH, PowerSeries.coeff_mk, one_ne_zero, if_false] using h
  have hpow : ∀ j : ℕ, 1 ≤ j →
      3 * (hannaPoly (2 ^ j + 1)).coeff 2 = 4 * (2 : ℤ) ^ j + 6 - (-1 : ℤ) ^ j := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      rcases k with _ | t
      · have h := hhrec 2
        rw [if_pos rfl, show 2 / 2 = 1 from rfl, hr2] at h
        simp only [quadH, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, one_ne_zero, if_false,
          hp2, add_zero] at h
        norm_num [h]
      · have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by omega)
        have h := hhrec (2 ^ (t + 2))
        have hdiv : 2 ^ (t + 2) / 2 = 2 ^ (t + 1) := by
          rw [pow_succ', Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        have hmod : 2 ^ (t + 2) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
        rw [if_pos hmod, hdiv, hrpow (t + 2) (by omega)] at h
        simp only [quadH, PowerSeries.coeff_mk, if_neg (by positivity : (2 : ℕ) ^ (t + 2) ≠ 0),
          if_neg (by positivity : (2 : ℕ) ^ (t + 1) ≠ 0)] at h
        have ih1 := ih (by omega)
        have h2s : (2 : ℤ) ^ (t + 2) = 2 * (2 : ℤ) ^ (t + 1) := by rw [pow_succ']
        have h2s' : (2 : ℤ) ^ (t + 2 + 1) = 4 * (2 : ℤ) ^ (t + 1) := by rw [pow_succ', h2s]; ring
        have hms : (-1 : ℤ) ^ (t + 2) = -((-1 : ℤ) ^ (t + 1)) := by rw [pow_succ]; ring
        linarith
  have htwo : ∀ a b : ℕ, a < b →
      3 * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2 =
        (-1 : ℤ) ^ (a + b) *
          (2 * (4 * ((2 : ℤ) ^ b + (2 : ℤ) ^ a) + 6 -
            (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) - 2))) := by
    intro a
    induction a with
    | zero =>
      intro b hb
      have hodd : (1 + 2 ^ b) % 2 = 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
        rw [pow_succ']; omega
      have h := hhrec (1 + 2 ^ b)
      rw [if_neg (by omega), add_zero, hra0 b hb] at h
      simp only [quadH, PowerSeries.coeff_mk, if_neg (by omega : 1 + 2 ^ b ≠ 0)] at h
      simp only [pow_zero, zero_add, Nat.sub_zero, one_mul]
      rw [h, pow_succ]
      ring
    | succ c ih =>
      intro b hb
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      have hcd : c < d := by omega
      have ih1 := ih d hcd
      have hev : (2 ^ (c + 1) + 2 ^ (d + 1)) % 2 = 0 := by
        rw [pow_succ', pow_succ']; omega
      have hdiv : (2 ^ (c + 1) + 2 ^ (d + 1)) / 2 = 2 ^ c + 2 ^ d := by
        rw [pow_succ', pow_succ', ← mul_add, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      have h := hhrec (2 ^ (c + 1) + 2 ^ (d + 1))
      rw [if_pos hev, hdiv, hrab (c + 1) (d + 1) (by omega) hb] at h
      have hne1 : 2 ^ (c + 1) + 2 ^ (d + 1) ≠ 0 := by positivity
      have hne2 : 2 ^ c + 2 ^ d ≠ 0 := by positivity
      simp only [quadH, PowerSeries.coeff_mk, if_neg hne1, if_neg hne2] at h
      rw [Nat.succ_sub_succ]
      have hsgn : (-1 : ℤ) ^ (c + 1 + (d + 1)) = (-1 : ℤ) ^ (c + d) := by
        rw [show c + 1 + (d + 1) = c + d + 2 from by omega, pow_add]; norm_num
      have hsgnC : (-1 : ℤ) ^ (c + 1) = -((-1 : ℤ) ^ c) := by rw [pow_succ]; ring
      have h2c : (2 : ℤ) ^ (c + 1) = 2 * (2 : ℤ) ^ c := by rw [pow_succ']
      have h2d : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
      rw [hsgn, h2c, h2d] at h
      rw [hsgn, hsgnC, h2c, h2d]
      linarith
  have hpos : ∀ a b : ℕ, a < b →
      0 < (-1 : ℤ) ^ (a + b) * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2 := by
    intro a b hab
    have h3 : 3 * ((-1 : ℤ) ^ (a + b) * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2) =
        2 * (4 * ((2 : ℤ) ^ b + (2 : ℤ) ^ a) + 6 -
          (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) - 2)) := by
      have hsq : (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ (a + b) = 1 := by
        rw [← mul_pow, show (-1 : ℤ) * (-1) = 1 from by norm_num, one_pow]
      calc
        3 * ((-1 : ℤ) ^ (a + b) * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2)
            = (-1 : ℤ) ^ (a + b) * (3 * (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2) := by ring
        _ = ((-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ (a + b)) *
              (2 * (4 * ((2 : ℤ) ^ b + (2 : ℤ) ^ a) + 6 -
                (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) - 2))) := by rw [htwo a b hab]; ring
        _ = _ := by rw [hsq, one_mul]
    have h2a : (1 : ℤ) ≤ (2 : ℤ) ^ a := one_le_pow₀ (by norm_num)
    have h2b : (2 : ℤ) ^ (b - a) ≤ (2 : ℤ) ^ b := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : b - a ≤ b)
    have h2ba : (2 : ℤ) ≤ (2 : ℤ) ^ (b - a) := by
      have : 2 ^ 1 ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      exact_mod_cast this
    have hsgn : (-1 : ℤ) ^ a = 1 ∨ (-1 : ℤ) ^ a = -1 := by
      rcases (show a % 2 = 0 ∨ a % 2 = 1 from by omega) with hp | hp
      · left
        rw [show a = 2 * (a / 2) from by omega, pow_mul]
        norm_num
      · right
        rw [show a = 2 * (a / 2) + 1 from by omega, pow_succ, pow_mul]
        norm_num
    rcases hsgn with hs | hs <;> rw [hs] at h3 <;> omega
  have hge3 : ∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (hannaPoly n).coeff 2 = 0 := by
    intro n hn hs
    obtain ⟨q, hq⟩ := (pow_popcount_dvd_hannaPoly_and_rev n hn).1
    obtain ⟨t, ht⟩ : ∃ t, popcount (n - 1) = t + 3 := ⟨popcount (n - 1) - 3, by omega⟩
    rw [hq, ht, pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc,
      Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
  exact ⟨hp1, hp2, hpow, htwo, hpos, hge3⟩

/-- Exact closed form of the quadratic reversion coefficient `[c^2] Q_n` for every `n >= 1`:
`[c^2] Q_1 = [c^2] Q_2 = 0`; for every `j >= 1`,
`3 * [c^2] Q_{2^j + 1} = 2^(j + 1) + 6 + (-1)^j`; for every `b >= 1`,
`[c^2] Q_{2^b + 2} = (-1)^b * (2^(b + 1) + 4)`; for all `1 <= a < b`,
`[c^2] Q_{2^a + 2^b + 1} = [c^2] P_{2^(a - 1) + 2^(b - 1) + 1}`; and `[c^2] Q_n = 0` whenever
`3 <= popcount(n - 1)`. -/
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
  let XP : Polynomial ℤ := Polynomial.X
  let U0 : PowerSeries (Polynomial ℤ) := PowerSeries.mk (unitSqCoeff XP)
  have hU0_coeff : ∀ j d : ℕ, (PowerSeries.coeff (j + 2) U0).coeff d =
      if d = j then (-1 : ℤ) ^ j * ((j + 1 : ℕ) : ℤ) else 0 := by
    intro j d
    rw [PowerSeries.coeff_mk, unitSqCoeff_add_two]
    rw [show (-XP) ^ j * ((j + 1 : ℕ) : Polynomial ℤ) =
      Polynomial.C ((-1 : ℤ) ^ j * ((j + 1 : ℕ) : ℤ)) * XP ^ j from by
        rw [show (-XP : Polynomial ℤ) = Polynomial.C (-1 : ℤ) * XP from by
          simp only [map_neg, map_one, neg_one_mul], mul_pow, ← map_pow]
        simp only [map_mul, map_natCast]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero]
  have hU0_0 : polyCoeffHom 0 U0 = PowerSeries.X ^ 2 := by
    ext n
    simp only [polyCoeffHom, U0, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    rcases n with _ | _ | j
    · rw [unitSqCoeff_zero, Polynomial.coeff_zero _, if_neg (by omega)]
    · rw [unitSqCoeff_one, Polynomial.coeff_zero _, if_neg (by omega)]
    · rw [unitSqCoeff_add_two]
      have hc := hU0_coeff j 0
      simp only [U0, PowerSeries.coeff_mk, unitSqCoeff_add_two] at hc
      rw [hc]
      rcases j with _ | t
      · norm_num
      · rw [if_neg (by omega), if_neg (by omega)]
  have hU0_1 : polyCoeffHom 1 U0 = PowerSeries.C (-2 : ℤ) * PowerSeries.X ^ 3 := by
    ext n
    simp only [polyCoeffHom, U0, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    rcases n with _ | _ | j
    · rw [if_neg (by omega), mul_zero, unitSqCoeff_zero, Polynomial.coeff_zero _]
    · rw [if_neg (by omega), mul_zero, unitSqCoeff_one, Polynomial.coeff_zero _]
    · rw [unitSqCoeff_add_two]
      have hc := hU0_coeff j 1
      simp only [U0, PowerSeries.coeff_mk, unitSqCoeff_add_two] at hc
      rw [hc]
      rcases j with _ | _ | t
      · rw [if_neg (by omega), if_neg (by omega), mul_zero]
      · norm_num
      · rw [if_neg (by omega), if_neg (by omega), mul_zero]
  have hgen : ∀ m : ℕ, 1 ≤ m → (hannaRevPoly (m + 1)).coeff 2 =
      (if m = 2 then 3 else 0) +
        (if m % 2 = 1 ∧ 3 ≤ m then
          -2 * (((m - 1) / 2 + 1 : ℕ) : ℤ) * (hannaPoly ((m - 1) / 2 + 1)).coeff 1
        else 0) +
        (if m % 2 = 0 then (hannaPoly (m / 2 + 1)).coeff 2 else 0) := by
    intro m hm
    have hc := congrArg (fun S => (PowerSeries.coeff (m + 2) S).coeff 2)
      (subst_unitSq_eq_X_mul_rev XP)
    rw [PowerSeries.coeff_succ_X_mul,
      coeff_subst_eq_sum_half (coeff_hannaGen_zero _) (coeff_unitSq_zero _) (coeff_unitSq_one _),
      Polynomial.finsetSum_coeff] at hc
    rw [show PowerSeries.coeff (m + 1) (hannaRevSeries XP) = hannaRevPoly (m + 1) from
      PowerSeries.coeff_mk _ _] at hc
    rw [← hc]
    have hsplit : Finset.Icc 1 ((m + 2) / 2) = insert 1 (Finset.Icc 2 ((m + 2) / 2)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one,
      coeff_hannaGen_one _, one_mul, hU0_coeff m 2]
    have hd1 : (if 2 = m then (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) else 0) =
        if m = 2 then 3 else 0 := by
      by_cases hm2 : m = 2
      · subst hm2; norm_num
      · rw [if_neg (by omega), if_neg hm2]
    rw [hd1, add_assoc]
    refine congrArg ((if m = 2 then 3 else 0) + ·) ?_
    have hterm : ∀ d ∈ Finset.Icc 2 ((m + 2) / 2),
        (PowerSeries.coeff d (hannaGenSeries XP) * PowerSeries.coeff (m + 2) (U0 ^ d)).coeff 2 =
          (if m + 2 = 2 * d + 1 then -2 * (d : ℤ) * (hannaPoly d).coeff 1 else 0) +
            (if m + 2 = 2 * d then (hannaPoly d).coeff 2 else 0) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by
        ext ab
        simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
      rw [show PowerSeries.coeff d (hannaGenSeries XP) = hannaPoly d from
        PowerSeries.coeff_mk _ _]
      rw [Polynomial.coeff_mul, hant,
        Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega),
        Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
        show d = (d - 1) + 1 from by omega, hannaPoly_coeff_zero (d - 1),
        if_neg (by omega), zero_mul, zero_add, show d - 1 + 1 = d from by omega,
        coeff_polyCoeffHom 1 (m + 2) (U0 ^ d),
        coeff_polyCoeffHom 0 (m + 2) (U0 ^ d),
        polyCoeff_pow_one U0 d (by omega), hU0_0, hU0_1,
        show PowerSeries.C (d : ℤ) * (PowerSeries.X ^ 2) ^ (d - 1) *
            (PowerSeries.C (-2 : ℤ) * PowerSeries.X ^ 3) =
          PowerSeries.C (-2 * (d : ℤ)) * PowerSeries.X ^ (2 * d + 1) from by
            rw [← pow_mul, show PowerSeries.C (d : ℤ) * PowerSeries.X ^ (2 * (d - 1)) *
                (PowerSeries.C (-2 : ℤ) * PowerSeries.X ^ 3) =
              PowerSeries.C (d : ℤ) * PowerSeries.C (-2 : ℤ) *
                (PowerSeries.X ^ (2 * (d - 1)) * PowerSeries.X ^ 3) from by ring,
              ← map_mul, ← pow_add, show 2 * (d - 1) + 3 = 2 * d + 1 from by omega]
            simp only [map_mul, map_neg, map_ofNat]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        polyCoeff_pow_zero, hU0_0, ← pow_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    refine congrArg₂ Add.add ?_ ?_
    · by_cases ho : m % 2 = 1 ∧ 3 ≤ m
      · rw [if_pos ho, Finset.sum_eq_single ((m - 1) / 2 + 1)]
        · rw [if_pos (by omega)]
        · intro d _ hne; rw [if_neg (by omega)]
        · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn
      · rw [if_neg ho]
        exact Finset.sum_eq_zero (fun d hd => by
          rw [Finset.mem_Icc] at hd
          rw [if_neg (by omega)])
    · by_cases he : m % 2 = 0
      · rw [if_pos he, Finset.sum_eq_single (m / 2 + 1)]
        · rw [if_pos (by omega)]
        · intro d _ hne; rw [if_neg (by omega)]
        · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn
      · rw [if_neg he]
        exact Finset.sum_eq_zero (fun d _ => by rw [if_neg (by omega)])
  obtain ⟨_, hp2_2, hp2_pow, _, _, _⟩ := hannaPoly_coeff_two
  refine ⟨?_, ?_, fun j hj => ?_, fun b hb => ?_, fun a b ha hab => ?_, fun n hn hs => ?_⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [(hannaRevPoly_leading_and_subleading.1 1 (by omega)).1]; omega)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [(hannaRevPoly_leading_and_subleading.1 2 (by omega)).1]; omega)
  · rcases j with _ | _ | t
    · omega
    · rw [pow_one, hgen 2 (by omega), if_pos rfl, if_neg (by omega), if_pos rfl,
        show 2 / 2 + 1 = 2 from rfl, hp2_2]
      norm_num
    · have hge4 : 4 ≤ 2 ^ (t + 2) := by
        have := Nat.one_le_pow t 2 (by omega); rw [pow_succ', pow_succ']; omega
      have hev : 2 ^ (t + 2) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
      have hdiv : 2 ^ (t + 2) / 2 = 2 ^ (t + 1) := by
        rw [pow_succ', Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      rw [hgen (2 ^ (t + 2)) (by omega), if_neg (by omega), if_neg (by omega), if_pos hev, hdiv,
        zero_add, zero_add, hp2_pow (t + 1) (by omega),
        show 4 * (2 : ℤ) ^ (t + 1) = (2 : ℤ) ^ (t + 2 + 1) from by
          rw [pow_succ', pow_succ']; ring,
        show (-1 : ℤ) ^ (t + 2) = -((-1 : ℤ) ^ (t + 1)) from by rw [pow_succ]; ring]
      ring
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hm : 2 ^ (k + 1) + 2 = (2 ^ (k + 1) + 1) + 1 := rfl
    have hodd : (2 ^ (k + 1) + 1) % 2 = 1 := by rw [pow_succ']; omega
    have hdiv : (2 ^ (k + 1) + 1 - 1) / 2 = 2 ^ k := by
      rw [Nat.add_sub_cancel, pow_succ', Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [hm, hgen (2 ^ (k + 1) + 1) (by omega), if_neg (by rw [pow_succ']; omega),
      if_pos ⟨hodd, by rw [pow_succ']; omega⟩, if_neg (by omega), hdiv, zero_add, add_zero,
      hannaPoly_and_rev_coeff_one.1 k]
    push_cast
    rw [pow_succ (-1 : ℤ) k, pow_succ' (2 : ℤ) (k + 1), pow_succ' (2 : ℤ) k]
    ring
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by omega)
    have h2 : 2 ^ c < 2 ^ d := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    have hev : (2 ^ (c + 1) + 2 ^ (d + 1)) % 2 = 0 := by rw [pow_succ', pow_succ']; omega
    have hdiv : (2 ^ (c + 1) + 2 ^ (d + 1)) / 2 = 2 ^ c + 2 ^ d := by
      rw [pow_succ', pow_succ', ← mul_add, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [hgen (2 ^ (c + 1) + 2 ^ (d + 1)) (by omega),
      if_neg (by rw [pow_succ', pow_succ']; omega), if_neg (by omega), if_pos hev, hdiv]
    simp only [Nat.add_sub_cancel, zero_add]
  · obtain ⟨_, ⟨q, hq⟩, _⟩ := pow_popcount_dvd_hannaPoly_and_rev n hn
    obtain ⟨t, ht⟩ : ∃ t, popcount (n - 1) = t + 3 := ⟨popcount (n - 1) - 3, by omega⟩
    rw [hq, ht, pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc,
      Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]

/-- Universal modulo-`c^3` truncation law for every integer parameter `c` and index `n >= 2`:
`a_c(n) == [c^1] P_n * c + [c^2] P_n * c^2 (mod c^3)` and
`q_c(n) == [c^1] Q_n * c + [c^2] Q_n * c^2 (mod c^3)`. -/
theorem hannaGenCoeff_mod_cube (c : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    c ^ 3 ∣ hannaGenCoeff c n - ((hannaPoly n).coeff 1 * c + (hannaPoly n).coeff 2 * c ^ 2) ∧
      c ^ 3 ∣
        hannaRevCoeff c n - ((hannaRevPoly n).coeff 1 * c + (hannaRevPoly n).coeff 2 * c ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrev0 : (hannaRevPoly (m + 1)).coeff 0 = 0 := by
    obtain ⟨_, ⟨q, hq⟩, _⟩ := pow_popcount_dvd_hannaPoly_and_rev (m + 1) (by omega)
    have h1 : 1 ≤ popcount m := popcount_properties.2.2.2.2.2.2 m (by omega)
    obtain ⟨t, ht⟩ : ∃ t, popcount m = t + 1 := ⟨popcount m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hq
    rw [hq, ht, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  exact ⟨hannaGenCoeff_int_eq_eval c (m + 1) ▸
    poly_eval_mod_cube (hannaPoly (m + 1)) (by rw [hannaPoly_coeff_zero, if_neg (by omega)]) c,
    hannaRevCoeff_int_eq_eval c (m + 1) ▸ poly_eval_mod_cube (hannaRevPoly (m + 1)) hrev0 c⟩

/-! ## Section 7: Complete All-Index Mod-27 Classification, 2-Automaticity, and Main Theorem -/

private lemma two_pow_mod_nine (j : ℕ) :
    (2 : ℤ) ^ j % 9 =
      match j % 6 with
      | 0 => 1
      | 1 => 2
      | 2 => 4
      | 3 => 8
      | 4 => 7
      | _ => 5 := by
  have h6 : ∀ q : ℕ, (2 : ℤ) ^ (6 * q) % 9 = 1 := by
    intro q
    induction q with
    | zero => norm_num
    | succ t ih =>
      rw [Nat.mul_succ, pow_add, Int.mul_emod, ih]
      norm_num
  have hsplit : j = 6 * (j / 6) + j % 6 := (Nat.div_add_mod j 6).symm
  conv_lhs => rw [hsplit, pow_add, Int.mul_emod, h6 (j / 6), one_mul, Int.emod_emod]
  rcases (show j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 from
    by omega) with h | h | h | h | h | h <;> rw [h] <;> norm_num

private lemma two_pow_mod_three (j : ℕ) :
    (2 : ℤ) ^ j % 3 = if j % 2 = 0 then 1 else 2 := by
  have h2 : ∀ q : ℕ, (2 : ℤ) ^ (2 * q) % 3 = 1 := by
    intro q
    induction q with
    | zero => norm_num
    | succ t ih => rw [Nat.mul_succ, pow_add, Int.mul_emod, ih]; norm_num
  have hsplit : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
  conv_lhs => rw [hsplit, pow_add, Int.mul_emod, h2 (j / 2), one_mul, Int.emod_emod]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 from by omega) with h | h <;> rw [h] <;> norm_num

private lemma neg_one_pow_eq (j : ℕ) :
    (-1 : ℤ) ^ j = if j % 2 = 0 then 1 else -1 := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 from by omega) with h | h
  · rw [if_pos h, show j = 2 * (j / 2) from by omega, pow_mul]; norm_num
  · rw [if_neg (by omega), show j = 2 * (j / 2) + 1 from by omega, pow_succ, pow_mul]; norm_num

/-- Complete zero-exception all-index modulo-`27` classification of OEIS A372536:
* `a(1) % 27 = 1`;
* `a(2^j + 1) % 27 = mod27Pow2 j` (strict period `6`: `[6, 12, 15, 3, 24, 21][j % 6]`) for every
  `j >= 0`;
* `a(2^a + 2^b + 1) % 27 = mod27TwoBit a b` (depending only on `(a % 6, b % 2)`) for all
  `0 <= a < b`;
* `27 | a(n)` (so `a(n) % 27 = 0`) for every `n >= 1` with `3 <= popcount(n - 1)`. -/
theorem seqA_mod_27_classification :
    seqA 1 % 27 = 1 ∧
      (∀ j : ℕ, seqA (2 ^ j + 1) % 27 = mod27Pow2 j) ∧
      (∀ a b : ℕ, a < b → seqA (2 ^ a + 2 ^ b + 1) % 27 = mod27TwoBit a b) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (27 : ℤ) ∣ seqA n ∧ seqA n % 27 = 0) := by
  have ha1 : seqA 1 % 27 = 1 := by rw [seqA_initial.2.1]; norm_num
  have hpow : ∀ j : ℕ, seqA (2 ^ j + 1) % 27 = mod27Pow2 j := by
    intro j
    rcases j with _ | k
    · rw [pow_zero, seqA_initial.2.2.1]; rfl
    · let j := k + 1
      have hge2 : 2 ≤ 2 ^ j + 1 := by linarith [Nat.one_le_pow j 2 (by omega)]
      obtain ⟨⟨q, hq⟩, _⟩ := hannaGenCoeff_mod_cube 3 (2 ^ j + 1) hge2
      have h1 := hannaPoly_and_rev_coeff_one.1 j
      have h2 := hannaPoly_coeff_two.2.2.1 j (by omega)
      have heq : seqA (2 ^ j + 1) = 3 * (4 * (2 : ℤ) ^ j + 6 + (-1 : ℤ) ^ j) + 27 * q := by
        change hannaGenCoeff 3 (2 ^ j + 1) = _
        linarith
      rw [heq, Int.add_mul_emod_self_left]
      have hm9 := two_pow_mod_nine j
      have hs := neg_one_pow_eq j
      have h2div : (2 : ℤ) ^ j = 9 * ((2 : ℤ) ^ j / 9) + (2 : ℤ) ^ j % 9 :=
        (Int.mul_ediv_add_emod _ 9).symm
      rw [h2div, hs]
      unfold mod27Pow2
      rcases (show j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 from
        by omega) with h | h | h | h | h | h
      all_goals
        have hp : j % 2 = (j % 6) % 2 := by omega
        rw [h] at hm9 hp ⊢
        norm_num at hm9 ⊢
        rw [hm9, hp]
        norm_num
        omega
  have htwo : ∀ a b : ℕ, a < b → seqA (2 ^ a + 2 ^ b + 1) % 27 = mod27TwoBit a b := by
    intro a b hab
    have hge2 : 2 ≤ 2 ^ a + 2 ^ b + 1 := by
      linarith [Nat.one_le_pow a 2 (by omega), Nat.one_le_pow b 2 (by omega)]
    obtain ⟨⟨q, hq⟩, _⟩ := hannaGenCoeff_mod_cube 3 (2 ^ a + 2 ^ b + 1) hge2
    have h1 : (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 1 = 0 :=
      hannaPoly_and_rev_coeff_one.2.1 (2 ^ a + 2 ^ b) (fun j hj => by
        have hs2 : popcount (2 ^ a + 2 ^ b) = 2 := (popcount_small_iff _).2.2.mpr ⟨a, b, hab, rfl⟩
        have hs1 : popcount (2 ^ j) = 1 := (popcount_small_iff _).2.1.mpr ⟨j, rfl⟩
        rw [hj] at hs2; omega)
    let p2 := (hannaPoly (2 ^ a + 2 ^ b + 1)).coeff 2
    have hp2 : 3 * p2 = (-1 : ℤ) ^ (a + b) *
        (2 * (4 * ((2 : ℤ) ^ b + (2 : ℤ) ^ a) + 6 -
          (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) - 2))) := hannaPoly_coeff_two.2.2.2.1 a b hab
    have hred : seqA (2 ^ a + 2 ^ b + 1) = 9 * p2 + 27 * q := by
      change hannaGenCoeff 3 (2 ^ a + 2 ^ b + 1) = _
      linarith
    have hp2mod : p2 % 3 = (3 * p2) % 9 / 3 := by
      have hd : p2 = 3 * (p2 / 3) + p2 % 3 := (Int.mul_ediv_add_emod p2 3).symm
      have hr : 0 ≤ p2 % 3 ∧ p2 % 3 < 3 := ⟨Int.emod_nonneg p2 (by omega),
        Int.emod_lt_of_pos p2 (by omega)⟩
      conv_rhs => rw [hd]
      omega
    have h9 : (9 * p2) % 27 = 9 * (p2 % 3) := by
      have hd : p2 = 3 * (p2 / 3) + p2 % 3 := (Int.mul_ediv_add_emod p2 3).symm
      have hr : 0 ≤ p2 % 3 ∧ p2 % 3 < 3 := ⟨Int.emod_nonneg p2 (by omega),
        Int.emod_lt_of_pos p2 (by omega)⟩
      conv_lhs => rw [hd]
      omega
    rw [hred, Int.add_mul_emod_self_left, h9]
    -- Compute (3 * p2) % 9 using a % 6 and b % 6!
    have hma := two_pow_mod_nine a
    have hmb := two_pow_mod_nine b
    have hmba := two_pow_mod_nine (b - a)
    have hsa := neg_one_pow_eq a
    have hsab := neg_one_pow_eq (a + b)
    have hda : (2 : ℤ) ^ a = 9 * ((2 : ℤ) ^ a / 9) + (2 : ℤ) ^ a % 9 :=
      (Int.mul_ediv_add_emod _ 9).symm
    have hdb : (2 : ℤ) ^ b = 9 * ((2 : ℤ) ^ b / 9) + (2 : ℤ) ^ b % 9 :=
      (Int.mul_ediv_add_emod _ 9).symm
    have hdba : (2 : ℤ) ^ (b - a) = 9 * ((2 : ℤ) ^ (b - a) / 9) + (2 : ℤ) ^ (b - a) % 9 :=
      (Int.mul_ediv_add_emod _ 9).symm
    have hmod9 : (3 * p2) % 9 =
        ((-1 : ℤ) ^ (a + b) * (2 * (4 * ((2 : ℤ) ^ b % 9 + (2 : ℤ) ^ a % 9) + 6 -
          (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) % 9 - 2)))) % 9 := by
      rw [hp2]
      conv_lhs => rw [hda, hdb, hdba]
      have hdiff : (-1 : ℤ) ^ (a + b) *
          (2 * (4 * (9 * ((2 : ℤ) ^ b / 9) + (2 : ℤ) ^ b % 9 +
            (9 * ((2 : ℤ) ^ a / 9) + (2 : ℤ) ^ a % 9)) + 6 -
            (-1 : ℤ) ^ a * (9 * ((2 : ℤ) ^ (b - a) / 9) + (2 : ℤ) ^ (b - a) % 9 - 2))) =
          (-1 : ℤ) ^ (a + b) * (2 * (4 * ((2 : ℤ) ^ b % 9 + (2 : ℤ) ^ a % 9) + 6 -
            (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) % 9 - 2))) +
          9 * ((-1 : ℤ) ^ (a + b) * (8 * ((2 : ℤ) ^ b / 9 + (2 : ℤ) ^ a / 9) -
            2 * (-1 : ℤ) ^ a * ((2 : ℤ) ^ (b - a) / 9))) := by ring
      rw [hdiff, Int.add_mul_emod_self_left]
    rw [hp2mod, hmod9, hsab, hsa]
    let m9 : ℕ → ℤ := fun r =>
      match r with
      | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 7 | _ => 5
    have hma' : (2 : ℤ) ^ a % 9 = m9 (a % 6) := hma
    have hmb' : (2 : ℤ) ^ b % 9 = m9 (b % 6) := hmb
    have hmba' : (2 : ℤ) ^ (b - a) % 9 = m9 ((b % 6 + 6 - a % 6) % 6) := by
      rwa [show (b - a) % 6 = (b % 6 + 6 - a % 6) % 6 from by omega] at hmba
    have hap : a % 2 = (a % 6) % 2 := by omega
    have habp : (a + b) % 2 = (a % 6 + b % 6) % 2 := by omega
    have hbp : b % 2 = (b % 6) % 2 := by omega
    rw [hma', hmb', hmba', hap, habp]
    unfold mod27TwoBit
    rw [hbp]
    have hfin : ∀ u v : ℕ, u < 6 → v < 6 →
        9 * (((if (u + v) % 2 = 0 then (1 : ℤ) else -1) *
          (2 * (4 * (m9 v + m9 u) + 6 -
            (if u % 2 = 0 then 1 else -1) * (m9 ((v + 6 - u) % 6) - 2)))) % 9 / 3) =
        match u, v % 2 with
        | 0, 0 => 9
        | 1, 0 => 9
        | 1, _ => 18
        | 2, 0 => 18
        | 3, _ => 9
        | 5, 0 => 9
        | _, _ => 0 := by
      intro u v hu hv
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 from by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 from by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [m9]
    exact hfin (a % 6) (b % 6) (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega))
  have hge3 : ∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (27 : ℤ) ∣ seqA n ∧ seqA n % 27 = 0 := by
    intro n hn hs
    have hd : (27 : ℤ) ∣ seqA n :=
      dvd_trans
        (by simpa only [show (3 : ℤ) ^ 3 = 27 from by norm_num] using pow_dvd_pow (3 : ℤ) hs)
        (three_pow_popcount_dvd_seqA n hn).1
    exact ⟨hd, Int.emod_eq_zero_of_dvd hd⟩
  exact ⟨ha1, hpow, htwo, hge3⟩

/-- Exact characterization of `27 | a(2^a + 2^b + 1)` on the two-bit stratum (`0 <= a < b`),
separating exact `3`-adic valuation `v_3 = 2` from `v_3 >= 3`: `27` divides `a(2^a + 2^b + 1)`
if and only if `a % 6 = 4` or `(a % 6 in {0, 2, 5} /\ b % 2 = 1)`. -/
theorem twenty_seven_dvd_seqA_two_bit_iff (a b : ℕ) (hab : a < b) :
    (27 : ℤ) ∣ seqA (2 ^ a + 2 ^ b + 1) ↔
      a % 6 = 4 ∨ ((a % 6 = 0 ∨ a % 6 = 2 ∨ a % 6 = 5) ∧ b % 2 = 1) := by
  rw [Int.dvd_iff_emod_eq_zero, seqA_mod_27_classification.2.2.1 a b hab]
  unfold mod27TwoBit
  rcases (show a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 from
    by omega) with ha | ha | ha | ha | ha | ha <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 from by omega) with hb | hb <;>
    (rw [ha, hb]; norm_num)

/-- Complete zero-exception all-index modulo-`27` classification of the series reversion `r(n)` of
OEIS A372536:
* `r(1) % 27 = 1`;
* `r(2^j + 1) % 27 = mod27Pow2 (j + 5)` (shifted period `6`: `[21, 6, 12, 15, 3, 24][j % 6]`) for
  every `j >= 0`;
* `r(2^b + 2) % 27 = if b % 2 = 1 then 9 else 0` for every `b >= 1`;
* `r(2^a + 2^b + 1) % 27 = mod27TwoBit (a - 1) (b - 1)` (exact halving shift) for all `1 <= a < b`;
* `27 | r(n)` (so `r(n) % 27 = 0`) for every `n >= 1` with `3 <= popcount(n - 1)`. -/
theorem seqR_mod_27_classification :
    seqR 1 % 27 = 1 ∧
      (∀ j : ℕ, seqR (2 ^ j + 1) % 27 = mod27Pow2 (j + 5)) ∧
      (∀ b : ℕ, 1 ≤ b → seqR (2 ^ b + 2) % 27 = if b % 2 = 1 then 9 else 0) ∧
      (∀ a b : ℕ, 1 ≤ a → a < b → seqR (2 ^ a + 2 ^ b + 1) % 27 = mod27TwoBit (a - 1) (b - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → 3 ≤ popcount (n - 1) → (27 : ℤ) ∣ seqR n ∧ seqR n % 27 = 0) := by
  refine ⟨by rw [seqR_initial.2.1]; norm_num, fun j => ?_, fun b hb => ?_,
    fun a b ha hab => ?_, fun n hn hs => ?_⟩
  · rcases j with _ | k
    · rw [pow_zero, seqR_initial.2.2.1]; norm_num [mod27Pow2]
    · have hge2 : 2 ≤ 2 ^ (k + 1) + 1 := by linarith [Nat.one_le_pow (k + 1) 2 (by omega)]
      obtain ⟨_, ⟨q, hq⟩⟩ := hannaGenCoeff_mod_cube 3 (2 ^ (k + 1) + 1) hge2
      have h1 := hannaPoly_and_rev_coeff_one.2.2.1 (k + 1)
      have h2 := hannaRevPoly_coeff_two.2.2.1 (k + 1) (by omega)
      have heq : seqR (2 ^ (k + 1) + 1) =
          3 * (4 * (2 : ℤ) ^ k + 6 + (-1 : ℤ) ^ k) + 27 * q := by
        have h2p : (2 : ℤ) ^ (k + 1 + 1) = 4 * (2 : ℤ) ^ k := by rw [pow_succ', pow_succ']; ring
        have hmp : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
        change hannaRevCoeff 3 (2 ^ (k + 1) + 1) = _
        linarith
      have hmod : (k + 1 + 5) % 6 = k % 6 := by omega
      have hmk := two_pow_mod_nine k
      have hsk := neg_one_pow_eq k
      have hdk : (2 : ℤ) ^ k = 9 * ((2 : ℤ) ^ k / 9) + (2 : ℤ) ^ k % 9 :=
        (Int.mul_ediv_add_emod _ 9).symm
      rw [heq, Int.add_mul_emod_self_left, hdk, hsk]
      unfold mod27Pow2
      rw [hmod]
      rcases (show k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 from
        by omega) with h | h | h | h | h | h
      · have hp : k % 2 = 0 := by omega
        simp only [h, hp, if_true] at hmk ⊢; rw [hmk]; omega
      · have hp : k % 2 ≠ 0 := by omega
        simp only [h, hp, if_false] at hmk ⊢; rw [hmk]; omega
      · have hp : k % 2 = 0 := by omega
        simp only [h, hp, if_true] at hmk ⊢; rw [hmk]; omega
      · have hp : k % 2 ≠ 0 := by omega
        simp only [h, hp, if_false] at hmk ⊢; rw [hmk]; omega
      · have hp : k % 2 = 0 := by omega
        simp only [h, hp, if_true] at hmk ⊢; rw [hmk]; omega
      · have hp : k % 2 ≠ 0 := by omega
        simp only [h, hp, if_false] at hmk ⊢; rw [hmk]; omega
  · have hge2 : 2 ≤ 2 ^ b + 2 := by linarith [Nat.one_le_pow b 2 (by omega)]
    obtain ⟨_, ⟨q, hq⟩⟩ := hannaGenCoeff_mod_cube 3 (2 ^ b + 2) hge2
    have h1 : (hannaRevPoly (2 ^ b + 2)).coeff 1 = 0 := by
      rw [show 2 ^ b + 2 = (1 + 2 ^ b) + 1 from by omega]
      exact hannaPoly_and_rev_coeff_one.2.2.2 (1 + 2 ^ b) (fun j hj => by
        have hs2 : popcount (2 ^ 0 + 2 ^ b) = 2 := (popcount_small_iff _).2.2.mpr ⟨0, b, hb, rfl⟩
        have hs1 : popcount (2 ^ j) = 1 := (popcount_small_iff _).2.1.mpr ⟨j, rfl⟩
        rw [pow_zero, hj] at hs2; omega)
    have h2 := hannaRevPoly_coeff_two.2.2.2.1 b hb
    have heq : seqR (2 ^ b + 2) = 9 * ((-1 : ℤ) ^ b * (2 * (2 : ℤ) ^ b + 4)) + 27 * q := by
      rw [pow_succ'] at h2
      change hannaRevCoeff 3 (2 ^ b + 2) = _
      linarith
    have hmb := two_pow_mod_three b
    have hsb := neg_one_pow_eq b
    have hdb : (2 : ℤ) ^ b = 3 * ((2 : ℤ) ^ b / 3) + (2 : ℤ) ^ b % 3 :=
      (Int.mul_ediv_add_emod _ 3).symm
    rw [heq, Int.add_mul_emod_self_left, hdb, hmb, hsb]
    rcases (show b % 2 = 0 ∨ b % 2 = 1 from by omega) with hp | hp <;>
      simp only [hp, if_true, if_false, Nat.one_ne_zero] <;> omega
  · have hge2 : 2 ≤ 2 ^ a + 2 ^ b + 1 := by
      linarith [Nat.one_le_pow a 2 (by omega), Nat.one_le_pow b 2 (by omega)]
    have hge2' : 2 ≤ 2 ^ (a - 1) + 2 ^ (b - 1) + 1 := by
      linarith [Nat.one_le_pow (a - 1) 2 (by omega), Nat.one_le_pow (b - 1) 2 (by omega)]
    obtain ⟨_, ⟨qR, hqR⟩⟩ := hannaGenCoeff_mod_cube 3 (2 ^ a + 2 ^ b + 1) hge2
    obtain ⟨⟨qA, hqA⟩, _⟩ := hannaGenCoeff_mod_cube 3 (2 ^ (a - 1) + 2 ^ (b - 1) + 1) hge2'
    have h1R : (hannaRevPoly (2 ^ a + 2 ^ b + 1)).coeff 1 = 0 :=
      hannaPoly_and_rev_coeff_one.2.2.2 (2 ^ a + 2 ^ b) (fun j hj => by
        have hs2 : popcount (2 ^ a + 2 ^ b) = 2 := (popcount_small_iff _).2.2.mpr ⟨a, b, hab, rfl⟩
        have hs1 : popcount (2 ^ j) = 1 := (popcount_small_iff _).2.1.mpr ⟨j, rfl⟩
        rw [hj] at hs2; omega)
    have h1A : (hannaPoly (2 ^ (a - 1) + 2 ^ (b - 1) + 1)).coeff 1 = 0 :=
      hannaPoly_and_rev_coeff_one.2.1 (2 ^ (a - 1) + 2 ^ (b - 1)) (fun j hj => by
        have hs2 : popcount (2 ^ (a - 1) + 2 ^ (b - 1)) = 2 :=
          (popcount_small_iff _).2.2.mpr ⟨a - 1, b - 1, by omega, rfl⟩
        have hs1 : popcount (2 ^ j) = 1 := (popcount_small_iff _).2.1.mpr ⟨j, rfl⟩
        rw [hj] at hs2; omega)
    have h2eq := hannaRevPoly_coeff_two.2.2.2.2.1 a b ha hab
    have hdiff : seqR (2 ^ a + 2 ^ b + 1) =
        seqA (2 ^ (a - 1) + 2 ^ (b - 1) + 1) + 27 * (qR - qA) := by
      change hannaRevCoeff 3 (2 ^ a + 2 ^ b + 1) =
        hannaGenCoeff 3 (2 ^ (a - 1) + 2 ^ (b - 1) + 1) + 27 * (qR - qA)
      linarith
    rw [hdiff, Int.add_mul_emod_self_left,
      seqA_mod_27_classification.2.2.1 (a - 1) (b - 1) (by omega)]
  · have hd : (27 : ℤ) ∣ seqR n :=
      dvd_trans
        (by simpa only [show (3 : ℤ) ^ 3 = 27 from by norm_num] using pow_dvd_pow (3 : ℤ) hs)
        (three_pow_popcount_dvd_seqA n hn).2
    exact ⟨hd, Int.emod_eq_zero_of_dvd hd⟩

-- 2-Automaticity of (a(m + 1) mod 27)_{m >= 0}
private lemma mod27AutoLoop_congr :
    ∀ {f1 f2 m : ℕ}, m ≤ f1 → m ≤ f2 → ∀ st : ℕ,
      mod27AutoLoop mod27AutoStep f1 m st = mod27AutoLoop mod27AutoStep f2 m st
  | 0, f2, m, h1, _, st => by
    rw [Nat.eq_zero_of_le_zero h1]
    rcases f2 with _ | k
    · rfl
    · rfl
  | _ + 1, 0, m, h1, h2, st => (mod27AutoLoop_congr h2 h1 st).symm
  | k1 + 1, k2 + 1, m, h1, h2, st => by
    by_cases hm0 : m = 0
    · simp only [mod27AutoLoop, hm0, if_true]
    · simp only [mod27AutoLoop, hm0, if_false]
      exact mod27AutoLoop_congr (by omega) (by omega) _

private lemma mod27AutoLoop_step {m : ℕ} (hm : 1 ≤ m) (st : ℕ) :
    mod27AutoLoop mod27AutoStep m m st =
      mod27AutoLoop mod27AutoStep (m / 2) (m / 2) (mod27AutoStep st (m % 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [mod27AutoLoop, Nat.add_one_ne_zero, if_false]
  exact mod27AutoLoop_congr (by omega) (le_refl _) _

private lemma mod27AutoLoop_sink18 :
    ∀ m : ℕ, mod27AutoLoop mod27AutoStep m m 18 = 18 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · rw [mod27AutoLoop_step (by omega)]
      have hst : mod27AutoStep 18 (m % 2) = 18 := by
        unfold mod27AutoStep
        rcases (show m % 2 = 0 ∨ m % 2 = 1 from by omega) with h | h <;> simp only [h] <;> norm_num
      rw [hst, ih (m / 2) (by omega)]

private lemma mod27AutoLoop_two (st : ℕ) (hst : 18 ≤ st) :
    ∀ m : ℕ, mod27AutoLoop mod27AutoStep m m st = if m = 0 then st else 18 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · rw [mod27AutoLoop_step (by omega), if_neg hm0]
      rcases (show m % 2 = 0 ∨ m % 2 = 1 from by omega) with hp | hp
      · have hs : mod27AutoStep st 0 = st := by
          unfold mod27AutoStep
          simp only [if_neg (by omega : ¬ st < 6), if_neg (by omega : ¬ st < 18), if_true]
        rw [hp, hs, ih (m / 2) (by omega), if_neg (by omega)]
      · have hs : mod27AutoStep st 1 = 18 := by
          unfold mod27AutoStep
          simp only [if_neg (by omega : ¬ st < 6), if_neg (by omega : ¬ st < 18),
            if_false, Nat.one_ne_zero]
        rw [hp, hs, mod27AutoLoop_sink18]

private lemma mod27AutoLoop_one :
    ∀ m a pos : ℕ,
      let st := 6 + 2 * (a % 6) + pos % 2
      mod27AutoOutput (mod27AutoLoop mod27AutoStep m m st) =
        if m = 0 then mod27Pow2 a
        else if popcount m = 1 then
          (Finset.range (m + 1)).sum
            (fun d => if m = 2 ^ d then mod27TwoBit a (pos + d) else 0)
        else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a pos
    let st := 6 + 2 * (a % 6) + pos % 2
    have hst6 : ¬ st < 6 := by omega
    have hst18 : st < 18 := by omega
    have hdiv : (st - 6) / 2 = a % 6 := by omega
    have hmod : (st - 6) % 2 = pos % 2 := by omega
    by_cases hm0 : m = 0
    · subst hm0
      change mod27AutoOutput st = _
      simp only [if_true, mod27AutoOutput, if_neg hst6, if_pos hst18, hdiv]
      unfold mod27Pow2
      rw [Nat.mod_mod]
    · change mod27AutoOutput (mod27AutoLoop mod27AutoStep m m st) = _
      rw [mod27AutoLoop_step (by omega), if_neg hm0]
      rcases (show m % 2 = 0 ∨ m % 2 = 1 from by omega) with hp | hp
      · have hstep : mod27AutoStep st 0 = 6 + 2 * (a % 6) + (pos + 1) % 2 := by
          unfold mod27AutoStep
          simp only [if_neg hst6, if_pos hst18, hdiv, hmod, if_true]
          omega
        have hpc : popcount m = popcount (m / 2) := by
          conv_lhs => rw [show m = 2 * (m / 2) from by omega, popcount_properties.2.1]
        rw [hp, hstep, ih (m / 2) (by omega) a (pos + 1), if_neg (by omega), hpc]
        by_cases hs1 : popcount (m / 2) = 1
        · rw [if_pos hs1, if_pos hs1]
          obtain ⟨k, hk⟩ := (popcount_small_iff (m / 2)).2.1.mp hs1
          have hm2 : m = 2 ^ (k + 1) := by rw [pow_succ']; omega
          have hklt : k < m / 2 + 1 := by linarith [Nat.lt_two_pow_self (n := k)]
          have hk1lt : k + 1 < m + 1 := by linarith [Nat.lt_two_pow_self (n := k + 1)]
          rw [Finset.sum_eq_single k, Finset.sum_eq_single (k + 1), if_pos hk, if_pos hm2,
            show pos + 1 + k = pos + (k + 1) from by omega]
          · intro d _ hne
            rw [if_neg (fun h => hne (Nat.pow_right_injective (by omega : 1 < 2)
              (h.symm.trans hm2)))]
          · intro hn; exact absurd (Finset.mem_range.mpr hk1lt) hn
          · intro d _ hne
            rw [if_neg (fun h => hne (Nat.pow_right_injective (by omega : 1 < 2)
              (h.symm.trans hk)))]
          · intro hn; exact absurd (Finset.mem_range.mpr hklt) hn
        · rw [if_neg hs1, if_neg hs1]
      · let st' := mod27AutoStep st 1
        have hst' : 18 ≤ st' ∧ mod27AutoOutput st' = mod27TwoBit a pos := by
          unfold st' mod27AutoStep mod27AutoOutput mod27TwoBit
          simp only [if_neg hst6, if_pos hst18, hdiv, hmod, if_false, Nat.one_ne_zero]
          rcases (show a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 from
            by omega) with ha | ha | ha | ha | ha | ha <;>
            rcases (show pos % 2 = 0 ∨ pos % 2 = 1 from by omega) with hpo | hpo <;>
            simp only [ha, hpo] <;> norm_num
        rw [hp, mod27AutoLoop_two st' hst'.1]
        by_cases hq0 : m / 2 = 0
        · have hm1 : m = 1 := by omega
          subst hm1
          simp only [if_true, show popcount 1 = 1 from rfl, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
            OfNat.one_ne_ofNat, if_false, add_zero, zero_add]
          exact hst'.2
        · have hs2 : popcount m ≠ 1 := by
            have hge1 : 1 ≤ popcount (m / 2) := popcount_properties.2.2.2.2.2.2 (m / 2) (by omega)
            rw [show m = 2 * (m / 2) + 1 from by omega, popcount_properties.2.2.1]
            omega
          rw [if_neg hq0, if_neg hs2]
          rfl

/-- Explicit `2`-automaticity of OEIS A372536 modulo `27`: for every `m >= 0`, the `21`-state
least-significant-bit-first deterministic finite `2`-automaton `mod27AutoRun` computes
`a(m + 1) % 27` exactly. -/
theorem seqA_mod_27_eq_mod27AutoRun (m : ℕ) :
    seqA (m + 1) % 27 = mod27AutoRun m := by
  obtain ⟨ha1, hpow, htwo, hge3⟩ := seqA_mod_27_classification
  have hzero : ∀ x pos : ℕ,
      mod27AutoOutput (mod27AutoLoop mod27AutoStep x x (pos % 6)) =
        seqA (2 ^ pos * x + 1) % 27 := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro pos
      by_cases hx0 : x = 0
      · subst hx0
        simp only [Nat.mul_zero, zero_add, ha1]
        have hlt : pos % 6 < 6 := Nat.mod_lt pos (by omega)
        change mod27AutoOutput (pos % 6) = 1
        simp only [mod27AutoOutput, if_pos hlt]
      · rw [mod27AutoLoop_step (by omega)]
        have hlt6 : pos % 6 < 6 := Nat.mod_lt pos (by omega)
        rcases (show x % 2 = 0 ∨ x % 2 = 1 from by omega) with hp | hp
        · have hstep : mod27AutoStep (pos % 6) 0 = (pos + 1) % 6 := by
            unfold mod27AutoStep
            simp only [if_pos hlt6, if_true]
            omega
          rw [hp, hstep, ih (x / 2) (by omega) (pos + 1),
            show 2 ^ (pos + 1) * (x / 2) = 2 ^ pos * x from by
              rw [pow_succ, mul_assoc, show 2 * (x / 2) = x from by omega]]
        · have hstep : mod27AutoStep (pos % 6) 1 = 6 + 2 * (pos % 6) + (pos + 1) % 2 := by
            unfold mod27AutoStep
            simp only [if_pos hlt6, if_false, Nat.one_ne_zero]
            omega
          rw [hp, hstep, mod27AutoLoop_one (x / 2) pos (pos + 1)]
          let q := x / 2
          have hxq : x = 2 * q + 1 := by omega
          by_cases hq0 : q = 0
          · rw [if_pos hq0, hxq, hq0, Nat.mul_zero, zero_add, mul_one, hpow pos]
          · rw [if_neg hq0]
            by_cases hq1 : popcount q = 1
            · rw [if_pos hq1]
              obtain ⟨d, hd⟩ := (popcount_small_iff q).2.1.mp hq1
              have hdlt : d < q + 1 := by linarith [Nat.lt_two_pow_self (n := d)]
              rw [Finset.sum_eq_single d, if_pos hd, hxq, hd,
                show 2 ^ pos * (2 * 2 ^ d + 1) = 2 ^ pos + 2 ^ (pos + 1 + d) from by
                  rw [show pos + 1 + d = pos + (d + 1) from by omega, pow_add, pow_succ']; ring,
                htwo pos (pos + 1 + d) (by omega)]
              · intro i _ hne
                rw [if_neg (fun h => hne (Nat.pow_right_injective (by omega : 1 < 2)
                  (h.symm.trans hd)))]
              · intro hn; exact absurd (Finset.mem_range.mpr hdlt) hn
            · rw [if_neg hq1]
              have hq2 : 2 ≤ popcount q := by
                have := popcount_properties.2.2.2.2.2.2 q (by omega); omega
              have hpc3 : 3 ≤ popcount (2 ^ pos * x) := by
                have hmul : ∀ p y : ℕ, popcount (2 ^ p * y) = popcount y := by
                  intro p
                  induction p with
                  | zero => intro y; simp only [pow_zero, one_mul]
                  | succ r ihr =>
                    intro y
                    rw [pow_succ', mul_assoc, popcount_properties.2.1, ihr]
                rw [hmul, hxq, popcount_properties.2.2.1]
                omega
              exact (hge3 (2 ^ pos * x + 1) (by omega)
                (by simpa only [Nat.add_sub_cancel] using hpc3)).2.symm
  have h0 := hzero m 0
  simp only [Nat.zero_mod, pow_zero, one_mul] at h0
  exact h0.symm

/-- Combined resolution of OEIS A372536: unique existence of the generating function `A` satisfying
`A(A^2 / (1 + 3 * A)^2) = X * A`, universal binary Hamming-weight divisibility
`3^(popcount(n - 1)) | a(n)`, Paul D. Hanna's Conjecture (1) (`3 | a(n)` for `n >= 2`),
Paul D. Hanna's Conjecture (2) together with its sharp all-index modulo-`9` `iff` converse, and
the complete all-index modulo-`27` classification and `2`-automaticity of `a(n)`. -/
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
      (∀ m : ℕ, seqA (m + 1) % 27 = mod27AutoRun m) :=
  ⟨exists_unique_isHannaSeries 3,
    fun n hn => (three_pow_popcount_dvd_seqA n hn).1,
    hanna_conjecture_one.1,
    hanna_conjecture_two,
    seqA_mod_nine_classification.1,
    seqA_mod_nine_classification.2.1,
    seqA_mod_27_classification.2.1,
    seqA_mod_27_classification.2.2.1,
    fun n hn hs => (seqA_mod_27_classification.2.2.2 n hn hs).1,
    seqA_mod_27_eq_mod27AutoRun⟩

end OeisA372536

end
