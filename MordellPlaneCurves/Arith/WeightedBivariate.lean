import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MordellPlaneCurves.Arith.WittModelSpecs

/-!
# Weighted Bivariate Algebra, Shift Homomorphism, and Jacobian Bracket

Reading edition of project 11:
- `P.M51297` (lines 1–176): weighted degree calculus for `WeightedDegLe` (`w476273`),
  including multiplication, addition, subtraction, derivatives, monic division/remainder, and
  the bundled specification `weightedDegCalculus_holds` (`w863053`).
- `P.M14169` (lines 1–71): weighted shift ring homomorphism `weightedShiftHom` (`w109559`) and
  factorization preservation `weightedDegFactor_holds` (`w202688`).
- `P.M01870` (lines 1–273): derivation identities for `coeffDeriv` (`w950630`) and
  `jacobianBracket` (`w780761`), characteristic-`p` fraction-field reduction, and
  `jacobianBracket_nonvanishing` (`w469013`).
- `P.M31080` (lines 1–110): invariant propagation for `WittLiftCongruence` (`w660772`) under
  `jacobianBracket`, left multiplication, addition, and base case `wittLiftCongruence_one` (`w847891`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

/-! ### Weighted Degree Calculus on `K[X][X]` (`P.M51297`) -/

-- Project 11 · P.M51297 · lines 7–168
section WeightedDegLeCalculus

variable {K : Type} [Field K] {a : ℕ}

/-- Coefficient `i` of `coeffDeriv u` is `derivative (u.coeff i)`. (`w938222`, `w249395`) -/
theorem coeff_coeffDeriv (u : K[X][X]) (i : ℕ) :
    (coeffDeriv u).coeff i = derivative (u.coeff i) := by
  classical
  rw [coeffDeriv, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

namespace WeightedDegLe

/-- The zero polynomial satisfies every weighted degree bound. (`w476273.v665726`) -/
theorem zero (n : ℤ) : WeightedDegLe a n (0 : K[X][X]) := by
  intro i h
  simp at h

/-- Weighted degree bounds add under multiplication. (`w476273.mul`) -/
theorem mul {n m : ℤ} {u v : K[X][X]} (hu : WeightedDegLe a n u) (hv : WeightedDegLe a m v) :
    WeightedDegLe a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2 ≠ 0 →
      ((u.coeff y.1 * v.coeff y.2).natDegree + a * k : ℤ) ≤ n + m := by
    intro y hy hy0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 := hu y.1 (left_ne_zero_of_mul hy0)
    have h2 := hv y.2 (right_ne_zero_of_mul hy0)
    have h3 : ((u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
        (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast natDegree_mul_le
    rw [← hy]
    push_cast
    linarith
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k :=
    Int.toNat_of_nonneg
      (by linarith [key x hx hx0, Int.natCast_nonneg (u.coeff x.1 * v.coeff x.2).natDegree])
  have hle := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun y => u.coeff y.1 * v.coeff y.2) (n := (n + m - a * k).toNat) fun y hy => by
      by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
      · simp [hy0]
      · have := key y hy hy0
        zify
        linarith
  zify at hle
  linarith

/-- Weighted degree bounds are preserved under addition. (`w476273.add`) -/
theorem add {n : ℤ} {u v : K[X][X]} (hu : WeightedDegLe a n u) (hv : WeightedDegLe a n v) :
    WeightedDegLe a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact hv i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have h := natDegree_add_le (u.coeff i) (v.coeff i)
  rw [max_def] at h
  split_ifs at h <;> zify at h <;> linarith [hu i h1, hv i h2]

/-- Weighted degree bounds are preserved under negation. (`w476273.v480196`) -/
theorem neg {n : ℤ} {u : K[X][X]} (hu : WeightedDegLe a n u) : WeightedDegLe a n (-u) := by
  intro i hi
  rw [coeff_neg, neg_ne_zero] at hi
  rw [coeff_neg, natDegree_neg]
  exact hu i hi

/-- Weighted degree bounds are preserved under subtraction. (`w476273.v121055`) -/
theorem sub {n : ℤ} {u v : K[X][X]} (hu : WeightedDegLe a n u) (hv : WeightedDegLe a n v) :
    WeightedDegLe a n (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Monotonicity of `WeightedDegLe` in the degree bound. (`w476273.mono`) -/
theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : WeightedDegLe a n u) :
    WeightedDegLe a m u :=
  fun i hi => (hu i hi).trans h

/-- Coefficientwise `t`-differentiation decreases weighted degree by `1`. (`w476273.w395097`) -/
theorem coeffDeriv_le {n : ℤ} {u : K[X][X]} (hu : WeightedDegLe a n u) :
    WeightedDegLe a (n - 1) (coeffDeriv u) := by
  intro i hi
  rw [coeff_coeffDeriv] at hi ⊢
  have hd : (u.coeff i).natDegree ≠ 0 := fun hd => hi (derivative_of_natDegree_zero hd)
  have h1 := hu i fun h => hi (by rw [h, derivative_zero])
  have h2 := natDegree_derivative_lt hd
  zify at h2
  linarith

/-- Univariate `s`-differentiation decreases weighted degree by `a`. (`w476273.w264976`) -/
theorem derivative_le {n : ℤ} {u : K[X][X]} (hu : WeightedDegLe a n u) :
    WeightedDegLe a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have h1 := hu (i + 1) (left_ne_zero_of_mul hi)
  have h2 : (u.coeff (i + 1) * (i + 1)).natDegree ≤ (u.coeff (i + 1)).natDegree :=
    natDegree_mul_le.trans (by rw [← Nat.cast_succ, natDegree_natCast, add_zero])
  zify at h2
  push_cast at h1
  linarith

/-- Multiplying by `C h` (`h ≠ 0`) shifts the weighted degree bound by `h.natDegree`.
(`w476273.w026871`) -/
theorem C_mul_iff {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    WeightedDegLe a (n + h.natDegree) (C h * u) ↔ WeightedDegLe a n u := by
  refine forall_congr' fun i => ?_
  rw [coeff_C_mul, mul_ne_zero_iff, and_iff_right hh]
  refine imp_congr_right fun hi => ?_
  rw [natDegree_mul hh hi]
  push_cast
  constructor <;> intro <;> linarith

/-- Monomial `C (X ^ j) * X ^ e` has weighted degree at most `j + a * e`. (`w476273.w795537`) -/
theorem C_X_pow_mul_X_pow (j e : ℕ) :
    WeightedDegLe a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    simp
  · exact absurd rfl hi

-- w446159
private theorem exists_modByMonic_and_divByMonic {N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : WeightedDegLe a (a * N) G) (k : ℕ) :
    ∀ (n : ℤ) (u : K[X][X]), u.natDegree = k → WeightedDegLe a n u →
      ∃ f r : K[X][X], WeightedDegLe a (n - a * N) f ∧ WeightedDegLe a n r ∧
        r.degree < G.degree ∧ r + G * f = u := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have hNk : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hG0 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hG0 (degree_eq_bot.mp (le_bot_iff.mp (degree_zero (R := K[X]) ▸ hb)))
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with hw_def
  have hw_deg : WeightedDegLe a (n - a * N) w := by
    intro i hi
    rw [hw_def, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have := hu k hlc
      rw [Nat.cast_sub hNk]
      linarith
    · exact absurd rfl hi
  have hrem_deg : WeightedDegLe a n (u - w * G) := hu.sub (by simpa using hw_deg.mul hw)
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, hw_deg, zero _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
      exact hG0
    · linear_combination (-1 : K[X][X]) * hu'
  have hwG_deg : (w * G).degree = u.degree := by
    rw [hG.degree_mul, hw_def, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNk]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hw_def, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left hwG_deg.symm hu0 hlead
  obtain ⟨f, r, hf, hr, hrd, he⟩ :=
    ih _ (hk ▸ natDegree_lt_natDegree hu' hlt) n (u - w * G) rfl hrem_deg
  exact ⟨f + w, r, hf.add hw_deg, hr, hrd, by linear_combination he⟩

/-- Weighted degree bounds for remainder and quotient under division by a monic weighted-bounded
polynomial `G`. (`w476273.w925325`) -/
theorem modByMonic_and_divByMonic {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : WeightedDegLe a (a * N) G) (hu : WeightedDegLe a n u) :
    WeightedDegLe a n (u %ₘ G) ∧ WeightedDegLe a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := exists_modByMonic_and_divByMonic hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end WeightedDegLe

end WeightedDegLeCalculus

-- Project 11 · P.M51297 · lines 170–175
/-- Verification of `WeightedDegCalculusProp`. (`w863053`) -/
theorem weightedDegCalculus_holds : WeightedDegCalculusProp := fun _ _ _ =>
  ⟨fun _ _ _ _ => WeightedDegLe.mul,
    fun _ _ _ hu hv => ⟨hu.add hv, hu.sub hv⟩,
    fun _ _ _ h hu => hu.mono h,
    fun _ _ hu => hu.coeffDeriv_le,
    fun _ _ hu => hu.derivative_le,
    fun _ _ _ _ hG hN hw hu => WeightedDegLe.modByMonic_and_divByMonic hG hN hw hu,
    fun _ _ _ hh => WeightedDegLe.C_mul_iff hh,
    fun j e => WeightedDegLe.C_X_pow_mul_X_pow j e⟩

/-! ### Weighted Shift Homomorphism and Factor Bounds (`P.M14169`) -/

-- Project 11 · P.M14169 · lines 9–69
section WeightedShift

variable {K : Type} [Field K]

/-- Ring homomorphism sending `(t, s) ↦ (t, t * s^a)` on `K[X][X]`, turning weighted degree into
`natDegree`. (`w109559`) -/
def weightedShiftHom (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

-- w343365
private theorem coeff_weightedShiftHom_coeff (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((weightedShiftHom a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : weightedShiftHom a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [weightedShiftHom, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow,
        ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

-- w705764
private theorem natDegree_weightedShiftHom_le {a n : ℕ} {u : K[X][X]}
    (hu : WeightedDegLe a (n : ℤ) u) :
    (weightedShiftHom a u).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  ext i
  rw [coeff_weightedShiftHom_coeff, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

-- w987950
private theorem weighted_le_natDegree_weightedShiftHom {a i : ℕ} {u : K[X][X]}
    (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (weightedShiftHom a u).natDegree ∧ weightedShiftHom a u ≠ 0 := by
  have h : (weightedShiftHom a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => by
    have := congrArg (coeff · i) h
    simp only [coeff_weightedShiftHom_coeff, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      coeff_zero] at this
    exact leadingCoeff_ne_zero.mpr hc this
  exact ⟨le_natDegree_of_ne_zero h, fun h0 => h (by rw [h0, coeff_zero])⟩

-- w898030
private theorem weightedDegLe_of_natDegree_weightedShiftHom {a : ℕ} {u : K[X][X]}
    (h : (weightedShiftHom a u).natDegree ≤ a * u.natDegree) :
    WeightedDegLe a (a * u.natDegree : ℕ) u :=
  fun i hi => by exact_mod_cast (weighted_le_natDegree_weightedShiftHom hi).1.trans h

end WeightedShift

/-- Verification of `WeightedDegFactorProp`. (`w202688`) -/
theorem weightedDegFactor_holds : WeightedDegFactorProp := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have hdeg := natDegree_weightedShiftHom_le hw
  have l₁ := weighted_le_natDegree_weightedShiftHom (a := a) (h₁.coeff_natDegree ▸ one_ne_zero)
  have l₂ := weighted_le_natDegree_weightedShiftHom (a := a) (h₂.coeff_natDegree ▸ one_ne_zero)
  rw [h₁.coeff_natDegree, natDegree_one, zero_add] at l₁
  rw [h₂.coeff_natDegree, natDegree_one, zero_add] at l₂
  rw [← hN, hG, h₁.natDegree_mul h₂, map_mul, natDegree_mul l₁.2 l₂.2, mul_add] at hdeg
  exact ⟨weightedDegLe_of_natDegree_weightedShiftHom (by omega),
    weightedDegLe_of_natDegree_weightedShiftHom (by omega)⟩

/-! ### Jacobian Bracket Calculus and Characteristic-`p` Nonvanishing (`P.M01870`, `P.M31080`) -/

-- Project 11 · P.M01870 · lines 7–72 · P.M31080 · lines 10–55
section BracketCalculus

variable {K : Type} [Field K]

-- w837067
private theorem coeffDeriv_sub (u v : K[X][X]) :
    coeffDeriv (u - v) = coeffDeriv u - coeffDeriv v :=
  Polynomial.ext fun n => by simp only [coeff_coeffDeriv, coeff_sub, derivative_sub]

/-- Leibniz rule for `coeffDeriv`. (`w216010`) -/
theorem coeffDeriv_mul (u v : K[X][X]) :
    coeffDeriv (u * v) = coeffDeriv u * v + u * coeffDeriv v := by
  ext1 n
  simp only [coeff_coeffDeriv, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

/-- `coeffDeriv` on constant polynomials in `K[X][X]`. (`w264608`) -/
theorem coeffDeriv_C (f : K[X]) : coeffDeriv (C f) = C (derivative f) := by
  ext1 n
  rw [coeff_coeffDeriv, coeff_C, coeff_C]
  split_ifs <;> simp

-- w302594
private def jacobianBracketHom (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (jacobianBracket G) fun u v => by
    have : coeffDeriv (u + v) = coeffDeriv u + coeffDeriv v := by
      ext1 n; simp only [coeff_coeffDeriv, coeff_add, derivative_add]
    simp only [jacobianBracket, this, derivative_add]
    ring

-- w254687
private theorem jacobianBracket_sub (G u v : K[X][X]) :
    jacobianBracket G (u - v) = jacobianBracket G u - jacobianBracket G v := by
  simp only [jacobianBracket, coeffDeriv_sub, derivative_sub]
  ring

/-- Leibniz rule for `jacobianBracket G`. (`w953184`) -/
theorem jacobianBracket_mul (G u v : K[X][X]) :
    jacobianBracket G (u * v) = jacobianBracket G u * v + u * jacobianBracket G v := by
  simp only [jacobianBracket, coeffDeriv_mul, derivative_mul]
  ring

/-- `jacobianBracket G G = 0`. (`w545394`) -/
theorem jacobianBracket_self (G : K[X][X]) : jacobianBracket G G = 0 := by
  rw [jacobianBracket]
  ring

/-- `jacobianBracket G (C f) = derivative G * C (derivative f)`. (`w886955`) -/
theorem jacobianBracket_C (G : K[X][X]) (f : K[X]) :
    jacobianBracket G (C f) = derivative G * C (derivative f) := by
  simp only [jacobianBracket, coeffDeriv_C, derivative_C, mul_zero, sub_zero]

/-- Power rule for `jacobianBracket G`. (`w524457`, `w076264`) -/
theorem jacobianBracket_pow (G u : K[X][X]) (n : ℕ) :
    jacobianBracket G (u ^ n) = n * u ^ (n - 1) * jacobianBracket G u := by
  induction n with
  | zero =>
    have h : coeffDeriv (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [coeff_coeffDeriv, coeff_one]; split_ifs <;> simp
    simp [jacobianBracket, h]
  | succ n ih =>
    rw [pow_succ, jacobianBracket_mul, ih]
    cases n <;> simp [pow_succ]
    ring

/-- In characteristic `p`, `jacobianBracket G (u ^ p) = 0`. (`w241196`) -/
theorem jacobianBracket_pow_char (p : ℕ) [CharP K p] (G u : K[X][X]) :
    jacobianBracket G (u ^ p) = 0 := by
  rw [jacobianBracket_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

/-- `G ∣ w` implies `G ∣ jacobianBracket G w`. (`w679676`, `w952953`) -/
theorem dvd_jacobianBracket {G w : K[X][X]} (h : G ∣ w) :
    G ∣ jacobianBracket G w := by
  obtain ⟨v, rfl⟩ := h
  rw [jacobianBracket_mul, jacobianBracket_self, zero_mul, zero_add]
  exact dvd_mul_right G _

-- w746480
private theorem jacobianBracket_C_mul_X_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    jacobianBracket G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [jacobianBracket_mul, jacobianBracket_C, pow_mul', jacobianBracket_pow_char p]
  ring

end BracketCalculus

-- Project 11 · P.M01870 · lines 74–167
-- w977233
private theorem derivative_ne_X_pow_mul_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {m : K[X]} (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (coeff · (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact ⟨m.natDegree + 1, by zify [hp1]; ring⟩
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

-- w471546
private theorem fraction_basis_reduction {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hdeg : G.natDegree = N)
    (hirr : Irreducible G) (hN : 0 < N) (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let G_F : F[X] := G.map φ
  have hG_F : G_F.Monic := hG.map φ
  have hirr_F : Irreducible G_F := (hG.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible G_F) := ⟨hirr_F⟩
  let L := AdjoinRoot G_F
  let ι : K[X][X] →+* L := (AdjoinRoot.mk G_F).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk G_F (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ hG
  have hι_C : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk G_F ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root G_F
  have hsep : G_F.Separable := (separable_iff_derivative_ne_zero hirr_F).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hminpoly : minpoly F s = G_F :=
    (minpoly.eq_of_irreducible_of_monic hirr_F (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      hG_F).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, hminpoly]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top G_F
  let pb := AdjoinRoot.powerBasis hG_F.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hG.natDegree_map, hdeg]
  have hminpoly_pow : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    hminpoly_pow ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hι_sum : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hι_X : ι X = s := by
      change AdjoinRoot.mk G_F ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, hι_C, hι_X, Algebra.smul_def, pow_mul]
  have hbasis_mul : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [hι_sum]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := hbasis_mul (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, hι_C, hf, sub_self])⟩
  · rw [← hι, hι_sum] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have hι_R' : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hbasis_mul (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hι_C, ← hf, mul_left_comm, mul_inv_cancel₀ hι_R', mul_one, sub_self]

-- Project 11 · P.M01870 · lines 169–271
/-- If `G ∤ R'`, then `G` does not divide `R' * jacobianBracket G R - R * jacobianBracket G R' -
derivative G * C (X ^ (p - 1)) * R' ^ 2`. (`w469013`) -/
theorem jacobianBracket_nonvanishing {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : CharPModelSpec p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * jacobianBracket G R - R * jacobianBracket G R' - derivative G * cXPowPred p *
      R' ^ 2 := by
  intro hdvd
  have hpp : p.Prime := Fact.out
  have hNpos : 0 < N := by have := hA.two_le; omega
  have hNp : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N hNpos)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd hNpos h1) (by omega)
  have hndvd_g : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have hprimeG : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨hbasis, hind, hinv⟩ :=
    fraction_basis_reduction p hA.monic hA.natDegree_eq hA.irreducible hNpos hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : jacobianBracket G u =
      S ^ p * R' ^ k * (R' * jacobianBracket G R - R * jacobianBracket G R') := by
    rw [hu, show p - 1 = k + 1 by omega, jacobianBracket_mul, jacobianBracket_pow_char p,
      jacobianBracket_mul, jacobianBracket_pow, Nat.add_sub_cancel]
    linear_combination (R * R' ^ k * jacobianBracket G R' * S ^ p) * hcast
  have hdiv_u : G ∣ jacobianBracket G u - derivative G * cXPowPred p * C n ^ p := by
    have e : jacobianBracket G u - derivative G * cXPowPred p * C n ^ p =
        S ^ p * R' ^ k * (R' * jacobianBracket G R - R * jacobianBracket G R' -
          derivative G * cXPowPred p * R' ^ 2) +
          derivative G * cXPowPred p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hdvd _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hbasis u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have hC_u : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have hC_du : G ∣ C (h ^ p) * jacobianBracket G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have hChp : jacobianBracket G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact jacobianBracket_pow_char p G _
    have := dvd_jacobianBracket hC_u
    have hsum := map_sum (jacobianBracketHom G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (jacobianBracketHom G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [jacobianBracketHom, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, jacobianBracket_mul, hsum, hChp, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => jacobianBracket_C_mul_X_pow_mul p G (f' i) i] at this
  have hdiv_g : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (jacobianBracket G u - derivative G * cXPowPred p * C n ^ p) -
          (C (h ^ p) * jacobianBracket G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [cXPowPred, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hdiv_u _) hC_du
  have hdiv_sum := (hprimeG.dvd_or_dvd hdiv_g).resolve_left hndvd_g
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ hdiv_sum) 0 hNpos
  simp only [e, ↓reduceIte] at h0
  exact derivative_ne_X_pow_mul_pow p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

-- Project 11 · P.M31080 · lines 57–108
section CongruencePropagation

/-- `WittLiftCongruence` is preserved under applying the `jacobianBracket` step.
(`w660772.w780761`) -/
theorem WittLiftCongruence.jacobianBracket {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : CharPModelSpec p a N G b c Δ)
    {q qs qt R R' : K[X][X]} (h : WittLiftCongruence p G b c Δ q qs qt R R') :
    WittLiftCongruence p G b c Δ
      (Arith.jacobianBracket G q - derivative G * cXPowPred p * qt +
        coeffDeriv G * X ^ (p - 1) * qs)
      (Arith.jacobianBracket G qs) (Arith.jacobianBracket G qt)
      (Arith.jacobianBracket G R - derivative G * cXPowPred p * R')
      (Arith.jacobianBracket G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : Arith.jacobianBracket G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact jacobianBracket_pow_char p G _
  have hb := jacobianBracket_pow_char p G b
  have hGt := jacobianBracket_pow_char p G (coeffDeriv G)
  have hc : Arith.jacobianBracket G c =
      derivative G * coeffDeriv G ^ p * cXPowPred p - coeffDeriv G * derivative G ^ p * X ^ (p - 1) := by
    simp only [Arith.jacobianBracket, hA.deriv_c, hA.coeffDeriv_c]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.dvd_disc_sub (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (Arith.jacobianBracket G q - derivative G * cXPowPred p * qt +
          coeffDeriv G * X ^ (p - 1) * qs) - b ^ p * c * Arith.jacobianBracket G qs -
          (Arith.jacobianBracket G R - derivative G * cXPowPred p * R') =
        Arith.jacobianBracket G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * cXPowPred p * (C (Δ ^ p) * qt - b ^ p * coeffDeriv G ^ p * qs - R') +
          coeffDeriv G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [jacobianBracket_sub, jacobianBracket_mul, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (dvd_jacobianBracket h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert dvd_jacobianBracket h₂ using 1
    simp only [jacobianBracket_sub, jacobianBracket_mul, hΔ, hb, hGt]; ring

/-- `WittLiftCongruence` is preserved under left multiplication by `w : K[X][X]`.
(`w660772.v731108`) -/
theorem WittLiftCongruence.mul_left {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs qt R R' : K[X][X]} (w : K[X][X]) (h : WittLiftCongruence p G b c Δ q qs qt R R') :
    WittLiftCongruence p G b c Δ (w * q) (w * qs) (w * qt) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

/-- `WittLiftCongruence` is preserved under addition. (`w660772.add`) -/
theorem WittLiftCongruence.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs qt R R' q₂ qs₂ qt₂ R₂ R₂' : K[X][X]} (h : WittLiftCongruence p G b c Δ q qs qt R R')
    (h₂ : WittLiftCongruence p G b c Δ q₂ qs₂ qt₂ R₂ R₂') :
    WittLiftCongruence p G b c Δ (q + q₂) (qs + qs₂) (qt + qt₂) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

/-- Base congruence `WittLiftCongruence p G b c Δ 1 0 0 (C (Δ ^ p)) 0`. (`w847891`) -/
theorem wittLiftCongruence_one {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    WittLiftCongruence p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end CongruencePropagation

end MordellPlaneCurvesReading.Arith
