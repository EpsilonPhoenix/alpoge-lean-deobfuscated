import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic

/-!
# Polynomial approximation for iterated differential operators

Reading edition of project 11, `P.M49405` (lines 10–22), `P.M00387` (lines 10–110),
`P.M17556` (lines 10–42), `P.M08708` (lines 11–264), `P.M31941` (lines 10–65), and
`P.M82995` (lines 9–48), with private house-sum helpers from `P.M66903` (lines 10–198).

Proves `DiffOpPolyApproxProp` (`diff_op_poly_approx`): applying `C.diffOp (ev (C M.R)) δ (2 * δ ^ 4)`
to `ev A / ev (C M.Δ)` yields `ev A' / ev (C M.Δ) ^ (2 * δ ^ 5 + 1)` for a polynomial
`A' : (𝓞 K)[X][X]` satisfying explicit degree and log-house bounds.
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField

section PolyApprox

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

-- Project 11 · P.M49405 · lines 10–22
private def derivCoeff (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  P.sum fun j p => monomial j (derivative p)

private def diffStep (M : IntegralModel K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * derivCoeff A - derivCoeff M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) +
    (c : (𝓞 K)[X][X]) * C (derivative M.R) * C M.Δ * A

private def diffList (M : IntegralModel K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (diffStep M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

private def diffPoly (M : IntegralModel K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  diffList M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

-- Project 11 · P.M00387 · lines 10–53
section Evaluation

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

omit [NumberField K] in
private lemma deriv_algebraMap_ringInt (cm : CurveModel Ω) (ι : K →+* AlgebraicNumbers)
    (a : 𝓞 K) :
    cm.d ((((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact cm.d.map_algebraMap _

omit [NumberField K] in
private lemma deriv_eval₂_poly (cm : CurveModel Ω) (ι : K →+* AlgebraicNumbers)
    (p : (𝓞 K)[X]) :
    cm.d (eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K))
        cm.t p) =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K))
        cm.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      cm.dtEqOne, deriv_algebraMap_ringInt, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero,
      map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma derivCoeff_add (P Q : (𝓞 K)[X][X]) :
    derivCoeff (P + Q) = derivCoeff P + derivCoeff Q := by
  unfold derivCoeff
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma derivCoeff_monomial (n : ℕ) (p : (𝓞 K)[X]) :
    derivCoeff (monomial n p) = monomial n (derivative p) := by
  unfold derivCoeff
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma deriv_evalModel (cm : CurveModel Ω) (ι : K →+* AlgebraicNumbers) (y : Ω)
    (P : (𝓞 K)[X][X]) :
    cm.d (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y P) =
      evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (derivCoeff P) +
        evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (derivative P) * cm.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [evalModel, eval₂_add, map_add, derivCoeff_add] at hP hQ ⊢
    rw [hP, hQ]
    ring
  | monomial n p =>
    rw [derivCoeff_monomial, derivative_monomial]
    simp only [evalModel, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      deriv_eval₂_poly, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma evalModel_C_Delta_ne_zero (M : IntegralModel K δ Λ) (ι : K →+* AlgebraicNumbers)
    (cm : CurveModel Ω) (y : Ω) :
    evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 cm.transcendental
  simpa [evalModel, aeval_def, eval₂_map, RingHom.comp_assoc] using h

-- Project 11 · P.M00387 · lines 65–110
private lemma diffStep_evalModel (M : IntegralModel K δ Λ) (ι : K →+* AlgebraicNumbers)
    (cm : CurveModel Ω) (y : Ω) (hM : M.IsModel ι cm y) (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.R) *
        cm.d (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y A /
          evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ^ (k + 1)) +
      (c : Ω) * cm.d (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.R)) *
        (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y A /
          evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ^ (k + 1)) =
      evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (diffStep M e c k A) /
        evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ^ (k + 2) := by
  classical
  set ev := evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y with hev
  have hD : ev (C M.Δ) ≠ 0 := evalModel_C_Delta_ne_zero M ι cm y
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (derivCoeff M.g) + ev (derivative M.g) * cm.d y = 0 := by
    rw [hev, ← deriv_evalModel, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.derivDiv
  have hB : ev M.B * ev (derivative M.g) = ev (C M.Δ) := by
    have hcongr := congrArg ev hQ
    simp only [hev, evalModel, eval₂_sub, eval₂_mul] at hcongr hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at hcongr
    exact hcongr
  have hdy : ev (C M.Δ) * cm.d y = -(ev M.B * ev (derivCoeff M.g)) := by
    linear_combination ev M.B * h0 - cm.d y * hB
  have hC : ∀ p : (𝓞 K)[X], cm.d (ev (C p)) = ev (C (derivative p)) := by
    intro p
    rw [hev, deriv_evalModel, derivative_C, derivCoeff]
    simp [evalModel, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) cm.t) y P :=
    fun _ => rfl
  have hdy_div : cm.d y = -(ev M.B * ev (derivCoeff M.g)) / ev (C M.Δ) := by
    field_simp
    linear_combination hdy
  have hdA : cm.d (ev A) = ev (derivCoeff A) + ev (derivative A) * cm.d y :=
    deriv_evalModel cm ι y A
  rw [hE (diffStep M e c k A)]
  simp only [diffStep, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, hdA, hdy_div]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

-- Project 11 · P.M17556 · lines 10–42
private lemma diffList_evalModel (M : IntegralModel K δ Λ) (ι : K →+* AlgebraicNumbers)
    (cm : CurveModel Ω) (y : Ω) (hM : M.IsModel ι cm y) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X])
    (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) =>
        (p.1 : Ω) * evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.R) * cm.d u +
          (p.2 : Ω) * cm.d (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.R)) * u)
        (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y A /
          evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ^ (k + 1)) =
      evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (diffList M l A k) /
        evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [diffList]
  | cons p l ih =>
    rw [List.foldl_cons, diffStep_evalModel M ι cm y hM, ih]
    simp only [diffList, List.foldl_cons, List.length_cons,
      show k + 1 + l.length + 1 = k + (l.length + 1) + 1 by omega]

private lemma diffPoly_evalModel (M : IntegralModel K δ Λ) (ι : K →+* AlgebraicNumbers)
    (cm : CurveModel Ω) (y : Ω) (hM : M.IsModel ι cm y) (N m : ℕ) (A : (𝓞 K)[X][X]) :
    cm.diffOp (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.R)) N m
        (evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y A /
          evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ)) =
      evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (diffPoly M N m A) /
        evalModel ((algebraMap AlgebraicNumbers Ω).comp ι) cm.t y (C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := diffList_evalModel M ι cm y hM
    ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end Evaluation

-- Project 11 · P.M66903 · lines 10–198
section HouseBounds

section GenericCoeffSum

variable {R : Type*} [Semiring R] (f : R → ℝ)

private def coeffSum (p : R[X]) : ℝ :=
  ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private lemma coeffSum_eq_sum_subset (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    coeffSum f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private lemma coeffSum_nonneg (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ coeffSum f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private lemma apply_coeff_le_coeffSum (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ coeffSum f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact coeffSum_nonneg hnn p

private lemma coeffSum_zero : coeffSum f (0 : R[X]) = 0 := by
  simp [coeffSum]

private lemma coeffSum_monomial (h0 : f 0 = 0) (n : ℕ) (c : R) :
    coeffSum f (monomial n c) = f c := by
  rw [coeffSum_eq_sum_subset h0 (support_monomial_subset n c), Finset.sum_singleton,
    coeff_monomial_same]

private lemma coeffSum_add_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (p q : R[X]) : coeffSum f (p + q) ≤ coeffSum f p + coeffSum f q := by
  rw [coeffSum_eq_sum_subset h0 (support_add (p := p) (q := q)),
    coeffSum_eq_sum_subset h0 (Finset.subset_union_left (s₂ := q.support)),
    coeffSum_eq_sum_subset h0 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact hadd _ _

private lemma coeffSum_sum_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    {ι : Type*} (s : Finset ι) (g : ι → R[X]) :
    coeffSum f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSum f (g i) :=
  Finset.le_sum_of_subadditive (coeffSum f) coeffSum_zero.le (coeffSum_add_le h0 hadd) s g

private lemma coeffSum_mul_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    coeffSum f (p * q) ≤ coeffSum f p * coeffSum f q := by
  calc coeffSum f (p * q)
      = coeffSum f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, coeffSum f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        coeffSum_sum_le h0 hadd _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coeffSum f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => coeffSum_sum_le h0 hadd _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [coeffSum_monomial h0]; exact hmul _ _
    _ = coeffSum f p * coeffSum f q := by rw [coeffSum, coeffSum, Finset.sum_mul_sum]

private lemma apply_nsmul_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (m : ℕ) (a : R) : f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [hadd (m • a) a]

private lemma coeffSum_derivative_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) :
    coeffSum f (derivative p) ≤ p.natDegree * coeffSum f p := by
  calc coeffSum f (derivative p)
      = coeffSum f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, coeffSum f (C (p.coeff n * n) * X ^ (n - 1)) :=
        coeffSum_sum_le h0 hadd _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, coeffSum_monomial h0, ← nsmul_eq_mul']
        exact (apply_nsmul_le h0 hadd n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * coeffSum f p := by rw [coeffSum, Finset.mul_sum]

end GenericCoeffSum

private def houseSum (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

private def intHouse (a : 𝓞 K) : ℝ := house (a : K)

private lemma intHouse_zero : intHouse (0 : 𝓞 K) = 0 := by
  simp [intHouse, house]

private lemma intHouse_nonneg (a : 𝓞 K) : 0 ≤ intHouse a := house_nonneg _

private lemma intHouse_add_le (a b : 𝓞 K) : intHouse (a + b) ≤ intHouse a + intHouse b := by
  simpa [intHouse] using house_add_le (a : K) b

private lemma intHouse_mul_le (a b : 𝓞 K) : intHouse (a * b) ≤ intHouse a * intHouse b := by
  simpa [intHouse] using house_mul_le (a : K) b

private def polyHouseSum (p : (𝓞 K)[X]) : ℝ := coeffSum intHouse p

private lemma polyHouseSum_zero : polyHouseSum (0 : (𝓞 K)[X]) = 0 := coeffSum_zero

private lemma polyHouseSum_nonneg (p : (𝓞 K)[X]) : 0 ≤ polyHouseSum p :=
  coeffSum_nonneg intHouse_nonneg p

private lemma polyHouseSum_add_le (p q : (𝓞 K)[X]) :
    polyHouseSum (p + q) ≤ polyHouseSum p + polyHouseSum q :=
  coeffSum_add_le intHouse_zero intHouse_add_le p q

private lemma polyHouseSum_mul_le (p q : (𝓞 K)[X]) :
    polyHouseSum (p * q) ≤ polyHouseSum p * polyHouseSum q :=
  coeffSum_mul_le intHouse_zero intHouse_add_le intHouse_mul_le p q

private lemma houseSum_eq_coeffSum (P : (𝓞 K)[X][X]) :
    houseSum P = coeffSum polyHouseSum P := rfl

private lemma houseSum_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ houseSum P :=
  coeffSum_nonneg polyHouseSum_nonneg P

private lemma house_coeff_le_houseSum (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ houseSum P :=
  (apply_coeff_le_coeffSum intHouse_zero intHouse_nonneg (P.coeff i) j).trans
    ((apply_coeff_le_coeffSum polyHouseSum_zero polyHouseSum_nonneg P i).trans_eq
      (houseSum_eq_coeffSum P).symm)

private lemma houseSum_add_le (P Q : (𝓞 K)[X][X]) :
    houseSum (P + Q) ≤ houseSum P + houseSum Q :=
  coeffSum_add_le polyHouseSum_zero polyHouseSum_add_le P Q

private lemma houseSum_mul_le (P Q : (𝓞 K)[X][X]) :
    houseSum (P * Q) ≤ houseSum P * houseSum Q :=
  coeffSum_mul_le polyHouseSum_zero polyHouseSum_add_le polyHouseSum_mul_le P Q

private lemma houseSum_pow_le (P : (𝓞 K)[X][X]) (n : ℕ) :
    houseSum (P ^ n) ≤ max 1 (houseSum P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, houseSum_eq_coeffSum, ← C_1, ← monomial_zero_left,
      coeffSum_monomial polyHouseSum_zero, polyHouseSum, ← C_1, ← monomial_zero_left,
      coeffSum_monomial intHouse_zero, intHouse]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (houseSum_mul_le _ _).trans <| mul_le_mul ih (le_max_right _ _) (houseSum_nonneg P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

private lemma houseSum_derivative_le (P : (𝓞 K)[X][X]) :
    houseSum (derivative P) ≤ P.natDegree * houseSum P :=
  coeffSum_derivative_le polyHouseSum_zero polyHouseSum_add_le polyHouseSum_nonneg P

private lemma houseSum_derivCoeff_le (P : (𝓞 K)[X][X]) (n : ℕ)
    (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    houseSum (derivCoeff P) ≤ n * houseSum P := by
  rw [houseSum_eq_coeffSum, houseSum_eq_coeffSum, derivCoeff, Polynomial.sum_def]
  calc coeffSum polyHouseSum (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, coeffSum polyHouseSum (monomial i (derivative (P.coeff i))) :=
        coeffSum_sum_le polyHouseSum_zero polyHouseSum_add_le _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * polyHouseSum (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [coeffSum_monomial polyHouseSum_zero]
        exact (coeffSum_derivative_le intHouse_zero intHouse_add_le intHouse_nonneg _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (polyHouseSum_nonneg _)
    _ = n * coeffSum polyHouseSum P := by rw [coeffSum, Finset.mul_sum]

private lemma house_coeff_le_exp {P : (𝓞 K)[X][X]} {n : ℕ} {B : ℝ}
    (h : polyHeightBound P n B) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp B := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

private lemma houseSum_le_of_polyHeightBound {P : (𝓞 K)[X][X]} {n : ℕ} {B : ℝ}
    (h : polyHeightBound P n B) :
    houseSum P ≤ (n + 1) ^ 2 * Real.exp B := by
  rw [houseSum_eq_coeffSum, coeffSum_eq_sum_subset polyHouseSum_zero
    (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), polyHouseSum (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp B : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [polyHouseSum, coeffSum_eq_sum_subset intHouse_zero
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), intHouse ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp B :=
              Finset.sum_le_sum fun j _ => house_coeff_le_exp h i j
          _ = (n + 1) * Real.exp B := by simp
    _ = (n + 1) ^ 2 * Real.exp B := by simp; ring

private lemma polyHeightBound_of_houseSum_le_exp {P : (𝓞 K)[X][X]} {n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (h1 : P.natDegree ≤ n) (h2 : ∀ i, (P.coeff i).natDegree ≤ n)
    (h : houseSum P ≤ Real.exp B) : polyHeightBound P n B := by
  refine ⟨h1, fun i => ⟨h2 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hB) ((house_coeff_le_houseSum P i j).trans h)

end HouseBounds

-- Project 11 · P.M08708 · lines 11–264
section StepEstimates

private def innerDegLe (P : (𝓞 K)[X][X]) (d : ℕ) : Prop :=
  ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma innerDegLe.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : innerDegLe P a) (hab : a ≤ b) :
    innerDegLe P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma innerDegLe.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : innerDegLe P a)
    (hQ : innerDegLe Q b) : innerDegLe (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma innerDegLe.sub {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : innerDegLe P d)
    (hQ : innerDegLe Q d) : innerDegLe (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma innerDegLe.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : innerDegLe P d)
    (hQ : innerDegLe Q d) : innerDegLe (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma innerDegLe_C {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) :
    innerDegLe (C p) d := fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma innerDegLe_natCast (m : ℕ) : innerDegLe (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact innerDegLe_C (natDegree_natCast m).le

omit [NumberField K] in
private lemma derivCoeff_coeff (P : (𝓞 K)[X][X]) (i : ℕ) :
    (derivCoeff P).coeff i = derivative (P.coeff i) := by
  rw [derivCoeff, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma natDegree_derivCoeff_le (P : (𝓞 K)[X][X]) :
    (derivCoeff P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [derivCoeff_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma innerDegLe.derivCoeff {P : (𝓞 K)[X][X]} {d : ℕ} (h : innerDegLe P d) :
    innerDegLe (derivCoeff P) d := fun i => by
  rw [derivCoeff_coeff]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma innerDegLe.derivative {P : (𝓞 K)[X][X]} {d : ℕ} (h : innerDegLe P d) :
    innerDegLe (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma derivCoeff_C (p : (𝓞 K)[X]) : derivCoeff (C p) = C (derivative p) := by
  rw [derivCoeff, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

private lemma diffStep_deg_le (M : IntegralModel K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n) (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (diffStep M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((diffStep M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΔ_deg : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have hR_deg : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR hΔ_deg hR_deg hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * derivCoeff A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((natDegree_derivCoeff_le A).trans hA)).trans
        (by omega)
    have t2 : (derivCoeff M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le ((natDegree_derivCoeff_le M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have t3 : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have hX : (C M.Δ * derivCoeff A - derivCoeff M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) t3)
    unfold diffStep
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
        (natDegree_C _).le) hX).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
        (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have hAi : innerDegLe A n := hA'
    have hgi : innerDegLe (derivCoeff M.g) (2 * D) :=
      innerDegLe.derivCoeff fun i => (hg.2 i).1
    have hBi : innerDegLe M.B (2 * D) := fun i => (hB.2 i).1
    have hRi : innerDegLe (C M.R) (2 * D) := innerDegLe_C hR_deg
    have hΔi : innerDegLe (C M.Δ) (2 * D) := innerDegLe_C hΔ_deg
    have hdRi : innerDegLe (C (derivative M.R)) (2 * D) :=
      innerDegLe_C ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hR_deg))
    have hdΔi : innerDegLe (C (derivative M.Δ)) (2 * D) :=
      innerDegLe_C ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hΔ_deg))
    have hX : innerDegLe (C M.Δ * derivCoeff A - derivCoeff M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((hΔi.mul hAi.derivCoeff).mono (by omega)).sub
        (((hgi.mul hBi).mul hAi.derivative).mono (by omega))).sub
        ((((innerDegLe_natCast _).mul hdΔi).mul hAi).mono (by omega))
    have hK : innerDegLe (diffStep M e c k A) (n + 6 * D) :=
      ((((innerDegLe_natCast e).mul hRi).mul hX).mono (by omega)).add
        (((((innerDegLe_natCast c).mul hdRi).mul hΔi).mul hAi).mono (by omega))
    exact hK j

private lemma houseSum_natCast_le (m : ℕ) : houseSum (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [houseSum]
  | succ m ih =>
    have h1 : houseSum (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using houseSum_pow_le (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (houseSum_add_le _ _).trans (add_le_add ih h1)

private lemma houseSum_neg (P : (𝓞 K)[X][X]) : houseSum (-P) = houseSum P := by
  simp [houseSum, house]

private lemma houseSum_sub_le (P Q : (𝓞 K)[X][X]) :
    houseSum (P - Q) ≤ houseSum P + houseSum Q := by
  rw [sub_eq_add_neg, ← houseSum_neg Q]
  exact houseSum_add_le _ _

private lemma houseSum_C_derivative_le {p : (𝓞 K)[X]} {m : ℕ}
    (h : polyHeightBound (C p) m Λ) :
    houseSum (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← derivCoeff_C]
  exact (houseSum_derivCoeff_le (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (houseSum_le_of_polyHeightBound h) (Nat.cast_nonneg _))

private lemma diffStep_houseSum_le (M : IntegralModel K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ)
    (he : e ≤ δ) (hc : c ≤ 2 * δ ^ 4) (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8)
    (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n) (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    houseSum (diffStep M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * houseSum A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have hd0 : 0 ≤ d := zero_le_one.trans hd1
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) hd1]))
      (Real.one_le_exp hΛ)
  have hbound : ∀ {P : (𝓞 K)[X][X]}, polyHeightBound P (2 * δ ^ 3) Λ → houseSum P ≤ Q := fun h => by
    have := houseSum_le_of_polyHeightBound h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have hderiv_bound : ∀ {p : (𝓞 K)[X]}, polyHeightBound (C p) (2 * δ ^ 3) Λ →
      houseSum (C (derivative p)) ≤ 2 * d ^ 3 * Q := fun h => by
    have := houseSum_C_derivative_le h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have ha := houseSum_nonneg A
  have hsR := hbound hR
  have hsΔ := hbound hΔ
  have hsB := hbound hB
  have hsdR := hderiv_bound hR
  have hsdΔ := hderiv_bound hΔ
  have hsdg : houseSum (derivCoeff M.g) ≤ 2 * d ^ 3 * Q := by
    have := (houseSum_derivCoeff_le M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (hbound hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have hsdA : houseSum (derivCoeff A) ≤ n * houseSum A := houseSum_derivCoeff_le A n hA'
  have hs_dA : houseSum (derivative A) ≤ n * houseSum A :=
    (houseSum_derivative_le A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have hse : houseSum (e : (𝓞 K)[X][X]) ≤ d :=
    (houseSum_natCast_le e).trans (by rw [hd]; exact_mod_cast he)
  have hsc : houseSum (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (houseSum_natCast_le c).trans (by rw [hd]; exact_mod_cast hc)
  have hsk : houseSum ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (houseSum_natCast_le _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have hn_real : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := houseSum_nonneg (K := K)
  have step : houseSum (diffStep M e c k A) ≤ houseSum (e : (𝓞 K)[X][X]) * houseSum (C M.R) *
      (houseSum (C M.Δ) * houseSum (derivCoeff A) +
        houseSum (derivCoeff M.g) * houseSum M.B * houseSum (derivative A) +
        houseSum ((k + 1 : ℕ) : (𝓞 K)[X][X]) * houseSum (C (derivative M.Δ)) * houseSum A) +
      houseSum (c : (𝓞 K)[X][X]) * houseSum (C (derivative M.R)) *
        houseSum (C M.Δ) * houseSum A := by
    unfold diffStep
    refine (houseSum_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (houseSum_mul_le _ _).trans (mul_le_mul (houseSum_mul_le _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (houseSum_sub_le _ _).trans (add_le_add ((houseSum_sub_le _ _).trans (add_le_add
        (houseSum_mul_le _ _) ((houseSum_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (houseSum_mul_le _ _) (hs _)))))
        ((houseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right (houseSum_mul_le _ _) (hs _))))
    · exact (houseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((houseSum_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (houseSum_mul_le _ _) (hs _))) (hs _))
  have hpoly : houseSum (diffStep M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * houseSum A := by
    have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
    have h_eR := mul_le_mul hse hsR (hs _) hd0
    have hX1 := mul_le_mul hsΔ hsdA (hs _) hQ0
    have hX2 := mul_le_mul (mul_le_mul hsdg hsB (hs _) (by positivity)) hs_dA (hs _) (by positivity)
    have hX3 := mul_le_mul_of_nonneg_right (mul_le_mul hsk hsdΔ (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul hsc hsdR (hs _) (by positivity)) hsΔ (hs _) (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
      (mul_le_mul h_eR (add_le_add (add_le_add hX1 hX2) hX3)
        (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have hkey : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hd1 (by norm_num))
      (pow_le_pow_right₀ hQ1 (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hd1 (by norm_num))
      (pow_le_pow_right₀ hQ1 (by norm_num)) (by positivity) (by positivity)
    have f3 : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hd1 (by norm_num))
      (pow_le_pow_right₀ hQ1 (by norm_num)) (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hn_real (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hn_real (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, f3, h1, h2]
  have hexp : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hd1]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have hd_exp : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have hpoly_exp : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact hpoly.trans (mul_le_mul_of_nonneg_right (hkey.trans hexp) ha)

end StepEstimates

-- Project 11 · P.M31941 · lines 10–65
private lemma diffList_deg_and_houseSum_le (M : IntegralModel K δ Λ) (hδ : 1 ≤ δ)
    (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X])
    (k n : ℕ) (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n) (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (diffList M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((diffList M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      houseSum (diffList M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * houseSum A := by
  induction l generalizing A k n with
  | nil => simpa [diffList] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have hstep : diffList M (p :: l) A k = diffList M l (diffStep M p.1 p.2 k A) (k + 1) := by
      simp [diffList]
    obtain ⟨hd, hd'⟩ := diffStep_deg_le M p.1 p.2 k n A hA hA'
    have hh := diffStep_houseSum_le M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (diffStep M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
      (by nlinarith) hd hd'
    rw [hstep]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc houseSum (diffList M l (diffStep M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * houseSum (diffStep M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length *
          (Real.exp (3 * Λ + 100 * δ) * houseSum A) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * houseSum A := by ring

private lemma diffPoly_deg_and_houseSum_le (M : IntegralModel K δ Λ) (hδ : 1 ≤ δ)
    (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (diffPoly M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((diffPoly M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      houseSum (diffPoly M δ (2 * δ ^ 4) A) ≤
        Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * houseSum A := by
  set l := (List.range δ).flatMap fun e => (List.range (2 * δ ^ 4)).map fun i =>
    (e + 1, 2 * δ ^ 4 - i) with hl
  have hlen : l.length = 2 * δ ^ 5 := by
    simp [hl, List.length_flatMap, List.sum_replicate]
    ring
  have hmem : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4 := by
    intro p hp
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨e, he, i, -, rfl⟩ := hp
    exact ⟨by simp; omega, by simp⟩
  have hdeg_bound : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := diffList_deg_and_houseSum_le M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
    (by rw [hlen]; exact hdeg_bound) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans hdeg_bound, fun j => (h2 j).trans hdeg_bound, ?_⟩
  change houseSum (diffList M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

-- Project 11 · P.M82995 · lines 9–48
private lemma const_mul_pow_six_le_add_two_pow_ten (x : ℝ) (hx : 0 ≤ x) :
    3360 * x ^ 6 ≤ (x + 2) ^ 10 := by
  have h : 0 ≤ x ^ 10 + 20 * x ^ 9 + 180 * x ^ 8 + 960 * x ^ 7 + 8064 * x ^ 5 + 13440 * x ^ 4 +
      15360 * x ^ 3 + 11520 * x ^ 2 + 5120 * x + 1024 := by positivity
  nlinarith [h]

theorem diff_op_poly_approx : DiffOpPolyApproxProp := by
  intro K _ _ δ Λ L M i Ω _ _ cm y A hM hA
  have hδ : 1 ≤ δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h
    · exfalso
      have hg : M.g = 1 := (Polynomial.Monic.natDegree_eq_zero M.monic).1
        (by have := M.degree; omega)
      have h1 := hM.1
      rw [hg] at h1
      simp [evalModel] at h1
    · exact h
  obtain ⟨hd, hd', hh⟩ := diffPoly_deg_and_houseSum_le M hδ A hA.1 fun j => (hA.2 j).1
  refine ⟨diffPoly M δ (2 * δ ^ 4) A, ?_, ?_⟩
  · have hL : 0 ≤ L := ((hA.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    have hΛ : 0 ≤ Λ := ((M.sized.1.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    refine polyHeightBound_of_houseSum_le_exp (by positivity) hd hd' (hh.trans ?_)
    have hx : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have h10 := const_mul_pow_six_le_add_two_pow_ten (δ : ℝ) (by positivity)
    have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : (δ : ℝ) ^ 5 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h_nonneg : 0 ≤ (δ : ℝ) ^ 6 * Λ := by positivity
    calc Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * houseSum A
        ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (((2 * δ ^ 3 : ℕ) + 1) ^ 2 * Real.exp L) :=
          mul_le_mul_of_nonneg_left (houseSum_le_of_polyHeightBound hA) (Real.exp_pos _).le
      _ ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) *
          (Real.exp (2 * δ ^ 3 : ℕ) ^ 2 * Real.exp L) := by
          gcongr
          exact Real.add_one_le_exp _
      _ ≤ Real.exp (L + (δ + 2) ^ 10 * (Λ + 1)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right h10 hΛ, mul_le_mul_of_nonneg_right h5 hΛ]
  · have h := diffPoly_evalModel M i cm y hM δ (2 * δ ^ 4) A
    rwa [show δ * (2 * δ ^ 4) + 1 = 2 * δ ^ 5 + 1 by ring] at h

end PolyApprox

end MordellPlaneCurvesReading
