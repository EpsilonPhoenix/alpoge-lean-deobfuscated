import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic

/-!
# House-Sum Bounds for Polynomials over `𝓞 K`

Reading edition of project 11, `P.M66903` (lines 10–199).
Defines `polyHouseSum` as the sum of Weil houses over all coefficients of a polynomial in
`(𝓞 K)[X][X]`, establishes subadditivity, submultiplicativity, and derivative bounds, and relates
`polyHouseSum` to `polyHeightBound`.
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial

section HouseBounds

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M66903 · lines 10–11
/-- Sum of the algebraic houses of all `(𝓞 K)` coefficients of `P : (𝓞 K)[X][X]`. -/
def polyHouseSum (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

-- Project 11 · P.M66903 · lines 13–92
section CoeffSum

variable {R : Type*} [Semiring R] (f : R → ℝ)

private def coeffSum (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem coeffSum_eq_sum_subset (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    coeffSum f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem coeffSum_nonneg (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ coeffSum f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_le_coeffSum (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ coeffSum f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact coeffSum_nonneg hnn p

private theorem coeffSum_zero : coeffSum f (0 : R[X]) = 0 := by
  simp [coeffSum]

private theorem coeffSum_monomial (h0 : f 0 = 0) (n : ℕ) (c : R) :
    coeffSum f (monomial n c) = f c := by
  rw [coeffSum_eq_sum_subset h0 (support_monomial_subset n c), Finset.sum_singleton,
    coeff_monomial_same]

private theorem coeffSum_add_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (p q : R[X]) : coeffSum f (p + q) ≤ coeffSum f p + coeffSum f q := by
  rw [coeffSum_eq_sum_subset h0 (support_add (p := p) (q := q)),
    coeffSum_eq_sum_subset h0 (Finset.subset_union_left (s₂ := q.support)),
    coeffSum_eq_sum_subset h0 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact hadd _ _

private theorem coeffSum_sum_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : coeffSum f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSum f (g i) :=
  Finset.le_sum_of_subadditive (coeffSum f) coeffSum_zero.le (coeffSum_add_le h0 hadd) s g

private theorem coeffSum_mul_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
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

private theorem nsmul_le_mul_of_subadditive (h0 : f 0 = 0)
    (hadd : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [hadd (m • a) a]

private theorem coeffSum_derivative_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) :
    coeffSum f (derivative p) ≤ p.natDegree * coeffSum f p := by
  calc coeffSum f (derivative p)
      = coeffSum f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, coeffSum f (C (p.coeff n * n) * X ^ (n - 1)) :=
        coeffSum_sum_le h0 hadd _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, coeffSum_monomial h0, ← nsmul_eq_mul']
        exact (nsmul_le_mul_of_subadditive h0 hadd n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * coeffSum f p := by rw [coeffSum, Finset.mul_sum]

end CoeffSum

-- Project 11 · P.M66903 · lines 94–122
private def intHouse (a : 𝓞 K) : ℝ := house (a : K)

private theorem intHouse_zero : intHouse (0 : 𝓞 K) = 0 := by
  simp [intHouse, house]

private theorem intHouse_nonneg (a : 𝓞 K) : 0 ≤ intHouse a := house_nonneg _

private theorem intHouse_add_le (a b : 𝓞 K) : intHouse (a + b) ≤ intHouse a + intHouse b := by
  simpa [intHouse] using house_add_le (a : K) b

private theorem intHouse_mul_le (a b : 𝓞 K) : intHouse (a * b) ≤ intHouse a * intHouse b := by
  simpa [intHouse] using house_mul_le (a : K) b

private def univPolyHouseSum (p : (𝓞 K)[X]) : ℝ := coeffSum intHouse p

private theorem univPolyHouseSum_zero : univPolyHouseSum (0 : (𝓞 K)[X]) = 0 := coeffSum_zero

private theorem univPolyHouseSum_nonneg (p : (𝓞 K)[X]) : 0 ≤ univPolyHouseSum p :=
  coeffSum_nonneg intHouse_nonneg p

private theorem univPolyHouseSum_add_le (p q : (𝓞 K)[X]) :
    univPolyHouseSum (p + q) ≤ univPolyHouseSum p + univPolyHouseSum q :=
  coeffSum_add_le intHouse_zero intHouse_add_le p q

private theorem univPolyHouseSum_mul_le (p q : (𝓞 K)[X]) :
    univPolyHouseSum (p * q) ≤ univPolyHouseSum p * univPolyHouseSum q :=
  coeffSum_mul_le intHouse_zero intHouse_add_le intHouse_mul_le p q

private theorem polyHouseSum_eq_coeffSum (P : (𝓞 K)[X][X]) :
    polyHouseSum P = coeffSum univPolyHouseSum P := rfl

-- Project 11 · P.M66903 · lines 124–199
/-- `polyHouseSum` is always nonnegative. -/
theorem polyHouseSum_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ polyHouseSum P :=
  coeffSum_nonneg univPolyHouseSum_nonneg P

/-- Any individual coefficient's house is bounded by `polyHouseSum`. -/
theorem house_coeff_le_polyHouseSum (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ polyHouseSum P :=
  (coeff_le_coeffSum intHouse_zero intHouse_nonneg (P.coeff i) j).trans
    ((coeff_le_coeffSum univPolyHouseSum_zero univPolyHouseSum_nonneg P i).trans_eq
      (polyHouseSum_eq_coeffSum P).symm)

/-- Formula for `polyHouseSum` on constant polynomials `C p`. -/
theorem polyHouseSum_C (p : (𝓞 K)[X]) :
    polyHouseSum (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [polyHouseSum_eq_coeffSum, ← monomial_zero_left, coeffSum_monomial univPolyHouseSum_zero]
  rfl

/-- Subadditivity of `polyHouseSum`. -/
theorem polyHouseSum_add_le (P Q : (𝓞 K)[X][X]) :
    polyHouseSum (P + Q) ≤ polyHouseSum P + polyHouseSum Q :=
  coeffSum_add_le univPolyHouseSum_zero univPolyHouseSum_add_le P Q

/-- Submultiplicativity of `polyHouseSum`. -/
theorem polyHouseSum_mul_le (P Q : (𝓞 K)[X][X]) :
    polyHouseSum (P * Q) ≤ polyHouseSum P * polyHouseSum Q :=
  coeffSum_mul_le univPolyHouseSum_zero univPolyHouseSum_add_le univPolyHouseSum_mul_le P Q

/-- Power bound for `polyHouseSum`. -/
theorem polyHouseSum_pow_le (P : (𝓞 K)[X][X]) (n : ℕ) :
    polyHouseSum (P ^ n) ≤ max 1 (polyHouseSum P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, polyHouseSum_eq_coeffSum, ← C_1, ← monomial_zero_left,
      coeffSum_monomial univPolyHouseSum_zero, univPolyHouseSum, ← C_1, ← monomial_zero_left,
      coeffSum_monomial intHouse_zero, intHouse]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyHouseSum_mul_le _ _).trans <| mul_le_mul ih (le_max_right _ _)
      (polyHouseSum_nonneg P) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

/-- Outer-variable derivative bound for `polyHouseSum`. -/
theorem polyHouseSum_derivative_le (P : (𝓞 K)[X][X]) :
    polyHouseSum (derivative P) ≤ P.natDegree * polyHouseSum P :=
  coeffSum_derivative_le univPolyHouseSum_zero univPolyHouseSum_add_le univPolyHouseSum_nonneg P

/-- Inner-variable derivative bound for `polyHouseSum`. -/
theorem polyHouseSum_coeffDerivative_le (P : (𝓞 K)[X][X]) (n : ℕ)
    (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    polyHouseSum (P.sum fun i p => monomial i (derivative p)) ≤ n * polyHouseSum P := by
  rw [polyHouseSum_eq_coeffSum, polyHouseSum_eq_coeffSum, Polynomial.sum_def]
  calc coeffSum univPolyHouseSum (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, coeffSum univPolyHouseSum (monomial i (derivative (P.coeff i))) :=
        coeffSum_sum_le univPolyHouseSum_zero univPolyHouseSum_add_le _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * univPolyHouseSum (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [coeffSum_monomial univPolyHouseSum_zero]
        exact (coeffSum_derivative_le intHouse_zero intHouse_add_le intHouse_nonneg _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (univPolyHouseSum_nonneg _)
    _ = n * coeffSum univPolyHouseSum P := by rw [coeffSum, Finset.mul_sum]

private theorem house_coeff_le_exp_of_polyHeightBound {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ}
    (h : polyHeightBound P n Λ) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

/-- Bound `polyHouseSum P` in terms of `polyHeightBound P n Λ`. -/
theorem polyHouseSum_le_of_polyHeightBound {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ}
    (h : polyHeightBound P n Λ) :
    polyHouseSum P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [polyHouseSum_eq_coeffSum,
    coeffSum_eq_sum_subset univPolyHouseSum_zero (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), univPolyHouseSum (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) :=
        Finset.sum_le_sum fun i _ => by
          rw [univPolyHouseSum,
            coeffSum_eq_sum_subset intHouse_zero
              (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
          calc ∑ j ∈ Finset.range (n + 1), intHouse ((P.coeff i).coeff j)
              ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
                Finset.sum_le_sum fun j _ => house_coeff_le_exp_of_polyHeightBound h i j
            _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

/-- Convert a `polyHouseSum` bound into `polyHeightBound`. -/
theorem polyHeightBound_of_polyHouseSum_le {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hdeg : P.natDegree ≤ n) (hcdeg : ∀ i, (P.coeff i).natDegree ≤ n)
    (h : polyHouseSum P ≤ Real.exp Λ) : polyHeightBound P n Λ := by
  refine ⟨hdeg, fun i => ⟨hcdeg i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((house_coeff_le_polyHouseSum P i j).trans h)

end HouseBounds

end MordellPlaneCurvesReading
