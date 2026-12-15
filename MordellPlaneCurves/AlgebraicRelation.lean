import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.HouseBounds
import MordellPlaneCurves.AlgRelHelpers1
import MordellPlaneCurves.AlgRelHelpers2

/-!
# Algebraic Relation for Quotients on Integral Models

Reading edition of project 11, `P.M70076` (lines 17–256).
Constructs the homogenized bivariate minimal polynomial `G : (BivariatePoly K)[X]` for
`ev A / ev (C M.Δ) ^ n` whenever the quotient is integral over `AlgebraicNumbers[C.t]`,
verifying `IsBivariateForm (2 * δ * m) C.deg G`, the `bivariatePolyHeight` bound, vanishing at
`(C.t, ev A / ev (C M.Δ) ^ n)`, and specialization to rational points `(t₀, y₀)` on `M.g`,
establishing `algebraic_relation : AlgebraicRelationProp`.
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M70076 · lines 17–256
section AlgebraicRelation

variable {K : Type} [Field K] [NumberField K]

private def quotientCoeffPoly {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ) (A : (𝓞 K)[X][X])
    (n j : ℕ) : K[X] :=
  ((charpolyMul M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def relationBivariatePoly {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ) (A : (𝓞 K)[X][X])
    (m n : ℕ) : (BivariatePoly K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (homogenizePoly (2 * δ * m * (M.g.natDegree - j)) (quotientCoeffPoly M A n j))

section Helpers

variable {δ m n : ℕ} {Λ L : ℝ} (M : IntegralModel K δ Λ) (A : (𝓞 K)[X][X])

private lemma coeff_relationBivariatePoly (i : ℕ) :
    (relationBivariatePoly M A m n).coeff i = if i ≤ M.g.natDegree then
      homogenizePoly (2 * δ * m * (M.g.natDegree - i)) (quotientCoeffPoly M A n i) else 0 := by
  simp [relationBivariatePoly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private lemma quotientCoeffPoly_natDegree_eq :
    quotientCoeffPoly M A n M.g.natDegree = 1 := by
  have h := (charpolyMul_monic M.g A M.monic).coeff_natDegree
  rw [charpolyMul_natDegree] at h
  simp [quotientCoeffPoly, h]

private lemma natDegree_quotientCoeffPoly_le (hA : polyHeightBound A m L) (j : ℕ) :
    (quotientCoeffPoly M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (natDegree_coeff_charpolyMul_le M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private lemma natDegree_quotientCoeffPoly_bound (j : ℕ) :
    (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private lemma isBivariateForm_relationBivariatePoly (hA : polyHeightBound A m L) :
    IsBivariateForm (2 * δ * m) M.g.natDegree (relationBivariatePoly M A m n) := by
  have htop : (relationBivariatePoly M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [coeff_relationBivariatePoly, quotientCoeffPoly_natDegree_eq, homogenizePoly, h1]
  have hle : (relationBivariatePoly M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      simp [coeff_relationBivariatePoly, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle htop,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [coeff_relationBivariatePoly, hi, ↓reduceIte]
  refine isHomogeneous_homogenizePoly ((natDegree_quotientCoeffPoly_le M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private lemma eval₂_relationBivariatePoly {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : evalModel φ t y M.g = 0)
    (hd : evalModel φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((charpolyMul M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (relationBivariatePoly M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (evalModel φ t y A / evalModel φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have hevΔ : evalModel φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [evalModel, eval₂_map]
  have hc : ∀ j, ((charpolyMul M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      evalModel φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) *
        (quotientCoeffPoly M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
      eval₂_pow, ← hevΔ]
    rfl
  have hch := eval₂_charpolyMul M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, charpolyMul_natDegree] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [relationBivariatePoly, eval₂_finsetSum]
  simp only [eval₂_monomial, eval₂Hom_homogenizePoly]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : evalModel φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      evalModel φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) *
        (evalModel φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj_le]
  rw [hsplit, div_pow]
  field_simp
  rfl

private lemma bivariatePolyHeight_ineq {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have hQ1 : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ +
        6 * δ ^ 2 + 12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 +
        24 * m + 24 * δ + 15 := by positivity
    linarith
  have hδX : δ + 1 ≤ X := by rw [hX]; linarith
  have hX3 : 0 ≤ X ^ 3 := by positivity
  have hX2_4 : 4 ≤ X ^ 2 := by nlinarith
  have h4X3 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have h4X5 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have hpos : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private lemma bivariatePolyHeight_relationBivariatePoly_le (hA : polyHeightBound A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((charpolyMul M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    bivariatePolyHeight (relationBivariatePoly M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have hNδ : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΔsize := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at hΔsize
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (hΔsize.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
      one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have hℓ0 : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have hcoeff : ∀ j k, absoluteLogHeight ((quotientCoeffPoly M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) *
        (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) + (2 * (δ : ℝ) ^ 3 + 1)) +
        ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (absoluteLogHeight_coeff_div_pow_le (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => log_house_coeff_charpolyMul_le M A hA j k) (fun k => (hΔsize.2 k).trans hℓ) k).trans ?_
    have hp : (((charpolyMul M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (natDegree_coeff_charpolyMul_le M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (natDegree_quotientCoeffPoly_bound M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) hNδ)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hΔsize.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have hlogP : Real.log ((((charpolyMul M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((charpolyMul M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have hlogΔ0 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have hlogP0 : 0 ≤ Real.log ((((charpolyMul M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
        (by linarith [(((charpolyMul M.g A M.monic).coeff j).natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) *
      (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) + (2 * (δ : ℝ) ^ 3 + 1)) +
      ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := isBivariateForm_relationBivariatePoly (n := n) M A hA
  have hsub : (relationBivariatePoly M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : bivariatePolyHeight (relationBivariatePoly M A m n) =
      ∑ j ∈ Finset.range (M.g.natDegree + 1),
        ∑ k ∈ (quotientCoeffPoly M A n j).support,
          absoluteLogHeight ((quotientCoeffPoly M A n j).coeff k) := by
    rw [bivariatePolyHeight, Finset.sum_subset hsub fun j _ hj => by
      rw [notMem_support_iff.mp hj]; simp [mvPolyHeight]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [coeff_relationBivariatePoly, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
      mvPolyHeight_homogenizePoly]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) *
          (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) + (2 * (δ : ℝ) ^ 3 + 1)) +
          ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ =>
          (Finset.sum_le_card_nsmul _ _ _ fun k _ => hcoeff j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((quotientCoeffPoly M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by
              simpa using (natDegree_quotientCoeffPoly_le M A hA j).trans
                (natDegree_quotientCoeffPoly_bound M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) *
          (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) + (2 * (δ : ℝ) ^ 3 + 1)) +
          ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) *
          (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) + (2 * (δ : ℝ) ^ 3 + 1)) +
          ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := bivariatePolyHeight_ineq (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end Helpers

/-- Existence and height bounds for the bivariate minimal polynomial relation of `ev A / ev (C M.Δ) ^ n`
when integral over `AlgebraicNumbers[C.t]`. -/
theorem algebraic_relation : AlgebraicRelationProp := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => delta_pow_dvd_coeff_charpolyMul M i C y A n hgen hint j
  have hd : evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have hΔ0 : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, hΔ0, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [evalModel] using h
  refine ⟨relationBivariatePoly M A m n,
    hgen.2.2 ▸ isBivariateForm_relationBivariatePoly M A hA,
    bivariatePolyHeight_relationBivariatePoly_le M A hA hnm hdvd,
    eval₂_relationBivariatePoly M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : evalModel (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have hΔsize := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at hΔsize
    refine absoluteLogHeight_le_of_root M.ne_zero hΔsize.2 ?_
    simpa [evalModel, eval_map] using hz
  · exact Or.inr ⟨_, eval₂_relationBivariatePoly M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end AlgebraicRelation

end MordellPlaneCurvesReading
