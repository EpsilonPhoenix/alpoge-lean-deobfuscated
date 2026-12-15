import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.ModelSpecs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Plane Curve Shear Maps and Point Height Dichotomy

Reading edition of project 11 `P.M10611` smooth-plane-curve shear and point-height modules:
- `P.M70304` (lines 1–31): ternary evaluation of lifted normalized shears
  (`evalTernary_liftBivariateForm_normalizedShear`).
- `P.M79497` (lines 1–143): `IsBivariateForm 1 N` for `normalizedShear`
  (`isBivariateForm_normalizedShear`).
- `P.M03556` (lines 1–237): height bound on `s` when `evalTernary G 1 s t = 0`
  (`absoluteLogHeight_le_of_evalTernary_one`).
- `P.M38769` (lines 1–184): height bound on `y / z` when `evalTernary G 0 y z = 0`
  (`absoluteLogHeight_div_le_of_evalTernary_zero`).
- `P.M99687` (lines 1–225): height bound dichotomy for projective points on a sheared plane curve
  (`absoluteLogHeight_ratio_le_or_exists_shear_root`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

section ShearEval

variable {F : Type} [Field F]

-- Project 11 · P.M70304 · lines 10–30
-- w617653
private theorem eval₂_liftBivariateForm_shearHom (L : Type) [Field L] [Algebra F L] (u v : F)
    (x y z : L) (P : MvPolynomial (Fin 3) F) :
    ((shearHom u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [shearHom, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [shearHom]

/-- Ternary evaluation of `liftBivariateForm L (normalizedShear G u v)` at `(x, y, z)`. (`w059661`) -/
theorem evalTernary_liftBivariateForm_normalizedShear (L : Type) [Field L] [Algebra F L]
    (G : MvPolynomial (Fin 3) F) (u v : F) (x y z : L) :
    evalTernary (liftBivariateForm L (normalizedShear G u v)) x y z =
      (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
        MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold evalTernary liftBivariateForm normalizedShear
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, eval₂_liftBivariateForm_shearHom, Polynomial.map_C,
    Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end ShearEval

section ShearForm

variable {F : Type} [Field F]

-- Project 11 · P.M79497 · lines 10–142
-- w654877
private def IsShearBounded (n : ℕ) (P : (BivariatePoly F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

-- w502403
private theorem isShearBounded_zero (n : ℕ) : IsShearBounded n (0 : (BivariatePoly F)[X]) :=
  ⟨by simp, fun _ _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

-- w406458
private theorem isShearBounded_add {n : ℕ} {P Q : (BivariatePoly F)[X]}
    (hP : IsShearBounded n P) (hQ : IsShearBounded n Q) : IsShearBounded n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

-- w519813
private theorem isShearBounded_C_mul {n : ℕ} {P : (BivariatePoly F)[X]} (c : BivariatePoly F)
    (hc : c.IsHomogeneous 0) (hP : IsShearBounded n P) :
    IsShearBounded n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

-- w554654
private theorem isShearBounded_mul {m n : ℕ} {P Q : (BivariatePoly F)[X]}
    (hP : IsShearBounded m P) (hQ : IsShearBounded n Q) :
    IsShearBounded (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

-- w667225
private theorem isShearBounded_one : IsShearBounded 0 (1 : (BivariatePoly F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

-- w825072
private theorem isShearBounded_pow {n : ℕ} {P : (BivariatePoly F)[X]} (hP : IsShearBounded n P)
    (k : ℕ) : IsShearBounded (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact isShearBounded_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact isShearBounded_mul ih hP

-- w089009
private theorem isShearBounded_X : IsShearBounded 1 (Polynomial.X : (BivariatePoly F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

-- w318557
private theorem isShearBounded_linear (A c : BivariatePoly F) (hA : A.IsHomogeneous 1)
    (hc : c.IsHomogeneous 0) :
    IsShearBounded 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

-- w001318
private theorem isShearBounded_shearX0 (u : F) :
    IsShearBounded 1
      (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  isShearBounded_linear _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

-- w820086
private theorem isShearBounded_shearX2 (v : F) :
    IsShearBounded 1
      (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) :=
  isShearBounded_linear _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

-- w976644
private theorem shearHom_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    shearHom u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s 0 *
        Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s 2) := by
  rw [shearHom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

-- w272986
private theorem isShearBounded_shearHom_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    IsShearBounded (s 0 + s 1 + s 2) (shearHom u v (MvPolynomial.monomial s c)) := by
  rw [shearHom_monomial]
  refine isShearBounded_C_mul _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := isShearBounded_mul
    (isShearBounded_mul (isShearBounded_pow (isShearBounded_shearX0 u) (s 0))
      (isShearBounded_pow isShearBounded_X (s 1)))
    (isShearBounded_pow (isShearBounded_shearX2 v) (s 2))
  simpa only [mul_one] using h

-- w288017
private theorem coeff_shearHom_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (shearHom u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (isShearBounded_pow (isShearBounded_shearX0 u) (s 0)).1
  have h1 := (isShearBounded_pow (isShearBounded_X (F := F)) (s 1)).1
  have h2 := (isShearBounded_pow (isShearBounded_shearX2 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (isShearBounded_shearX0 u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (isShearBounded_shearX2 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [shearHom_monomial, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, map_mul, map_pow]

/-- The normalized shear `normalizedShear G u v` of a degree-`N` homogeneous ternary form
satisfying `G(u, 1, v) ≠ 0` is an `IsBivariateForm 1 N`. (`w616339`) -/
theorem isBivariateForm_normalizedShear {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N) {u v : F} (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    IsBivariateForm 1 N (normalizedShear G u v) := by
  classical
  have hsum : shearHom u v G = ∑ s ∈ G.support, shearHom u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have hdeg_sum : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : IsShearBounded N (shearHom u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (IsShearBounded N) (fun _ _ => isShearBounded_add)
      (isShearBounded_zero N) fun s hs => ?_
    rw [← hdeg_sum s hs]
    exact isShearBounded_shearHom_monomial u v s _
  have hlead : (shearHom u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← hdeg_sum s hs, coeff_shearHom_monomial]
  have hM : IsShearBounded N (normalizedShear G u v) :=
    isShearBounded_C_mul _ (MvPolynomial.isHomogeneous_C _ _) hW
  have hcoeffN : (normalizedShear G u v).coeff N = 1 := by
    rw [normalizedShear, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hnatDeg : (normalizedShear G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [hcoeffN]; exact one_ne_zero)
  refine ⟨?_, hnatDeg, fun i hi => ?_⟩
  · show (normalizedShear G u v).leadingCoeff = 1
    rw [leadingCoeff, hnatDeg, hcoeffN]
  · rw [one_mul]
    exact hM.2 i hi

end ShearForm

section HeightHelpers

-- Project 11 · P.M03556 · lines 13–188 · P.M38769 · lines 14–105 · P.M99687 · lines 18–85

section MonicRootHeights

open Height AdmissibleAbsValues

-- w717836
private lemma max_abv_one_le_of_pow_le {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {w : K}
    {N : ℕ} {B : ℝ} (hN : N ≠ 0) (hB : 1 ≤ B)
    (h : 1 < v w → v w ^ N ≤ B * v w ^ (N - 1)) : max (v w) 1 ≤ B := by
  refine max_le ?_ hB
  rcases le_or_gt (v w) 1 with hw | hw
  · exact hw.trans hB
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hpos : 0 < v w ^ n := pow_pos (zero_lt_one.trans hw) _
  have := h hw
  simp only [Nat.succ_sub_one, pow_succ] at this
  rw [mul_comm B] at this
  exact le_of_mul_le_mul_left this hpos

-- w091493
private lemma abv_term_le_prod_max_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (c : ℕ → K) {w : K} (hw : 1 ≤ v w) {k : ℕ} (hk : k ∈ Finset.range N) :
    v (c k * w ^ k) ≤ (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) := by
  rw [map_mul, map_pow]
  have hk' : k ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  gcongr
  exact Finset.le_prod_max_one hk fun j => v (c j)

-- w305874
private lemma ne_zero_of_monic_root {K : Type*} [Field K] {N : ℕ} {c : ℕ → K} {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) : N ≠ 0 := by
  rintro rfl
  simp at h

-- w306015
private lemma abv_pow_eq_sum_of_monic_root {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    {c : ℕ → K} {w : K} (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    v w ^ N = v (∑ k ∈ Finset.range N, c k * w ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, AbsoluteValue.map_neg]

-- w025189
private lemma max_abv_one_le_of_monic_root {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (c : ℕ → K) {w : K} (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    max (v w) 1 ≤ N * ∏ k ∈ Finset.range N, max (v (c k)) 1 := by
  have hN := ne_zero_of_monic_root h
  have hP : 1 ≤ ∏ k ∈ Finset.range N, max (v (c k)) 1 :=
    Finset.one_le_prod₀ fun _ _ => le_max_right ..
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  refine max_abv_one_le_of_pow_le hN (one_le_mul_of_one_le_of_one_le hN1 hP) fun hw => ?_
  rw [abv_pow_eq_sum_of_monic_root v h]
  refine (v.sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range N, v (c k * w ^ k)
      ≤ ∑ _k ∈ Finset.range N, (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) :=
        Finset.sum_le_sum fun k hk => abv_term_le_prod_max_one v c hw.le hk
    _ = N * (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

-- w799282
private lemma max_abv_one_le_of_monic_root_nonarch {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    max (v w) 1 ≤ ∏ k ∈ Finset.range N, max (v (c k)) 1 := by
  have hN := ne_zero_of_monic_root h
  have hs : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN
  refine max_abv_one_le_of_pow_le hN (Finset.one_le_prod₀ fun _ _ => le_max_right ..) fun hw => ?_
  rw [abv_pow_eq_sum_of_monic_root v h]
  exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun k hk =>
    abv_term_le_prod_max_one v c hw.le hk)

-- w307248 / w867356
private lemma mulHeight₁_le_of_monic_root {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ}
    (c : ℕ → K) {w : K} (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    mulHeight₁ w ≤ (N : ℝ) ^ totalWeight K * ∏ k ∈ Finset.range N, mulHeight₁ (c k) := by
  simp only [mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ => by positivity
  · exact Multiset.prod_map_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ =>
      max_abv_one_le_of_monic_root v c h
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ => by positivity) (by fun_prop) fun v =>
      max_abv_one_le_of_monic_root_nonarch (isNonarchimedean _ v.prop) c h

-- w106035 / w488321
private lemma absoluteLogHeight_root_of_monic {K : Type} [Field K] [NumberField K] {N : ℕ}
    (c : ℕ → K) {w : K} (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    absoluteLogHeight w ≤ Real.log N + ∑ k ∈ Finset.range N, absoluteLogHeight (c k) := by
  have hN := ne_zero_of_monic_root h
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hlog : Height.logHeight₁ w ≤ Module.finrank ℚ K * Real.log N +
      ∑ k ∈ Finset.range N, Height.logHeight₁ (c k) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [Height.logHeight₁_eq_log_mulHeight₁, ← NumberField.totalWeight_eq_finrank K]
    refine (Real.log_le_log (Height.mulHeight₁_pos w) (mulHeight₁_le_of_monic_root c h)).trans_eq ?_
    rw [Real.log_mul (pow_ne_zero _ hNpos.ne')
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Height.mulHeight₁_ne_zero _),
      Real.log_pow, Real.log_prod (fun _ _ => Height.mulHeight₁_ne_zero _)]
    rfl
  unfold absoluteLogHeight
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end MonicRootHeights

section BasicHeightLemmas

variable {F : Type} [Field F] [NumberField F]

-- w051990
private lemma ht_nonneg (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

-- w505886
private lemma ht_one : absoluteLogHeight (1 : F) = 0 := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_one, zero_div]

-- w472959
private lemma ht_zero : absoluteLogHeight (0 : F) = 0 := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_zero, zero_div]

-- w586136
private lemma ht_mul_le (x y : F) :
    absoluteLogHeight (x * y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  unfold absoluteLogHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

-- w713931
private lemma ht_inv (x : F) : absoluteLogHeight x⁻¹ = absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_inv]

-- w802837
private lemma ht_div_le (x y : F) :
    absoluteLogHeight (x / y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  rw [div_eq_mul_inv]
  have h := ht_mul_le x y⁻¹
  rwa [ht_inv] at h

-- w593230
private lemma ht_pow (x : F) (n : ℕ) : absoluteLogHeight (x ^ n) = n * absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_pow, mul_div_assoc]

-- w112910
private lemma ht_add_le (x y : F) :
    absoluteLogHeight (x + y) ≤ Real.log 2 + absoluteLogHeight x + absoluteLogHeight y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold absoluteLogHeight
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

-- w536190
private lemma ht_sum_le {α : Type*} (s : Finset α) (x : α → F) :
    absoluteLogHeight (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, absoluteLogHeight (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hweight : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_sum_le s x
  rw [hweight] at h
  unfold absoluteLogHeight
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

-- w180134
private lemma log_nat_le (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

-- w677842
private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

-- w455583
private lemma ht_natCast_le {n N : ℕ} (hn : n ≤ N) : absoluteLogHeight (n : F) ≤ N := by
  have h : absoluteLogHeight (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, ht_zero, le_refl]
    | succ n ih =>
      push_cast
      have h' := ht_add_le (n : F) 1
      rw [ht_one] at h'
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_two_le_one
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

-- w214668
private lemma mvPolyHeight_nonneg (P : BivariatePoly F) : 0 ≤ mvPolyHeight P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg _

-- w615235
private lemma bivariatePolyHeight_nonneg (H : (BivariatePoly F)[X]) : 0 ≤ bivariatePolyHeight H :=
  Finset.sum_nonneg fun _ _ => mvPolyHeight_nonneg _

-- w574052
private lemma ht_eval_one_t_le {n N : ℕ} {P : BivariatePoly F} (hom : P.IsHomogeneous n)
    (hn : n ≤ N) (t : F) :
    absoluteLogHeight (MvPolynomial.eval ![1, t] P) ≤
      ((N : ℝ) + 1) + mvPolyHeight P + ((N : ℝ) + 1) * N * absoluteLogHeight t := by
  classical
  have hsum : ∀ m ∈ P.support, m 0 + m 1 = n := fun m hm => by
    have := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    exact this.symm
  have hcard : P.support.card ≤ N + 1 := by
    calc P.support.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card_of_injOn (fun m => m 1)
            (fun m hm => Finset.mem_coe.2 (Finset.mem_range.2
              (by have := hsum m hm; dsimp only; omega)))
            (fun m hm m' hm' he => by
              have h1 := hsum m hm
              have h2 := hsum m' hm'
              have h1eq : m 1 = m' 1 := he
              exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, h1eq⟩))
      _ = N + 1 := Finset.card_range _
  have he : MvPolynomial.eval ![1, t] P = ∑ m ∈ P.support, P.coeff m * t ^ m 1 := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  have ht0 := ht_nonneg t
  have hterm : ∀ m ∈ P.support,
      absoluteLogHeight (P.coeff m * t ^ m 1) ≤
        absoluteLogHeight (P.coeff m) + N * absoluteLogHeight t := fun m hm => by
    refine (ht_mul_le _ _).trans ?_
    rw [ht_pow]
    have hm1 : m 1 ≤ N := by
      have := hsum m hm
      omega
    have : (m 1 : ℝ) ≤ N := by exact_mod_cast hm1
    nlinarith
  rw [he]
  refine (ht_sum_le P.support _).trans ?_
  have hc : (P.support.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have hNt : 0 ≤ (N : ℝ) * absoluteLogHeight t := mul_nonneg (Nat.cast_nonneg _) ht0
  calc Real.log P.support.card + ∑ m ∈ P.support, absoluteLogHeight (P.coeff m * t ^ m 1)
      ≤ P.support.card + ∑ m ∈ P.support, (absoluteLogHeight (P.coeff m) + N * absoluteLogHeight t) :=
        add_le_add (log_nat_le _) (Finset.sum_le_sum hterm)
    _ = P.support.card + mvPolyHeight P + P.support.card * (N * absoluteLogHeight t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [mvPolyHeight]
        ring
    _ ≤ ((N : ℝ) + 1) + mvPolyHeight P + ((N : ℝ) + 1) * N * absoluteLogHeight t := by
        nlinarith

end BasicHeightLemmas

end HeightHelpers

section PointHeightBounds

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M03556 · lines 191–235
/-- Height bound on `s` when `evalTernary G 1 s t = 0` for a bivariate form `G` of degree `N`. (`w560716`) -/
theorem absoluteLogHeight_le_of_evalTernary_one {N : ℕ} {G : (BivariatePoly F)[X]}
    (hF : IsBivariateForm 1 N G) {s t : F} (h : evalTernary G 1 s t = 0) :
    absoluteLogHeight s ≤ bivariatePolyHeight G + (N + 1) ^ 3 * absoluteLogHeight t + (N + 1) ^ 2 := by
  classical
  have hc : G.coeff N = 1 := by
    have := hF.monic.coeff_natDegree
    rwa [hF.deg] at this
  have hroot : s ^ N + ∑ l ∈ Finset.range N, MvPolynomial.eval ![1, t] (G.coeff l) * s ^ l = 0 := by
    have h' := h
    simp only [evalTernary] at h'
    rw [Polynomial.eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hc, map_one, one_mul] at h'
    rw [add_comm]
    exact h'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hroot
    · exact h0
  have h1 := absoluteLogHeight_root_of_monic (fun l => MvPolynomial.eval ![1, t] (G.coeff l)) hroot
  have hcoeff : ∀ l ∈ Finset.range N, absoluteLogHeight (MvPolynomial.eval ![1, t] (G.coeff l)) ≤
      ((N : ℝ) + 1) + mvPolyHeight (G.coeff l) + ((N : ℝ) + 1) * N * absoluteLogHeight t :=
    fun l hl => ht_eval_one_t_le (hF.hom l (Finset.mem_range.1 hl).le) (by omega) t
  have hsum := Finset.sum_le_sum hcoeff
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hheight : ∑ l ∈ Finset.range N, mvPolyHeight (G.coeff l) ≤ bivariatePolyHeight G := by
    have hfilt : ∑ l ∈ (Finset.range N).filter (· ∈ G.support), mvPolyHeight (G.coeff l) =
        ∑ l ∈ Finset.range N, mvPolyHeight (G.coeff l) :=
      Finset.sum_filter_of_ne fun l _ hne => by
        by_contra hl
        rw [Polynomial.notMem_support_iff.1 hl] at hne
        exact hne (by simp [mvPolyHeight])
    rw [← hfilt]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
      fun l _ _ => mvPolyHeight_nonneg _
  have hlog := log_nat_le N
  have ht0 := ht_nonneg t
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmul : (N : ℝ) * (((N : ℝ) + 1) * N * absoluteLogHeight t) ≤
      ((N : ℝ) + 1) ^ 3 * absoluteLogHeight t := by
    have hk : (N : ℝ) * (((N : ℝ) + 1) * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right hk ht0
    linarith
  have hconst : Real.log N + (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  linarith

-- Project 11 · P.M38769 · lines 109–182
-- w352912
private lemma eval_zero_z_eq_coeff_mul_pow {F : Type} [Field F] {P : BivariatePoly F} {d : ℕ}
    (hP : P.IsHomogeneous d) (z : F) :
    MvPolynomial.eval ![0, z] P = P.coeff (Finsupp.single 1 d) * z ^ d := by
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hne
    have hdeg : m 0 + m 1 = d := by
      simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using hP (MvPolynomial.mem_support_iff.mp hm)
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hne
      ext i
      fin_cases i
      · simpa using h0
      · simp only [h0, zero_add] at hdeg
        simpa using hdeg
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

/-- Height bound on `y / z` when `evalTernary G 0 y z = 0` and `z ≠ 0` for a bivariate form `G`. (`w870703`) -/
theorem absoluteLogHeight_div_le_of_evalTernary_zero {N : ℕ} {G : (BivariatePoly F)[X]}
    (hF : IsBivariateForm 1 N G) {y z : F} (hz : z ≠ 0) (h : evalTernary G 0 y z = 0) :
    absoluteLogHeight (y / z) ≤ bivariatePolyHeight G + (N + 1) ^ 2 := by
  set c : ℕ → F := fun k => (G.coeff k).coeff (Finsupp.single 1 (N - k)) with hc
  have heval : ∀ k ≤ N, MvPolynomial.eval ![0, z] (G.coeff k) = c k * z ^ (N - k) := fun k hk => by
    have := eval_zero_z_eq_coeff_mul_pow (hF.hom k hk) z
    rw [one_mul] at this
    exact this
  have hGN : G.coeff N = 1 := hF.deg ▸ hF.monic.coeff_natDegree
  have hcN : c N = 1 := by simp [hc, hGN]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * z ^ (N - k) * y ^ k = 0 := by
    rw [evalTernary, eval₂_eq_sum_range, hF.deg] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k hk => by
      rw [heval k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hzN : z ^ N ≠ 0 := pow_ne_zero _ hz
  have key : z ^ N * ((y / z) ^ N + ∑ k ∈ Finset.range N, c k * (y / z) ^ k) =
      ∑ k ∈ Finset.range (N + 1), c k * z ^ (N - k) * y ^ k := by
    rw [Finset.sum_range_succ, hcN, Nat.sub_self, pow_zero, one_mul, one_mul, mul_add,
      Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := (Finset.mem_range.mp hk).le
      have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz
      rw [div_pow, ← pow_sub_mul_pow z hkN]
      field_simp
    · rw [div_pow]
      field_simp
  have hroot : (y / z) ^ N + ∑ k ∈ Finset.range N, c k * (y / z) ^ k = 0 :=
    (mul_eq_zero.mp (key.trans hsum)).resolve_left hzN
  have hck : ∀ k, absoluteLogHeight (c k) ≤ mvPolyHeight (G.coeff k) := fun k => by
    by_cases hm : Finsupp.single 1 (N - k) ∈ (G.coeff k).support
    · unfold mvPolyHeight
      exact Finset.single_le_sum (f := fun m => absoluteLogHeight ((G.coeff k).coeff m))
        (fun m _ => ht_nonneg _) hm
    · rw [show c k = 0 from MvPolynomial.notMem_support_iff.mp hm]
      simpa [ht_zero] using mvPolyHeight_nonneg (G.coeff k)
  have hsum_ck : ∑ k ∈ Finset.range N, absoluteLogHeight (c k) ≤ bivariatePolyHeight G := by
    classical
    refine (Finset.sum_le_sum fun k _ => hck k).trans ?_
    rw [← Finset.sum_subset (Finset.filter_subset (fun k => G.coeff k ≠ 0) (Finset.range N))
      (fun k hk hk' => by
        have : G.coeff k = 0 := by
          simp only [Finset.mem_filter, not_and, not_not] at hk'
          exact hk' hk
        simp [this, mvPolyHeight])]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Polynomial.mem_support_iff.mpr (Finset.mem_filter.mp hk).2)
      fun k _ _ => mvPolyHeight_nonneg _
  have hlogN : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg N)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := absoluteLogHeight_root_of_monic c hroot
  nlinarith

-- Project 11 · P.M99687 · lines 76–224
-- w253682
private theorem ht_ratio_le_of_scaled {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k)
    (ha : a ≠ 0) {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ}
    (hB : ∀ k, absoluteLogHeight (c k) ≤ B k) {M : ℝ} (hM : 0 ≤ M)
    (hBM : ∀ k l, k ≠ l → B k + B l ≤ M) : absoluteLogHeight (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, ht_one]; exact hM
  · exact (ht_div_le _ _).trans ((add_le_add (hB j) (hB i)).trans (hBM j i hij))

-- w119904
omit [NumberField F] in
private theorem eval_scaled_ternary {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) :
    MvPolynomial.eval (fun k => a * c k) G = a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdeg]
  ring

-- w912667
omit [NumberField F] in
private theorem liftBivariateForm_self (H : (BivariatePoly F)[X]) : liftBivariateForm F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : BivariatePoly F →+* BivariatePoly F) =
      RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [liftBivariateForm, e, Polynomial.map_id]

/-- Height bound dichotomy for a projective point `P` on `G = 0` under a nonvanishing small integer
shear `normalizedShear G u v`. (`w035785`) -/
theorem absoluteLogHeight_ratio_le_or_exists_shear_root {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N) {u v : ℕ} (hu : u ≤ N) (hv : v ≤ N)
    (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    absoluteLogHeight (P j / P i) ≤
        2 * bivariatePolyHeight (normalizedShear G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, evalTernary (normalizedShear G u v) 1 s t = 0 ∧
        absoluteLogHeight (P j / P i) ≤
          2 * bivariatePolyHeight (normalizedShear G u v) +
            3 * (N + 1) ^ 3 * (1 + absoluteLogHeight t) := by
  have hF : IsBivariateForm 1 N (normalizedShear G (u : F) (v : F)) :=
    isBivariateForm_normalizedShear hH hc
  have hGnn : 0 ≤ bivariatePolyHeight (normalizedShear G (u : F) (v : F)) :=
    bivariatePolyHeight_nonneg _
  have hu' : absoluteLogHeight (u : F) ≤ N := ht_natCast_le hu
  have hv' : absoluteLogHeight (v : F) ≤ N := ht_natCast_le hv
  have hlog2 := log_two_le_one
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have heval_shear : ∀ a b d : F, evalTernary (normalizedShear G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ *
        MvPolynomial.eval ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := evalTernary_liftBivariateForm_normalizedShear F G (u : F) (v : F) a b d
    simp only [liftBivariateForm_self, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have hPeq : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  · subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * bivariatePolyHeight (normalizedShear G (u : F) (v : F)) +
        3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine ht_ratio_le_of_scaled (c := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [ht_zero, ht_one]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have heval0 : evalTernary (normalizedShear G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [heval_shear, hPeq, hPG, mul_zero]
      have hzy : absoluteLogHeight (z / P 1) ≤
          bivariatePolyHeight (normalizedShear G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, ht_zero]; positivity
        · rw [← inv_div, ht_inv]
          exact absoluteLogHeight_div_le_of_evalTernary_zero hF hz heval0
      have h2 : absoluteLogHeight (z / P 1 + v) ≤
          1 + (bivariatePolyHeight (normalizedShear G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := ht_add_le (z / P 1) (v : F)
        linarith
      refine ht_ratio_le_of_scaled (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (bivariatePolyHeight (normalizedShear G (u : F) (v : F)) +
          (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [ht_one]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l hkl
        fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> nlinarith
  · right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : evalTernary (normalizedShear G (u : F) (v : F)) 1 s t = 0 := by
      rw [heval_shear]
      have h := eval_scaled_ternary hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have hs_le := absoluteLogHeight_le_of_evalTernary_one hF hst
    have ht_nn := ht_nonneg t
    have hs_nn := ht_nonneg s
    have h0 : absoluteLogHeight (1 + u * s) ≤ 1 + N + absoluteLogHeight s := by
      have h1 := ht_add_le (1 : F) (u * s)
      have h2 := ht_mul_le (u : F) s
      rw [ht_one] at h1
      linarith
    have h2 : absoluteLogHeight (t + v * s) ≤ 1 + N + absoluteLogHeight t + absoluteLogHeight s := by
      have h1 := ht_add_le t (v * s)
      have h2 := ht_mul_le (v : F) s
      linarith
    have hcube : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have hpoly : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : absoluteLogHeight t ≤ (N + 1) ^ 3 * absoluteLogHeight t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * bivariatePolyHeight (normalizedShear G (u : F) (v : F)) +
        3 * (N + 1) ^ 3 * (1 + absoluteLogHeight t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + absoluteLogHeight t) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    refine ht_ratio_le_of_scaled hPc hx hi
      (B := ![1 + N + absoluteLogHeight s, absoluteLogHeight s,
        1 + N + absoluteLogHeight t + absoluteLogHeight s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> nlinarith

end PointHeightBounds

end MordellPlaneCurvesReading.Arith
