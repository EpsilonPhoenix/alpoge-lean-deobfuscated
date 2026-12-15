import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.ModelSpecs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Nonvanishing Shears and Shear Height Bounds

Reading edition of project 11 `P.M10611` smooth-plane-curve choice and height-bound modules:
- `P.M77648` (lines 1–83): existence of small nonnegative integers `u, v ≤ N` with
  `G(u, 1, v) ≠ 0` (`exists_small_nonvanishing_shear_point`).
- `P.M39125` (lines 1–313): explicit height bound on `normalizedShear G u v`
  (`bivariatePolyHeight_normalizedShear_le`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

section SmallShearPoint

variable {F : Type} [Field F]

-- Project 11 · P.M77648 · lines 11–82
-- w119904
private lemma eval_scaled_ternary_point {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N) (c : F) (s : Fin 3 → F) :
    MvPolynomial.eval (fun i => c * s i) G = c ^ N * MvPolynomial.eval s G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hH.degree_eq_sum_deg_support hd]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

-- w849403
private lemma degreeOf_bind₁_le {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (h : Fin 3 → MvPolynomial (Fin 2) F) (k : Fin 2) (hk : ∀ j, (h j).degreeOf k ≤ 1) :
    (MvPolynomial.bind₁ h G).degreeOf k ≤ N := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
  rw [hH.degree_eq_sum_deg_support hd]
  exact Finset.sum_le_sum fun j _ => (MvPolynomial.degreeOf_pow_le _ _ _).trans
    ((Nat.mul_le_mul_left _ (hk j)).trans (Nat.mul_one _).le)

/-- For a nonzero homogeneous ternary form `G` of degree `N` over a field of characteristic `0`,
there exist `u, v ≤ N` such that `G(u, 1, v) ≠ 0`. (`w060488`) -/
theorem exists_small_nonvanishing_shear_point [CharZero F] {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N) (h0 : G ≠ 0) :
    ∃ u v : ℕ, u ≤ N ∧ v ≤ N ∧ MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0 := by
  classical
  by_contra hcontra
  push Not at hcontra
  apply h0
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin 2) F,
      Q = MvPolynomial.bind₁ ![MvPolynomial.X 0, 1, MvPolynomial.X 1] G := ⟨_, rfl⟩
  have hQe : ∀ x : Fin 2 → F, MvPolynomial.eval x Q = MvPolynomial.eval ![x 0, 1, x 1] G := by
    intro x
    rw [hQ]
    change MvPolynomial.eval₂Hom (RingHom.id F) x (MvPolynomial.bind₁ _ G) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval _ G = _
    refine congrArg (fun y => MvPolynomial.eval y G) ?_
    funext i
    fin_cases i <;> simp
  have hQ0 : Q = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → F))
    · intro k
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, hQ]
      refine Nat.lt_succ_of_le (degreeOf_bind₁_le hH _ k fun j => ?_)
      refine (MvPolynomial.degreeOf_le_totalDegree _ _).trans ?_
      fin_cases j <;> simp [MvPolynomial.totalDegree_X]
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨v, hv, hxv⟩ := Finset.mem_image.mp (hx 1)
      rw [hQe, ← hxu, ← hxv]
      exact hcontra u v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv))
  have hG : ∀ r : Fin 3 → F, r 1 ≠ 0 → MvPolynomial.eval r G = 0 := by
    intro r hr
    have hr' : r = fun i => r 1 * (![r 0 / r 1, 1, r 2 / r 1] : Fin 3 → F) i := by
      funext i
      fin_cases i <;> simp <;> field_simp
    have hv := hQe ![r 0 / r 1, r 2 / r 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    rw [hr', eval_scaled_ternary_point hH, ← hv, hQ0, map_zero, mul_zero]
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have hXG : MvPolynomial.X 1 * G = 0 := by
    apply MvPolynomial.funext
    intro r
    by_cases hr : r 1 = 0
    · simp [hr]
    · simp [hG r hr]
  exact (mul_eq_zero.mp hXG).resolve_left (MvPolynomial.X_ne_zero 1)

end SmallShearPoint

section ShearHeightBound

variable {F : Type} [Field F]

-- Project 11 · P.M39125 · lines 14–312
section Helpers

variable [NumberField F]
open NumberField Height

-- w324144
private lemma shearHt_nonneg (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

-- w060849
private lemma shearHt_mul_le (x y : F) :
    absoluteLogHeight (x * y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  unfold absoluteLogHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

-- w609513
private lemma shearHt_inv (x : F) : absoluteLogHeight x⁻¹ = absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [logHeight₁_inv]

-- w596917
private lemma shearHt_pow (x : F) (n : ℕ) :
    absoluteLogHeight (x ^ n) = n * absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [logHeight₁_pow, mul_div_assoc]

-- w803003
private lemma shearHt_sum_le {α : Type*} (s : Finset α) (x : α → F) :
    absoluteLogHeight (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, absoluteLogHeight (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hweight : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [hweight] at h
  unfold absoluteLogHeight
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

-- w055666
private lemma shear_log_nat_le (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

-- w229109
private lemma shearHt_natCast_le_log (n : ℕ) : absoluteLogHeight (n : F) ≤ Real.log n := by
  have h := shearHt_sum_le (Finset.range n) (fun _ => (1 : F))
  have h1 : absoluteLogHeight (1 : F) = 0 := by simp [absoluteLogHeight, logHeight₁_one]
  simpa [h1] using h

-- w772491
private lemma shearHt_choose_le (m j : ℕ) : absoluteLogHeight ((m.choose j : ℕ) : F) ≤ m := by
  refine (shearHt_natCast_le_log _).trans ?_
  rcases Nat.eq_zero_or_pos (m.choose j) with h | h
  · rw [h]; simp
  · have h2 : ((m.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
    have h3 := Real.log_le_log (by exact_mod_cast h) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h5 : (m : ℝ) * Real.log 2 ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Helpers

-- w473621
private lemma ternary_exponent_sum {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 + m 2 = N := by
  have h := hH (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
  simpa [Fin.sum_univ_three] using h

-- w797177
private lemma ternary_support_card_le {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N) : G.support.card ≤ (N + 1) ^ 2 := by
  classical
  have : G.support.card ≤ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 2)) (by
      intro m hm
      have := ternary_exponent_sum hH hm
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      omega) (by
      intro m hm m' hm' h
      have h1 := ternary_exponent_sum hH hm
      have h2 := ternary_exponent_sum hH hm'
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      exacts [h.1, show m 1 = m' 1 by omega, h.2])
  simpa [Finset.card_product, sq] using this

-- w628234
private lemma add_pow_eq_sum_range {R : Type*} [CommSemiring R] (x y : R) {n N : ℕ}
    (hn : n ≤ N) :
    (x + y) ^ n = ∑ j ∈ Finset.range (N + 1), x ^ j * y ^ (n - j) * (n.choose j : R) := by
  rw [add_pow]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · simp only [Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

-- w762310
private lemma monomial_single_pair_eq (j k : ℕ) (a : F) :
    MvPolynomial.monomial (Finsupp.single 0 j + Finsupp.single 1 k) a =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

-- w832435
private lemma shearHom_eq_sum {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (u v : F) :
    shearHom u v G = ∑ t ∈ G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
      Polynomial.monomial (N - t.2.1 - t.2.2)
        (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
          (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * u ^ (t.1 0 - t.2.1) *
            ((t.1 2).choose t.2.2 : F) * v ^ (t.1 2 - t.2.2)))) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := ternary_exponent_sum hH hm
  rw [shearHom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [add_pow_eq_sum_range _ _ (show m 0 ≤ N by omega),
    add_pow_eq_sum_range _ _ (show m 2 ≤ N by omega), Finset.sum_product]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j ≤ m 0
  · by_cases hk : k ≤ m 2
    · have he : N - j - k = (m 0 - j) + m 1 + (m 2 - k) := by omega
      rw [he, monomial_single_pair_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_mul, map_pow,
        map_natCast, pow_add, mul_pow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show m 2 < k by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show m 0 < j by omega)]

-- w498586
private lemma bivariatePolyHeight_C_mul_sum_monomial_le [NumberField F] {ι : Type*} (T : Finset ι)
    (e : ι → ℕ) (f : ι → Fin 2 →₀ ℕ) (a : ι → F) (c : F)
    (P : Finset (ℕ × (Fin 2 →₀ ℕ))) (hTP : ∀ t ∈ T, (e t, f t) ∈ P) :
    bivariatePolyHeight (Polynomial.C (MvPolynomial.C c) *
        ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t))) ≤
      P.card * absoluteLogHeight c + ∑ t ∈ T, absoluteLogHeight (a t) + T.card := by
  classical
  set H := Polynomial.C (MvPolynomial.C c) *
    ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t)) with hH
  have hcoeff : ∀ p : ℕ × (Fin 2 →₀ ℕ), (H.coeff p.1).coeff p.2 =
      c * ∑ t ∈ T with (e t, f t) = p, a t := by
    intro p
    rw [hH, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      MvPolynomial.coeff_sum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.coeff_monomial]
    by_cases h1 : e t = p.1 <;> by_cases h2 : f t = p.2 <;>
      simp [h1, h2, MvPolynomial.coeff_monomial, Prod.ext_iff]
  have hp : ∀ p : ℕ × (Fin 2 →₀ ℕ), absoluteLogHeight ((H.coeff p.1).coeff p.2) ≤
      absoluteLogHeight c + ∑ t ∈ T with (e t, f t) = p, (absoluteLogHeight (a t) + 1) := by
    intro p
    rw [hcoeff]
    refine (shearHt_mul_le _ _).trans ?_
    have h := shearHt_sum_le (T.filter fun t => (e t, f t) = p) a
    have hl := shear_log_nat_le (T.filter fun t => (e t, f t) = p).card
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsub : ∀ x ∈ H.support.sigma (fun i => (H.coeff i).support), (x.1, x.2) ∈ P := by
    intro x hx
    rw [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hx
    have h' : (H.coeff (x.1, x.2).1).coeff (x.1, x.2).2 ≠ 0 := hx.2
    rw [hcoeff] at h'
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h')
    rw [Finset.mem_filter] at ht
    rw [← ht.2]
    exact hTP t ht.1
  have hfib := Finset.sum_fiberwise_of_maps_to (g := fun t => (e t, f t)) hTP
    (fun t => absoluteLogHeight (a t) + 1)
  calc bivariatePolyHeight H = ∑ x ∈ H.support.sigma (fun i => (H.coeff i).support),
        absoluteLogHeight ((H.coeff x.1).coeff x.2) := by
        simp only [bivariatePolyHeight, mvPolyHeight]
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ (H.support.sigma fun i => (H.coeff i).support).image (fun x => (x.1, x.2)),
          absoluteLogHeight ((H.coeff p.1).coeff p.2) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
    _ ≤ ∑ p ∈ P, absoluteLogHeight ((H.coeff p.1).coeff p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => shearHt_nonneg _)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hsub x hx
    _ ≤ ∑ p ∈ P, (absoluteLogHeight c +
          ∑ t ∈ T with (e t, f t) = p, (absoluteLogHeight (a t) + 1)) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = P.card * absoluteLogHeight c + ∑ t ∈ T, (absoluteLogHeight (a t) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hfib]
    _ = P.card * absoluteLogHeight c + ∑ t ∈ T, absoluteLogHeight (a t) + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

/-- Height bound on `normalizedShear G u v` for a degree-`N` homogeneous ternary form `G` and
`u, v ≤ N`. (`w593523`) -/
theorem bivariatePolyHeight_normalizedShear_le [NumberField F] {N : ℕ}
    {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : ℕ} (hu : u ≤ N)
    (hv : v ≤ N) :
    bivariatePolyHeight (normalizedShear G u v) ≤ 6 * (N + 1) ^ 6 * (1 + mvPolyHeight G) := by
  classical
  set c : F := MvPolynomial.eval ![(u : F), 1, (v : F)] G with hc
  obtain ⟨T, hT⟩ : ∃ T : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ),
      T = G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × (Fin 2 →₀ ℕ)), P =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
      (fun q => (N - q.1 - q.2, Finsupp.single 0 q.1 + Finsupp.single 1 q.2)) := ⟨_, rfl⟩
  have hTP : ∀ t ∈ T, (N - t.2.1 - t.2.2, Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) ∈ P := by
    intro t ht
    rw [hT] at ht
    rw [hP]
    exact Finset.mem_image.mpr ⟨t.2, (Finset.mem_product.mp ht).2, rfl⟩
  have key := bivariatePolyHeight_C_mul_sum_monomial_le T (fun t => N - t.2.1 - t.2.2)
      (fun t => Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
    (fun t => G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) c⁻¹ P hTP
  rw [normalizedShear, shearHom_eq_sum hH, ← hT]
  refine key.trans ?_
  rw [shearHt_inv]
  have hS : (G.support.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast ternary_support_card_le hH
  have hPc : (P.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : P.card ≤ (N + 1) ^ 2 := by
      rw [hP]
      exact Finset.card_image_le.trans (by simp [Finset.card_product, sq])
    exact_mod_cast this
  have hTcard : (T.card : ℝ) = G.support.card * ((N : ℝ) + 1) ^ 2 := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hu' : absoluteLogHeight (u : F) ≤ N :=
    (shearHt_natCast_le_log u).trans ((shear_log_nat_le u).trans (by exact_mod_cast hu))
  have hv' : absoluteLogHeight (v : F) ≤ N :=
    (shearHt_natCast_le_log v).trans ((shear_log_nat_le v).trans (by exact_mod_cast hv))
  have hGnn : 0 ≤ mvPolyHeight G := Finset.sum_nonneg fun m _ => shearHt_nonneg _
  have hGdef : mvPolyHeight G = ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) := rfl
  have hceval : c = ∑ m ∈ G.support, G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2) := by
    rw [hc, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp
  have hc_le : absoluteLogHeight c ≤ G.support.card + mvPolyHeight G + G.support.card * ((N : ℝ) * N) := by
    rw [hceval]
    refine (shearHt_sum_le _ _).trans ?_
    have h1 := shear_log_nat_le G.support.card
    have h2 : ∑ m ∈ G.support, absoluteLogHeight (G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2)) ≤
        ∑ m ∈ G.support, (absoluteLogHeight (G.coeff m) + (N : ℝ) * N) := by
      refine Finset.sum_le_sum fun m hm => (shearHt_mul_le _ _).trans ?_
      have hd := ternary_exponent_sum hH hm
      have e1 := shearHt_mul_le ((u : F) ^ m 0) ((v : F) ^ m 2)
      rw [shearHt_pow, shearHt_pow] at e1
      have p1 : ((m 0 : ℕ) : ℝ) * absoluteLogHeight (u : F) ≤ (m 0 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
      have p2 : ((m 2 : ℕ) : ℝ) * absoluteLogHeight (v : F) ≤ (m 2 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
      have hdeg_mul : ((m 0 : ℝ) + m 2) * N ≤ (N : ℝ) * N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m 0 + m 2 ≤ N))
          (Nat.cast_nonneg _)
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hc0 := shearHt_nonneg c
  have hat : ∀ t ∈ T, absoluteLogHeight (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) *
      (u : F) ^ (t.1 0 - t.2.1) * ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) ≤
        absoluteLogHeight (G.coeff t.1) + ((N : ℝ) + N * N) := by
    intro t ht
    rw [hT] at ht
    have hm : t.1 ∈ G.support := (Finset.mem_product.mp ht).1
    have hd := ternary_exponent_sum hH hm
    have e1 := shearHt_mul_le (G.coeff t.1) (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))
    have e2 := shearHt_mul_le (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F)) ((v : F) ^ (t.1 2 - t.2.2))
    have e3 := shearHt_mul_le (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1))
      ((t.1 2).choose t.2.2 : F)
    have e4 := shearHt_mul_le ((t.1 0).choose t.2.1 : F) ((u : F) ^ (t.1 0 - t.2.1))
    have c1 : absoluteLogHeight ((t.1 0).choose t.2.1 : F) ≤ t.1 0 := shearHt_choose_le _ _
    have c2 : absoluteLogHeight ((t.1 2).choose t.2.2 : F) ≤ t.1 2 := shearHt_choose_le _ _
    rw [shearHt_pow] at e2 e4
    have p1 : ((t.1 0 - t.2.1 : ℕ) : ℝ) * absoluteLogHeight (u : F) ≤ (t.1 0 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hu' (shearHt_nonneg _) (Nat.cast_nonneg _)
    have p2 : ((t.1 2 - t.2.2 : ℕ) : ℝ) * absoluteLogHeight (v : F) ≤ (t.1 2 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hv' (shearHt_nonneg _) (Nat.cast_nonneg _)
    have hdeg_mul : ((t.1 0 : ℝ) + t.1 2) * N ≤ (N : ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N))
        (Nat.cast_nonneg _)
    have hdeg_le : (t.1 0 : ℝ) + t.1 2 ≤ N := by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N)
    nlinarith
  have hsum := Finset.sum_le_sum hat
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hsum_G : ∑ t ∈ T, absoluteLogHeight (G.coeff t.1) = ((N : ℝ) + 1) ^ 2 * mvPolyHeight G := by
    rw [hT, Finset.sum_product, hGdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hA : (P.card : ℝ) * absoluteLogHeight c ≤ ((N : ℝ) + 1) ^ 2 *
      (G.support.card + mvPolyHeight G + G.support.card * ((N : ℝ) * N)) :=
    mul_le_mul hPc hc_le hc0 (by positivity)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hB : (G.support.card : ℝ) * (((N : ℝ) + 1) ^ 2 * (2 + N + 2 * (N * N))) ≤
      ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) ^ 2)) := by
    refine mul_le_mul hS (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hC : ((N : ℝ) + 1) ^ 2 * mvPolyHeight G ≤ ((N : ℝ) + 1) ^ 6 * mvPolyHeight G :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) hGnn
  rw [hTcard] at hsum ⊢
  rw [hsum_G] at hsum
  nlinarith [hA, hB, hC, hsum, hGnn]

end ShearHeightBound

end MordellPlaneCurvesReading.Arith
