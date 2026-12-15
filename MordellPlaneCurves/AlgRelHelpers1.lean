import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic

/-!
# Algebraic Relation Helpers (Part 1)

Reading edition of project 11:
- `P.M93716` (lines 6–34): left-multiplication matrix entries for `AdjoinRoot.powerBasis'` and
  base-change invariance of `Algebra.norm` in `AdjoinRoot`
- `P.M53384` (lines 10–35): characteristic polynomial `charpolyMul` of multiplication by `A`
  modulo monic `g`, its monicity, degree, and specialization
- `P.M01614` (lines 10–74): bivariate homogenization `homogenizePoly` of univariate polynomials
  with homogeneity, specialization at `![1, t]`, and height formula
- `P.M00305` (lines 12–212): `absoluteLogHeight_le_of_root` bounding the height of a root of an
  `(𝓞 K)[X]` polynomial in terms of the log-house bound
- `P.M85033` (lines 10–269): `absoluteLogHeight_coeff_div_pow_le` bounding coefficient heights
  of an exact polynomial quotient `P / D ^ k` over `(𝓞 K)[X]`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M93716 · lines 6–34
section AdjoinRootNorm

/-- Entry `(i, j)` of the left-multiplication matrix of `AdjoinRoot.mk G H` in
`AdjoinRoot.powerBasis' hG`. -/
theorem leftMulMatrix_adjoinRoot_powerBasis' {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic)
    (H : R[X]) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G H) i j =
      ((H * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
    ← AdjoinRoot.mk_X]
  simp only [← map_pow, ← map_mul]
  change (AdjoinRoot.powerBasisAux' hG).repr _ i = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
    (congrArg (fun q => q.coeff i) (AdjoinRoot.modByMonicHom_mk hG _))

/-- Norm of `AdjoinRoot.mk G H` commutes with coefficient ring homomorphisms `f : R →+* S`. -/
theorem map_norm_adjoinRoot {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    f (Algebra.norm R (AdjoinRoot.mk G H)) =
      Algebra.norm S (AdjoinRoot.mk (G.map f) (H.map f)) := by
  nontriviality S
  have hG' : (G.map f).Monic := hG.map f
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG').basis, RingHom.map_det]
  let e : Fin (AdjoinRoot.powerBasis' hG).dim ≃ Fin (AdjoinRoot.powerBasis' hG').dim :=
    finCongr (hG.natDegree_map f).symm
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    leftMulMatrix_adjoinRoot_powerBasis', leftMulMatrix_adjoinRoot_powerBasis', ← coeff_map,
    map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rfl

end AdjoinRootNorm

-- Project 11 · P.M53384 · lines 10–35
section CharpolyMul

variable {R : Type} [CommRing R]

/-- Characteristic polynomial of left multiplication by `AdjoinRoot.mk g A` over `R[X]`. -/
def charpolyMul (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

/-- `charpolyMul g A hg` is monic. -/
theorem charpolyMul_monic (g A : R[X][X]) (hg : g.Monic) : (charpolyMul g A hg).Monic :=
  Matrix.charpoly_monic _

/-- The degree of `charpolyMul g A hg` equals `g.natDegree`. -/
theorem charpolyMul_natDegree [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (charpolyMul g A hg).natDegree = g.natDegree := by
  rw [charpolyMul, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

/-- Evaluating `charpolyMul g A hg` at `A(t, y)` vanishes whenever `g(t, y) = 0`. -/
theorem eval₂_charpolyMul {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (charpolyMul g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have hchar : aeval (AdjoinRoot.mk g A) (charpolyMul g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, charpolyMul, Matrix.aeval_self_charpoly]
  have h := congrArg φ hchar
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end CharpolyMul

-- Project 11 · P.M01614 · lines 10–74
section HomogenizePoly

variable {F : Type} [Field F]

/-- Homogenize a univariate polynomial `p : F[X]` to degree `D` in `BivariatePoly F`. -/
def homogenizePoly (D : ℕ) (p : F[X]) : BivariatePoly F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def homogenizeExp (D k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma homogenizeExp_one (D k : ℕ) : homogenizeExp D k 1 = k := by
  simp [homogenizeExp]

private lemma homogenizeExp_injective (D : ℕ) : Function.Injective (homogenizeExp D) :=
  fun _ _ h => by simpa [homogenizeExp_one] using congrArg (· 1) h

private lemma coeff_homogenizePoly_homogenizeExp (D : ℕ) (p : F[X]) (k : ℕ) :
    (homogenizePoly D p).coeff (homogenizeExp D k) = p.coeff k := by
  classical
  rw [homogenizePoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if homogenizeExp D j = homogenizeExp D k then p.coeff j else 0) = p.coeff k
  simp_rw [(homogenizeExp_injective D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma coeff_homogenizePoly_of_ne (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, homogenizeExp D k ≠ m) : (homogenizePoly D p).coeff m = 0 := by
  classical
  rw [homogenizePoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma support_homogenizePoly (D : ℕ) (p : F[X]) :
    (homogenizePoly D p).support = p.support.map ⟨homogenizeExp D, homogenizeExp_injective D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, not_and] at hne
    refine h (coeff_homogenizePoly_of_ne D p fun k hk => ?_)
    subst hk
    exact hne k (by rwa [coeff_homogenizePoly_homogenizeExp] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [coeff_homogenizePoly_homogenizeExp]

/-- `homogenizePoly D p` is homogeneous of degree `D` whenever `p.natDegree ≤ D`. -/
theorem isHomogeneous_homogenizePoly {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (homogenizePoly D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

/-- Evaluating `homogenizePoly D p` at `![1, t]` recovers `p.eval₂ φ t`. -/
theorem eval₂Hom_homogenizePoly {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (homogenizePoly D p) = p.eval₂ φ t := by
  rw [homogenizePoly, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

/-- The multivariate coefficient height sum of `homogenizePoly D p` equals the univariate sum. -/
theorem mvPolyHeight_homogenizePoly [NumberField F] (D : ℕ) (p : F[X]) :
    mvPolyHeight (homogenizePoly D p) = ∑ k ∈ p.support, absoluteLogHeight (p.coeff k) := by
  rw [mvPolyHeight, support_homogenizePoly, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, coeff_homogenizePoly_homogenizeExp]

end HomogenizePoly

-- Project 11 · P.M00305 · lines 12–212
section RootHeightBound

variable {K : Type} [Field K] [NumberField K]

private lemma absVal_leadingCoeff_mul_max_le {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {Q : F[X]} (hQ : Q ≠ 0) {α : F} (h : Q.eval α = 0) :
    v Q.leadingCoeff * max (v α) 1 ≤ 2 * ⨆ k : Fin (Q.natDegree + 1), v (Q.coeff k) := by
  set n := Q.natDegree
  set M := ⨆ k : Fin (n + 1), v (Q.coeff k)
  have hM : ∀ k ≤ n, v (Q.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v Q.leadingCoeff ≤ M := hM n le_rfl
  have hleadPos : 0 < v Q.leadingCoeff := v.pos (leadingCoeff_ne_zero.mpr hQ)
  rcases le_or_gt (v α) 1 with hα | hα
  · rw [max_eq_right hα, mul_one]
    linarith
  · rw [max_eq_left hα.le]
    have hsum : Q.leadingCoeff * α ^ n = -∑ i ∈ Finset.range n, Q.coeff i * α ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v α
    have h1 : v Q.leadingCoeff * r ^ n ≤ M * ∑ i ∈ Finset.range n, r ^ i := by
      calc v Q.leadingCoeff * r ^ n = v (Q.leadingCoeff * α ^ n) := by
            rw [map_mul, map_pow]
        _ = v (∑ i ∈ Finset.range n, Q.coeff i * α ^ i) := by
            rw [hsum, AbsoluteValue.map_neg]
        _ ≤ ∑ i ∈ Finset.range n, v (Q.coeff i * α ^ i) := v.sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, M * r ^ i := by
            gcongr with i hi
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_right (hM i (by simp at hi; omega)) (by positivity)
        _ = M * ∑ i ∈ Finset.range n, r ^ i := by rw [Finset.mul_sum]
    have hg := geom_sum_mul r n
    have hMPos : 0 < M := lt_of_lt_of_le hleadPos hlead
    have hrn : 0 < r ^ n := by positivity
    have h2 : v Q.leadingCoeff * (r - 1) * r ^ n < M * r ^ n := by
      calc v Q.leadingCoeff * (r - 1) * r ^ n = v Q.leadingCoeff * r ^ n * (r - 1) := by ring
        _ ≤ M * (∑ i ∈ Finset.range n, r ^ i) * (r - 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = M * (r ^ n - 1) := by rw [mul_assoc, hg]
        _ < M * r ^ n := by nlinarith
    have h3 : v Q.leadingCoeff * (r - 1) < M := lt_of_mul_lt_mul_right h2 hrn.le
    nlinarith

private lemma absVal_leadingCoeff_mul_max_le_nonarch {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hnonarch : IsNonarchimedean v) {Q : F[X]} (hQ : Q ≠ 0) {α : F}
    (h : Q.eval α = 0) :
    v Q.leadingCoeff * max (v α) 1 ≤ ⨆ k : Fin (Q.natDegree + 1), v (Q.coeff k) := by
  set n := Q.natDegree
  set M := ⨆ k : Fin (n + 1), v (Q.coeff k)
  have hM : ∀ k ≤ n, v (Q.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v Q.leadingCoeff ≤ M := hM n le_rfl
  have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  rcases le_or_gt (v α) 1 with hα | hα
  · rw [max_eq_right hα, mul_one]
    exact hlead
  · rw [max_eq_left hα.le]
    have hsum : Q.leadingCoeff * α ^ n = -∑ i ∈ Finset.range n, Q.coeff i * α ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v α
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      rcases Nat.eq_zero_or_eq_succ_pred n with h0 | h0
      · rw [h0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, neg_zero] at hsum
        exact absurd hsum hl
      · exact ⟨_, h0⟩
    have hne : (Finset.range n).Nonempty := ⟨0, by simp [hm]⟩
    have h1 : v Q.leadingCoeff * (r * r ^ m) ≤ M * r ^ m := by
      calc v Q.leadingCoeff * (r * r ^ m) = v (Q.leadingCoeff * α ^ n) := by
            rw [map_mul, map_pow, hm, pow_succ, mul_comm (r ^ m) r]
        _ = v (∑ i ∈ Finset.range n, Q.coeff i * α ^ i) := by
            rw [hsum, AbsoluteValue.map_neg]
        _ ≤ (Finset.range n).sup' hne (fun i => v (Q.coeff i * α ^ i)) :=
            hnonarch.apply_sum_le_sup hne
        _ ≤ M * r ^ m := by
            refine Finset.sup'_le hne _ fun i hi => ?_
            have hi' : i ≤ m := by simp at hi; omega
            rw [map_mul, map_pow]
            exact mul_le_mul (hM i (by omega)) (pow_le_pow_right₀ hα.le hi') (by positivity)
              (lt_of_lt_of_le (v.pos hl) hlead).le
    have hrm : 0 < r ^ m := by positivity
    have : v Q.leadingCoeff * r * r ^ m ≤ M * r ^ m := by rw [mul_assoc]; exact h1
    exact le_of_mul_le_mul_right this hrm

private lemma iSup_absVal_smul_pair {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (c α : F) :
    ⨆ i, v ((c • ![α, 1]) i) = v c * max (v α) 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← Real.mul_iSup_of_nonneg (v.nonneg c)]
  congr 1
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp))

open Height AdmissibleAbsValues in
private lemma mulHeight₁_le_of_eval_eq_zero {F : Type*} [Field F] [Height.AdmissibleAbsValues F]
    {Q : F[X]} (hQ : Q ≠ 0) {α : F} (h : Q.eval α = 0) :
    Height.mulHeight₁ α ≤ 2 ^ Height.totalWeight F *
      Height.mulHeight (fun k : Fin (Q.natDegree + 1) => Q.coeff k) := by
  have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hx : (fun k : Fin (Q.natDegree + 1) => Q.coeff k) ≠ 0 := fun H => by
    have := congrFun H (Fin.last _)
    simp only [Fin.val_last, Pi.zero_apply] at this
    exact hl this
  have hy : Q.leadingCoeff • ![α, 1] ≠ 0 := fun H => by
    simpa [hl] using congrFun H 1
  rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hl, mulHeight_eq hy,
    mulHeight_eq hx]
  simp only [iSup_absVal_smul_pair]
  rw [← mul_assoc]
  have harch : (archAbsVal.map fun v : AbsoluteValue F ℝ => v Q.leadingCoeff * max (v α) 1).prod ≤
      2 ^ totalWeight F * (archAbsVal.map fun v : AbsoluteValue F ℝ =>
        ⨆ k : Fin (Q.natDegree + 1), v (Q.coeff k)).prod := by
    have h2 : (2 : ℝ) ^ totalWeight F = (archAbsVal.map fun _ : AbsoluteValue F ℝ =>
        (2 : ℝ)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
    rw [h2, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
      fun v _ => absVal_leadingCoeff_mul_max_le v hQ h
  have hnon : ∏ᶠ v : nonarchAbsVal (K := F), v.val Q.leadingCoeff * max (v.val α) 1 ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k : Fin (Q.natDegree + 1), v.val (Q.coeff k) :=
    finprod_le_finprod₀ (by fun_prop)
      (fun v => mul_nonneg (v.val.nonneg _) (le_max_of_le_right zero_le_one)) (by fun_prop) fun v =>
      absVal_leadingCoeff_mul_max_le_nonarch (isNonarchimedean _ v.prop) hQ h
  have h0 : 0 ≤ (archAbsVal.map fun v : AbsoluteValue F ℝ => v Q.leadingCoeff * max (v α) 1).prod :=
    Multiset.prod_map_nonneg fun v _ => mul_nonneg (v.nonneg _) (le_max_of_le_right zero_le_one)
  exact mul_le_mul harch hnon (finprod_nonneg fun _ => by positivity) (h0.trans harch)

private lemma mulHeight_le_exp_of_house_le {ι : Type*} [Finite ι] {a : ι → 𝓞 K} (ha : a ≠ 0)
    {Λ : ℝ} (hΛ : ∀ i, Real.log (max 1 (house (a i : K))) ≤ Λ) :
    Height.mulHeight (fun i => (a i : K)) ≤ Real.exp Λ ^ finrank ℚ K := by
  have ha' : (fun i => (a i : K)) ≠ 0 := fun H => ha (funext fun i => by
    simpa using congrFun H i)
  rw [NumberField.mulHeight_eq ha']
  have hN := absNorm_mul_finprod_finitePlace_eq_one ha
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K) ≤ 1 := by
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K) :=
      finprod_nonneg fun v => Real.iSup_nonneg fun i => v.1.nonneg _
    have h1 : (1 : ℝ) ≤ (Ideal.span (Set.range a)).absNorm := by
      rcases Nat.eq_zero_or_pos (Ideal.span (Set.range a)).absNorm with h | h
      · rw [h, Nat.cast_zero, zero_mul] at hN
        exact absurd hN zero_ne_one
      · exact_mod_cast h
    nlinarith
  have hw : ∀ w : InfinitePlace K, ⨆ i, w (a i : K) ≤ Real.exp Λ := fun w => by
    have : Nonempty ι := (Function.ne_iff.mp ha).nonempty
    refine ciSup_le fun i => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a i : K)‖ ≤ house (a i : K) := norm_embedding_le_house _ _
      _ ≤ max 1 (house (a i : K)) := le_max_right _ _
      _ ≤ Real.exp Λ := (Real.log_le_iff_le_exp (by positivity)).mp (hΛ i)
  have harch : ∏ w : InfinitePlace K, (⨆ i, w (a i : K)) ^ w.mult ≤ Real.exp Λ ^ finrank ℚ K := by
    calc ∏ w : InfinitePlace K, (⨆ i, w (a i : K)) ^ w.mult
        ≤ ∏ w : InfinitePlace K, Real.exp Λ ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (Real.iSup_nonneg fun i => w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg fun i => w.1.nonneg _) (hw w) _
      _ = Real.exp Λ ^ finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc (∏ w : InfinitePlace K, (⨆ i, w (a i : K)) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K)
      ≤ Real.exp Λ ^ finrank ℚ K * 1 :=
        mul_le_mul harch hfin (finprod_nonneg fun v => Real.iSup_nonneg fun i => v.1.nonneg _)
          (by positivity)
    _ = Real.exp Λ ^ finrank ℚ K := mul_one _

/-- Any root `t₀ : K` of a nonzero polynomial `P : (𝓞 K)[X]` with log-house bound `Λ` satisfies
`absoluteLogHeight t₀ ≤ Λ + 1`. -/
theorem absoluteLogHeight_le_of_root {P : (𝓞 K)[X]} {Λ : ℝ} (hP0 : P ≠ 0)
    (hP : ∀ k, Real.log (max 1 (house ((P.coeff k : 𝓞 K) : K))) ≤ Λ) {t₀ : K}
    (h : (P.map (algebraMap (𝓞 K) K)).eval t₀ = 0) : absoluteLogHeight t₀ ≤ Λ + 1 := by
  set Q := P.map (algebraMap (𝓞 K) K)
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP0
  set a : Fin (Q.natDegree + 1) → 𝓞 K := fun k => P.coeff k
  have hQa : (fun k : Fin (Q.natDegree + 1) => Q.coeff k) = fun k => (a k : K) := by
    funext k
    simp [Q, a, coeff_map]
  have ha : a ≠ 0 := fun H => by
    have hx : (fun k : Fin (Q.natDegree + 1) => Q.coeff k) ≠ 0 := fun H' =>
      (leadingCoeff_ne_zero.mpr hQ) (by
        have := congrFun H' (Fin.last _)
        simp only [Fin.val_last, Pi.zero_apply] at this
        exact this)
    apply hx
    rw [hQa, H]
    funext k
    simp
  have hmul := mulHeight₁_le_of_eval_eq_zero hQ h
  rw [hQa] at hmul
  have hb := mulHeight_le_exp_of_house_le ha (fun k => hP k)
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hwt : Height.totalWeight K = finrank ℚ K := totalWeight_eq_finrank K
  have hbound : Height.mulHeight₁ t₀ ≤ (2 * Real.exp Λ) ^ finrank ℚ K := by
    rw [mul_pow, ← hwt]
    exact hmul.trans (mul_le_mul_of_nonneg_left (hwt ▸ hb) (by positivity))
  have hlog : Height.logHeight₁ t₀ ≤ finrank ℚ K * (Real.log 2 + Λ) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    calc Real.log (Height.mulHeight₁ t₀) ≤ Real.log ((2 * Real.exp Λ) ^ finrank ℚ K) :=
          Real.log_le_log (Height.mulHeight₁_pos _) hbound
      _ = finrank ℚ K * (Real.log 2 + Λ) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos Λ).ne', Real.log_exp]
  rw [absoluteLogHeight, div_le_iff₀ hd]
  have := Real.log_two_lt_d9
  nlinarith

end RootHeightBound

-- Project 11 · P.M85033 · lines 10–269
section QuotientCoeffHeight

variable {K : Type} [Field K] [NumberField K]

private lemma absoluteLogHeight_le_log_house_of_isIntegral {x : K} (hx : IsIntegral ℤ x) :
    absoluteLogHeight x ≤ Real.log (max 1 (house x)) := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := ⟨⟨x, hx⟩, rfl⟩
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [absoluteLogHeight, div_le_iff₀ hd, NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (algebraMap (𝓞 K) K a)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have h1 : v (algebraMap (𝓞 K) K a) ≤ 1 := by
      rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
      exact FinitePlace.norm_le_one K (FinitePlace.maximalIdeal v) a
    rw [Real.posLog_def]
    exact max_eq_left (Real.log_nonpos (by positivity) h1)
  rw [hfin, add_zero]
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (algebraMap (𝓞 K) K a))
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (house (algebraMap (𝓞 K) K a))) := by
        refine Finset.sum_le_sum fun v _ => ?_
        gcongr
        rw [← Real.posLog_eq_log_max_one (house_nonneg _)]
        rw [← InfinitePlace.norm_embedding_eq]
        refine Real.posLog_le_posLog ?_ ?_
        · linarith [norm_nonneg (v.embedding (algebraMap (𝓞 K) K a))]
        exact norm_embedding_le_house _ _
    _ = Real.log (max 1 (house (algebraMap (𝓞 K) K a))) * finrank ℚ K := by
        rw [← Finset.sum_mul, mul_comm, ← InfinitePlace.sum_mult_eq]
        push_cast
        ring

omit [NumberField K] in
private lemma coeff_mul_eq_sum (F G : K[X]) (m : ℕ) :
    (F * G).coeff m =
      ∑ b ∈ Finset.range (G.natDegree + 1), (if b ≤ m then F.coeff (m - b) else 0) * G.coeff b := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs <;> simp

private lemma house_coeff_mul_le (F G : K[X]) {A B : ℝ} (hF : ∀ j, house (F.coeff j) ≤ A)
    (hG : ∀ j, house (G.coeff j) ≤ B) (m : ℕ) :
    house ((F * G).coeff m) ≤ (G.natDegree + 1) * (A * B) := by
  have hA : 0 ≤ A := (house_nonneg _).trans (hF 0)
  rw [coeff_mul_eq_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ b ∈ Finset.range (G.natDegree + 1),
        house ((if b ≤ m then F.coeff (m - b) else 0) * G.coeff b)
      ≤ ∑ b ∈ Finset.range (G.natDegree + 1), A * B := by
        refine Finset.sum_le_sum fun b _ => (house_mul_le _ _).trans ?_
        refine mul_le_mul ?_ (hG b) (house_nonneg _) hA
        split_ifs
        · exact hF _
        · simpa [house] using hA
    _ = (G.natDegree + 1) * (A * B) := by simp

private lemma house_coeff_pow_le (G : K[X]) {B : ℝ} (hG : ∀ j, house (G.coeff j) ≤ B)
    (k m : ℕ) : house ((G ^ k).coeff m) ≤ ((G.natDegree + 1) * B) ^ k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs
    · simpa using (house_intCast (K := K) 1).le
    · have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [h0]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ]
    refine (house_coeff_mul_le _ _ ih hG m).trans (le_of_eq ?_)
    ring

private lemma house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  have hneg : house (-y) = house y := by simp [house]
  rw [sub_eq_add_neg, ← hneg]
  exact house_add_le _ _

private lemma isIntegral_and_house_quotient_coeff (Q E : K[X]) {H M : ℝ} (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hPi : ∀ j, IsIntegral ℤ ((Q * E).coeff j)) (hEi : ∀ j, IsIntegral ℤ (E.coeff j))
    (hProd : ∀ j, house ((Q * E).coeff j) ≤ H) (hE : ∀ j, house (E.coeff j) ≤ M) (r : ℕ)
    (hr : r ≤ Q.natDegree) :
    IsIntegral ℤ (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ∧
      house (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ≤
        H * ((E.natDegree + 1) * M) ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  set c := E.leadingCoeff with hc
  have hc' : c = E.coeff e := rfl
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hcM : house c ≤ M := hc' ▸ hE e
  have key : c ^ (r + 1) * Q.coeff (n - r) = c ^ r * (Q * E).coeff (n - r + e) -
      ∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b := by
    rw [coeff_mul_eq_sum, Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_left (by simp only [Finset.mem_range] at hb; omega)], Finset.sum_range_succ,
      Nat.add_sub_cancel, ← hc', ← he, mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    ring
  set T : ℝ := if r = 0 then 0 else H * M ^ r * (e + 1) ^ (r - 1) with hT
  have hT0 : 0 ≤ T := by rw [hT]; split_ifs <;> positivity
  have hterm : ∀ b ∈ Finset.range e, IsIntegral ℤ (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ∧
      house (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ T := by
    intro b hb
    simp only [Finset.mem_range] at hb
    by_cases hs : r < e - b
    · have hz : Q.coeff (n - r + e - b) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [hz, mul_zero, zero_mul, h0]
      exact ⟨isIntegral_zero, hT0⟩
    · rw [not_lt] at hs
      obtain ⟨hu, hhouse⟩ := ih (r - (e - b)) (by omega) (by omega)
      have hidx : n - r + e - b = n - (r - (e - b)) := by omega
      have hsplit : c ^ r * Q.coeff (n - r + e - b) * E.coeff b =
          c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) * E.coeff b := by
        rw [hidx, ← mul_assoc, ← pow_add]
        congr 3
        omega
      rw [hsplit]
      refine ⟨((hEi e).pow _ |>.mul hu).mul (hEi b), ?_⟩
      have hr0 : r ≠ 0 := by omega
      rw [hT, ite_eq_right hr0]
      calc house (c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) *
            E.coeff b)
          ≤ M ^ (e - b - 1) * (H * ((e + 1) * M) ^ (r - (e - b))) * M := by
            refine (house_mul_le _ _).trans (mul_le_mul ?_ (hE b) (house_nonneg _) (by positivity))
            refine (house_mul_le _ _).trans (mul_le_mul ?_ hhouse (house_nonneg _) (by positivity))
            exact (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hcM _)
        _ = H * M ^ r * (e + 1) ^ (r - (e - b)) := by
            have : M ^ (e - b - 1) * M ^ (r - (e - b)) * M = M ^ r := by
              rw [← pow_add, ← pow_succ]
              congr 1
              omega
            rw [mul_pow, ← this]
            ring
        _ ≤ H * M ^ r * (e + 1) ^ (r - 1) := by
            gcongr
            · linarith
            · omega
  refine ⟨?_, ?_⟩
  · rw [key]
    exact ((hEi e).pow _ |>.mul (hPi _)).sub (IsIntegral.sum _ fun b hb => (hterm b hb).1)
  · rw [key]
    refine (house_sub_le _ _).trans ?_
    have h1 : house (c ^ r * (Q * E).coeff (n - r + e)) ≤ M ^ r * H :=
      (house_mul_le _ _).trans (mul_le_mul ((house_pow _ _).le.trans
        (pow_le_pow_left₀ (house_nonneg _) hcM _)) (hProd _) (house_nonneg _) (by positivity))
    have h2 : house (∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ e * T :=
      (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun b hb => (hterm b hb).2).trans
        (by simp))
    refine (add_le_add h1 h2).trans ?_
    rw [hT]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · rw [ite_eq_right h.ne']
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have h1pow : (1 : ℝ) ≤ (e + 1) ^ r' :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
      have hHM : 0 ≤ H * M ^ (r' + 1) := by positivity
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ (_ + 1 : ℝ) r']
      nlinarith [mul_le_mul_of_nonneg_left h1pow hHM, (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

/-- Bound on `absoluteLogHeight` of coefficients of an exact quotient `P / D ^ k` of polynomials
over `𝓞 K`. -/
theorem absoluteLogHeight_coeff_div_pow_le {P D : (𝓞 K)[X]} (k : ℕ) {ℓ : ℝ} (hD : D ≠ 0)
    (hdvd : D.map (algebraMap (𝓞 K) K) ^ k ∣ P.map (algebraMap (𝓞 K) K))
    (hP : ∀ j, Real.log (max 1 (house ((P.coeff j : 𝓞 K) : K))) ≤ ℓ)
    (hD' : ∀ j, Real.log (max 1 (house ((D.coeff j : 𝓞 K) : K))) ≤ ℓ) (j : ℕ) :
    absoluteLogHeight ((P.map (algebraMap (𝓞 K) K) / D.map (algebraMap (𝓞 K) K) ^ k).coeff j) ≤
      (4 * P.natDegree + 4) * ((k + 1) * (ℓ + Real.log (D.natDegree + 2)) + Real.log
          (P.natDegree + 2) + 1) := by
  have hinj := RingOfIntegers.coe_injective (K := K)
  have hℓ : 0 ≤ ℓ := (Real.log_nonneg (le_max_left _ _)).trans (hP 0)
  have hp0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D.natDegree := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hlogP2 : 0 ≤ Real.log (P.natDegree + 2) := Real.log_nonneg (by linarith)
  have hlogD2 : 0 ≤ Real.log (D.natDegree + 2) := Real.log_nonneg (by linarith)
  have hlogD1 : 0 ≤ Real.log (D.natDegree + 1) := Real.log_nonneg (by linarith)
  have hlog_D_le : Real.log (D.natDegree + 1) ≤ Real.log (D.natDegree + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  set PK := P.map (algebraMap (𝓞 K) K) with hPK
  set DK := D.map (algebraMap (𝓞 K) K) with hDK
  set E := DK ^ k with hE_def
  set Q := PK / E with hQ
  have hE0 : E ≠ 0 := pow_ne_zero _ ((Polynomial.map_ne_zero_iff hinj).mpr hD)
  have hQE : Q * E = PK := by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hE0 hdvd
  by_cases hj : Q = 0 ∨ Q.natDegree < j
  · have hz : Q.coeff j = 0 := by
      rcases hj with h | h
      · rw [h, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt h
    rw [hz, absoluteLogHeight, Height.logHeight₁_zero, zero_div]
    positivity
  rw [not_or, not_lt] at hj
  obtain ⟨hQ0, hj⟩ := hj
  have hhouse_of_log : ∀ x : 𝓞 K, Real.log (max 1 (house (x : K))) ≤ ℓ →
      house (algebraMap (𝓞 K) K x) ≤ Real.exp ℓ :=
    fun x hx => (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)
  have hProd : ∀ i, house (PK.coeff i) ≤ Real.exp ℓ := fun i => by
    rw [coeff_map]; exact hhouse_of_log _ (hP i)
  have hDK_coeff : ∀ i, house (DK.coeff i) ≤ Real.exp ℓ := fun i => by
    rw [coeff_map]; exact hhouse_of_log _ (hD' i)
  set M := ((D.natDegree + 1) * Real.exp ℓ) ^ k with hM_def
  have hE_coeff : ∀ i, house (E.coeff i) ≤ M := fun i => by
    have := house_coeff_pow_le DK hDK_coeff k i
    rwa [hDK, natDegree_map_eq_of_injective hinj] at this
  have hexp1 : 1 ≤ Real.exp ℓ := Real.one_le_exp hℓ
  have hM : 1 ≤ M := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hexp1)
  have hPi : ∀ i, IsIntegral ℤ ((Q * E).coeff i) := fun i => by
    rw [hQE, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  have hEi : ∀ i, IsIntegral ℤ (E.coeff i) := fun i => by
    rw [hE_def, hDK, ← Polynomial.map_pow, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  have hdeg : n + e = P.natDegree := by
    rw [hn, he, ← natDegree_mul hQ0 hE0, hQE, hPK, natDegree_map_eq_of_injective hinj]
  set r := n - j with hr
  obtain ⟨hu, hhouse⟩ := isIntegral_and_house_quotient_coeff Q E (Real.exp_pos ℓ).le hM hPi hEi
    (by rw [hQE]; exact hProd) hE_coeff r (by omega)
  have hnr : n - r = j := by omega
  rw [← hn, hnr] at hu hhouse
  set c := E.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hE0
  have hcM : house c ≤ M := hE_coeff e
  have hsplit : Q.coeff j = (c ^ (r + 1))⁻¹ * (c ^ (r + 1) * Q.coeff j) := by
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hc0)]
  have hht_split : absoluteLogHeight (Q.coeff j) ≤
      (r + 1) * absoluteLogHeight c + absoluteLogHeight (c ^ (r + 1) * Q.coeff j) := by
    conv_lhs => rw [hsplit]
    simp only [absoluteLogHeight]
    rw [← mul_div_assoc, ← add_div]
    gcongr
    refine (Height.logHeight₁_mul_le _ _).trans (le_of_eq ?_)
    rw [Height.logHeight₁_inv, Height.logHeight₁_pow]
    push_cast
    ring
  have hc1 : absoluteLogHeight c ≤ Real.log M :=
    (absoluteLogHeight_le_log_house_of_isIntegral (hEi e)).trans
      (Real.log_le_log (by positivity) (max_le hM hcM))
  have hu1 : absoluteLogHeight (c ^ (r + 1) * Q.coeff j) ≤
      Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) := by
    refine (absoluteLogHeight_le_log_house_of_isIntegral hu).trans
      (Real.log_le_log (by positivity) (max_le ?_ hhouse))
    exact one_le_mul_of_one_le_of_one_le hexp1 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) hM))
  have hlogM : Real.log M = k * (Real.log (D.natDegree + 1) + ℓ) := by
    rw [hM_def, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hlog_prod : Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) =
      ℓ + r * (Real.log (e + 1) + Real.log M) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
  have hrp : (r : ℝ) ≤ P.natDegree := by exact_mod_cast (show r ≤ P.natDegree by omega)
  have hlog_e1 : Real.log (e + 1) ≤ Real.log (P.natDegree + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have : (e : ℝ) ≤ P.natDegree := by exact_mod_cast (show e ≤ P.natDegree by omega)
    linarith
  have hlog_e1_nonneg : 0 ≤ Real.log (e + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  refine hht_split.trans ?_
  rw [hlog_prod, hlogM] at hu1
  rw [hlogM] at hc1
  have hX : k * (Real.log (D.natDegree + 1) + ℓ) ≤ (k + 1) * (ℓ + Real.log (D.natDegree + 2)) := by
    nlinarith
  have hk_nonneg : 0 ≤ k * (Real.log (D.natDegree + 1) + ℓ) := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith [mul_le_mul hrp hX hk_nonneg hp0, mul_le_mul hrp hlog_e1 hlog_e1_nonneg hp0,
    mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ r + 1)]

end QuotientCoeffHeight

end MordellPlaneCurvesReading
