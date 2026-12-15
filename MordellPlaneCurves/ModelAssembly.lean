import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic

/-!
# Norm denominator lower bound to weighted polynomial curve data

Reading edition of project 11, `P.M09888` (lines 8–435).
Combines weighted matrix degree bounds for the companion matrix of a weighted monic polynomial,
determinant formulas for norms in `AdjoinRoot`, and the differentiation chain rule on a
function field chart to derive `ModelData` from a lower bound on shifted norm
denominator degrees (`ResultantDegreeBoundProp`).
-/

noncomputable section

namespace MordellPlaneCurvesReading

open Polynomial IntermediateField Module

section Degrees

variable {F : Type} [Field F]

-- Project 11 · P.M09888 · lines 11–64
private def supportDegreeAtMost (x : BivariatePoly F) (d : ℤ) : Prop :=
  ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma support_degree_zero (d : ℤ) :
    supportDegreeAtMost (0 : BivariatePoly F) d := by
  simp [supportDegreeAtMost]

private lemma supportDegreeAtMost.mono {x : BivariatePoly F} {d e : ℤ}
    (h : supportDegreeAtMost x d) (hde : d ≤ e) : supportDegreeAtMost x e :=
  fun m hm => (h m hm).trans hde

private lemma supportDegreeAtMost.add {x y : BivariatePoly F} {d : ℤ}
    (hx : supportDegreeAtMost x d) (hy : supportDegreeAtMost y d) :
    supportDegreeAtMost (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma supportDegreeAtMost.neg {x : BivariatePoly F} {d : ℤ}
    (hx : supportDegreeAtMost x d) : supportDegreeAtMost (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma support_degree_sum {ι : Type*} (s : Finset ι) (f : ι → BivariatePoly F)
    {d : ℤ} (h : ∀ k ∈ s, supportDegreeAtMost (f k) d) :
    supportDegreeAtMost (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => supportDegreeAtMost x d) (fun _ _ hx hy => hx.add hy)
    (support_degree_zero d) h

private lemma supportDegreeAtMost.mul {x y : BivariatePoly F} {d e : ℤ}
    (hx : supportDegreeAtMost x d) (hy : supportDegreeAtMost y e) :
    supportDegreeAtMost (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma support_degree_one : supportDegreeAtMost (1 : BivariatePoly F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma support_degree_prod {ι : Type*} (s : Finset ι) (f : ι → BivariatePoly F)
    (d : ι → ℤ) (h : ∀ k ∈ s, supportDegreeAtMost (f k) (d k)) :
    supportDegreeAtMost (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using support_degree_one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma support_degree_of_homogeneous {x : BivariatePoly F} {n : ℕ}
    (h : x.IsHomogeneous n) : supportDegreeAtMost x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma total_degree_le_of_support_degree {x : BivariatePoly F} {n : ℕ}
    (h : supportDegreeAtMost x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section MatrixWeights

variable {F : Type} [Field F] {n : ℕ}

-- Project 11 · P.M09888 · lines 71–162
private lemma support_degree_C (c : F) :
    supportDegreeAtMost (MvPolynomial.C c : BivariatePoly F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def matrixDegreeAtMost (a : ℕ) (w : ℤ)
    (E : Matrix (Fin n) (Fin n) (BivariatePoly F)) : Prop :=
  ∀ i j : Fin n, supportDegreeAtMost (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma matrix_degree_one (a : ℕ) :
    matrixDegreeAtMost a 0 (1 : Matrix (Fin n) (Fin n) (BivariatePoly F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact support_degree_one.mono (le_of_eq (by ring))
  · exact support_degree_zero _

private lemma matrixDegreeAtMost.mul {a : ℕ} {w v : ℤ}
    {E E' : Matrix (Fin n) (Fin n) (BivariatePoly F)} (hE : matrixDegreeAtMost a w E)
    (hE' : matrixDegreeAtMost a v E') : matrixDegreeAtMost a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact support_degree_sum _ _ fun k _ => ((hE i k).mul (hE' k j)).mono (le_of_eq (by ring))

private lemma matrixDegreeAtMost.pow {a : ℕ} {w : ℤ}
    {E : Matrix (Fin n) (Fin n) (BivariatePoly F)} (hE : matrixDegreeAtMost a w E)
    (k : ℕ) : matrixDegreeAtMost a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using matrix_degree_one (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma matrixDegreeAtMost.smul {a : ℕ} {w v : ℤ} {c : BivariatePoly F}
    {E : Matrix (Fin n) (Fin n) (BivariatePoly F)} (hc : supportDegreeAtMost c v)
    (hE : matrixDegreeAtMost a w E) : matrixDegreeAtMost a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma matrix_degree_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) (BivariatePoly F)) {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, matrixDegreeAtMost a w (f k)) :
    matrixDegreeAtMost a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact support_degree_sum _ _ fun k hk => h k hk i j

private lemma matrix_degree_aeval {a : ℕ} {w : ℤ}
    {E : Matrix (Fin n) (Fin n) (BivariatePoly F)} (hE : matrixDegreeAtMost a a E)
    (H : (BivariatePoly F)[X]) (hH : ∀ k, supportDegreeAtMost (H.coeff k) (w - a * k)) :
    matrixDegreeAtMost a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine matrix_degree_sum _ _ fun k _ => ?_
  have := matrixDegreeAtMost.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma support_degree_det {a : ℕ} {w : ℤ}
    {E : Matrix (Fin n) (Fin n) (BivariatePoly F)} (hE : matrixDegreeAtMost a w E) :
    supportDegreeAtMost E.det (n * w) := by
  rw [Matrix.det_apply]
  refine support_degree_sum _ _ fun σ _ => ?_
  have hProdWeight : supportDegreeAtMost (∏ i, E (σ i) i) (n * w) := by
    have := support_degree_prod Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact hProdWeight.neg

private def rootMultiplicationMatrix {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma left_mul_root_eq_root_matrix {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
      rootMultiplicationMatrix G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
    (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma norm_mk_eq_det_aeval_root_matrix {R : Type*} [CommRing R] {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (rootMultiplicationMatrix G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
    ← aeval_algHom_apply, left_mul_root_eq_root_matrix hG]
  rfl

end MatrixWeights

section Resultant

variable {F : Type} [Field F]

-- Project 11 · P.M09888 · lines 169–255
private lemma X_pow_nat_degree_mod_by_monic {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) : X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
    (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma matrix_degree_root_matrix {G : (BivariatePoly F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    matrixDegreeAtMost a a (rootMultiplicationMatrix G) := by
  intro i j
  simp only [rootMultiplicationMatrix, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact support_degree_one.mono (le_of_eq (by rw [e]; ring))
    · exact support_degree_zero _
  · have hSuccEqDegree : (j : ℕ) + 1 = G.natDegree := by omega
    rw [hSuccEqDegree, X_pow_nat_degree_mod_by_monic hG, coeff_sub, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt hi), zero_sub]
    refine (support_degree_of_homogeneous (hom i hi.le)).neg.mono (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ) = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hSuccEqDegree.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma derivative_norm_total_degree_le {G : (BivariatePoly F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (resultantNorm G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, supportDegreeAtMost ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : BivariatePoly F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((support_degree_of_homogeneous (hom (k + 1) hk)).mul (support_degree_C _)).mono
        (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ) - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact support_degree_zero _
  have := support_degree_det (matrix_degree_aeval (matrix_degree_root_matrix hG hom) _ hD)
  rw [resultantNorm, norm_mk_eq_det_aeval_root_matrix hG]
  exact total_degree_le_of_support_degree (by rw [Nat.cast_mul]; exact this)

private lemma map_norm_adjoin_root_mk {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {G : R[X]} (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) =
      Algebra.norm S (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [norm_mk_eq_det_aeval_root_matrix hG, norm_mk_eq_det_aeval_root_matrix (hG.map φ),
    RingHom.map_det]
  have hNatDegree : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr hNatDegree
  have hMapMatrixReindex :
      φ.mapMatrix (rootMultiplicationMatrix G) =
        Matrix.reindex e e (rootMultiplicationMatrix (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, rootMultiplicationMatrix, Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have hMapAeval : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [hMapAeval, hMapMatrixReindex, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply,
    Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self]

end Resultant

section ChartChainRule

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

-- Project 11 · P.M09888 · lines 259–303
private lemma derivation_eval_eq_eval_pderiv (C : CurveModel Ω)
    (i : K →+* AlgebraicNumbers) (P : BivariatePoly K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
        (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.dtEqOne]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hX]

private lemma derivation_eval_chain_rule (C : CurveModel Ω)
    (i : K →+* AlgebraicNumbers) (s : Ω) (P : (BivariatePoly K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s) =
      (pderivPoly 1 P).eval₂
        (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s +
      (derivative P).eval₂
        (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (pderivPoly 1 P).eval₂ ψ s =
      ∑ j ∈ P.support, ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [pderivPoly, eval₂_finsetSum, eval₂_monomial]
  have hDerivativeEvalSum :
      (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, hDerivativeEvalSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_eval_eq_eval_pderiv]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma dehomogenize_nat_degree_le (i : K →+* AlgebraicNumbers) (P : BivariatePoly K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
    Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end ChartChainRule

-- Project 11 · P.M09888 · lines 306–434
/-- Converts a lower bound on shifted norm denominators into `ModelData`, proving
geometric irreducibility and the resultant common-divisor degree bound
`h.totalDegree + 2 * N < a * N * (N - 1)`. -/
theorem data_of_norm_denominator_bound : ResultantDegreeBoundProp := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF hGSpec hs hR
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  let baseHom : BivariatePoly K →+* AlgebraicNumbers⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp i)
      ![1, AdjoinSimple.gen AlgebraicNumbers C.t]
  set ψ : BivariatePoly K →+* Ω :=
    MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] with hPsiDef
  have hψ : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp baseHom = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [baseHom, ψ]
    · fin_cases n <;> simp [baseHom, ψ]
  have hAevalMapEq : ∀ P : (BivariatePoly K)[X], aeval s (P.map baseHom) = P.eval₂ ψ s :=
    fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : AlgebraicNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact hGSpec)
  have hsi : IsIntegral AlgebraicNumbers⟮C.t⟯ s := .of_finite _ s
  have hMapEqMinpoly : G.map baseHom = minpoly AlgebraicNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map baseHom)
      (minpoly.dvd _ s (by rw [hAevalMapEq]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : AlgebraicNumbers⟮C.t⟯[X],
      Algebra.norm AlgebraicNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgebraicNumbers⟮C.t⟯ s) p) =
        Algebra.norm AlgebraicNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgebraicNumbers⟮C.t⟯ s) ≃ₐ[AlgebraicNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (BivariatePoly K)[X],
      baseHom (resultantNorm G H) = Algebra.norm AlgebraicNumbers⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [resultantNorm, map_norm_adjoin_root_mk baseHom hF.monic, hMapEqMinpoly, hnorm,
      hAevalMapEq]
  have hd := derivation_eval_chain_rule C i s G
  rw [← hPsiDef, hs, map_zero] at hd
  have hf :
      (diffForm G 0 (-1)
        (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
        (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [diffForm, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow,
      map_zero, map_neg, map_one, zero_mul, zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [hPsiDef]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [hPsiDef]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← hAevalMapEq, ← derivative_map, hMapEqMinpoly]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : baseHom (resultantNorm G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ :
      baseHom (resultantNorm G (diffForm G 0 (-1)
        (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
        baseHom (resultantNorm G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : BivariatePoly K →+* AlgebraicNumbers[X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((baseHom P : AlgebraicNumbers⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp baseHom = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
      (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K AlgebraicNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgebraicNumbers := IsAlgClosed.lift
    let closureEval : BivariatePoly (AlgebraicClosure K) →+* AlgebraicNumbers⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp j.toRingHom)
        ![1, AdjoinSimple.gen AlgebraicNumbers C.t]
    have hcomp :
        closureEval.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = baseHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [closureEval, baseHom, RingHom.comp_apply, MvPolynomial.map_C,
          MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [closureEval, baseHom]
    have hClosureMapMonic :
        (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
      hF.monic.map _
    have hirr : Irreducible (G.map baseHom) := hMapEqMinpoly ▸ minpoly.irreducible hsi
    have key : ∀ P : (BivariatePoly (AlgebraicClosure K))[X],
        IsUnit P.leadingCoeff → IsUnit (P.map closureEval) → IsUnit P := by
      intro P hu hPolySpec
      have h0 : closureEval P.leadingCoeff ≠ 0 := (hu.map closureEval).ne_zero
      have hP := natDegree_eq_zero_of_isUnit hPolySpec
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, hClosureMapMonic.leadingCoeff]
      have hMapProd : G.map baseHom = P.map closureEval * Q.map closureEval := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit hMapProd with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h hDividesDerivativeNorm hDividesDirectionalNorm
    obtain ⟨k, hk⟩ := hDividesDerivativeNorm
    obtain ⟨m, hm⟩ := hDividesDirectionalNorm
    have hDeltaProductNeZero := hΔ
    rw [hk, map_mul] at hDeltaProductNeZero
    have hMapHNeZero : baseHom h ≠ 0 := left_ne_zero_of_mul hDeltaProductNeZero
    have hMapKNeZero : baseHom k ≠ 0 := right_ne_zero_of_mul hDeltaProductNeZero
    have hMapMEqMul : baseHom m = baseHom k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ hMapHNeZero this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply hMapKNeZero
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have hDenomDeg := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, hMapMEqMul]; push_cast; ring)
    have hNatDeg : (ρ k).natDegree ≤ k.totalDegree := dehomogenize_nat_degree_le i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have hDerivNormDeg := derivative_norm_total_degree_le hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => hMapHNeZero (by rw [h0, map_zero]))
      (fun h0 => hMapKNeZero (by rw [h0, map_zero])), hF.deg] at hDerivNormDeg
    have e : C.deg * (a * (C.deg - 1)) =
        a * C.deg * (C.deg - 1) := by ring
    omega

end MordellPlaneCurvesReading
