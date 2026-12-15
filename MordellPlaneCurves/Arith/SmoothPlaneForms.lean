import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.PolynomialHeights
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Smooth Plane Curve Derivatives, Resultants, and Absolute Irreducibility

Reading edition of project 11 `P.M10611` smooth-plane-curve form and resultant modules:
- `P.M12130` (lines 1–151): nonvanishing of lifted partial/Z derivatives of `normalizedShear`
  (`exists_evalTernary_deriv_ne_zero_of_isSmoothPlaneCurve`).
- `P.M18363` (lines 1–108): common divisors of homogeneous forms with disjoint projective zero loci
  have degree `0` (`totalDegree_eq_zero_of_dvd_no_common_zero`).
- `P.M74536` (lines 1–85): projective zero locus characterization of `resultantNorm`
  (`eval_resultantNorm_eq_zero_iff`).
- `P.M87905` (lines 1–15): base change of `resultantNorm` along field extensions
  (`map_resultantNorm`).
- `P.M94642` (lines 1–55): nonvanishing of the discriminant `resultantNorm G (derivative G)`
  (`resultantNorm_derivative_ne_zero`).
- `P.M96097` (lines 1–233): absolute irreducibility of `normalizedShear` for smooth plane curves
  (`irreducible_liftBivariateForm_normalizedShear`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

section ShearDerivatives

variable {F : Type} [Field F]

-- Project 11 · P.M12130 · lines 10–150
-- w315522
private theorem coeff_pderivPoly (i : Fin 2) (G : (BivariatePoly F)[X]) (n : ℕ) :
    (pderivPoly i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [pderivPoly, Polynomial.coeff_monomial, h]

-- w493598
private theorem pderivPoly_add (i : Fin 2) (G H : (BivariatePoly F)[X]) :
    pderivPoly i (G + H) = pderivPoly i G + pderivPoly i H := by
  ext1 n
  simp [coeff_pderivPoly]

-- w837436
private theorem pderivPoly_mul (i : Fin 2) (G H : (BivariatePoly F)[X]) :
    pderivPoly i (G * H) = pderivPoly i G * H + G * pderivPoly i H := by
  ext1 n
  simp only [coeff_pderivPoly, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

-- w396567
private theorem pderivPoly_C (i : Fin 2) (a : BivariatePoly F) :
    pderivPoly i (Polynomial.C a) = Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [coeff_pderivPoly, Polynomial.coeff_C, hn]

-- w724294
private theorem pderivPoly_X (i : Fin 2) :
    pderivPoly i (Polynomial.X : (BivariatePoly F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [coeff_pderivPoly, Polynomial.coeff_X, hn, eq_comm]

-- v113546
private theorem derivation_shearHom (u v : F) (δ : (BivariatePoly F)[X] → (BivariatePoly F)[X])
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0) (Q : MvPolynomial (Fin 3) F) :
    δ (shearHom u v Q) =
      ∑ j, shearHom u v (MvPolynomial.pderiv j Q) * δ (shearHom u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, hadd, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

-- w210992
private theorem shearHom_X0 (u v : F) :
    shearHom u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [shearHom]

-- w108519
private theorem shearHom_X1 (u v : F) :
    shearHom u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [shearHom]

-- w095466
private theorem shearHom_X2 (u v : F) :
    shearHom u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [shearHom]

-- w826669
private theorem pderivPoly_zero_shearHom (u v : F) (Q : MvPolynomial (Fin 3) F) :
    pderivPoly 0 (shearHom u v Q) = shearHom u v (MvPolynomial.pderiv 0 Q) := by
  rw [derivation_shearHom u v (pderivPoly 0) (pderivPoly_add 0) (pderivPoly_mul 0)
      (fun c => by simp [pderivPoly_C]),
    Fin.sum_univ_three, shearHom_X0, shearHom_X1, shearHom_X2]
  simp [pderivPoly_add, pderivPoly_mul, pderivPoly_C, pderivPoly_X, MvPolynomial.pderiv_X]

-- w994243
private theorem pderivPoly_one_shearHom (u v : F) (Q : MvPolynomial (Fin 3) F) :
    pderivPoly 1 (shearHom u v Q) = shearHom u v (MvPolynomial.pderiv 2 Q) := by
  rw [derivation_shearHom u v (pderivPoly 1) (pderivPoly_add 1) (pderivPoly_mul 1)
      (fun c => by simp [pderivPoly_C]),
    Fin.sum_univ_three, shearHom_X0, shearHom_X1, shearHom_X2]
  simp [pderivPoly_add, pderivPoly_mul, pderivPoly_C, pderivPoly_X, MvPolynomial.pderiv_X]

-- w500567
private theorem derivative_shearHom (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (shearHom u v Q) =
      Polynomial.C (MvPolynomial.C u) * shearHom u v (MvPolynomial.pderiv 0 Q) +
        shearHom u v (MvPolynomial.pderiv 1 Q) +
        Polynomial.C (MvPolynomial.C v) * shearHom u v (MvPolynomial.pderiv 2 Q) := by
  rw [derivation_shearHom u v derivative (fun _ _ => derivative_add) (fun _ _ => derivative_mul)
      (fun _ => derivative_C),
    Fin.sum_univ_three, shearHom_X0, shearHom_X1, shearHom_X2]
  simp
  ring

-- w795549
private theorem evalTernary_liftBivariateForm_shearHom (L : Type) [Field L] [Algebra F L]
    (u v : F) (x y z : L) (P : MvPolynomial (Fin 3) F) :
    evalTernary (liftBivariateForm L (shearHom u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold evalTernary liftBivariateForm
  induction P using MvPolynomial.induction_on with
  | C a => simp [shearHom, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [shearHom]

-- w218825
private theorem evalTernary_liftBivariateForm_C_mul (L : Type) [Field L] [Algebra F L] (k : F)
    (H : (BivariatePoly F)[X]) (x y z : L) :
    evalTernary (liftBivariateForm L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
      algebraMap F L k * evalTernary (liftBivariateForm L H) x y z := by
  unfold evalTernary liftBivariateForm
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

-- w502641
private theorem evalTernary_liftBivariateForm_add (L : Type) [Field L] [Algebra F L]
    (A B : (BivariatePoly F)[X]) (x y z : L) :
    evalTernary (liftBivariateForm L (A + B)) x y z =
      evalTernary (liftBivariateForm L A) x y z + evalTernary (liftBivariateForm L B) x y z := by
  unfold evalTernary liftBivariateForm
  simp [Polynomial.map_add, Polynomial.eval₂_add]

/-- For a smooth projective plane curve `G`, at least one partial derivative of
`normalizedShear G u v` does not vanish at any nonzero projective point `(x, y, z)`. (`w271712`) -/
theorem exists_evalTernary_deriv_ne_zero_of_isSmoothPlaneCurve {N : ℕ}
    {G : MvPolynomial (Fin 3) F} (hS : IsSmoothPlaneCurve N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    evalTernary (liftBivariateForm _ (pderivPoly 0 (normalizedShear G u v))) x y z ≠ 0 ∨
      evalTernary (liftBivariateForm _ (pderivPoly 1 (normalizedShear G u v))) x y z ≠ 0 ∨
      evalTernary (liftBivariateForm _ (derivative (normalizedShear G u v))) x y z ≠ 0 := by
  obtain ⟨P, hPeq⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have hpderiv : ∀ i : Fin 2, pderivPoly i (normalizedShear G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) *
        pderivPoly i (shearHom u v G) := by
    intro i
    rw [normalizedShear, pderivPoly_mul, pderivPoly_C, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [hPeq] using congrFun h 1
    have hx : x = 0 := by simpa [hPeq, hy] using congrFun h 0
    have hz : z = 0 := by simpa [hPeq, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra hcontra
  simp only [not_or, not_not] at hcontra
  obtain ⟨e0, e1, e2⟩ := hcontra
  rw [hpderiv, evalTernary_liftBivariateForm_C_mul, pderivPoly_zero_shearHom,
    evalTernary_liftBivariateForm_shearHom, ← hPeq, mul_eq_zero, or_iff_right hk] at e0
  rw [hpderiv, evalTernary_liftBivariateForm_C_mul, pderivPoly_one_shearHom,
    evalTernary_liftBivariateForm_shearHom, ← hPeq, mul_eq_zero, or_iff_right hk] at e1
  rw [normalizedShear, derivative_mul, derivative_C, zero_mul, zero_add,
    evalTernary_liftBivariateForm_C_mul, derivative_shearHom, evalTernary_liftBivariateForm_add,
    evalTernary_liftBivariateForm_add, evalTernary_liftBivariateForm_C_mul,
    evalTernary_liftBivariateForm_C_mul, evalTernary_liftBivariateForm_shearHom,
    evalTernary_liftBivariateForm_shearHom, evalTernary_liftBivariateForm_shearHom, ← hPeq,
    mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have hall : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (hall i)

end ShearDerivatives

section CommonZeroDivisor

variable {F : Type} [Field F]

-- Project 11 · P.M18363 · lines 11–107
-- w749066
private theorem eval_dehomogenize {K : Type} [Field K] (P : BivariatePoly K) (s : K) :
    (dehomogenize P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp dehomogenize = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun key P

-- w363425
private theorem eval_aeval_bivariate {K : Type} [Field K] (g : Fin 2 → BivariatePoly K)
    (v : Fin 2 → K) (P : BivariatePoly K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

/-- Any common divisor `h` of two bivariate polynomials `Δ` and `Φ` (with `Δ` homogeneous and
nonzero) that have no common nonzero projective zero over `AlgebraicClosure F` has `totalDegree = 0`. (`w188668`) -/
theorem totalDegree_eq_zero_of_dvd_no_common_zero {D : ℕ} {Δ Φ : BivariatePoly F}
    (hΔ : Δ.IsHomogeneous D) (hΔ0 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : BivariatePoly F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra hdeg
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with hΔ'
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with hΦ'
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have hΔ'0 : Δ' ≠ 0 := fun h0 => hΔ0 (hinj (by rw [← hΔ', h0, map_zero]))
  have hΔ'hom : Δ'.IsHomogeneous D := hΔ.map _
  have hdehom0 : dehomogenize Δ' ≠ 0 := fun h0 =>
    hΔ'0 (eq_of_dehomogenize_eq hΔ'hom (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (dehomogenize Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hdehom0 (Polynomial.funext fun r => by simp [hc r])
  rw [eval_dehomogenize] at hc
  set g : Fin 2 → BivariatePoly (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have haeval_inv : ∀ P : BivariatePoly (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hΔg_hom : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := hΔ'hom.aeval g hgh
  have hΔg01 : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have hev : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [eval_aeval_bivariate, hev]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hC' : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← haeval_inv h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', hC', MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
        (congrArg (fun p : BivariatePoly (AlgebraicClosure F) => p.coeff 0) hC').symm)
    exact hdeg (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := total_degree_le_nat_degree_dehomogenize hΔg_hom hΔg01 hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (dehomogenize (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have hev1t : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have hh'_zero : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← hev1t, ← eval_aeval_bivariate, ← eval_dehomogenize]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases ht0 : t = 0
    · right
      simp [ht0]
    · exact Or.inl ht0
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [hΔ', hq, map_mul, map_mul, ← hh', hh'_zero, zero_mul]
  · rw [hΦ', hr, map_mul, map_mul, ← hh', hh'_zero, zero_mul]

end CommonZeroDivisor

section ResultantNormProperties

variable {F : Type} [Field F]

-- Project 11 · P.M74536 · lines 10–84
-- w206623
private theorem powerBasisAux'_repr_mk {R : Type} [CommRing R] {G : R[X]} (hG : G.Monic)
    (p : R[X]) (i : Fin G.natDegree) :
    (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.mk G p) i = (p %ₘ G).coeff i := by
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

-- w728262
private theorem powerBasisAux'_repr_mk_mul_basis {R : Type} [CommRing R] {G : R[X]} (hG : G.Monic)
    (p : R[X]) (i j : Fin G.natDegree) :
    (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.mk G p * AdjoinRoot.powerBasisAux' hG j) i =
      (p * X ^ (j : ℕ) %ₘ G).coeff i := by
  have hb : AdjoinRoot.powerBasisAux' hG j = AdjoinRoot.mk G (X ^ (j : ℕ)) := by
    have h : AdjoinRoot.powerBasisAux' hG j = AdjoinRoot.root G ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' hG).basis_eq_pow j
    rw [h, map_pow, AdjoinRoot.mk_X]
  rw [hb, ← map_mul, powerBasisAux'_repr_mk]

-- w743895
private theorem leftMulMatrix_powerBasisAux' {R : Type} [CommRing R] {G : R[X]} (hG : G.Monic)
    (p : R[X]) (i j : Fin G.natDegree) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hG) (AdjoinRoot.mk G p) i j =
      (p * X ^ (j : ℕ) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, powerBasisAux'_repr_mk_mul_basis]

-- w383986
private theorem eval_resultantNorm_eq_norm {K : Type} [Field K] {G : (BivariatePoly K)[X]}
    (hG : G.Monic) (H : (BivariatePoly K)[X]) (x z : K) :
    MvPolynomial.eval ![x, z] (resultantNorm G H) = Algebra.norm K
      (AdjoinRoot.mk (G.map (MvPolynomial.eval ![x, z])) (H.map (MvPolynomial.eval ![x, z]))) := by
  have hg : (G.map (MvPolynomial.eval ![x, z])).Monic := hG.map _
  have hd : (G.map (MvPolynomial.eval ![x, z])).natDegree = G.natDegree := hG.natDegree_map _
  rw [resultantNorm, Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasisAux' hG), RingHom.map_det,
    Algebra.norm_eq_matrix_det ((AdjoinRoot.powerBasisAux' hg).reindex (finCongr hd))]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, leftMulMatrix_powerBasisAux',
    Algebra.leftMulMatrix_eq_repr_mul]
  simp only [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    powerBasisAux'_repr_mk_mul_basis, finCongr_symm, finCongr_apply, Fin.val_cast]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ hG, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

-- w740503
private theorem norm_eq_zero_iff_not_isUnit {K S : Type} [Field K] [CommRing S] [Algebra K S]
    [Module.Finite K S] [Module.Free K S] (s : S) : Algebra.norm K s = 0 ↔ ¬ IsUnit s := by
  rw [Algebra.norm_apply, ← not_iff_not, not_not, ← ne_eq, ← isUnit_iff_ne_zero,
    ← LinearMap.isUnit_iff_isUnit_det]
  exact Algebra.lmul_isUnit_iff

-- w101415
private theorem isUnit_adjoinRoot_mk_iff {K : Type} [Field K] [IsAlgClosed K] (g h : K[X]) :
    IsUnit (AdjoinRoot.mk g h) ↔ ∀ y, g.eval y ≠ 0 ∨ h.eval y ≠ 0 := by
  constructor
  · intro hu y
    by_contra hy
    rw [not_or, not_not, not_not] at hy
    have hr : g.eval₂ (RingHom.id K) y = 0 := hy.1
    have h0 := hu.map (AdjoinRoot.lift (RingHom.id K) y hr)
    have hh : h.eval₂ (RingHom.id K) y = 0 := hy.2
    rw [AdjoinRoot.lift_mk, hh] at h0
    exact not_isUnit_zero h0
  · intro hy
    obtain ⟨u, v, huv⟩ := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K g h).2
      (by simpa only [Polynomial.coe_aeval_eq_eval] using hy)
    have h1 : AdjoinRoot.mk g (u * g + v * h) = 1 := by rw [huv, map_one]
    rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_mul, mul_comm] at h1
    exact IsUnit.of_mul_eq_one _ h1

/-- Over an algebraically closed field `K`, `resultantNorm G H` vanishes at `(x, z)` iff
`G` and `H` share a root `y` at `(x, y, z)`. (`w269563`) -/
theorem eval_resultantNorm_eq_zero_iff {K : Type} [Field K] [IsAlgClosed K]
    {G : (BivariatePoly K)[X]} (hG : G.Monic) (H : (BivariatePoly K)[X]) (x z : K) :
    MvPolynomial.eval ![x, z] (resultantNorm G H) = 0 ↔
      ∃ y, evalTernary G x y z = 0 ∧ evalTernary H x y z = 0 := by
  have hg : (G.map (MvPolynomial.eval ![x, z])).Monic := hG.map _
  have := hg.free_adjoinRoot
  have := hg.finite_adjoinRoot
  rw [eval_resultantNorm_eq_norm hG, norm_eq_zero_iff_not_isUnit, isUnit_adjoinRoot_mk_iff]
  simp only [evalTernary, Polynomial.eval_map, not_forall, not_or, not_not]

-- Project 11 · P.M87905 · lines 11–14
/-- Base change of `resultantNorm G H` along a field extension `F →+* L`. (`w586643`) -/
theorem map_resultantNorm (L : Type) [Field L] [Algebra F L] {G : (BivariatePoly F)[X]}
    (hG : G.Monic) (H : (BivariatePoly F)[X]) :
    MvPolynomial.map (algebraMap F L) (resultantNorm G H) =
      resultantNorm (liftBivariateForm L G) (liftBivariateForm L H) :=
  map_norm_adjoinRoot (MvPolynomial.map (algebraMap F L)) hG H

-- Project 11 · P.M94642 · lines 10–54
/-- In characteristic `0`, if `G` is monic and irreducible over `AlgebraicClosure F`, then its
discriminant `resultantNorm G (derivative G)` is nonzero. (`w253874`) -/
theorem resultantNorm_derivative_ne_zero [CharZero F] {G : (BivariatePoly F)[X]} (hG : G.Monic)
    (hi : Irreducible (liftBivariateForm (AlgebraicClosure F) G)) :
    resultantNorm G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (BivariatePoly L)
  set φ : BivariatePoly F →+* BivariatePoly L := MvPolynomial.map (algebraMap F L)
  have hφ : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : BivariatePoly F →+* K := (algebraMap (BivariatePoly L) K).comp φ
  have hψ : Function.Injective ψ := (IsFractionRing.injective (BivariatePoly L) K).comp hφ
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (hψ.comp (MvPolynomial.C_injective _ _))
  have hGmap : G.map ψ = (liftBivariateForm L G).map (algebraMap (BivariatePoly L) K) := by
    rw [liftBivariateForm, Polynomial.map_map]
  have hirred : Irreducible (G.map ψ) := by
    rw [hGmap]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible hirred
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective hψ G,
      ← Polynomial.natDegree_map_eq_of_injective hψ (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have hdeg : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, liftBivariateForm, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (derivative G) le_rfl le_rfl (Or.inl hdeg)
  have hmk : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (BivariatePoly F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (BivariatePoly F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (BivariatePoly F)) hmk
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (BivariatePoly F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end ResultantNormProperties

section ShearIrreducibility

-- Project 11 · P.M96097 · lines 8–232
section KrullIrreducibility

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

-- w587913
private def truncSubst (k : Type*) [Field k] (n j : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => if (i : ℕ) < j then 0 else X i

-- w141680
private theorem truncSubst_comp (j : ℕ) :
    (truncSubst k n (j + 1)).comp (truncSubst k n j) = truncSubst k n (j + 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : (i : ℕ) < j
  · simp [truncSubst, h, lt_asymm h]
  · simp [truncSubst, h]

-- w482614
private theorem ker_truncSubst_strictMono (j : ℕ) (hj : j < n) :
    RingHom.ker (truncSubst k n j) < RingHom.ker (truncSubst k n (j + 1)) := by
  refine lt_of_le_of_ne (fun p hp => ?_) (fun h => ?_)
  · rw [RingHom.mem_ker] at hp ⊢
    rw [← truncSubst_comp, AlgHom.comp_apply, hp, map_zero]
  · have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin n) k) ∈ RingHom.ker (truncSubst k n (j + 1)) := by
      simp [RingHom.mem_ker, truncSubst]
    rw [← h, RingHom.mem_ker] at h1
    simp [truncSubst] at h1

-- w754370
private theorem three_le_height_of_ker_le (hn : 3 ≤ n) (m : Ideal (MvPolynomial (Fin n) k))
    [m.IsPrime] (hm : RingHom.ker (truncSubst k n 3) ≤ m) : 3 ≤ m.height := by
  have : ∀ j, (RingHom.ker (truncSubst k n j)).IsPrime := fun j => RingHom.ker_isPrime _
  have h01 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_truncSubst_strictMono (k := k) (n := n) 0 (by omega)))
  have h12 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_truncSubst_strictMono (k := k) (n := n) 1 (by omega)))
  have h23 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_truncSubst_strictMono (k := k) (n := n) 2 (by omega)))
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (truncSubst k n 0)).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (RingHom.ker (truncSubst k n 1)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (truncSubst k n 2)).height + 1 := by gcongr
    _ ≤ (RingHom.ker (truncSubst k n 3)).height := h23
    _ ≤ m.height := Ideal.height_mono hm

-- w807348
private theorem exists_nonzero_common_zero (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (hn : 3 ≤ n) (A B : MvPolynomial (Fin n) k) (hA : aeval (0 : Fin n → L) A = 0)
    (hB : aeval (0 : Fin n → L) B = 0) :
    ∃ x : Fin n → L, x ≠ 0 ∧ aeval x A = 0 ∧ aeval x B = 0 := by
  by_contra! h
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {A, B}
  let m : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (MvPolynomial.aeval (R := k) (0 : Fin n → L))
  have hmp : m.IsPrime := RingHom.ker_isPrime _
  have hIm : I ≤ m := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact hA
    · exact hB
  have hrad : I.radical = m := by
    apply le_antisymm
    · exact (Ideal.radical_mono hIm).trans hmp.radical.le
    · rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hxA := hx A (Ideal.subset_span (by simp))
      have hxB := hx B (Ideal.subset_span (by simp))
      by_cases hx0 : x = 0
      · subst hx0
        exact hp
      · exact absurd hxB (h x hx0 hxA)
  have hmin : m ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hle := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I m hmin
  have hcard : Cardinal.mk ({A, B} : Set (MvPolynomial (Fin n) k)) ≤ 2 :=
    Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton]; norm_num)
  have hspan : Cardinal.toENat (Submodule.spanRank I) ≤ 2 := by
    have := Cardinal.toENat.monotone'
      ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin n) k) _).trans hcard)
    simpa using this
  have h3 : 3 ≤ m.height := three_le_height_of_ker_le hn m fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    have hcomp : (MvPolynomial.aeval (R := k) (0 : Fin n → L)).comp (truncSubst k n 3) =
        MvPolynomial.aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : (i : ℕ) < 3 <;> simp [truncSubst, hi]
    rw [← hcomp, AlgHom.comp_apply, hp, map_zero]
  have := h3.trans (hle.trans hspan)
  norm_num at this

-- w017566
private theorem homogeneousComponent_top_mul (a b : MvPolynomial (Fin n) k) :
    homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
  have hcomp : ∀ i j, homogeneousComponent (a.totalDegree + b.totalDegree)
      (homogeneousComponent i a * homogeneousComponent j b) =
        if a.totalDegree + b.totalDegree = i + j then
          homogeneousComponent i a * homogeneousComponent j b else 0 := fun i j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      ((homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)))
  rw [show a * b = ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
      homogeneousComponent i a * homogeneousComponent j b by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]]
  simp_rw [map_sum, hcomp]
  rw [Finset.sum_eq_single a.totalDegree]
  · rw [Finset.sum_eq_single b.totalDegree]
    · simp
    · intro j hj _
      rw [Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr fun _ => by omega
    · intro hj
      simp at hj
  · intro i hi _
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right_iff.mpr fun _ => by omega
  · intro hi
    simp at hi

-- w087031
private theorem totalDegree_pos_of_not_isUnit {p : MvPolynomial (Fin n) k} (hp : p ≠ 0)
    (hu : ¬IsUnit p) : 0 < p.totalDegree := by
  by_contra h0
  have hdeg : p.totalDegree = 0 := by omega
  obtain ⟨c, hc⟩ : ∃ c, p = MvPolynomial.C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hdeg⟩
  refine hu (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
    ⟨c, isUnit_iff_ne_zero.mpr fun hc0 => hp ?_, hc⟩)
  rw [hc, hc0, map_zero]

-- w735840
private theorem aeval_zero_homogeneousComponent (L : Type*) [Field L] [Algebra k L]
    (p : MvPolynomial (Fin n) k) {d : ℕ} (hd : 0 < d) :
    aeval (0 : Fin n → L) (homogeneousComponent d p) = 0 := by
  rw [MvPolynomial.aeval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [hd.ne]

-- w326026
private theorem irreducible_of_smooth_homogeneous {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
    {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous N)
    (hsmooth : ∀ P : Fin 3 → K, P ≠ 0 → ∃ i, eval P (pderiv i G) ≠ 0) : Irreducible G := by
  have hP : (Pi.single 0 1 : Fin 3 → K) ≠ 0 := fun h => by simpa using congrFun h 0
  have hnc : ∀ r : K, G ≠ MvPolynomial.C r := by
    rintro r rfl
    obtain ⟨i, hi⟩ := hsmooth _ hP
    simp at hi
  have hG0 : G ≠ 0 := by simpa using hnc 0
  have hGdeg : G.totalDegree = N := hG.totalDegree hG0
  have hGunit : ¬IsUnit G := fun hu => by
    obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    exact hnc r hr
  refine irreducible_iff.mpr ⟨hGunit, fun a b hab => ?_⟩
  by_contra! hcontra
  obtain ⟨ha, hb⟩ := hcontra
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hG0 (by simpa using hab)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hG0 (by simpa using hab)
  have hAB : G = homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
    have h1 := homogeneousComponent_top_mul a b
    rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hGdeg,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hG), ite_eq_left rfl] at h1
    exact h1
  obtain ⟨x, hx0, hxA, hxB⟩ := exists_nonzero_common_zero K le_rfl _ _
    (aeval_zero_homogeneousComponent K a (totalDegree_pos_of_not_isUnit ha0 ha))
    (aeval_zero_homogeneousComponent K b (totalDegree_pos_of_not_isUnit hb0 hb))
  obtain ⟨i, hi⟩ := hsmooth x hx0
  apply hi
  rw [hAB, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  rw [show eval x (homogeneousComponent a.totalDegree a) = 0 from hxA,
    show eval x (homogeneousComponent b.totalDegree b) = 0 from hxB]
  ring

end KrullIrreducibility

variable {F : Type} [Field F]

-- w126144
private theorem map_shearHom {L : Type} [Field L] (φ : F →+* L) (u v : F)
    (G : MvPolynomial (Fin 3) F) :
    (shearHom u v G).map (MvPolynomial.map φ) = shearHom (φ u) (φ v) (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shearHom]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, MvPolynomial.map_X]
    rw [hp]
    congr 1
    fin_cases i <;> simp [shearHom]

-- w809216
private def shearHomInv {K : Type} [Field K] (u v : K) :
    (BivariatePoly K)[X] →+* MvPolynomial (Fin 3) K :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1,
      MvPolynomial.X 2 - MvPolynomial.C v * MvPolynomial.X 1]) (MvPolynomial.X 1)

-- w528147
private def shearEquiv {K : Type} [Field K] (u v : K) :
    MvPolynomial (Fin 3) K ≃+* (BivariatePoly K)[X] :=
  RingEquiv.ofRingHom (shearHom u v).toRingHom (shearHomInv u v)
    (by
      refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)) ?_
      · simp [shearHomInv, shearHom]
      · fin_cases i <;> simp [shearHomInv, shearHom]
      · simp [shearHomInv, shearHom])
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [shearHomInv, shearHom]
      · fin_cases i <;> simp [shearHomInv, shearHom])

/-- The lifted normalized shear `liftBivariateForm (AlgebraicClosure F) (normalizedShear G u v)`
of a smooth projective plane curve `G` with `G(u, 1, v) ≠ 0` is irreducible. (`w712710`) -/
theorem irreducible_liftBivariateForm_normalizedShear {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hS : IsSmoothPlaneCurve N G) {u v : F} (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    Irreducible (liftBivariateForm (AlgebraicClosure F) (normalizedShear G u v)) := by
  have hc' : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G) ≠ 0 :=
    (_root_.map_ne_zero _).mpr hc
  have hdecomp : liftBivariateForm (AlgebraicClosure F) (normalizedShear G u v) =
      Polynomial.C (MvPolynomial.C (algebraMap F (AlgebraicClosure F)
        (MvPolynomial.eval ![u, 1, v] G))⁻¹) *
        shearEquiv (algebraMap F (AlgebraicClosure F) u) (algebraMap F (AlgebraicClosure F) v)
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G) := by
    simp [liftBivariateForm, normalizedShear, shearEquiv, map_shearHom]
  have hu : IsUnit (Polynomial.C (MvPolynomial.C
      (algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G))⁻¹) :
        (BivariatePoly (AlgebraicClosure F))[X]) :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc')).map MvPolynomial.C).map Polynomial.C
  rw [hdecomp, irreducible_isUnit_mul hu, MulEquiv.irreducible_iff]
  exact irreducible_of_smooth_homogeneous (hS.1.map _) hS.2

end ShearIrreducibility

end MordellPlaneCurvesReading.Arith
