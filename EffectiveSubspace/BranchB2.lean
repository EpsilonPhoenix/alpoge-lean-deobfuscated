import EffectiveSubspace.Basic
import EffectiveSubspace.Reduction
import EffectiveSubspace.SpineB
import EffectiveSubspace.BranchB2Helpers
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Branch B2 Root Theorems

Reading edition of the 10 project-11 root modules for Wave 6 Branch B2, exporting their
root theorems in `namespace EffectiveSubspaceReading`:
- `P.M74306`: `wedge_height_bound_assembly : GapHeightReduction`
- `P.M49589`: `exceptional_subspace_of_minima_gap : SubspaceAlternativeReduction` and
  `bounded_normal_of_scaled_forms : SubspaceExplicitReduction`
- `P.M25325`: `subspace_height_le_list_height_bound : ExceptionalSubspaceListHeightBound`
- `P.M92495`: `exists_complementary_wedge_system : PluckerDualBasisExists`
- `P.M77880`: `integer_relation_descent_bound : ArchimedeanExplicitReduction`
- `P.M85444`: `explicit_constants_first_form : ClearFormDenominatorsBound fun _ _ d => d`
- `P.M63654`: `exists_annihilator_height_le : SubspaceOrthogonalVectorBound`
- `P.M39416`: `exists_perm_mulVec_norm_bound : TriangularPermBound`
- `P.M42130`: `integer_relation_height_bound : RationalDescentBound`
- `P.M41964`: `affine_height_field_embedding : HeightEmbeddingInvariance` and
  `affine_height_field_automorphism : HeightAutomorphismInvariance`
-/

open scoped BigOperators
open NumberField Matrix

noncomputable section

namespace EffectiveSubspaceReading

open BranchB2

/-! ## Gap Height Reduction (`P.M74306`) -/

-- Project 11 · P.M74306 · lines 10–564
set_option maxHeartbeats 1600000 in
theorem wedge_height_bound_assembly : GapHeightReduction := by
  intro boundFn C₃ cExp hH hM hE hCB hDAux6 hUProp hWLe2 n R d s u hn K _ _ hd L h₁ hL hh₁ T fI2 fF2 hFApplied a b x lam
    hMin2 h S₀ hSZero hb hV k hk hkBound5 hGapLe hG
  classical
  set X := fieldHeightOverhead K h₁ + Real.log (placeNormProduct T) + S₀ with hX
  set GroundRelation : ℝ := (gapHeightConst boundFn C₃ cExp n R d s u : ℝ) with hGBound3
  set auxConst2 := boundFn (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with hAuxConstDef
  have hBasicBound : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have hdNonneg : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hT0 : 0 ≤ Real.log (placeNormProduct T) := by
    apply Real.log_nonneg
    unfold placeNormProduct
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have huBound : 1 ≤ fieldHeightOverhead K h₁ := by simp only [fieldHeightOverhead]; linarith
  have hH1LeX : h₁ ≤ X := by simp only [hX, fieldHeightOverhead]; linarith
  have hHeightKLeX : fieldHeightOverhead K h₁ ≤ X := by simp only [hX]; linarith
  have hS0LeX : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hC3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have hConstNonneg : (0 : ℝ) ≤ cExp n R d := Nat.cast_nonneg _
  have hAuxConstNonneg : (0 : ℝ) ≤ auxConst2 := Nat.cast_nonneg _
  have hValFactorial : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hRBound : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hgAux4 : ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + auxConst2) ≤ GroundRelation := by
    have hsum : (auxConst2 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (boundFn (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (boundFn (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + auxConst2)
        ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (boundFn (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = GroundRelation := by
          simp only [hGBound3, gapHeightConst]
          push_cast
          ring
  have hOneLeC3Sum : (1 : ℝ) ≤ (C₃ n R d : ℝ) + cExp n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeC3Sum h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have hFactAuxConstLe : ((n.factorial : ℝ) + 1) * auxConst2 ≤ GroundRelation := by
    refine le_trans ?_ hgAux4
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * auxConst2 ≤ ((n.factorial : ℝ) + 1) * (1 + auxConst2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + auxConst2)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have hC3SumProdLe : ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ GroundRelation := by
    refine le_trans ?_ hgAux4
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + auxConst2) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + auxConst2)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have hTwoSFactC3SumLe : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + cExp n R d + 1) ≤ GroundRelation := by
    refine le_trans ?_ hgAux4
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + auxConst2) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have hMulLeftLe : (1 : ℝ) ≤ 1 + auxConst2 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + cExp n R d + 1)
        = (((C₃ n R d : ℝ) + cExp n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + cExp n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + auxConst2)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have hGOne : 1 ≤ GroundRelation := le_trans hP2 hC3SumProdLe
  have hGX : GroundRelation * X ≤ h := hG
  have hCAgreement : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) hGOne) hGX
  have hhNonneg2 : 0 < h := by linarith
  have hnNonneg : 0 < n := by omega
  have hmono : Monotone lam := successiveMinima_monotone hMin2
  have hx0 := (hMin2.2 ⟨0, hnNonneg⟩).1
  have hLamNonneg := twisted_norm_lower_bound_of_integral hDAux6 hL hh₁ T fI2 fF2 hFApplied.1 b (h + S₀) hb
    (x ⟨0, hnNonneg⟩) hx0.1 (hMin2.1.ne_zero _)
  rw [← (hMin2.2 ⟨0, hnNonneg⟩).2.1, hd] at hLamNonneg
  have hExpLowerPos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have hLamZeroPos : 0 < lam ⟨0, hnNonneg⟩ := lt_of_lt_of_le hExpLowerPos hLamNonneg
  have hLamPos : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le hLamZeroPos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hLogNFactNonneg : 0 ≤ Real.log n.factorial := Real.log_nonneg hValFactorial
  have hLogLamZeroLower : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, hnNonneg⟩) := by
    have := Real.log_le_log hExpLowerPos hLamNonneg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have hLogLamZeroLe : ∀ i, Real.log (lam ⟨0, hnNonneg⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log hLamZeroPos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set sumLogLam := ∑ i, Real.log (lam i) with hSumIdentity2
  have hMk := hM n R d K hd L h₁ hL hh₁ T fI2 fF2 hFApplied a b x lam hMin2
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hLamPos i).ne')] at hMk
  have hVLoc : (d : ℝ) * sumLogLam + adelicLogVolume (AdelicFrame.ofLinearForms L T fI2 fF2) a b ≤
      C₃ n R d * fieldHeightOverhead K h₁ :=
    (abs_le.mp hMk).2
  have hSumLogLamLe : sumLogLam ≤ R * h + S₀ + C₃ n R d * fieldHeightOverhead K h₁ := by
    have h2 : (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ ≤ d * (C₃ n R d * fieldHeightOverhead K h₁) :=
      le_mul_of_one_le_left (mul_nonneg hC3 (by linarith)) hBasicBound
    have : (d : ℝ) * sumLogLam ≤ d * (R * h + S₀ + C₃ n R d * fieldHeightOverhead K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hKSubOneLtN : k - 1 < n := by omega
  set importedHeightGapProof := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, hKSubOneLtN⟩) with hGapDef
  have hScaledLe : h / ((s : ℝ) + 1) ≤ importedHeightGapProof := hGapLe
  have hLamGapNonneg : 0 ≤ importedHeightGapProof := le_trans (div_nonneg hhNonneg2.le (by positivity)) hScaledLe
  obtain ⟨g, π, hgMem, hGPerm, hMatrixNormBound⟩ := hE n R d K hd L h₁ hL hh₁ T fI2 fF2 hFApplied a b x lam hMin2
  have hGUnitriangular : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, hPos12, hGMul⟩ := hGPerm j
      exact ⟨t, hPos12, hGMul⟩
  have hSubBasis := wedge_unipotent_invariant hGUnitriangular k hk.le
  obtain ⟨ξ, y, hXiNeZero, hXiYProp, hYCond, hXiYRel, hJAux6⟩ :=
    hWLe2 K n k hk g (linearIndependent_unipotent hMin2.1 hGUnitriangular)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (hgMem j).1 i
  have hyIntegral : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, hIndexJ, -, hyc⟩ := hJAux6 c
    rw [hyc]
    exact isIntegral_det_of_entries _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, hyIntegral c i⟩
  have hIntegral7 : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have hDetAux2 : ∀ w, (shearMatrix2 L (fI2 w)).det ≠ 0 := fun w => det_ne_zero_of_independent_rows (hFApplied.1 w)
  have hDetOne : ∀ v ∈ T, (shearMatrix2 L (fF2 v)).det ≠ 0 :=
    fun v hWitness => det_ne_zero_of_independent_rows (hFApplied.2 v hWitness)
  let tailIndices : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (subsetEmb n (n - k) I a)) = tailIndices
  let rat : ℝ := lam ⟨k - 1, hKSubOneLtN⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let rowSchedule : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (cExp n R d * fieldHeightOverhead K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (subsetEmb n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (subsetEmb n (n - k) I j))) * F w I)
  have hRatAux : 0 < rat := div_pos (hLamPos _) (hLamPos _)
  have hLevelEst : rat ≤ 1 := (div_le_one (hLamPos _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact hRatAux
    · exact one_pos
  have hValNonzero : ∀ w I, 0 < rowSchedule w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (subsetEmb n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => hLamPos _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (subsetEmb n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (subset_enum_injective n (n - k) I)
  have hwy : ∀ w I c, w ((compoundMatrix (n - k) (shearMatrix2 L (fI2 w)) *ᵥ y c) I) ≤ rowSchedule w I := by
    intro w I c
    obtain ⟨J, hIndexJ, hInf, hyc⟩ := hJAux6 c
    rw [hyc, ← (hCB K n (n - k) (shearMatrix2 L (fI2 w)) (shearMatrix2 L (fI2 w))).2.2]
    have hDetAux4 := hDAux6 K w.1 (n - k)
      (Matrix.of fun a b' => (shearMatrix2 L (fI2 w) *ᵥ g (J.orderEmbOfFin hIndexJ b'))
        (subsetEmb n (n - k) I a))
      (fun a => Real.exp (b w (subsetEmb n (n - k) I a)))
      (fun a => lam ((π w).symm (subsetEmb n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin hIndexJ b'))
      (Real.exp (cExp n R d * fieldHeightOverhead K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (hLamPos _).le)
      (fun _ => (hLamPos _).le) (fun a b' => by
        have h1 := hMatrixNormBound w ((π w).symm (subsetEmb n (n - k) I a)) (J.orderEmbOfFin hIndexJ b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have hMinLamProd : min (∏ a, lam ((π w).symm (subsetEmb n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin hIndexJ b')) ≤
        (∏ a, lam ((π w).symm (subsetEmb n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (subsetEmb n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (subsetEmb n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ tailIndices, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (subsetEmb n (n - k) I a)) = tailIndices := hc
        have key := prod_shift_le_of_monotone hkp hkBound5 hp1 lam (fun i => (hLamPos i).le) hmono J hIndexJ
          hInf
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (hLamPos _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (pluckerCoords (fun b' => shearMatrix2 L (fI2 w) *ᵥ g (J.orderEmbOfFin hIndexJ b')) I)
        = w.1 (Matrix.of fun a b' =>
            (shearMatrix2 L (fI2 w) *ᵥ g (J.orderEmbOfFin hIndexJ b'))
              (subsetEmb n (n - k) I a)).det := rfl
      _ ≤ _ := hDetAux4
      _ ≤ rowSchedule w I := by
        simp only [rowSchedule]
        gcongr
  have hLogFLeZero : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos hRatAux.le hLevelEst
    · simp
  have hLogTermEq : ∀ w I, Real.log (rowSchedule w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁) + ∑ j, b w (subsetEmb n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hEPrime : Real.exp (cExp n R d * fieldHeightOverhead K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (subsetEmb n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (subsetEmb n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => hLamPos _).ne'
    simp only [rowSchedule]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf hEPrime) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf hEPrime) hP1, Real.log_mul hf hEPrime, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (subsetEmb n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (subsetEmb n (n - k) I j)))
        (fun j _ => (hLamPos _).ne')]
    simp only [Real.log_exp]
    ring
  have hHeightBound9 : ∀ w, ∑ I, Real.log (F w I) ≤ -importedHeightGapProof := fun w => by
    let S : Finset (Fin n) := tailIndices.map (π w).toEmbedding
    have hCardEqNSubK : tailIndices.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, hCardEqNSubK]
    have hr : subsetEmb n (n - k) (subsetCardEquiv n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [subsetEmb]
    have hc : cond w (subsetCardEquiv n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (subsetEmb n (n - k) (subsetCardEquiv n (n - k) ⟨S, hS⟩) a)) = tailIndices
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => hLogFLeZero w I
    have h2 : Real.log (F w I₀) = -importedHeightGapProof := by
      simp only [F, hI₀, ↓reduceIte, rat, hGapDef]
      rw [← inv_div, Real.log_inv]
    linarith
  have hLogSLe : ∀ w I, ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) ≤
      sumLogLam - k * Real.log (lam ⟨0, hnNonneg⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (subsetEmb n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = sumLogLam :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, hnNonneg⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, hnNonneg⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, hnNonneg⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hLogLamZeroLe i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have hSumEq5 : ∀ w I, ∑ j, b w (subsetEmb n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (subsetEmb n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have height_condition_of_normalization : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogSubFactLe : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have hUpper13 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ cExp n R d * fieldHeightOverhead K h₁ := mul_nonneg hConstNonneg (by linarith)
  have hC3HeightNonneg : (0 : ℝ) ≤ C₃ n R d * fieldHeightOverhead K h₁ := mul_nonneg hC3 (by linarith)
  have hSetAux2 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (cExp n R d * fieldHeightOverhead K h₁) +
      C₃ n R d * fieldHeightOverhead K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left hH1LeX (Nat.cast_nonneg _)
    have hDepthLe : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have hFirstProduct : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have hKMulDAddOneLe : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hUpper13 (by linarith)
    have hSecondProduct : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right hKMulDAddOneLe hA) (mul_le_mul_of_nonneg_left hFirstProduct (by positivity))
    have hDataZ := constants_poly_le n d (C₃ n R d) (cExp n R d) (by omega)
    have hDeltaLe4 : (n : ℝ) * (cExp n R d * fieldHeightOverhead K h₁) ≤ n * (cExp n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHeightKLeX hConstNonneg) (Nat.cast_nonneg _)
    have fourCoordinateTensor : (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ ≤ C₃ n R d * X :=
      mul_le_mul_of_nonneg_left hHeightKLeX hC3
    have hWidthLe : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hS0LeX (by
        positivity)
    have hIndep : (((n : ℝ) + 1) + n.factorial + n * cExp n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ GroundRelation * X :=
      mul_le_mul_of_nonneg_right (hDataZ.trans hC3SumProdLe) (by linarith)
    linarith
  have hJPos : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) hhNonneg2
  have hLogTermLe : ∀ w I, Real.log (rowSchedule w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [hLogTermEq]
    have e2 : ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁) ≤
        n * (cExp n R d * fieldHeightOverhead K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have hSix2 : (k : ℝ) * (-(Real.log (lam ⟨0, hnNonneg⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hkReal
    linarith [hSumEq5 w I, hLogSLe w I, hLogFLeZero w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with hIndexJ
  have hJNe : J ≠ 0 := hJPos.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (rowSchedule w I) / J
  have hExp : ∀ w I, Real.exp (c w I * J) = rowSchedule w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ hJNe, Real.exp_log (hValNonzero w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one hJPos).mpr (hLogTermLe w I)
  have hper : ∀ w, ∑ I, Real.log (rowSchedule w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam - importedHeightGapProof := fun w => by
    rw [Finset.sum_congr rfl fun I _ => hLogTermEq w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sum_over_all_subsets hp1 (b w)
    have e3 : ∑ r, Real.log (lam ((π w).symm r)) = sumLogLam :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam := by
      rw [← e3]
      exact sum_over_all_subsets hp1 fun r => Real.log (lam ((π w).symm r))
    have := hHeightBound9 w
    linarith
  have hMult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (subsetEmb n (n - k) I j)
  have hFinSumEq : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (subsetEmb n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sum_over_all_subsets hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, finitePlaceNorm]
    rw [hs]
    ring
  have hArchSum : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (rowSchedule w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ hJNe]
  have hWeightedSum : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (rowSchedule w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁)) + ((n - 1).choose (n - k -
            1) : ℝ) * sumLogLam - importedHeightGapProof) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (rowSchedule w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁)) + ((n - 1).choose (n - k -
            1) : ℝ) * sumLogLam - importedHeightGapProof) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hMult] at hsum
    linarith [hsum]
  have hFormula3 : adelicLogVolume (AdelicFrame.ofLinearForms L T fI2 fF2) a b =
      (∑ w, (w.mult : ℝ) * ∑ r, b w r) - ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v) := rfl
  have hCeilBound2 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁)) ≤
      n.factorial * (1 + cExp n R d * fieldHeightOverhead K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast choose_mul_factorial_le (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have e3 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have hNBound : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have hEstimate12 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 hNBound) e1
    have hRelBound : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e3 hNBound) e1
    have hSix2 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁) ≤
        n.factorial * (cExp n R d * fieldHeightOverhead K h₁) := mul_le_mul_of_nonneg_right hRelBound hCs
    linarith
  have hMaxBound2 : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      choose_mul_factorial_le (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have e3 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans e3
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + cExp n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left hCeilBound2 hdNonneg
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
          n.factorial * (C₃ n R d * fieldHeightOverhead K h₁) :=
        mul_le_mul_of_nonneg_right hMaxBound2 hC3HeightNonneg
      have hCombined3 : (n.factorial : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
          d * (n.factorial * (C₃ n R d * fieldHeightOverhead K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hC3HeightNonneg) hBasicBound
      have hConstraint : 1 + cExp n R d * fieldHeightOverhead K h₁ + C₃ n R d * fieldHeightOverhead K h₁ ≤
          ((C₃ n R d : ℝ) + cExp n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left hHeightKLeX hConstNonneg, mul_le_mul_of_nonneg_left hHeightKLeX hC3]
      have hSpec12 : (d : ℝ) * (n.factorial * (1 + cExp n R d * fieldHeightOverhead K h₁ +
          C₃ n R d * fieldHeightOverhead K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + cExp n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hConstraint (by positivity)) hdNonneg
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + cExp n R d + 1) * X))) ≤
        d * (GroundRelation * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwoSFactC3SumLe (by linarith : (0 : ℝ) ≤ X))
        hdNonneg
      linarith
    have e3 : (d : ℝ) * (GroundRelation * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX hdNonneg
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have hCastSubOneAddOne : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [hArchSum, hFinSumEq, hCastSubOneAddOne]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [hIndexJ]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have hsPos : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (cExp n R d * fieldHeightOverhead K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ hsPos]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) ≤ d * importedHeightGapProof := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hScaledLe hdNonneg
    have hComp10 : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have hComp11 := mul_le_mul_of_nonneg_left hVLoc hm0
    rw [hFormula3] at hComp11
    linarith [hWeightedSum, g1, g2, hComp10, hComp11]
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (evalIntegralForm (compoundIntegerFamily L hIntegral7 (n - k)) (finFunctionFinEquiv (fF2 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v hWitness I c'
    rw [compoundAction_eq_mulVec hCB L hIntegral7 (n - k) (fF2 v) (hDetOne v hWitness)]
    obtain ⟨J, hIndexJ, -, hyc⟩ := hJAux6 c'
    change v ((compoundMatrix (n - k) (shearMatrix2 L (fF2 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (shearMatrix2 L (fF2 v)) (shearMatrix2 L (fF2 v))).2.2]
    have hDetAux4 := hUProp K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (shearMatrix2 L (fF2 v) *ᵥ g (J.orderEmbOfFin hIndexJ b'))
        (subsetEmb n (n - k) I i))
      (fun i => finitePlaceNorm v ^ (-(a v (subsetEmb n (n - k) I i) : ℤ)))
      (fun i b' => (hgMem (J.orderEmbOfFin hIndexJ b')).2 v hWitness _)
    calc v (pluckerCoords (fun b' => shearMatrix2 L (fF2 v) *ᵥ g (J.orderEmbOfFin hIndexJ b')) I)
        = v.1 (Matrix.of fun i b' =>
            (shearMatrix2 L (fF2 v) *ᵥ g (J.orderEmbOfFin hIndexJ b'))
              (subsetEmb n (n - k) I i)).det := rfl
      _ ≤ _ := hDetAux4
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [finitePlaceNorm, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hPhiAux2 : (boundFn (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      integralFrameOverhead T (compoundIntegerFamily L hIntegral7 (n - k)) ≤ J := by
    have hAuxConstSymm : (boundFn (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) =
        auxConst2 := by
      rw [Nat.choose_symm hk.le]
    rw [hAuxConstSymm]
    have hB : matrixEntryHouse (compoundIntegerFamily L hIntegral7 (n - k)) ≤
        (n - k).factorial * Real.exp ((n - k : ℕ) * h₁) :=
      compoundFamily_size_le hL hh₁ (n - k)
    have hB1 : 1 ≤ matrixEntryHouse (compoundIntegerFamily L hIntegral7 (n - k)) := le_max_left _ _
    have hLogB : Real.log (matrixEntryHouse (compoundIntegerFamily L hIntegral7 (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) hH1LeX hh₁ (Nat.cast_nonneg _)
    have hParamBound2 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have hHeightBound3 : integralFrameOverhead T (compoundIntegerFamily L hIntegral7 (n - k)) ≤
        2 * ((n.factorial : ℝ) + 1) * X := by
      unfold integralFrameOverhead
      have hDepthLe : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have hMulBound2 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right hParamBound2 (by linarith)
      have hDiscrBound3 : 1 + Real.log |(discr K : ℝ)| + Real.log (placeNormProduct T) ≤ X := by
        simp only [hX, fieldHeightOverhead]
        linarith
      linarith
    calc (auxConst2 : ℝ) * integralFrameOverhead T (compoundIntegerFamily L hIntegral7 (n - k))
        ≤ auxConst2 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left hHeightBound3 hAuxConstNonneg
      _ = 2 * (((n.factorial : ℝ) + 1) * auxConst2) * X := by ring
      _ ≤ 2 * GroundRelation * X := by
          have := mul_le_mul_of_nonneg_right hFactAuxConstLe (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [hIndexJ]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this hhNonneg2.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (two_le_choose hk
      hkBound5)
    K hd (compoundIntegerFamily L hIntegral7 (n - k)) (compoundIntegerFamily_det_ne_zero L hIntegral7 (n - k)) T
    (fun w => finFunctionFinEquiv (fI2 w)) (fun v => finFunctionFinEquiv (fF2 v)) y' hYCond c a' J hc1
    (fun w I c' => by
      rw [hExp, compoundAction_eq_mulVec hCB L hIntegral7 (n - k) (fI2 w) (hDetAux2 w)]
      exact hwy w I c')
    hfin hvol hPhiAux2 ξ hXiNeZero hXiYRel
  rw [hXiYProp, hSubBasis] at hres
  exact hres

/-! ## Subspace Explicit and Alternative Reductions (`P.M49589`) -/

-- Project 11 · P.M49589 · lines 16–391
set_option maxHeartbeats 600000 in
theorem exceptional_subspace_of_minima_gap : SubspaceAlternativeReduction := by
  intro G C₃ C₇ Cₛ degreeBound2 hMin hMk hGenus hSc hSP hLAux3 n R d t hn K _ _ hd L T fI2 fF2 hF x hx hlhs hA
  obtain ⟨hHs, hLAux2, hHeightEstimates, -, -, -, hHeightAux2, hExpansion5⟩ := height_and_frame_norm_properties
  by_cases hD0 : (∃ w i, L (fI2 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (fF2 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hWitness, i, h0⟩
    · exact ⟨fI2 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨fF2 v i, (hF.2 v hWitness).ne_zero i, h0⟩
  right
  push Not at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hnNonneg : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (fI2 w₀ ⟨0, hnNonneg⟩)
  have hdPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, hTBound, hLBound, hHeightBound3⟩ := hHeightAux2 K n R L T
  obtain ⟨hPolyRel, hHeightNonneg6⟩ := hHeightEstimates K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnNonneg
  have hRadius : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : subspaceOverhead L T = 1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (placeNormProduct T) :=
    rfl
  obtain ⟨m, hm, hInt, hLogM⟩ := hSc n R d K hd L
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have hLPrimeScale : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have hLPrimeHeight : IntegralBoundedForms L' h₁ := by
    intro r j
    rw [hLPrimeScale, hh₁]
    exact hInt r j
  have hH1Nonneg : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hH1Le : h₁ ≤ (Cₛ n R d : ℝ) * subspaceOverhead L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  have hLogMLeH1 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact hLogM r
  have hmAux2 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hFApplied : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hmAux2 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames L' T fI2 fF2 := ⟨fun w => hFApplied _ (hF.1 w), fun v hWitness => hFApplied _ (hF.2 v hWitness)⟩
  obtain ⟨μ, hμ, hMu2, hMu, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (degreeBound2 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hCLe3 : c ≤ (degreeBound2 d : ℝ) * subspaceOverhead L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at hMu
  rw [← hx', ← hc] at hμf
  have hxPrimePos : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hxPrime2 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hMu2 j
  have hDot : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (fI2 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hDot]
    exact mul_ne_zero (mul_ne_zero (hmAux2 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (fF2 v i) ⬝ᵥ x' ≠ 0 := fun v hWitness i => by
    rw [hDot]
    exact mul_ne_zero (mul_ne_zero (hmAux2 _) hμ) (hT v hWitness i)
  have hFormNeZero : ∀ w i, L (fI2 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (fF2 v i) ⬝ᵥ x' ≠ 0 := fun v hWitness i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hWitness i)
  have hgx' : affineHeight x' = affineHeight x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhsEq : leftHandSide L T fI2 fF2 x' = leftHandSide L T fI2 fF2 x := by
    rw [hx']
    exact hLAux2 K n R L T fI2 fF2 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => finiteLogShift v (L' (fF2 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (fI2 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have hM4 : x' ∈ adelicLattice (AdelicFrame.ofLinearForms L' T fI2 fF2) a := by
    rw [ha]
    exact mem_local_shift_point_of_integral L' T fI2 fF2 (fun r j => (hLPrimeHeight r j).1) hxPrime2 hT'
  have hOneLe12 : weightedSupNorm (AdelicFrame.ofLinearForms L' T fI2 fF2) b x' = 1 := by
    rw [hb]
    exact weighted_sup_eq_one_of_log_values L' T fI2 fF2 hnNonneg hI'
  have hLogN2 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hLogNLeN : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affineHeight x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := infinite_place_dot_product_le w (fun j => (hLPrimeHeight r j).2) x'
      have h2 := hMu w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hSZero⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hSZeroPos : 0 ≤ S₀ := by
    rw [hSZero]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight x + S₀ := by
    rw [hB, hSZero]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hRadius
    linarith
  have hUniform : ∀ w i, b w i ≤ affineHeight x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hSumAux2 : -adelicLogVolume (AdelicFrame.ofLinearForms L' T fI2 fF2) a b ≤
      d * (R * affineHeight x + S₀) := by
    have h1 := neg_frame_log_sum_le L' T fI2 fF2 hF' (fun r j => (hLPrimeHeight r j).1) hxPrime2 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight x + S₀) := by
          rw [hB, hSZero]
          ring
  obtain ⟨xs, lam, hOff2⟩ := hMin n R K L' T fI2 fF2 hF' a b
  obtain ⟨hLogHeight2, hlm⟩ := hExpansion5 K n R L' T fI2 fF2 hF' a b xs lam hOff2
  have hli : LinearIndependent K xs := hOff2.1
  have htop : prefixSpan xs n = ⊤ := initial_span_eq_top hli
  obtain ⟨hK6, hkReal, hKMin⟩ : ∃ hK6, x' ∈ prefixSpan xs hK6 ∧ ∀ k < hK6, x' ∉ prefixSpan xs k := by
    classical
    have hex : ∃ k, x' ∈ prefixSpan xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hOneLeK2 : 1 ≤ hK6 := by
    rcases Nat.eq_zero_or_pos hK6 with h0 | h0
    · rw [h0, initial_span_zero, Submodule.mem_bot] at hkReal
      exact absurd hkReal hxPrimePos
    · exact h0
  have hKLeN : hK6 ≤ n := by
    by_contra hcon
    push Not at hcon
    exact hKMin n hcon (by rw [htop]; exact Submodule.mem_top)
  have hLogKNonneg2 : lam ⟨hK6 - 1, by omega⟩ ≤ 1 := by
    have h1 := (hOff2.2 ⟨hK6 - 1, by omega⟩).2.2 x' hM4 (hKMin (hK6 - 1) (by omega))
    rwa [hOneLe12] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + degreeBound2 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hProdLe : (subspaceBoundFn G C₃ C₇ Cₛ degreeBound2 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold subspaceBoundFn
    push_cast
    ring
  obtain ⟨hMPos, hMBound5, hMemSpan, hSpanProp, hZAuxBound⟩ := explicit_size_factor_bounds (C₃ n R d) (C₇ n R d)
    (Cₛ n R d) (degreeBound2 d) n R d t (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hMemSpan hSpanProp hZAuxBound
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hParamNonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have hAFour : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have hHNonneg3 : (0 : ℝ) ≤ subspaceOverhead L T := by linarith
  have hAX : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * subspaceOverhead L T ≤ (subspaceBoundFn G C₃ C₇ Cₛ degreeBound2 n R d t : ℝ) * subspaceOverhead L T :=
    fun X hX => mul_le_mul_of_nonneg_right (by rw [hProdLe]; linarith) hHNonneg3
  have hsS : fieldHeightOverhead K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * subspaceOverhead L T := by
    have e : fieldHeightOverhead K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have hSumLe4 : fieldHeightOverhead K h₁ + Real.log (placeNormProduct T) + S₀ ≤ M * subspaceOverhead L T := by
    have e : fieldHeightOverhead K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have one_le_I_two : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * subspaceOverhead L T + Cₛ n R d * subspaceOverhead L T +
          degreeBound2 d * subspaceOverhead L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * subspaceOverhead L T := le_mul_of_one_le_right (by linarith) hHeightBound3
      linarith
    have alpha_add_three_le_two_pow_I_two : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + degreeBound2 d)) *
        subspaceOverhead L T ≤ M * subspaceOverhead L T :=
      mul_le_mul_of_nonneg_right hMBound5 hHNonneg3
    have one_le_second_constant : 1 + Real.log |(discr K : ℝ)| + Real.log (placeNormProduct T) ≤
        subspaceOverhead L T := by
      rw [hhh']
      linarith
    have scaled_second_constant_le_aux : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + degreeBound2 d)) *
        subspaceOverhead L T =
        subspaceOverhead L T + Cₛ n R d * subspaceOverhead L T + R * (n * subspaceOverhead L T +
          Cₛ n R d * subspaceOverhead L T + degreeBound2 d * subspaceOverhead L T) := by
      ring
    rw [e, hSZero]
    linarith
  have hPhiAux2 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (fieldHeightOverhead K h₁ + Real.log (placeNormProduct T) + S₀) ≤ affineHeight x := by
    rw [← hg]
    have one_le_I_two : g * (fieldHeightOverhead K h₁ + Real.log (placeNormProduct T) + S₀) ≤
        g * (M * subspaceOverhead L T) :=
      mul_le_mul_of_nonneg_left hSumLe4 hg0
    have alpha_add_three_le_two_pow_I_two := hAX (g * M) hMemSpan
    have one_le_second_constant : g * (M * subspaceOverhead L T) = g * M * subspaceOverhead L T := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hnNonneg 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hnNonneg 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hZeroAux2 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hPos12 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hNAddROneNeZero : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hRPowNNeZero : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, hK6 ≤ k ∧
      affineHeight x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  · obtain ⟨k, hk, hkIntNonneg, hGapLe⟩ := hE
    have hkBound5 : 1 ≤ k := le_trans hOneLeK2 hkIntNonneg
    have hω := hLAux3 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hLPrimeHeight hH1Nonneg T fI2 fF2 hF' a b xs lam hOff2 (affineHeight x) S₀ hSZeroPos hUniform
      hSumAux2 k hk hkBound5 hGapLe hPhiAux2
    rw [hu₁] at hω
    rw [hs₁] at hGapLe
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight (pluckerCoords (prefixVectors xs k hk.le)) ≤
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hParamNonneg
    have e3 : (C₇ n R d : ℝ) * fieldHeightOverhead K h₁ < affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have one_le_I_two : (C₇ n R d : ℝ) * fieldHeightOverhead K h₁ ≤
          (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * subspaceOverhead L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have alpha_add_three_le_two_pow_I_two := mul_le_mul_of_nonneg_right one_le_I_two
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have scaled_second_constant_le_aux := hAX _ hSpanProp
      linarith
    have hGenAux := hGenus n R d K hd L' h₁ hLPrimeHeight hH1Nonneg T fI2 fF2 hF' a b xs lam hOff2 k hk hkBound5
      (by linarith)
    refine ⟨prefixSpan xs k, initial_span_rigid_of_wedge_span L hli hk hkBound5 ?_, ?_⟩
    · have e := wedge_kernel_space_smul_forms L hmAux2 (pluckerCoords (prefixVectors xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact hGenAux
    · have h1 : x' ∈ prefixSpan xs k := initial_span_mono xs hkIntNonneg hkReal
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  · exfalso
    push Not at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have hqPos2 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg hHeightNonneg6 hq.le
    have hEPrime : ∀ k (hk : k < n), hK6 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk hkIntNonneg
      have := hE k hk hkIntNonneg
      rwa [hs₁, ← hq'] at this
    have hsum := sum_log_le_of_successive_ratio_bound lam hLogHeight2 hlm hOneLeK2 hKLeN (fun _ => hLogKNonneg2)
      hqPos2 hEPrime
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hAux : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have hAuxBound6 := hMk n R d K hd L' h₁ hLPrimeHeight hH1Nonneg T fI2 fF2 hF' a b xs lam hOff2
    rw [Real.log_prod (fun j _ => (hLogHeight2 j).ne')] at hAuxBound6
    have hBaseCase2 := (abs_le.mp hAuxBound6).1
    have hDLe4 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans hAux) (by linarith)
    have hV := rescaled_frame_log_sum_le L L' m hLPrimeScale T fI2 fF2 hxPrimePos hxPrime2 hm hLogMLeH1 hFormNeZero hT''
    rw [← ha, ← hb, hd] at hV
    have hdNonneg : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (relativeLogHeight x) = d * affineHeight x := by
      have e : affineHeight x = Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have hlPos : 0 < leftHandSide L T fI2 fF2 x' := lhs_pos_of_nonvanishing L T fI2 fF2 hxPrimePos hFormNeZero hT''
    have hLBound2 : Real.log (leftHandSide L T fI2 fF2 x') ≤ -(n * (d * affineHeight x)) - d * ε' := by
      have h1 := Real.log_le_log hlPos (hLhsEq.symm ▸ hlhs)
      rw [Real.log_rpow hPolyRel, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * affineHeight x) =
          -(n * (d * affineHeight x)) - d * ε' := by
        rw [hε']
        ring
      linarith
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos w hxPrimePos) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') ≤ d * affineHeight x + c := by
      have h1 : Real.log (relativeLogHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') := by
        unfold relativeLogHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infinite_norm_pos w hxPrimePos) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight x') = d * affineHeight x := by
        have e : affineHeight x' = Real.log (relativeLogHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have hNormS := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hFirstCond : (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceOverhead L T) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hsS h3
      have alpha_add_three_le_two_pow_I_two : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceOverhead L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceOverhead L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hSum8 : (n : ℝ) * c ≤ d * ((n : ℝ) * degreeBound2 d * subspaceOverhead L T) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hCLe3 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have alpha_add_three_le_two_pow_I_two : (n : ℝ) * degreeBound2 d * subspaceOverhead L T ≤
          d * ((n : ℝ) * degreeBound2 d * subspaceOverhead L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hCubic : (n : ℝ) * Real.log (placeNormProduct T) ≤ d * ((n : ℝ) * subspaceOverhead L T) := by
      have h1 : Real.log (placeNormProduct T) ≤ subspaceOverhead L T := by
        rw [hhh']
        linarith
      have one_le_I_two := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have alpha_add_three_le_two_pow_I_two : (n : ℝ) * subspaceOverhead L T ≤
          d * ((n : ℝ) * subspaceOverhead L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hEstimate3 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * subspaceOverhead L T) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hH1Le (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have hDataZ : (d : ℝ) * (ε' / 2) ≤ d * (subspaceOverhead L T * ((n : ℝ) * (degreeBound2 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceOverhead L T) +
          d * ((n : ℝ) * degreeBound2 d * subspaceOverhead L T) + d * ((n : ℝ) * subspaceOverhead L T) +
          d * ((n : ℝ) * Cₛ n R d * subspaceOverhead L T) = d * (subspaceOverhead L T *
            ((n : ℝ) * (degreeBound2 d + Cₛ n R d + 1) + (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * affineHeight x + c) = n * (d * affineHeight x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left hDataZ (by linarith : (0 : ℝ) < d)
    have hH : affineHeight x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (degreeBound2 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * subspaceOverhead L T := by
      have e : affineHeight x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := hAX _ hZAuxBound
    linarith

-- Project 11 · P.M49589 · lines 393–444
theorem bounded_normal_of_scaled_forms : SubspaceExplicitReduction := by
  intro G C₃ C₇ Cₛ degreeBound2 hMin hMk hGenus hBalance hGSize hSc hSP hLAux3 n R d t hn K _ _ hd L T fI2 fF2 hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, hFAux2, hHeightAux2, -⟩ := height_and_frame_norm_properties
  obtain ⟨hD, hTBound, hLBound, hHeightBound3⟩ := hHeightAux2 K n R L T
  have hhh' : subspaceOverhead L T = 1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (placeNormProduct T) :=
    rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hProdLe : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (subspaceBoundFn G C₃ C₇ Cₛ degreeBound2 n R d t : ℝ) := by
    unfold subspaceBoundFn
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + degreeBound2 d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have hHNonneg3 : (0 : ℝ) ≤ subspaceOverhead L T := by linarith
  rcases exceptional_subspace_of_minima_gap G C₃ C₇ Cₛ degreeBound2 hMin hMk hGenus hSc hSP hLAux3 n R d t hn K hd L T
    fI2 fF2 hF x hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hFAux2 K n R L r hr0
    have e1 : subspaceOverhead L T ≤ (subspaceBoundFn G C₃ C₇ Cₛ degreeBound2 n R d t : ℝ) * subspaceOverhead L T := by
      have : (1 : ℝ) ≤ subspaceBoundFn G C₃ C₇ Cₛ degreeBound2 n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left hHNonneg3 this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have hmAux2 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : IsExceptionalSubspace (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [wedge_kernel_space_smul_forms L hmAux2]; exact hU.2.2⟩
    have hConstAux : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + listHeight L) := mul_nonneg hs (by linarith)
    have hSumBound5 := hBalance n R K (fun r => (m r : K) • L r) _ hInt hConstAux U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := hGSize n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + listHeight L) ≤ Cₛ n R d * subspaceOverhead L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * subspaceOverhead L T := le_mul_of_one_le_right (by linarith) hHeightBound3
    have e3 : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + listHeight L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * subspaceOverhead L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have one_le_I_two := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + listHeight L) + n ≤ (Cₛ n R d + n) * subspaceOverhead L T) this
      linarith
    have hEstimate12 := mul_le_mul_of_nonneg_right (hK.trans hProdLe) hHNonneg3
    linarith

/-! ## Exceptional Subspace List-Height Bound (`P.M25325`) -/

section SubspaceListHeightBound

open Height Height.AdmissibleAbsValues

section Admissible
variable {F : Type*} [Field F] [AdmissibleAbsValues F]

-- Project 11 · P.M25325 · lines 15–86
private theorem nonarch_sup_has_finite_mul_support2 {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  let : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i, (Function.mulSupport fun v : nonarchAbsVal (K := F) ↦
      if x i = 0 then (1 : ℝ) else v.val (x i)).Finite := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simp only [ite_eq_right h]
      exact AdmissibleAbsValues.hasFiniteMulSupport h
  refine (Set.finite_iUnion hfin).subset fun v hWitness => ?_
  rw [Set.mem_iUnion]
  by_contra! H
  apply hWitness
  have H1 : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi => by
    have := H i
    rw [Function.notMem_mulSupport, ite_eq_right hi] at this
    exact this
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le i₀ (H1 i₀ hi₀).ge)
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le_one
  · exact (H1 i hi).le

private theorem mul_height_le_of_local_sup_le {ι ι' : Type*} [Finite ι] [Finite ι']
    {x : ι → F} {X : ι' → F} (hX : X ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (hSup4 : ∀ v ∈ archAbsVal (K := F), ⨆ i, v (x i) ≤ c * ⨆ i, v (X i))
    (hna : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v (x i) ≤ ⨆ i, v (X i)) :
    mulHeight x ≤ c ^ totalWeight F * mulHeight X := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mulHeight X)
  rw [mulHeight_eq hx, mulHeight_eq hX]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤
      c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v ↦ c * ⨆ i, v (X i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) hSup4
      _ = c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hF : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) :=
    finprod_le_finprod₀ (nonarch_sup_has_finite_mul_support2 hx)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (nonarch_sup_has_finite_mul_support2 hX)
      fun v => hna v.1 v.2
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  have hNonneg : 0 ≤ c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha
        exact Real.iSup_nonneg_of_nonnegHomClass v _)
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod * ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)
      ≤ (c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod) *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) := mul_le_mul hA hF hF0 hNonneg
    _ = c ^ totalWeight F * ((archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i)) := by ring

private theorem mul_height_cons_one_zero (n : ℕ) :
    mulHeight (Fin.cons (1 : F) (0 : Fin n → F)) = 1 := by
  have hNonzero : (Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp⟩
  have h1 : ∀ v : AbsoluteValue F ℝ, ⨆ t, v ((Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F)
      t) = 1 :=
    fun v => le_antisymm
      (ciSup_le fun t => Fin.cases (by simp) (fun t => by simp) t)
      (Finite.le_ciSup_of_le 0 (by simp))
  rw [mulHeight_eq hNonzero]
  simp only [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, finprod_one, mul_one]

end Admissible

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M25325 · lines 92–223
private theorem exists_cramer_matrix_of_wedge_line {n R k : ℕ} {L : Fin R → Fin n → K}
    {ω : Fin (n.choose k) → K} (hω : ω ≠ 0) (hR : orthFrameMinorSubmodule L ω = K ∙ ω) :
    ∃ (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K) (i₀ j₀ : Fin (n.choose k)) (c : K),
      A i₀ = Pi.single j₀ 1 ∧ (∀ i, i ≠ i₀ → ∃ J : Fin k → Fin R, A i = frameMinorVector L J) ∧
      c ≠ 0 ∧ c • ω = A.cramer (Pi.single i₀ 1) := by
  classical
  let N := n.choose k
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => frameMinorVector L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => frameMinorVector L J.1
  have hmem : ∀ z, z ∈ orthFrameMinorSubmodule L ω ↔
      ∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ ω = 0 → frameMinorVector L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have hKer : LinearMap.ker F.mulVecLin = orthFrameMinorSubmodule L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J hIndexJ
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have hFinrankEq2 : Module.finrank K (orthFrameMinorSubmodule L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [hKer, hFinrankEq2, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, hsAux3, hBasisIndep⟩ := exists_linearIndependent K (Set.range F)
  let : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card hBasisIndep
    rw [Subtype.range_coe, hsAux3] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, hjZero⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨hBasisIndep, by rw [Subtype.range_coe, hsAux3]; exact hjZero⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have hDetAux4 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have hAction4 : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [hAction4, Equiv.apply_symm_apply] at h1
    have hNonzero : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, hNonzero] using h1
  have hvAux4 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [hAction4, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have hNz2 : v ≠ 0 := fun h => hDetAux4 (by rw [← hvAux4, h, Pi.zero_apply])
  have hW2 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hvAux3 : v ∈ orthFrameMinorSubmodule L ω := by
    rw [hmem]
    intro J hIndexJ
    apply hW2
    rw [hsAux3]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩, rfl⟩
  rw [hR] at hvAux3
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvAux3
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hNz2 (by rw [← hc, zero_smul])
  refine ⟨A, e.symm none, j₀, c, ?_, fun i hi => ?_, hc0, hc⟩
  · show g (e (e.symm none)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · have hsome : e i ≠ none := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rcases hExpLe8 : e i with _ | ⟨r, hr⟩
    · exact absurd hExpLe8 hsome
    · obtain ⟨J, hIndexJ⟩ := hsF hr
      refine ⟨J.1, ?_⟩
      show g (e i) = _
      rw [hExpLe8]
      exact hIndexJ.symm

omit [NumberField K] in
private theorem abs_wedge_entry_le_prod_sup {n R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R)
    (I : Fin (n.choose k)) (v : AbsoluteValue K ℝ) (C : ℝ)
    (hC : C = k.factorial ∨ (C = 1 ∧ IsNonarchimedean v)) :
    v (frameMinorVector L J I) ≤
      C * ∏ a, ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) := by
  let M : Matrix (Fin k) (Fin k) K := (Matrix.of fun a b => L (J b) (subsetEmb n k I a))ᵀ
  have hM : ∀ a b, v (M a b) ≤ ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) :=
    fun a b => Finite.le_ciSup_of_le (subsetEmb n k I b).succ (by simp [M])
  have hDetAux4 : frameMinorVector L J I = M.det := (Matrix.det_transpose _).symm
  rw [hDetAux4]
  rcases hC with rfl | ⟨rfl, hWitness⟩
  · have := det_le_factorial_weighted_bound K v k M
      (fun a => ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t))
      (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun a => Real.iSup_nonneg_of_nonnegHomClass v _) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun a b => by simpa using hM a b)
    simpa using this
  · rw [one_mul]
    exact det_le_prod_row_bounds_ultrametric K v hWitness k M _ hM

private theorem affine_height_eq_log_mul_height_div {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    affineHeight x = Real.log (mulHeight x) / Module.finrank ℚ K := by
  unfold affineHeight
  rw [relHeight_eq_mulHeight hx]

private theorem form_height_nonneg {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l := by
  have hNonzero : (Fin.cons 1 l : Fin (n + 1) → K) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  unfold formHeight
  rw [affine_height_eq_log_mul_height_div hNonzero]
  exact div_nonneg (Real.log_nonneg (one_le_mulHeight _)) (Nat.cast_nonneg _)

-- Project 11 · P.M25325 · lines 224–377
theorem subspace_height_le_list_height_bound : ExceptionalSubspaceListHeightBound := by
  intro n R K _ _ L T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := pluckerCoords (subspaceBasis T) with hExpDef
  have hUpper13 : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have hkBound5 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos hUpper13
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hLBound : 0 ≤ listHeight L := Real.iSup_nonneg fun r => form_height_nonneg (L r)
  have hbound : 0 ≤ (4 : ℝ) ^ n * n * (listHeight L + n) := by positivity
  unfold subspaceHeight
  rw [← hExpDef]
  by_cases hω : ω = 0
  · rw [hω]
    have hHouse2 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    refine (affineHeight_le_log_house_bound le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [hHouse2]; exact zero_le_one
    · rw [Real.log_one]; exact hbound
  obtain ⟨A, i₀, j₀, c, hNonneg, hDvd, hc0, hc⟩ := exists_cramer_matrix_of_wedge_line hω hR
  choose J hIndexJ using hDvd
  let b : Fin N → K := Pi.single i₀ 1
  let v : Fin N → K := A.cramer b
  have hNz2 : v ≠ 0 := by
    intro h
    apply hω
    have h' : c • ω = 0 := hc.trans h
    exact (smul_eq_zero.mp h').resolve_left hc0
  rw [← affineHeight_smul hω hc0, hc]
  let ℓ : Fin N → Fin k → Fin n → K := fun i a => if h : i = i₀ then 0 else L (J i h a)
  let y : Fin N × Fin k → Fin (n + 1) → K := fun p => Fin.cons 1 (ℓ p.1 p.2)
  have hy0 : ∀ p, y p ≠ 0 := fun p => Function.ne_iff.mpr ⟨0, by simp [y]⟩
  let X : (Fin N × Fin k → Fin (n + 1)) → K := fun I => ∏ p, y p (I p)
  have hXZero : X ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 0, by simp [X, y]⟩
  have hSupAbsEqProd : ∀ w : AbsoluteValue K ℝ, ⨆ I, w (X I) = ∏ p, ⨆ t, w (y p t) := fun w => by
    simp_rw [X, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w
  have hCAgreement : mulHeight X = ∏ p, mulHeight (y p) := mulHeight_fun_prod_eq hy0
  have hloc : ∀ (w : AbsoluteValue K ℝ) (heightFactor scaleFactor5 : ℝ), 1 ≤ heightFactor → 0 ≤ scaleFactor5 →
      (∀ (J : Fin k → Fin R) (I : Fin N), w (frameMinorVector L J I) ≤
        heightFactor * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t)) →
      (∀ (P : Matrix (Fin N) (Fin N) K) (β : Fin N → ℝ), (∀ i, 0 ≤ β i) →
        (∀ i j, w (P i j) ≤ β i) → w P.det ≤ scaleFactor5 * ∏ i, β i) →
      ⨆ j, w (v j) ≤ scaleFactor5 * heightFactor ^ N * ⨆ I, w (X I) := by
    intro w heightFactor scaleFactor5 hOneLeK hScaled hfw hDetAux4
    have hQLower : ∀ p, 1 ≤ ⨆ t, w (y p t) := fun p => Finite.le_ciSup_of_le 0 (by simp [y])
    let β : Fin N → ℝ := fun i => heightFactor * ∏ a, ⨆ t, w (y (i, a) t)
    have hBetaLe : ∀ i, 1 ≤ β i := fun i => one_le_mul_of_one_le_of_one_le hOneLeK
      ((Finset.prod_const_one).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => hQLower (i, a)))
    have hPair2 : ∀ (i : Fin N) (x : K), (x = 0 ∨ x = 1) → w x ≤ β i := by
      rintro i x (rfl | rfl)
      · rw [map_zero]; exact zero_le_one.trans (hBetaLe i)
      · rw [map_one]; exact hBetaLe i
    have hrows : ∀ j i j', w (A.updateCol j b i j') ≤ β i := by
      intro j i j'
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply hPair2
        by_cases hi : i = i₀
        · right; simp [b, hi]
        · left; simp [b, hi]
      · by_cases hi : i = i₀
        · apply hPair2
          rw [hi, hNonneg]
          by_cases hj : j' = j₀
          · right; simp [hj]
          · left; simp [hj]
        · have hy : ∀ a, y (i, a) = Fin.cons 1 (L (J i hi a)) := fun a => by simp [y, ℓ, hi]
          calc w (A i j') = w (frameMinorVector L (J i hi) j') := by rw [hIndexJ i hi]
            _ ≤ heightFactor * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J i hi a)) : Fin (n + 1) → K) t) := hfw _ _
            _ = β i := by
              show _ = heightFactor * ∏ a, ⨆ t, w (y (i, a) t)
              congr 1
              refine Finset.prod_congr rfl fun a _ => ?_
              rw [hy a]
    have hProdBound : ∏ i, β i = heightFactor ^ N * ⨆ I, w (X I) := by
      rw [hSupAbsEqProd, Fintype.prod_prod_type]
      show ∏ i, (heightFactor * ∏ a, ⨆ t, w (y (i, a) t)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hSupNonneg2 : 0 ≤ scaleFactor5 * heightFactor ^ N * ⨆ I, w (X I) :=
      mul_nonneg (mul_nonneg hScaled (pow_nonneg (zero_le_one.trans hOneLeK) _))
        (Real.iSup_nonneg_of_nonnegHomClass w _)
    refine Real.iSup_le (fun j => ?_) hSupNonneg2
    show w (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply, mul_assoc, ← hProdBound]
    exact hDetAux4 _ β (fun i => zero_le_one.trans (hBetaLe i)) (hrows j)
  have hk! : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hN! : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc1 : (1 : ℝ) ≤ (N.factorial : ℝ) * (k.factorial : ℝ) ^ N :=
    one_le_mul_of_one_le_of_one_le hN! (one_le_pow₀ hk!)
  have hH : mulHeight v ≤ ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X := by
    refine mul_height_le_of_local_sup_le hXZero hc1 (fun w _ => ?_) (fun w hw => ?_)
    · refine hloc w k.factorial N.factorial hk! (Nat.cast_nonneg _)
        (fun J I => abs_wedge_entry_le_prod_sup L J I w _ (Or.inl rfl)) fun P β hβ hP => ?_
      have h := det_le_factorial_weighted_bound K w N P β (fun _ => 1) (fun _ => 1) 1 zero_le_one hβ
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i j => by simpa using hP i j)
      simpa using h
    · have hNormEq := isNonarchimedean w hw
      have h := hloc w 1 1 le_rfl zero_le_one
        (fun J I => abs_wedge_entry_le_prod_sup L J I w _ (Or.inr ⟨rfl, hNormEq⟩))
        fun P β _ hP => by rw [one_mul]; exact det_le_prod_row_bounds_ultrametric K w hNormEq N P β hP
      simpa using h
  have hd' : (totalWeight K : ℝ) = Module.finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have hlog : Real.log (mulHeight v) ≤ Module.finrank ℚ K *
      Real.log ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) + ∑ p, Real.log (mulHeight (y p)) := by
    calc Real.log (mulHeight v)
        ≤ Real.log (((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X) :=
          Real.log_le_log (mulHeight_pos _) hH
      _ = _ := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hc1) _).ne' (mulHeight_ne_zero _),
            Real.log_pow, hCAgreement, Real.log_prod fun p _ => mulHeight_ne_zero _, hd']
  have point_count_hypotheses_is_formula : ∀ p, Real.log (mulHeight (y p)) =
      Module.finrank ℚ K * formHeight (ℓ p.1 p.2) := by
    intro p
    have h := affine_height_eq_log_mul_height_div (hy0 p)
    have h2 : formHeight (ℓ p.1 p.2) = affineHeight (y p) := rfl
    rw [h2, h]
    field_simp
  have hF : ∀ p : Fin N × Fin k, formHeight (ℓ p.1 p.2) ≤ listHeight L := by
    rintro ⟨i, a⟩
    by_cases hi : i = i₀
    · have hNonzero : (Fin.cons (1 : K) (0 : Fin n → K) : Fin (n + 1) → K) ≠ 0 :=
        Function.ne_iff.mpr ⟨0, by simp⟩
      have h0 : formHeight (ℓ i a) = 0 := by
        simp only [ℓ, dite_eq_left hi]
        unfold formHeight
        rw [affine_height_eq_log_mul_height_div hNonzero, mul_height_cons_one_zero, Real.log_one, zero_div]
      rw [h0]
      exact hLBound
    · simp only [ℓ, dite_eq_right hi]
      exact Finite.le_ciSup_of_le (J i hi a) le_rfl
  have hsum : ∑ p : Fin N × Fin k, formHeight (ℓ p.1 p.2) ≤ (N * k : ℝ) * listHeight L := by
    calc ∑ p : Fin N × Fin k, formHeight (ℓ p.1 p.2) ≤ ∑ _p : Fin N × Fin k, listHeight L :=
          Finset.sum_le_sum fun p _ => hF p
      _ = (N * k : ℝ) * listHeight L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  simp only [point_count_hypotheses_is_formula] at hlog
  rw [← Finset.mul_sum, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hfin := log_factorial_power_le_square_mul hkBound5 hUpper13 hN1 hN2 hLBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hfin
  rw [affine_height_eq_log_mul_height_div hNz2, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hsum hd.le
  have h2 := mul_le_mul_of_nonneg_left hfin hd.le
  nlinarith [h1, h2, hlog]

end SubspaceListHeightBound

/-! ## Plücker Dual Basis (`P.M92495`) -/

section ComplementaryWedges

open Function

variable {K : Type} [Field K] {n k m : ℕ}

-- Project 11 · P.M92495 · lines 13–267
private def finBlockEquiv (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

private def appendBlocks {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((finBlockEquiv h).symm i)

private theorem append_blocks_inl {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    appendBlocks h f g (finBlockEquiv h (Sum.inl a)) = f a := by
  simp [appendBlocks]

private theorem append_blocks_inr {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    appendBlocks h f g (finBlockEquiv h (Sum.inr a)) = g a := by
  simp [appendBlocks]

private theorem append_blocks_update_right {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    appendBlocks h f (update g j x) = update (appendBlocks h f g) (finBlockEquiv h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (finBlockEquiv h).surjective i
  rcases t with a | a
  · rw [append_blocks_inl, update_of_ne (by simp), append_blocks_inl]
  · rw [append_blocks_inr]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), append_blocks_inr]

private theorem append_blocks_injective {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (appendBlocks h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (finBlockEquiv h).surjective i
  obtain ⟨y, rfl⟩ := (finBlockEquiv h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [append_blocks_inl, append_blocks_inr] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

private theorem append_blocks_not_injective_of_eq {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (appendBlocks h f g) := fun hinj =>
  Sum.inl_ne_inr ((finBlockEquiv h).injective (hinj (by rw [append_blocks_inl, append_blocks_inr, hab])))

private theorem det_reindex_zero_of_not_injective (u : Fin n → Fin n → K) {γ : Fin n → Fin n}
    (hγ : ¬ Injective γ) : (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, hNonzero⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq hNonzero (by funext l; simp [hij])

private theorem det_reindex_ne_zero_of_independent {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {γ : Fin n → Fin n} (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

private def stackedDet (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (appendBlocks h w v)).det

private theorem stacked_det_update_right [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    stackedDet h w (update v j x) =
      (updateRow (Matrix.of (appendBlocks h w v)) (finBlockEquiv h (Sum.inr j)) x).det := by
  rw [stackedDet, append_blocks_update_right]
  rfl

private def stackedDetAlternating (h : k + m = n) (w : Fin k → Fin n → K) :
    (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := stackedDet h w v
  map_update_add' v j x y := by
    rw [stacked_det_update_right, stacked_det_update_right, stacked_det_update_right, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [stacked_det_update_right, stacked_det_update_right, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j hWitness hij := by
    refine det_zero_of_row_eq (i := finBlockEquiv h (Sum.inr i)) (j := finBlockEquiv h (Sum.inr j))
      (by simpa using hij) ?_
    show appendBlocks h w v _ = appendBlocks h w v _
    rw [append_blocks_inr, append_blocks_inr, hWitness]

private theorem stacked_det_eq_det_reindex (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    stackedDet h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ appendBlocks h α β)).det := by
  unfold stackedDet
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (finBlockEquiv h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, append_blocks_inl, append_blocks_inr]

private theorem stacked_det_zero_of_overlap (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    stackedDet h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [stacked_det_eq_det_reindex]
  exact det_reindex_zero_of_not_injective u (append_blocks_not_injective_of_eq h a b hab)

private theorem stacked_det_ne_zero_of_disjoint (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) {α : Fin k → Fin n} {β : Fin m → Fin n}
    (hα : Injective α) (hβ : Injective β) (hαβ : ∀ a b, α a ≠ β b) :
    stackedDet h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [stacked_det_eq_det_reindex]
  exact det_reindex_ne_zero_of_independent hu (append_blocks_injective h hα hβ hαβ)

private theorem subset_enumeration_injective {s : ℕ} (I : Fin (n.choose s)) :
    Injective (subsetEmb n s I) := by
  unfold subsetEmb
  exact (Finset.orderEmbOfFin _ _).injective

private theorem range_subset_enumeration {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (subsetEmb n s I) = ↑((subsetCardEquiv n s).symm I).1 := by
  unfold subsetEmb
  exact Finset.range_orderEmbOfFin _ _

private theorem subset_index_eq_of_range_subset {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, subsetEmb n s I c ∈ Set.range (subsetEmb n s J)) : I = J := by
  have hsub : ((subsetCardEquiv n s).symm I).1 ⊆ ((subsetCardEquiv n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (subsetEmb n s I) := by
      rw [range_subset_enumeration]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [range_subset_enumeration] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((subsetCardEquiv n s).symm I).2, ((subsetCardEquiv n s).symm J).2])
  exact (subsetCardEquiv n s).symm.injective (Subtype.ext heq)

private theorem exists_subset_perm_of_injective2 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = subsetEmb n m I (σ c) := by
  classical
  let S : SubsetCard n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (subsetEmb n m (subsetCardEquiv n m S)) = Set.range b := by
    rw [range_subset_enumeration, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, subsetEmb n m (subsetCardEquiv n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (subsetEmb n m (subsetCardEquiv n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ hSigmaZero using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← hSigmaZero c, ← hSigmaZero c', hcc])
  exact ⟨subsetCardEquiv n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (hSigmaZero c).symm⟩

private theorem wedge_basis_vectors_eq_single (I : Fin (n.choose m)) :
    pluckerCoords (fun c => (Pi.single (subsetEmb n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases hIndexJ : J = I
  · subst hIndexJ
    have h1 : (Matrix.of fun a b => (Pi.single (subsetEmb n m J b) (1 : K) : Fin n → K)
        (subsetEmb n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (subset_enumeration_injective J).eq_iff, hab]
    simp only [pluckerCoords, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hIndexJ]
    obtain ⟨c, hc⟩ : ∃ c, subsetEmb n m I c ∉ Set.range (subsetEmb n m J) := by
      by_contra hcon
      push Not at hcon
      exact hIndexJ (subset_index_eq_of_range_subset hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

private def complementaryWedge (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => stackedDet h w fun a => Pi.single (subsetEmb n m J a) 1

private def wedgeCoordAlternating (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (subsetEmb n m I))

private theorem wedge_coord_alternating_apply (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    wedgeCoordAlternating I v = pluckerCoords v I := by
  rw [pluckerCoords, ← det_transpose]
  rfl

private theorem alternating_map_sum_apply {ι : Type} (s : Finset ι)
    (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K) (v : Fin m → Fin n → K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

private theorem complementary_wedge_dot_eq_det (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) : complementaryWedge h w ⬝ᵥ pluckerCoords v = stackedDet h w v := by
  classical
  have key : (∑ I, complementaryWedge h w I • wedgeCoordAlternating I) = stackedDetAlternating h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := exists_subset_perm_of_injective2 hb
    have hWitness : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (subsetEmb n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [hWitness, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [alternating_map_sum_apply]
    simp only [AlternatingMap.smul_apply, wedge_coord_alternating_apply, wedge_basis_vectors_eq_single, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hWitness := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [alternating_map_sum_apply, AlternatingMap.smul_apply, wedge_coord_alternating_apply, smul_eq_mul] at hWitness
  exact hWitness

private def subsetComplementEquiv (h : k + m = n) : SubsetCard n m ≃ SubsetCard n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

private def complementIndexEquiv (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (subsetCardEquiv n m).symm.trans ((subsetComplementEquiv h).trans (subsetCardEquiv n k))

private theorem range_complement_index (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (subsetEmb n k (complementIndexEquiv h J)) = (Set.range (subsetEmb n m J))ᶜ := by
  rw [range_subset_enumeration, range_subset_enumeration]
  simp [complementIndexEquiv, subsetComplementEquiv]

private theorem complementary_wedge_eq_signed_minor (h : k + m = n) (w : Fin k → Fin n → K)
    (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ complementaryWedge h w J = ε * pluckerCoords w (complementIndexEquiv h J) := by
  classical
  have hdisj : ∀ a b, subsetEmb n k (complementIndexEquiv h J) a ≠ subsetEmb n m J b := by
    intro a b hab
    have h1 : subsetEmb n k (complementIndexEquiv h J) a ∈ (Set.range (subsetEmb n m J))ᶜ := by
      rw [← range_complement_index h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (appendBlocks h (subsetEmb n k (complementIndexEquiv h J)) (subsetEmb n m J)) :=
    append_blocks_injective h (subset_enumeration_injective _) (subset_enumeration_injective _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (appendBlocks h w fun a => Pi.single (subsetEmb n m J a) 1)
  have hEval : (M.submatrix id τ).submatrix (finBlockEquiv h) (finBlockEquiv h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (subsetEmb n k (complementIndexEquiv h J) b))
        (Matrix.of fun a b => w a (subsetEmb n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, append_blocks_inl]
    · simp [M, τ, append_blocks_inl, append_blocks_inr]
    · simp [M, τ, append_blocks_inl, append_blocks_inr, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, append_blocks_inr]
      · simp [M, τ, append_blocks_inr, (subset_enumeration_injective J).eq_iff, hab]
  have hDetAux4 : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = pluckerCoords w (complementIndexEquiv h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (finBlockEquiv h), hEval, det_fromBlocks_zero₂₁,
      det_one, mul_one, pluckerCoords, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← hDetAux4, ← mul_assoc, hsq, one_mul]
    rfl

-- Project 11 · P.M92495 · lines 269–340
private theorem affine_height_signed_reindex [NumberField K] {a b : ℕ} (c : Fin a ≃ Fin b)
    (ε : Fin a → K) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affineHeight (fun i => ε i * x (c i)) = affineHeight x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm w (fun i => ε i * x (c i)) = infiniteNorm w x := by
    intro w
    unfold infiniteNorm
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm v (fun i => ε i * x (c i)) = finiteNorm v x := by
    intro v
    unfold finiteNorm
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affineHeight, relativeLogHeight, h1, h2]

private theorem card_fin_filter_ge (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have hMapEq12 : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, hMapEq12, Nat.card_Ico]

private theorem linear_independent_basis_wedges (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : SubsetCard n m => pluckerCoords fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => complementaryWedge h (fun a => u ((subsetComplementEquiv h S).1.orderEmbOfFin
    (subsetComplementEquiv h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, complementary_wedge_dot_eq_det,
    smul_eq_mul] at hφ
  have hSRel : ∀ x, x ∈ (subsetComplementEquiv h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (stacked_det_ne_zero_of_disjoint h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (hSRel _).mp
      (Finset.orderEmbOfFin_mem (subsetComplementEquiv h S).1 (subsetComplementEquiv h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have htLower : t ∈ Set.range ((subsetComplementEquiv h S).1.orderEmbOfFin (subsetComplementEquiv h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((hSRel t).mpr htS)
    have hSq : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := htLower
    obtain ⟨b, hb⟩ := hSq
    rw [stacked_det_zero_of_overlap h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

-- Project 11 · P.M92495 · lines 343–408
theorem exists_complementary_wedge_system : PluckerDualBasisExists := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : SubsetCard n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, card_fin_filter_ge n k⟩, rfl⟩
  let P : Finset (SubsetCard n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ hIndexJ
      rw [hIndexJ, hJ₀, Finset.mem_filter] at hi
      omega
    · intro hNonzero
      by_contra hcon
      push Not at hcon
      refine hNonzero (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have hInf : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨complementaryWedge h (prefixVectors u k hk.le),
    fun c => pluckerCoords fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hNonzero := stacked_det_ne_zero_of_disjoint h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.val_castLE] at hb
        omega
    apply hNonzero
    have hd := complementary_wedge_dot_eq_det h (prefixVectors u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  · choose ε hε hξ using complementary_wedge_eq_signed_minor h (prefixVectors u k hk.le)
    rw [show complementaryWedge h (prefixVectors u k hk.le) =
      fun J => ε J * pluckerCoords (prefixVectors u k hk.le) (complementIndexEquiv h J) from funext hξ]
    exact affine_height_signed_reindex (complementIndexEquiv h) ε hε _
  · exact (linear_independent_basis_wedges h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  · intro c
    refine (complementary_wedge_dot_eq_det h _ _).trans ?_
    obtain ⟨i, hiNotMem, hik⟩ := hInf c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hiNotMem
    obtain ⟨b, hb⟩ := hi
    exact stacked_det_zero_of_overlap h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, hInf c, rfl⟩

end ComplementaryWedges

/-! ## Archimedean Explicit Reduction (`P.M77880`) -/

section GaloisDescent

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M77880 · lines 15–182
omit [NumberField K] in
private theorem infinite_place_intCast (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

private theorem finite_place_nonneg (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

private theorem finite_place_intCast_le_one (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
private theorem infiniteNorm_intCast_eq_supNorm {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infiniteNorm w (fun i => (x i : K)) = intSupNorm x := by
  unfold infiniteNorm intSupNorm
  simp only [infinite_place_intCast]

private theorem finprod_le_one {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

private theorem relHeight_intCast_le_pow_finrank {n : ℕ} (x : Fin n → ℤ) :
    relativeLogHeight (fun i => (x i : K)) ≤ intSupNorm x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ intSupNorm x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (fun i => (x i : K)) ≤ 1 :=
    finprod_le_one (fun v => Real.iSup_nonneg fun i => finite_place_nonneg v _)
      fun v => Real.iSup_le (fun i => finite_place_intCast_le_one v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infiniteNorm w (fun i => (x i : K)) ^ w.mult =
      intSupNorm x ^ Module.finrank ℚ K := by
    simp only [infiniteNorm_intCast_eq_supNorm]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold relativeLogHeight
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

private theorem mulHeight_sum_elim_neg {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

private theorem exists_aut_conjugating_embeddings (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

private theorem exists_orthogonal_vector_height_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ affineHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, hjZero⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hjZero.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, hjZero]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hjZero, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, hjZero] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := mulHeight_sum_elim_neg hx
    unfold affineHeight
    rw [relHeight_eq_mulHeight hu0, relHeight_eq_mulHeight hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

private theorem log_bound_chain_assembly (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {hBox4 hy hL' hL auxHeight2 logHouseBound : ℝ} (hz : hBox4 ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + auxHeight2)) (hListHeightLe : hL' ≤ hL) (hLNonneg : 0 ≤ hL')
    (hNonneg5 : 0 ≤ auxHeight2) (hDAux6 : auxHeight2 ≤ C d * (1 + logHouseBound)) (hDF : 0 ≤ logHouseBound) :
    hBox4 ≤ archimedeanBoundFn A C n R d t * (1 + hL + logHouseBound) := by
  have hLBound : 0 ≤ hL := hLNonneg.trans hListHeightLe
  have hCNonneg : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + logHouseBound := by linarith
  have hhNonneg : 0 ≤ 1 + hL' + auxHeight2 := by linarith
  have hHeightComparison : 1 + hL' + auxHeight2 ≤ ((C d : ℝ) + 1) * (1 + hL + logHouseBound) := by
    nlinarith [mul_nonneg hCNonneg hLBound]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hUpper3 : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have hSum : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hFactorialAux : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have hStep17 : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + logHouseBound))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + auxHeight2)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul hUpper3 hHeightComparison hhNonneg hSum)
          (mul_nonneg (by positivity) hhNonneg) hFactorialAux
  have hlog : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + logHouseBound) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + logHouseBound) := le_mul_of_one_le_right hFactorialAux hB1
  have hq : ((archimedeanBoundFn A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold archimedeanBoundFn
    push_cast
    ring
  rw [hq]
  calc hBox4 ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + logHouseBound))) + (d.factorial : ℝ) * (1 + hL + logHouseBound) :=
        add_le_add hStep17 hlog
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + logHouseBound))) + (d.factorial : ℝ) * (1 + hL + logHouseBound) +
          (1 + hL + logHouseBound) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end GaloisDescent

-- Project 11 · P.M77880 · lines 186–294
theorem integer_relation_descent_bound : ArchimedeanExplicitReduction := by
  intro A C hNF hGalois hBase2 hInputBound hTRpow n R d t hn F _ _ hF σ L f hIndepAux2 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, hdeg, hdisc⟩ := hGalois d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at hdeg
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have hCardEq2 : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hCardEq2)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose levelProduct hMain using fun w : InfinitePlace M => exists_aut_conjugating_embeddings M w.embedding τ
  let fI2 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, levelProduct w)
  let fF2 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hxM : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have hFrames : Frames L' ∅ fI2 fF2 := by
    refine ⟨fun w => ?_, fun v hWitness => by simp at hWitness⟩
    have hAction4 : (fun i => L' (fI2 w i)) =
        (((levelProduct w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [fI2, hL', Matrix.row]
    rw [hAction4, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp hIndepAux2
  have hVal2 : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (fI2 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show fI2 w i = P (f i, levelProduct w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, hMain, hτ']
  have hnI : ∀ w : InfinitePlace M, infiniteNorm w xM = intSupNorm x := fun w => infiniteNorm_intCast_eq_supNorm w x
  have hlhs : leftHandSide L' ∅ fI2 fF2 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / intSupNorm x) ^ e := by
    unfold leftHandSide
    rw [Finset.prod_empty, mul_one]
    simp only [hVal2, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ intSupNorm x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold intSupNorm; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have hSPos : 0 < intSupNorm x := one_pos.trans_le hS1
  have hQNonneg : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / intSupNorm x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) hSPos.le
  have hQBound3 : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / intSupNorm x ≤
      intSupNorm x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add hSPos, Real.rpow_neg hSPos.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg hSPos.le n)
  have hrel : relativeLogHeight xM ≤ intSupNorm x ^ e := by
    have h := relHeight_intCast_le_pow_finrank (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, hRestriction3, -⟩ := height_and_frame_norm_properties
  have hHeightPos2 : 0 < relativeLogHeight xM := (hpos M n xM hxM).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : leftHandSide L' ∅ fI2 fF2 xM ≤ relativeLogHeight xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (intSupNorm x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ hQNonneg hQBound3 e
      _ = (intSupNorm x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast hSPos.le, ← Real.rpow_natCast_mul hSPos.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hHeightPos2 hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      affineHeight y ≤ (A n (R * e) e t : ℝ) * subspaceOverhead L' ∅ := by
    by_cases hCases : (A n (R * e) e t : ℝ) * subspaceOverhead L' ∅ < affineHeight xM
    · exact hNF n (R * e) e t hn M he L' ∅ fI2 fF2 hFrames xM hxM hineq hCases
    · push Not at hCases
      obtain ⟨u, hu0, huSpec, hhOne⟩ := exists_orthogonal_vector_height_le hn hxM
      exact ⟨u, hu0, huSpec, hhOne.trans hCases⟩
  obtain ⟨z, hZero, hzx, hLogJac⟩ := hTRpow M n x y hy0 hyx
  refine ⟨z, hZero, hzx, ?_⟩
  rw [he] at hLogJac
  have hFormHeightEq : ∀ k, formHeight (L' k) = formHeight (L (P.symm k).1) := by
    intro k
    unfold formHeight
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (hInputBound M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (hBase2 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have hListHeightLe : listHeight L' ≤ listHeight L := by
    have h0 := (hRestriction3 F n R L ∅).2.2.1
    unfold listHeight at h0 ⊢
    exact Real.iSup_le (fun k => (hFormHeightEq k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have hLNonneg : 0 ≤ listHeight L' := (hRestriction3 M n (R * e) L' ∅).2.2.1
  have hHeightBound3 : subspaceOverhead L' ∅ = 1 + listHeight L' + Real.log |(discr M : ℝ)| := by
    unfold subspaceOverhead placeNormProduct
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [hHeightBound3] at hyh
  exact log_bound_chain_assembly A C n R d t e hdeg hLogJac hyh hListHeightLe hLNonneg
    (hRestriction3 M n (R * e) L' ∅).1 hdisc (hRestriction3 F n R L ∅).1

/-! ## Clear Form Denominators Bound (`P.M85444`) -/

section ClearDenominators

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M85444 · lines 11–182
private theorem one_lt_placeNorm (v : FinitePlace K) : 1 < finitePlaceNorm v := by
  unfold finitePlaceNorm
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem finitePlace_eq_placeNorm_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = finitePlaceNorm v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [finitePlaceNorm]

private theorem finitePlace_natCast_le_one (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem finitePlace_absNorm_mul_le_one (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finitePlaceNorm v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := one_lt_placeNorm v
  have hNBound : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := finitePlace_eq_placeNorm_zpow v hNBound
  rw [hk] at hlt ⊢
  have hkReal : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc finitePlaceNorm v ^ k * finitePlaceNorm v = finitePlaceNorm v ^ (k + 1) :=
        (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem isIntegral_of_finitePlace_le_one {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem one_le_finiteNorm_cons_one (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem one_le_infiniteNorm_cons_one (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem finitePlace_le_finiteNorm (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem finiteNorm_cons_one_eq_placeNorm_pow (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) = finitePlaceNorm v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := one_le_finiteNorm_cons_one v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := finitePlace_eq_placeNorm_zpow v hyi
  have hN := one_lt_placeNorm v
  have hkReal : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg hkReal]

private theorem finite_places_gt_one_finite (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v hWitness => ?_
    simp [hx] at hWitness
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hWitness => ne_of_gt hWitness

private theorem exists_pos_integral_multiple (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => finiteNorm_cons_one_eq_placeNorm_pow v l
  have hSFinite : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => finite_places_gt_one_finite (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ finitePlaceNorm v ^ e v := by
    intro v j
    rw [← he v]
    have h := finitePlace_le_finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ hSFinite.toFinset := by
    intro v hWitness
    rw [Function.mem_mulSupport] at hWitness
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (one_le_finiteNorm_cons_one v l) (Ne.symm hWitness)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ hSFinite.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply isIntegral_of_finitePlace_le_one
    intro v
    rw [map_mul]
    by_cases hWitness : v ∈ hSFinite.toFinset
    · rw [← Finset.mul_prod_erase _ _ hWitness, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := finitePlace_absNorm_mul_le_one v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have hRest := finitePlace_natCast_le_one v
        (∏ u ∈ hSFinite.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := one_lt_placeNorm v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ hSFinite.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * finitePlaceNorm v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRest (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finitePlaceNorm v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact hWitness ((Set.Finite.mem_toFinset hSFinite).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact (mul_le_mul (finitePlace_natCast_le_one v _) h1 (apply_nonneg _ _) zero_le_one).trans_eq
        (one_mul 1)
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, finitePlaceNorm]

private theorem infiniteNorm_le_weighted_product (w : InfinitePlace K) (l : Fin n → K) :
    infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infiniteNorm_cons_one u l)
  have h0 := one_le_infiniteNorm_cons_one w l
  calc infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem one_le_infiniteNorm_product (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infiniteNorm_cons_one u l)

private theorem house_le_infiniteNorm_product (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (infiniteNorm_le_weighted_product (InfinitePlace.mk φ) l)

-- Project 11 · P.M85444 · lines 183–217
theorem explicit_constants_first_form : ClearFormDenominatorsBound fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 hIsIntegral hmP using fun r => exists_pos_integral_multiple (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + listHeight L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + listHeight L)) := by
    intro r
    have hQ := one_le_infiniteNorm_product (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [hmP r, relativeLogHeight, mul_comm]
    have hpos : 0 < relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have hdNonneg : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have hlog : Real.log (relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * formHeight (L r) := by
      rw [formHeight, affineHeight, hd]; field_simp
    have hh : formHeight (L r) ≤ listHeight L := le_ciSup (f := fun r => formHeight (L r))
      (Set.finite_range _).bddAbove r
    have hle : relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + listHeight L)) := by
      rw [← Real.exp_log hpos, hlog]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨hIsIntegral r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + listHeight L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (house_le_infiniteNorm_product (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + listHeight L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end ClearDenominators

/-! ## Subspace Orthogonal Vector Bound (`P.M63654`) -/

section OrthogonalVectorBound

open Height

-- Project 11 · P.M63654 · lines 9–184
private theorem nonarch_sup_has_finite_mul_support {K ι : Type} [Field K] [AdmissibleAbsValues K]
    [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i : {j // x j ≠ 0}, (Function.mulSupport fun v :
      AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ v.val (x i)).Finite :=
    fun i => AdmissibleAbsValues.hasFiniteMulSupport i.2
  refine (Set.finite_iUnion hfin).subset fun v hWitness => ?_
  rw [Function.mem_mulSupport] at hWitness
  rw [Set.mem_iUnion]
  by_contra hNonzero
  have h : ∀ i : {j // x j ≠ 0}, v.val (x i) = 1 := fun i => by
    by_contra h1
    exact hNonzero ⟨i, h1⟩
  apply hWitness
  refine le_antisymm (ciSup_le fun j => ?_) (Finite.le_ciSup_of_le i₀ (h ⟨i₀, hi₀⟩).ge)
  rcases eq_or_ne (x j) 0 with hj | hj
  · rw [hj, v.val.map_zero]
    exact zero_le_one
  · exact (h ⟨j, hj⟩).le

private theorem mul_height_le_of_local_sup_le' {K ι ι' : Type} [Field K] [AdmissibleAbsValues K] [Finite ι]
    [Finite ι'] {x : ι' → K} {y : ι → K} (hy : y ≠ 0) (hx : x ≠ 0)
    (H : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) ≤ ⨆ j, v (x j)) : mulHeight y ≤ mulHeight x := by
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  rw [mulHeight_eq hy, mulHeight_eq hx]
  gcongr
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ H v
  · exact finprod_le_finprod₀ (nonarch_sup_has_finite_mul_support hy)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (nonarch_sup_has_finite_mul_support hx) fun v ↦ H v.val

private theorem affine_height_eq_log_mul_height_div' {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = Real.log (mulHeight x) / (Module.finrank ℚ K : ℝ) := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem wedge_apply_eq_minor_det {K : Type} [Field K] {n k : ℕ} (u : Fin k → Fin n → K)
    (I : Finset (Fin n)) (hI : I.card = k) :
    pluckerCoords u (subsetCardEquiv n k ⟨I, hI⟩) =
      (Matrix.of fun a b => u b (I.orderEmbOfFin hI a)).det := by
  simp only [pluckerCoords, subsetEmb, Equiv.symm_apply_apply]

private theorem exists_nonzero_minor3 {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ (I : Finset (Fin n)) (hI : I.card = k),
      (Matrix.of fun a b => u b (I.orderEmbOfFin hI a)).det ≠ 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin k) K, M = Matrix.of fun i b => u b i := ⟨_, rfl⟩
  have hrk : M.rank = k := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have hT : Mᵀ.row = u := by
      subst hM
      rfl
    rw [hT, finrank_span_eq_card hu, Fintype.card_fin]
  obtain ⟨κ, a, ha, homogeneous_eq_span_variable_pow, hli⟩ :
      ∃ (κ : Type) (a : κ → Fin n), Function.Injective a ∧
        Submodule.span K (Set.range (M.row ∘ a)) = Submodule.span K (Set.range M.row) ∧
        LinearIndependent K (M.row ∘ a) := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, homogeneous_eq_span_variable_pow, ← Matrix.rank_eq_finrank_span_row, hrk]
  have hI : (Finset.univ.image a).card = k := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard]
  refine ⟨Finset.univ.image a, hI, ?_⟩
  have hr : ∀ t, ∃ c, a c = (Finset.univ.image a).orderEmbOfFin hI t := fun t => by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp ((Finset.univ.image a).orderEmbOfFin_mem hI t)
    exact ⟨c, hc⟩
  choose σ hσ using hr
  have hσi : Function.Injective σ := fun t t' h =>
    ((Finset.univ.image a).orderEmbOfFin hI).injective (by rw [← hσ t, ← hσ t', h])
  have hrows : LinearIndependent K
      (Matrix.of fun t b => u b ((Finset.univ.image a).orderEmbOfFin hI t)).row := by
    have h := hli.comp σ hσi
    convert h using 1
    funext t b
    subst hM
    show u b _ = u b (a (σ t))
    rw [hσ t]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

private theorem exists_annihilator_signed_minors {K : Type} [Field K] {n k : ℕ}
    (u : Fin k → Fin n → K) (hu : LinearIndependent K u) (hk : k < n) :
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ b, y ⬝ᵥ u b = 0) ∧ pluckerCoords u ≠ 0 ∧
      ∀ m, y m = 0 ∨ ∃ J, y m = pluckerCoords u J ∨ y m = -pluckerCoords u J := by
  classical
  obtain ⟨I, hI, hDetAux4⟩ := exists_nonzero_minor3 hu
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra! h
    have h' := congrArg Finset.card (Finset.eq_univ_of_forall h)
    rw [hI, Finset.card_univ, Fintype.card_fin] at h'
    omega
  have hI' : (insert j I).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hI]
  obtain ⟨e, he⟩ : ∃ e, e = (insert j I).orderEmbOfFin hI' := ⟨_, rfl⟩
  have hBasisMem : ∀ i, e i ∈ insert j I := fun i => by
    rw [he]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hDet3 : ∀ (i : Fin (k + 1)) (S : Finset (Fin n)) (hS : S.card = k),
      (∀ a, e (i.succAbove a) ∈ S) →
      (Matrix.of fun a b => u b (e (i.succAbove a))) =
        Matrix.of fun a b => u b (S.orderEmbOfFin hS a) := by
    intro i S hS hmem
    have h := Finset.orderEmbOfFin_unique hS hmem (e.strictMono.comp (Fin.strictMono_succAbove i))
    ext a b
    simp only [Matrix.of_apply]
    rw [show e (i.succAbove a) = S.orderEmbOfFin hS a from congrFun h a]
  obtain ⟨c, hc⟩ : ∃ c : Fin (k + 1) → K, ∀ i,
      c i = (-1) ^ (i : ℕ) * (Matrix.of fun a b => u b (e (i.succAbove a))).det :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n → K, y = fun m => ∑ i, if e i = m then c i else 0 :=
    ⟨_, rfl⟩
  have hyEq2 : ∀ i, y (e i) = c i := fun i => by
    rw [hy]
    simp [e.injective.eq_iff]
  have hy0 : ∀ m, m ∉ Set.range e → y m = 0 := fun m hm => by
    rw [hy]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => hm ⟨i, h⟩)
  have hDot : ∀ z : Fin n → K, y ⬝ᵥ z = ∑ i, c i * z (e i) := fun z => by
    rw [hy]
    simp only [dotProduct, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ : j ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_self j I
    have hmem : ∀ a, e (i₀.succAbove a) ∈ I := fun a => by
      have h2 : e (i₀.succAbove a) ≠ j := by
        rw [← hi₀]
        exact fun h => Fin.succAbove_ne i₀ a (e.injective h)
      rcases Finset.mem_insert.mp (hBasisMem (i₀.succAbove a)) with h | h
      · exact absurd h h2
      · exact h
    have hNonzero : y (e i₀) ≠ 0 := by
      rw [hyEq2, hc, hDet3 i₀ I hI hmem]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hDetAux4
    exact fun h => hNonzero (by rw [h]; rfl)
  · intro b₀
    rw [hDot]
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
        B = Matrix.of fun r col => (Fin.cons (u b₀) u : Fin (k + 1) → Fin n → K) col (e r) :=
      ⟨_, rfl⟩
    have hB0 : B.det = 0 :=
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero b₀).symm fun r => by simp [hB]
    rw [Matrix.det_succ_column_zero] at hB0
    rw [← hB0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : B.submatrix i.succAbove Fin.succ =
        Matrix.of fun a b => u b (e (i.succAbove a)) := by
      ext a b
      simp [hB]
    rw [hsub, hc]
    simp only [hB, Matrix.of_apply, Fin.cons_zero]
    ring
  · intro h
    apply hDetAux4
    rw [← wedge_apply_eq_minor_det u I hI, h]
    rfl
  · intro m
    by_cases hm : m ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hm
      right
      have hS : ((insert j I).erase (e i)).card = k := by
        rw [Finset.card_erase_of_mem (hBasisMem i), hI', Nat.add_sub_cancel]
      refine ⟨subsetCardEquiv n k ⟨_, hS⟩, ?_⟩
      have hmem : ∀ a, e (i.succAbove a) ∈ (insert j I).erase (e i) := fun a =>
        Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i a (e.injective h), hBasisMem _⟩
      rw [hyEq2, hc, hDet3 i _ hS hmem, ← wedge_apply_eq_minor_det]
      rcases neg_one_pow_eq_or K (i : ℕ) with h | h <;> simp [h]
    · exact Or.inl (hy0 m hm)

-- Project 11 · P.M63654 · lines 186–212
theorem exists_annihilator_height_le : SubspaceOrthogonalVectorBound := by
  intro n K _ _ T hT
  have hk : Module.finrank K T < n := by
    have h := Submodule.finrank_lt hT
    rwa [Module.finrank_fin_fun] at h
  have hu : LinearIndependent K (subspaceBasis T) :=
    (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
  obtain ⟨y, hy, hPairing, hω, hCoord⟩ := exists_annihilator_signed_minors (subspaceBasis T) hu hk
  refine ⟨y, hy, fun z hz => ?_, ?_⟩
  · have hz' : z = ∑ i, ((Module.finBasisOfFinrankEq K T rfl).repr ⟨z, hz⟩ i) • subspaceBasis T i := by
      have h := congrArg Subtype.val ((Module.finBasisOfFinrankEq K T rfl).sum_repr ⟨z, hz⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.symm
    rw [hz', dotProduct_sum]
    simp [dotProduct_smul, hPairing]
  · unfold subspaceHeight
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [affine_height_eq_log_mul_height_div' hy, affine_height_eq_log_mul_height_div' hω]
    refine div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos _) ?_) (Nat.cast_nonneg _)
    refine mul_height_le_of_local_sup_le' hy hω fun v => ciSup_le fun m => ?_
    rcases hCoord m with h | ⟨J, h | h⟩
    · rw [h, map_zero]
      exact Real.iSup_nonneg_of_nonnegHomClass v _
    · rw [h]
      exact Finite.le_ciSup_of_le J le_rfl
    · rw [h, v.map_neg]
      exact Finite.le_ciSup_of_le J le_rfl

end OrthogonalVectorBound

/-! ## Triangular Permutation Bound (`P.M39416`) -/

section TriangularPerm

-- Project 11 · P.M39416 · lines 8–106
private theorem mulVec_sum_smul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (t : Fin n → ℂ) (r : Fin n) :
    (M *ᵥ ∑ i, t i • x i) r = ∑ i, t i * (M *ᵥ x i) r := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]

private theorem exists_coordinate_le_sum_erase {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → Fin n → ℂ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ t : Fin n → ℂ, (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤ ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
  classical
  have hjn : S.card - 1 < n := by
    have h1 := S.card_le_univ
    have h2 := hS.card_pos
    simp only [Fintype.card_fin] at h1
    omega
  let u : S → (Fin (S.card - 1) → ℂ) := fun r l => (M *ᵥ x (Fin.castLE hjn.le l)) r
  have hOneLe : ¬ LinearIndependent ℂ u := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h
    have h2 := hS.card_pos
    omega
  obtain ⟨c, hc, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp hOneLe
  let : Nonempty S := hS.to_subtype
  obtain ⟨p, hp⟩ := Finite.exists_max (fun r : S => ‖c r‖)
  let c' : Fin n → ℂ := fun r => if h : r ∈ S then c ⟨r, h⟩ else 0
  have hCoeffEq3 : c' p = c p := by simp [c', p.2]
  have hcp : c p ≠ 0 := by
    intro h0
    have h := hp r₀
    rw [h0, norm_zero] at h
    exact hr₀ (norm_le_zero_iff.mp h)
  have hmax : ∀ r ∈ S, ‖c' r‖ ≤ ‖c' p‖ := by
    intro r hr
    have h := hp ⟨r, hr⟩
    simpa [c', hr, p.2] using h
  have hinner : ∀ i : Fin n, i.val < S.card - 1 → ∑ r ∈ S, c' r * (M *ᵥ x i) r = 0 := by
    intro i hi
    have h := congrFun hc ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
    rw [← Finset.sum_coe_sort S]
    convert h using 2 with r
    simp [c', r.2]
  refine ⟨p, p.2, fun t ht => ?_⟩
  have hrel : ∑ r ∈ S, c' r * (M *ᵥ ∑ i, t i • x i) r = 0 := by
    simp_rw [mulVec_sum_smul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < S.card - 1
    · calc ∑ r ∈ S, c' r * (t i * (M *ᵥ x i) r) = t i * ∑ r ∈ S, c' r * (M *ᵥ x i) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hinner i hi, mul_zero]
    · simp [ht i (by omega)]
  have hsplit := Finset.add_sum_erase S (fun r => c' r * (M *ᵥ ∑ i, t i • x i) r) p.2
  rw [hrel] at hsplit
  have hneg : c' p * (M *ᵥ ∑ i, t i • x i) p =
      -∑ r ∈ S.erase p, c' r * (M *ᵥ ∑ i, t i • x i) r := by
    linear_combination hsplit
  have key : ‖c' p‖ * ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤
      ‖c' p‖ * ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    rw [← norm_mul, hneg, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax r (Finset.mem_of_mem_erase hr)) (norm_nonneg _)
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr (by rwa [hCoeffEq3]))

private theorem le_pow_two_mul_initial_sum {n : ℕ} (A : Fin n → ℝ) (k : ℕ)
    (hA : ∀ j : Fin n, k ≤ j.val → A j ≤ ∑ i : Fin n, if i.val < j.val then A i else 0)
    (j : Fin n) (hkj : k ≤ j.val) :
    A j ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
  have hB : ∀ m, k ≤ m → m ≤ n → (∑ i : Fin n, if i.val < m then A i else 0) ≤
      2 ^ (m - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
    intro m hkm2
    induction m, hkm2 using Nat.le_induction with
    | base => intro _; simp
    | succ m hkm2 ih =>
      intro hmn
      have hm : m < n := by omega
      have hPointwise : ∀ i : Fin n, (if i.val < m + 1 then A i else 0) =
          (if i.val < m then A i else 0) + (if i = ⟨m, hm⟩ then A i else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < m + 1 by omega]
        · by_cases h3 : i.val = m
          · have h4 : i = ⟨m, hm⟩ := Fin.ext h3
            subst h4
            simp
          · have h2 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
            simp [h1, h2, show ¬ i.val < m + 1 by omega]
      have hsplit : (∑ i : Fin n, if i.val < m + 1 then A i else 0) =
          (∑ i : Fin n, if i.val < m then A i else 0) + A ⟨m, hm⟩ := by
        rw [Finset.sum_congr rfl (fun i _ => hPointwise i), Finset.sum_add_distrib]
        simp
      have h1 : A ⟨m, hm⟩ ≤ ∑ i : Fin n, if i.val < m then A i else 0 := hA ⟨m, hm⟩ hkm2
      have h2 := ih (by omega)
      rw [hsplit, show m + 1 - k = m - k + 1 by omega, pow_succ]
      nlinarith [h1, h2]
  exact (hA j hkj).trans (hB j.val hkj j.isLt.le)

-- Project 11 · P.M39416 · lines 108–185
theorem exists_perm_mulVec_norm_bound : TriangularPermBound := by
  intro n M x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl _, fun _ _ _ j => j.elim0⟩
  let : NeZero n := ⟨hn.ne'⟩
  classical
  have hStep17 := fun S hS => exists_coordinate_le_sum_erase M x S hS
  let f : Finset (Fin n) → Fin n := fun S => if hS : S.Nonempty then (hStep17 S hS).choose else 0
  have hf : ∀ S : Finset (Fin n), S.Nonempty → f S ∈ S ∧ ∀ t : Fin n → ℂ,
      (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (f S)‖ ≤ ∑ r ∈ S.erase (f S), ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    intro S hS
    simp only [f, dite_eq_left hS]
    exact (hStep17 S hS).choose_spec
  let g : ℕ → Finset (Fin n) := fun m =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ T => T.erase (f T)) m
  have hgs : ∀ m, g (m + 1) = (g m).erase (f (g m)) := fun _ => rfl
  have hgCard : ∀ m, (g m).card = n - m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [hgs]
      by_cases hNonzero : (g m).Nonempty
      · rw [Finset.card_erase_of_mem (hf _ hNonzero).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
        rw [hNonzero] at ih ⊢
        simp only [Finset.erase_empty, Finset.card_empty] at ih ⊢
        omega
  have hAntitone : Antitone g := antitone_nat_of_succ_le fun m => by
    rw [hgs]; exact Finset.erase_subset _ _
  let π₀ : Fin n → Fin n := fun j => f (g (n - 1 - j.val))
  have hNonzero : ∀ j : Fin n, (g (n - 1 - j.val)).Nonempty := by
    intro j; rw [← Finset.card_pos, hgCard]; omega
  have hmem : ∀ j : Fin n, π₀ j ∈ g (n - 1 - j.val) := fun j => (hf _ (hNonzero j)).1
  have hnext : ∀ j : Fin n, g (n - j.val) = (g (n - 1 - j.val)).erase (π₀ j) := by
    intro j
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega]
  have hlt : ∀ i j : Fin n, i.val < j.val → π₀ i ∈ g (n - j.val) := fun i j h =>
    hAntitone (show n - j.val ≤ n - 1 - i.val by omega) (hmem i)
  have hinj : Function.Injective π₀ := by
    intro i j hij
    by_contra hij'
    rcases Nat.lt_or_gt_of_ne (fun h => hij' (Fin.ext h)) with h | h
    · have h' := hlt i j h
      rw [hij, hnext j] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    · have h' := hlt j i h
      rw [← hij, hnext i] at h'
      exact (Finset.mem_erase.mp h').1 rfl
  have himage : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).image π₀ = g (n - j.val) := by
    intro j
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hlt i j (Finset.mem_filter.mp hi).2
    · rw [hgCard, Finset.card_image_of_injective _ hinj, Fin.card_filter_val_lt]
      omega
  have hsum : ∀ (a : Fin n → ℝ) (j : Fin n),
      ∑ r ∈ g (n - j.val), a r = ∑ i : Fin n, if i.val < j.val then a (π₀ i) else 0 := by
    intro a j
    rw [← himage j, Finset.sum_image hinj.injOn, Finset.sum_filter]
  have hAction4 : ∀ (j : Fin n) (t : Fin n → ℂ), (∀ i : Fin n, j.val ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ i : Fin n, if i.val < j.val then ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖ else 0 := by
    intro j t ht
    have hc : (g (n - 1 - j.val)).card - 1 = j.val := by rw [hgCard]; omega
    have h : ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ r ∈ (g (n - 1 - j.val)).erase (π₀ j), ‖(M *ᵥ ∑ i, t i • x i) r‖ :=
      (hf _ (hNonzero j)).2 t (by rw [hc]; exact ht)
    rw [← hnext j, hsum (fun r => ‖(M *ᵥ ∑ l, t l • x l) r‖) j] at h
    exact h
  refine ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k t ht j hkj
  exact le_pow_two_mul_initial_sum (fun i => ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖) k
    (fun j' hj' => hAction4 j' t (fun i hi => ht i (by omega))) j hkj

end TriangularPerm

/-! ## Rational Descent Bound (`P.M42130`) -/

section RationalDescent

variable {M : Type} [Field M] [NumberField M]

-- Project 11 · P.M42130 · lines 12–85
private theorem relHeight_eq_mulHeight2 {n : ℕ} {x : Fin n → M} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem exists_nat_clearing_denominators {n : ℕ} (y : Fin n → M) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ i, IsIntegral ℤ ((c : M) * y i) := by
  have haLe4 : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr (.of_finite ℚ (y i))
  refine ⟨∏ i, Algebra.natDenominator (y i),
    Finset.prod_ne_zero_iff.mpr fun i _ => (haLe4 i).natDenominator_ne_zero, fun i => ?_⟩
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

omit [NumberField M] in
private theorem infinite_place_natCast (w : InfinitePlace M) (c : ℕ) : w (c : M) = c := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem exists_denominator_height_formula {n : ℕ} (y : Fin n → M) (j : Fin n) (hj : y j = 1) :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ i, IsIntegral ℤ ((m : M) * y i)) ∧
      relativeLogHeight y = (m : ℝ) * ∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult := by
  obtain ⟨c, hc0, hc⟩ := exists_nat_clearing_denominators y
  have hcM : (c : M) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  let a : Fin n → 𝓞 M := fun i => ⟨(c : M) * y i, hc i⟩
  have ha : ∀ i, algebraMap (𝓞 M) M (a i) = (c : M) * y i := fun i => rfl
  have haj : a j = (c : 𝓞 M) := RingOfIntegers.ext (by simp [a, hj])
  have hIAux : Ideal.span {(c : 𝓞 M)} ≤ Ideal.span (Set.range a) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (haj ▸ Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr hIAux
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff.mp h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hc0 (by exact_mod_cast hB)
  refine ⟨Ideal.absNorm B, hB0, fun i => ?_, ?_⟩
  · have hmem : a i * (Ideal.absNorm B : 𝓞 M) ∈ Ideal.span {(c : 𝓞 M)} :=
      by rw [hB]; exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.absNorm_mem B)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have hScaleBound : algebraMap (𝓞 M) M t * c = (c : M) * y i * (Ideal.absNorm B : ℕ) := by
      have := congrArg (algebraMap (𝓞 M) M) ht
      simpa only [map_mul, map_natCast, ha] using this
    have hScaledY : ((Ideal.absNorm B : ℕ) : M) * y i = algebraMap (𝓞 M) M t :=
      mul_right_cancel₀ hcM (by rw [hScaleBound]; ring)
    rw [hScaledY]
    exact RingOfIntegers.isIntegral_coe t
  · have hya : (fun i => algebraMap (𝓞 M) M (a i)) = (c : M) • y := funext fun i => ha i
    have hy0 : y ≠ 0 := fun h => one_ne_zero (hj ▸ congrFun h j)
    have hLocalEq : (fun i => algebraMap (𝓞 M) M (a i)) ≠ 0 := by
      rw [hya]; exact smul_ne_zero hcM hy0
    have ha0 : a ≠ 0 := fun h => hLocalEq (funext fun i => by simp [h])
    have hN := NumberField.absNorm_mul_finprod_finitePlace_eq_one ha0
    have hWeightBound : ((Ideal.absNorm (Ideal.span (Set.range a)) : ℕ) : ℝ) * (Ideal.absNorm B : ℕ) =
        (c : ℝ) ^ Module.finrank ℚ M := by
      rw [← Nat.cast_mul, ← map_mul Ideal.absNorm, ← hB, Ideal.absNorm_span_natCast,
        RingOfIntegers.rank, Nat.cast_pow]
    have h1 : relativeLogHeight y = relativeLogHeight (fun i => algebraMap (𝓞 M) M (a i)) := by
      rw [relHeight_eq_mulHeight2 hy0, relHeight_eq_mulHeight2 hLocalEq, hya,
        Height.mulHeight_smul_eq_mulHeight _ hcM]
    have h3 : ∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult =
        (c : ℝ) ^ Module.finrank ℚ M * ∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult := by
      have hw : ∀ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap (𝓞 M) M (a
          i)) = c * infiniteNorm w y := by
        intro w
        simp only [infiniteNorm, ha, map_mul, infinite_place_natCast]
        exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg c) _).symm
      simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]
    have h2 : relativeLogHeight (fun i => algebraMap (𝓞 M) M (a i)) =
        (∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult) *
          ∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i)) := rfl
    rw [h1, h2, h3]
    linear_combination (∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult) * ((Ideal.absNorm B : ℕ) :
        ℝ) * hN -
      (∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult) *
        (∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i))) * hWeightBound

-- Project 11 · P.M42130 · lines 87–180
theorem integer_relation_height_bound : RationalDescentBound := by
  intro M _ _ n x y hy hyx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hj0 : y j ≠ 0 := hj
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → M, y' = (y j)⁻¹ • y := ⟨_, rfl⟩
  have hYOne : y' j = 1 := by rw [hy']; simp [hj0]
  obtain ⟨m, hm0, hint, hH⟩ := exists_denominator_height_formula y' j hYOne
  have hz : ∀ i, ∃ k : ℤ, (k : ℚ) = Algebra.trace ℚ M ((m : M) * y' i) := fun i => by
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) (F
        := M) (hint i))
    exact ⟨k, by simpa using hk⟩
  choose z hz using hz
  have hdPos : 0 < Module.finrank ℚ M := Module.finrank_pos
  have hMapZ : (z j : ℚ) = (Module.finrank ℚ M : ℚ) * m := by
    rw [hz j, hYOne, mul_one, ← map_natCast (algebraMap ℚ M) m, Algebra.trace_algebraMap,
      nsmul_eq_mul]
  have hZNeZero : z j ≠ 0 := by
    intro h
    have hpos : (0 : ℚ) < z j := by
      rw [hMapZ]
      exact mul_pos (Nat.cast_pos.mpr hdPos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
    rw [h, Int.cast_zero] at hpos
    exact lt_irrefl _ hpos
  have hsum : ∑ i, (x i : ℚ) • ((m : M) * y' i) = 0 := by
    have hs : ∑ i, (x i : ℚ) • ((m : M) * y' i) =
        (m : M) * (y j)⁻¹ * (y ⬝ᵥ fun i => (x i : M)) := by
      simp only [dotProduct, Finset.mul_sum, Rat.smul_def, Rat.cast_intCast, hy', Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hyx, mul_zero]
  have hPairing : z ⬝ᵥ x = 0 := by
    have h : ((z ⬝ᵥ x : ℤ) : ℚ) = 0 := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hz]
      calc ∑ i, Algebra.trace ℚ M ((m : M) * y' i) * (x i : ℚ)
          = Algebra.trace ℚ M (∑ i, (x i : ℚ) • ((m : M) * y' i)) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        _ = 0 := by rw [hsum, map_zero]
    exact_mod_cast h
  have hPrimePos : y' ≠ 0 := fun h => one_ne_zero (hYOne ▸ congrFun h j)
  have hrel : relativeLogHeight y' = relativeLogHeight y := by
    rw [relHeight_eq_mulHeight2 hPrimePos, relHeight_eq_mulHeight2 hy, hy',
      Height.mulHeight_smul_eq_mulHeight _ (inv_ne_zero hj0)]
  have hBase4 : ∀ w : InfinitePlace M, 1 ≤ infiniteNorm w y' := fun w => by
    have hle : w (y' j) ≤ infiniteNorm w y' := by
      unfold infiniteNorm
      exact le_ciSup (Finite.bddAbove_range fun i => w (y' i)) j
    rwa [hYOne, map_one] at hle
  have hA : ∀ w : InfinitePlace M, infiniteNorm w y' ≤ ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult :=
    fun w => by
      classical
      calc infiniteNorm w y' ≤ infiniteNorm w y' ^ w.mult := le_self_pow₀ (hBase4 w) w.mult_ne_zero
        _ ≤ ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
          exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (hBase4 w)) _)
            (Finset.one_le_prod₀ fun u _ => one_le_pow₀ (hBase4 u))
  have hbound : ∀ i, |(z i : ℝ)| ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight y := fun i => by
    have hC : ((z i : ℤ) : ℂ) = ∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i) := by
      rw [← trace_eq_sum_embeddings (E := ℂ), ← hz i]
      simp
    have hσ : ∀ σ : M →ₐ[ℚ] ℂ,
        ‖σ ((m : M) * y' i)‖ ≤ (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult := fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      gcongr
      calc ‖σ (y' i)‖ = (InfinitePlace.mk σ.toRingHom) (y' i) := rfl
        _ ≤ infiniteNorm (InfinitePlace.mk σ.toRingHom) y' := by
          unfold infiniteNorm
          exact le_ciSup (Finite.bddAbove_range fun k => (InfinitePlace.mk σ.toRingHom) (y' k)) i
        _ ≤ _ := hA _
    rw [← Complex.norm_intCast, hC]
    calc ‖∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i)‖ ≤ ∑ σ : M →ₐ[ℚ] ℂ, ‖σ ((m : M) * y' i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : M →ₐ[ℚ] ℂ, (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult :=
          Finset.sum_le_sum fun σ _ => hσ σ
      _ = (Module.finrank ℚ M : ℝ) * relativeLogHeight y := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, ← hrel, hH]
  have hHeightLe4 : intSupNorm z ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight y := by
    let : Nonempty (Fin n) := ⟨j⟩
    unfold intSupNorm
    exact ciSup_le hbound
  have hPos8 : 0 < intSupNorm z := by
    unfold intSupNorm
    exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hZNeZero)) (le_ciSup
        (Finite.bddAbove_range fun i => |(z i : ℝ)|) j)
  have hHeightPos2 : 0 < relativeLogHeight y := by
    rw [relHeight_eq_mulHeight2 hy]
    exact Height.mulHeight_pos _
  have hd : (0 : ℝ) < Module.finrank ℚ M := Nat.cast_pos.mpr hdPos
  refine ⟨z, fun h => hZNeZero (congrFun h j), hPairing, ?_⟩
  calc Real.log (intSupNorm z) ≤ Real.log ((Module.finrank ℚ M : ℝ) * relativeLogHeight y) :=
        Real.log_le_log hPos8 hHeightLe4
    _ = (Module.finrank ℚ M : ℝ) * affineHeight y + Real.log (Module.finrank ℚ M) := by
        rw [Real.log_mul hd.ne' hHeightPos2.ne', affineHeight, mul_div_cancel₀ _ hd.ne', add_comm]

end RationalDescent

/-! ## Height Embedding and Automorphism Invariance (`P.M41964`) -/

section HeightInvariance

open Height

-- Project 11 · P.M41964 · lines 9–28
private theorem infinite_place_prod_eq_embedding_prod {K : Type} [Field K] [NumberField K]
    (G : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, G w ^ w.mult = ∏ φ : K →+* ℂ, G (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => G (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

private theorem relative_height_zero {K : Type} [Field K] [NumberField K] (n : ℕ) :
    relativeLogHeight (0 : Fin n → K) = 0 := by
  have h : ∀ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) = 0 := fun w => by simp [infiniteNorm]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [relativeLogHeight, Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, zero_pow w.mult_ne_zero]),
    zero_mul]

private theorem relative_height_eq_mul_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) : relativeLogHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

section Extension

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

-- Project 11 · P.M41964 · lines 34–143
open scoped Classical in
private theorem card_extensions_complex_embedding (ψ : F →+* ℂ) :
    (Finset.univ.filter fun φ : M →+* ℂ => φ.comp (algebraMap F M) = ψ).card =
      Module.finrank F M := by
  classical
  let _ : Algebra F ℂ := ψ.toAlgebra
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  rw [← AlgHom.natCard_of_splits F M ℂ (fun _ => IsAlgClosed.splits _), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun φ =>
        { toRingHom := φ.1
          commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp φ.2).2 r }
      invFun := fun f => ⟨(f : M →+* ℂ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        RingHom.ext fun r => f.commutes r⟩⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

private theorem infinite_norm_prod_algebra_map {n : ℕ} (x : Fin n → F) :
    ∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap F M (x i)) ^ w.mult =
      (∏ v : InfinitePlace F, infiniteNorm v x ^ v.mult) ^ Module.finrank F M := by
  classical
  rw [infinite_place_prod_eq_embedding_prod, infinite_place_prod_eq_embedding_prod, ← Finset.prod_pow]
  have hG : ∀ φ : M →+* ℂ, infiniteNorm (InfinitePlace.mk φ) (fun i => algebraMap F M (x i)) =
      infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x := fun φ => by
    simp only [infiniteNorm, InfinitePlace.apply, RingHom.comp_apply]
  simp_rw [hG]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : M →+* ℂ => φ.comp (algebraMap F M))
    (fun φ => infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => infiniteNorm (InfinitePlace.mk ψ) x)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert card_extensions_complex_embedding (M := M) ψ

private theorem finite_norm_finprod_algebra_map {n : ℕ} (y : Fin n → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace M, ⨆ i, w (algebraMap F M (y i : F)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F)) ^ Module.finrank F M := by
  have hz : (fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.algebraMap.injective F M (by simpa using congr_fun h i)
  have hF := absNorm_mul_finprod_finitePlace_eq_one hy
  have hM := absNorm_mul_finprod_finitePlace_eq_one hz
  have hSpan : Ideal.span (Set.range fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hSpan, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M] at hM
  push_cast at hM
  have hPAux2 := eq_inv_of_mul_eq_one_right hF
  have hTwoPLe := eq_inv_of_mul_eq_one_right hM
  rw [← inv_pow, ← hPAux2] at hTwoPLe
  exact hTwoPLe

private theorem mul_height_algebra_map_eq_pow {n : ℕ} (x : Fin n → F) :
    mulHeight (fun i => algebraMap F M (x i)) = mulHeight x ^ Module.finrank F M := by
  classical
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, mulHeight_zero, mulHeight_zero, one_pow]
  have halg : ∀ a : F, IsAlgebraic ℤ a := fun a =>
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ a)
  set N : ℕ := ∏ i, Algebra.natDenominator (x i)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (halg (x i)).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ (N • x i) := fun i =>
    Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let y : Fin n → 𝓞 F := fun i => ⟨N • x i, hint i⟩
  have hy : ∀ i, (y i : F) = (N : F) * x i := fun i => by
    simp [y, nsmul_eq_mul]
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNM : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hyx : (fun i => (y i : F)) = (N : F) • x := funext fun i => by simp [hy i]
  have hMulVecY : (fun i => algebraMap F M (y i : F)) = (N : M) • fun i => algebraMap F M (x i) :=
    funext fun i => by simp [hy i]
  have hy0 : (fun i => (y i : F)) ≠ 0 := by
    rw [hyx]
    exact smul_ne_zero hNF hx
  have hyAux4 : (fun i => algebraMap F M (y i : F)) ≠ 0 := by
    rw [hMulVecY]
    refine smul_ne_zero hNM fun h => hx (funext fun i => ?_)
    exact (algebraMap F M).injective (by simpa using congr_fun h i)
  have hY5 : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
  rw [← mulHeight_smul_eq_mulHeight x hNF, ← hyx,
    ← mulHeight_smul_eq_mulHeight (fun i => algebraMap F M (x i)) hNM, ← hMulVecY,
    NumberField.mulHeight_eq hy0, NumberField.mulHeight_eq hyAux4, mul_pow,
    ← finite_norm_finprod_algebra_map y hY5]
  congr 1
  exact infinite_norm_prod_algebra_map (fun i => (y i : F))

private theorem relative_height_algebra_map_eq_pow {n : ℕ} (x : Fin n → F) :
    relativeLogHeight (fun i => algebraMap F M (x i)) = relativeLogHeight x ^ Module.finrank F M := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, relative_height_zero, relative_height_zero, zero_pow Module.finrank_pos.ne']
  have hx' : (fun i => algebraMap F M (x i)) ≠ 0 := fun h =>
    hx (funext fun i => (algebraMap F M).injective (by simpa using congr_fun h i))
  rw [relative_height_eq_mul_height hx, relative_height_eq_mul_height hx', mul_height_algebra_map_eq_pow]

private theorem affine_height_algebra_map {n : ℕ} (x : Fin n → F) :
    affineHeight (fun i => algebraMap F M (x i)) = affineHeight x := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have hk : (0 : ℝ) < Module.finrank F M := Nat.cast_pos.mpr Module.finrank_pos
  rw [affineHeight, affineHeight, relative_height_algebra_map_eq_pow, Real.log_pow,
    ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  rw [mul_comm (Module.finrank ℚ F : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end Extension

-- Project 11 · P.M41964 · lines 146–153
theorem affine_height_field_embedding : HeightEmbeddingInvariance := by
  intro F M _ _ _ _ ι n x
  let _ : Algebra F M := ι.toAlgebra
  exact affine_height_algebra_map (M := M) x

theorem affine_height_field_automorphism : HeightAutomorphismInvariance := fun M _ _ g n x =>
  affine_height_field_embedding M M (g : M →+* M) n x

end HeightInvariance

end EffectiveSubspaceReading
