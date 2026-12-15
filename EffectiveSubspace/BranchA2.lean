import EffectiveSubspace.BranchA2Helpers
import EffectiveSubspace.SpineA
import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB
import RationalAbc.Auxiliary.Basic
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing

/-!
# Effective Subspace Branch A2: Witness Assembly, Slacks, Number-Field Helpers, and Reductions

Reading edition of project 11 root modules:
- `P.M05003` (lines 8–204): `unitFormWitnessAssemblySpec` (`UnitFormWitnessAssemblySpec`)
- `P.M60423` (lines 11–549): `multiUnitWitnessAssemblySpec` (`MultiUnitWitnessAssemblySpec`)
- `P.M49346` (lines 6–49): `multiUnit_stageZero_weightedSum_le` and
  `multiUnit_stageZeroSlackSpec` (`MultiUnitStageZeroSlackSpec`)
- `P.M46913` (lines 6–88): `multiUnit_frameStageExponentNext_succ` through
  `multiUnit_higherStageSlackSpec` (`MultiUnitHigherStageSlackSpec`)
- `P.M09804` (lines 9–242): `mem_ideal_span_of_finitePlace_le` and `bezoutHeightBound_of_specs`
  (`IntegerRoundingSpec → NormAndPlaceLowerBoundsSpec → BezoutHeightBoundSpec`)
- `P.M71213` (lines 8–87): `skipIndex_eq_succAbove`, `sum_signedMaximalMinor_mul_eq_det`,
  `signedMaximalMinor_dotProduct`, `signedMaximalMinor_ne_zero`, and `cofactorProportionalSpec`
  (`CofactorProportionalSpec`)
- `P.M40421` (lines 9–77): `mulHeight_le_prod_two_coord` and `twoCoordHeightSpec`
  (`TwoCoordHeightSpec`)
- `P.M16913` (lines 114–356): `normalizedToExcessReduction` (`NormalizedToExcessReduction`)
- `P.M52765` (lines 39–74): `excessToIntegralOrthogonalReduction`
  (`ExcessToIntegralOrthogonalReduction`)
- `P.M67618` (lines 9–34): `numberFieldPrimeSelection_mono` and `uniformNFPrimeSelectionReduction`
  (`UniformNFPrimeSelectionReduction`)
- `P.M12414` (lines 10–35): `nfPrimeDegreeRelaxation` (`NFPrimeDegreeRelaxation`)
-/

open scoped BigOperators
open MvPolynomial NumberField Matrix Module
open RationalAbcReading RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open EffectiveSubspaceReading.BranchA2

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Single-Unit Witness Assembly (`P.M05003`) -/

-- Project 11 · P.M05003 · lines 8–204
theorem unitFormWitnessAssemblySpec : UnitFormWitnessAssemblySpec := by
  intro cI cN cM hArch hFin hMin hSlack0 hSlackH hNorm N q d t u hN F _ _ hd B hB T fI fF y hli c a
      J hc1 hcFloor hFormNe hGe2 hLogNorm hTotalSum hinf hfin hvol hJ hVolT ξ hξ hDot hHeight
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (one_le_matrixEntryHouse B)
  have hOverGe1 : 1 ≤ integralMatrixOverhead B := by unfold integralMatrixOverhead; linarith
  have hLogBLeSub : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B - 1 := by
    unfold integralMatrixOverhead; linarith
  have hY : cI N q d t u + cN N q d t u + cM N q d t u + 1 ≤ unitFormWitnessCutoff cI cN cM N q d t u := by
    unfold unitFormWitnessCutoff; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFourLeConst : 4 ≤ unitFormWitnessCutoff cI cN cM N q d t u := by
    unfold unitFormWitnessCutoff
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ unitFormWitnessCutoff cI cN cM N q d t u → (k : ℝ) * integralMatrixOverhead B ≤ J :=
    fun k hk => le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hJ
  have hFourLeJ : 4 ≤ J := by
    have hFourLeConstReal : (4 : ℝ) ≤ unitFormWitnessCutoff cI cN cM N q d t u := by exact_mod_cast hFourLeConst
    nlinarith
  have hJNonneg : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := hArch N q d t u hN F hd B hB fI y hli c J hc1 hcFloor hinf (hcF _ (by omega))
  obtain ⟨u', y', A, M, hF⟩ :=
    hFin N q d t u hN F hd B hB T fF y hli a J hFormNe hGe2 hLogNorm hTotalSum hfin hI.yHeight
      (hcF _ (by omega)) hVolT
  obtain ⟨j₁, j₂, s, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    hMin N q d t u hN F hd B y hli J hI.yHeight (hcF _ (by omega)) ξ hξ hDot hHeight
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hDenomPos : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hhNonneg : 0 ≤ h' := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hDenomPos.le hneg.le
    linarith [hP.h_pos]
  have hLogHeightMLe : integerLogHeight M ≤ J := hF.mHeight.trans (hcF _ (by omega))
  have hLogHeightMZeroLe : integerLogHeight M₀ ≤ J := hP.m0Height.trans (hcF _ (by omega))
  have hsize := ringIntLogHouse_unitFormWitnessMap_le hN hdPos hJNonneg hI hF hP
  refine ⟨unitFormWitnessMap (t := t) B (unitFormFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀,
      unitFormFrameSel num fI, M, M₀, s, j₁, j₂, unitFormPlaceWeight num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      cBounds := unitFormPlaceWeight_bounds num hc1 hcFloor
      hNonneg := hhNonneg
      shiftLe := hP.shiftLe
      jNe := hP.jNe
      normTargetBounds := ?_
      ne := ?_
      small := ?_ }
  · exact eval_unitFormSystem_eq_zero (t := t) B (unitFormFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀
      M M₀ s j₁ j₂ hF.scaledFormEq hF.bezoutEq hP.firstMinorEq hP.combMinorEq hP.bezoutEq
  · intro x m
    refine ringIntLogHouse_le_of_house_le_exp _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_polyHouseNorm _ m).trans
      ((polyHouseNorm_unitFormSystem_le hN B (unitFormFrameSel num fI) M M₀ s hP.shiftLe j₁ j₂ x).trans
        ((two_mul_unitFormCoeffBound_le_exp (by omega) B M M₀).trans (Real.exp_le_exp.2
          (unitFormCoeffLogBound_le_cutoff cI cN cM (by omega) hOverGe1 hLogBLeSub hF.mHeight hP.m0Height))))
  · exact auxVarWeight_le_auxPrimeCutoff hN hdPos (unitFormPlaceWeight_bounds num hc1 hcFloor) hhNonneg hP.h_le
  · have hMulJLe : ∀ n : ℕ, n ≤ auxPrimeCutoff N q d t u → (n : ℝ) * J ≤ auxPrimeCutoff N q d t u * J :=
      fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg
    obtain ⟨hNB, -, hDB, -, -, hwB, h10⟩ := auxPrimeCutoffBase_lower_bounds N q d t u
    have hdConstLe : d * auxLargeWeightBound N q d t ≤ auxPrimeCutoff N q d t u := by
      have := twenty_mul_auxPrimeCutoffBase_pow_four_le N q d t u
      have h2 : d * auxLargeWeightBound N q d t ≤ auxPrimeCutoffBase N q d t u * auxPrimeCutoffBase N q d t u :=
        Nat.mul_le_mul hDB hwB
      have h3 : auxPrimeCutoffBase N q d t u * auxPrimeCutoffBase N q d t u ≤
          auxPrimeCutoffBase N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hTwoDNLe : 2 * d * N ≤ auxPrimeCutoff N q d t u := by
      have := twenty_mul_auxPrimeCutoffBase_pow_four_le N q d t u
      have h2 : d * N ≤ auxPrimeCutoffBase N q d t u * auxPrimeCutoffBase N q d t u :=
        Nat.mul_le_mul hDB hNB
      have h3 : auxPrimeCutoffBase N q d t u * auxPrimeCutoffBase N q d t u ≤
          auxPrimeCutoffBase N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : unitFormWitnessMap (t := t) B (unitFormFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀
          (elimTargetVar 0) = (∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ * ∏ g, u' g ^ auxUnitPower N q t := rfl
      rw [hz]
      have hφ : ringIntLogHouse ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ * ∏ g, u' g ^ auxUnitPower N q t) ≤
          (auxLargeWeightBound N q d t : ℝ) * J :=
        hsize (ElimVar.prodScale)
      have hNormProdNeZero : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) ≠ 0 :=
        Algebra.norm_ne_zero_iff.2 hI.prodNeZero
      have hu0 : ∀ g, Algebra.norm ℤ (u' g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.uNeZero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ *
          ∏ g, u' g ^ auxUnitPower N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (u' g) : ℤ) : ℝ) ^ auxUnitPower N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) : ℝ)| +
          ∑ g, (auxUnitPower N q t : ℝ) * Real.log |(Algebra.norm ℤ (u' g) : ℝ)| ≤
          integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ *
            ∏ g, u' g ^ auxUnitPower N q t)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_integerLogHeight _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast hNormProdNeZero)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, hSlack0 N q d t u _ _ _ _ _ J hN hdPos (by linarith) hvol hI.normLower hF.normSumLower hsum⟩
      calc integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ *
              ∏ g, u' g ^ auxUnitPower N q t))
          ≤ d * ringIntLogHouse ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ *
              ∏ g, u' g ^ auxUnitPower N q t) := (hNorm d F hd _).1
        _ ≤ d * ((auxLargeWeightBound N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * auxLargeWeightBound N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hMulJLe _ hdConstLe
    | succ j =>
      have hz : unitFormWitnessMap (t := t) B (unitFormFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀
          (elimTargetVar (j + 1)) = cc := rfl
      rw [hz]
      have hNormCcNeZero : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.ccNeZero
      refine ⟨?_, hSlackH N q d t u h' _ J hN hdPos (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_integerLogHeight _)) (j + 1) (by omega) hj⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg
      calc integerLogHeight (Algebra.norm ℤ cc) ≤ d * ringIntLogHouse cc := (hNorm d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.ccHeight.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hMulJLe _ hTwoDNLe
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M * M₀ * ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.mNeZero)
        hP.m0NeZero) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.prodNeZero
    · exact Algebra.norm_ne_zero_iff.2 hP.gNeZero
    · exact Algebra.norm_ne_zero_iff.2 hP.ccNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hB f)
  · show integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M * M₀ * ∏ f, Algebra.norm ℤ (B f).det) ≤ auxPrimeCutoff N q d t u * J
    have h1 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M) M₀
    have h3 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc) M
    have h4 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) * Algebra.norm ℤ gg)
      (Algebra.norm ℤ cc)
    have h5 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ)) (Algebra.norm ℤ gg)
    have hDetNormBound := integerLogHeight_prod_le Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
    obtain ⟨-, -, t2⟩ := inv_two_mul_auxScaleExponent_bounds N q d t
    have hHeightNormProdLe : integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ)) ≤
        d * ((2 * frameHeightScale N q d t * auxScaleExponent N q d t + 1 + 2 * frameHeightScale N q d t) * J) := by
      refine (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.prodHeight.trans ?_) hd0)
      refine mul_le_mul_of_nonneg_right ?_ hJNonneg
      nlinarith
    have hHeightNormGgLe : integerLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.gHeight hd0)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hHeightNormCcLe : integerLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.ccHeight.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg)) hd0)
    have hLogBLeJ : Real.log (matrixEntryHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have hSumHeightDetLe : ∑ f, integerLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, integerLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((ringIntLogHouse_matrixDet_le B f).trans (by
                have := mul_le_mul_of_nonneg_left hLogBLeJ (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hd0)
        _ = _ := by simp
    have hCoeffSumLe : (d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 1 +
          2 * frameHeightScale N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤ auxPrimeCutoff N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (unitFormNormBound_le_auxPrimeCutoff N q d t u)
      have e : ((d * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 1 +
            2 * frameHeightScale N q d t) + 3 * d * N + 2 + q * d * (N * N + N) : ℕ) : ℝ) =
          (d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 1 + 2 * frameHeightScale N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hCoeffSumLe hJNonneg
    linarith only [h1, h2, h3, h4, h5, hDetNormBound, hHeightNormProdLe, hHeightNormGgLe, hHeightNormCcLe,
      hSumHeightDetLe, hLogHeightMLe, hLogHeightMZeroLe, e1, e2]

/-! ## Multi-Unit Witness Assembly (`P.M60423`) -/

section MultiUnitAssemblyHelpers

section Field

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M60423 · lines 11–40
omit [NumberField F] in
private theorem eval_multiUnitSystem_eq_zero {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F)
    (u : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F)
    (y' : UnitExponentIndex N q (frameMaxExponent N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F) (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ)
    (s : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ frameMaxExponent N t * ∑ j, B g.1 i j * y b j =
      u g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ frameUnitPower N q t g' =
      (M : 𝓞 F) ^ frameTotalShiftBound N q t)
    (h₁ : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = gg * a)
    (h₂ : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (s : 𝓞 F) * signedMaximalMinor y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : MultiUnitElimEqIdx N q d (frameMaxExponent N t)) :
    eval (multiUnitWitnessMap B frameSel y ε θ u y' A a cc gg s₀ t₀)
      (multiUnitSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [multiUnitSystem, multiUnitElimEquations, multiUnitLinearFormPoly, multiUnitWitnessMap]
  · simp [multiUnitSystem, multiUnitElimEquations, multiUnitWitnessMap]
  · fin_cases k
    · simp [multiUnitSystem, multiUnitElimEquations, multiUnitWitnessMap]
    · simp [multiUnitSystem, multiUnitElimEquations, multiUnitWitnessMap]
  · simp only [multiUnitSystem, multiUnitElimEquations, multiUnitLinearFormPoly, map_sub, map_mul, map_pow,
      map_sum, eval_C, eval_X, multiUnitWitnessMap]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [multiUnitSystem, multiUnitElimEquations, multiUnitOtherProdPoly, Fin.zero_eta,
        Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum, map_prod, eval_C, eval_X, multiUnitWitnessMap]
      exact sub_eq_zero.2 hA
    · simp [multiUnitSystem, multiUnitElimEquations, multiUnitWitnessMap, eval_multiUnitMinorDetPoly, h₁]
    · simp [multiUnitSystem, multiUnitElimEquations, multiUnitWitnessMap, eval_multiUnitMinorDetPoly, h₂]
    · simp [multiUnitSystem, multiUnitElimEquations, multiUnitWitnessMap, hb]

end Field

-- Project 11 · P.M60423 · lines 44–236
private theorem inv_two_mul_frameScaleExponent_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (frameScaleExponent N q d t : ℝ)) ∧ 1 / (2 * (frameScaleExponent N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (frameScaleExponent N q d t : ℝ)) * frameScaleExponent N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (frameScaleExponent N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ frameScaleExponent N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith

private theorem eight_mul_finrank_mul_add_eight_le_frameLargeWeightBound {N q d t : ℕ} (_hN : 1 ≤ N) :
    8 * d * N + 8 ≤ frameLargeWeightBound N q d t := by
  have hA : 2 * d * N ≤ frameHeightScale N q d t := two_mul_finrank_mul_le_frameHeightScale
  unfold frameLargeWeightBound
  nlinarith [Nat.zero_le (frameHeightScale N q d t * frameScaleExponent N q d t),
    Nat.zero_le (frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8))]

private theorem multiUnitExpLogSum_le_frameTotalShiftBound {N q t : ℕ} (hN : 1 ≤ N) :
    N * N + frameLogParam N q + N * frameMaxExponent N t ≤ frameTotalShiftBound N q t := by
  have hs : frameLogParam N q + 4 ≤ frameOverheadParam N q := by unfold frameOverheadParam; omega
  have hr : 0 < frameMaxExponent N t := by unfold frameMaxExponent frameScaleFactor; positivity
  have hs1 : 0 < frameOverheadParam N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (frameOverheadParam N q * frameMaxExponent N t) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : frameLogParam N q ≤ N * N * (frameOverheadParam N q * frameMaxExponent N t) :=
    le_trans (by omega : frameLogParam N q ≤ frameOverheadParam N q)
      (le_trans (Nat.le_mul_of_pos_right _ hr) (Nat.le_mul_of_pos_left _ hNN))
  have hNm : N * frameMaxExponent N t ≤ N * N * (frameOverheadParam N q * frameMaxExponent N t) :=
    calc N * frameMaxExponent N t ≤ N * frameMaxExponent N t * (N * frameOverheadParam N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (frameOverheadParam N q * frameMaxExponent N t) := by ring
  unfold frameTotalShiftBound frameSeriesShift
  calc N * N + frameLogParam N q + N * frameMaxExponent N t ≤
        3 * (N * N * (frameOverheadParam N q * frameMaxExponent N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (frameOverheadParam N q * frameMaxExponent N t)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 16 * N * frameOverheadParam N q * (t + 1) * N * frameMaxExponent N t := by ring

private theorem multiUnitCoeffLogBound_le_cutoff (cI cN cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ}
    (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ} (hHh : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh)
    (h₁ : x₁ ≤ cM N q d t u * hh) :
    1 + (N : ℝ) * N + ((frameScaleExponent N q d t + 1 : ℕ) : ℝ) * d +
        (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * frameMaxExponent N t) + L +
      ((frameMaxExponent N t + frameTotalShiftBound N q t : ℕ) : ℝ) * x₀ + x₁ ≤
      multiUnitWitnessCutoff cI cN cM N q d t u * hh := by
  have hg := multiUnitExpLogSum_le_frameTotalShiftBound (q := q) (t := t) hN
  have hSum : N * N + (frameScaleExponent N q d t + 1) * d + frameLogParam N q + N * frameMaxExponent N t + 1 +
      (frameMaxExponent N t + frameTotalShiftBound N q t) * cN N q d t u + cM N q d t u ≤
      multiUnitWitnessCutoff cI cN cM N q d t u := by
    unfold multiUnitWitnessCutoff
    nlinarith [Nat.zero_le (frameScaleExponent N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((frameTotalShiftBound N q t + frameMaxExponent N t + frameScaleExponent N q d t * d + d) *
        cM N q d t u),
      Nat.zero_le ((frameTotalShiftBound N q t + frameMaxExponent N t + frameScaleExponent N q d t * d + d + 4) *
        cI N q d t u)]
  have hSumR : ((N * N + (frameScaleExponent N q d t + 1) * d + frameLogParam N q +
      N * frameMaxExponent N t + 1 + (frameMaxExponent N t + frameTotalShiftBound N q t) * cN N q d t u +
      cM N q d t u : ℕ) : ℝ) ≤ multiUnitWitnessCutoff cI cN cM N q d t u := by exact_mod_cast hSum
  push_cast at hSumR ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((frameScaleExponent N q d t : ℝ) + 1) * d + frameLogParam N q +
      N * frameMaxExponent N t := by positivity
  have hCh := le_mul_of_one_le_right hC hHh
  have hMx := mul_le_mul_of_nonneg_left h₀
    (by positivity : (0 : ℝ) ≤ (frameMaxExponent N t : ℝ) + frameTotalShiftBound N q t)
  have hRh := mul_le_mul_of_nonneg_right hSumR (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem frameVarWeight_le_five_mul_sq {N q d t : ℕ} (_hN : 2 ≤ N) (hd : 1 ≤ d)
    {c' : Fin d → Fin N → ℝ} (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1)
    {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N) {B : ℝ} (hNB : (N : ℝ) ≤ B)
    (hAB : (frameHeightScale N q d t : ℝ) ≤ B) (heB : (frameScaleExponent N q d t : ℝ) ≤ B)
    (hwB : (frameLargeWeightBound N q d t : ℝ) ≤ B) (h10 : 10 ≤ B)
    (l : MultiUnitElimVar N q d (frameMaxExponent N t)) :
    frameVarWeight N q d t c' h' l ≤ 5 * B ^ 2 := by
  have hA0 : (0 : ℝ) ≤ frameHeightScale N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ frameScaleExponent N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := inv_two_mul_frameScaleExponent_bounds N q d t
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hAe : (frameHeightScale N q d t : ℝ) * frameScaleExponent N q d t ≤ B ^ 2 := by
    rw [sq]; exact mul_le_mul hAB heB he0 (by linarith)
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _; nlinarith
  · show 2 * (frameHeightScale N q d t : ℝ) + 1 / (2 * frameScaleExponent N q d t) ≤ _; nlinarith
  · show 2 * (frameHeightScale N q d t : ℝ) + c' ρ i + 1 / (2 * frameScaleExponent N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (frameHeightScale N q d t : ℝ) -
        (frameSeriesShift N q t * ∑ i, c' ρ i + N * frameOverheadParam N q) +
        1 / (2 * frameScaleExponent N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ frameSeriesShift N q t := Nat.cast_nonneg _
    have hA : ((2 * d * N ^ 2 * frameSeriesShift N q t : ℕ) : ℝ) ≤ frameHeightScale N q d t := by
      exact_mod_cast two_mul_finrank_mul_sq_mul_frameSeriesShift_le_frameHeightScale N q d t
    push_cast at hA
    have hMul := mul_le_mul_of_nonneg_left hs hl
    have hNOv : (0 : ℝ) ≤ (N : ℝ) * frameOverheadParam N q := by positivity
    nlinarith
  · show (frameLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
  · show (frameLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
  · show (frameLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
  · fin_cases k
    · show 2 * (frameHeightScale N q d t : ℝ) ≤ _; nlinarith
    · show (2 * (frameHeightScale N q d t : ℝ) + 1 / (2 * frameScaleExponent N q d t)) *
          frameScaleExponent N q d t + 2 * frameHeightScale N q d t ≤ _
      nlinarith
    · show (frameLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _; nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _; nlinarith
    · show (N : ℝ) ≤ _; nlinarith
    · show (frameLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
    · show (frameLargeWeightBound N q d t : ℝ) ≤ _; nlinarith

private theorem frameVarWeight_le_framePrimeCutoff {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    {c' : Fin d → Fin N → ℝ} (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1)
    {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N) (l : MultiUnitElimVar N q d (frameMaxExponent N t)) :
    frameVarWeight N q d t c' h' l ≤ framePrimeCutoff N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h10⟩ := framePrimeCutoffBase_lower_bounds N q d t u
  have h5 : 5 * framePrimeCutoffBase N q d t u ^ 2 ≤ 20 * framePrimeCutoffBase N q d t u ^ 4 := by
    have : framePrimeCutoffBase N q d t u ^ 2 ≤ framePrimeCutoffBase N q d t u ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h5R : 5 * (framePrimeCutoffBase N q d t u : ℝ) ^ 2 ≤ framePrimeCutoff N q d t u := by
    exact_mod_cast h5.trans (twenty_mul_framePrimeCutoffBase_pow_four_le N q d t u)
  exact (frameVarWeight_le_five_mul_sq hN hd hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
    (by exact_mod_cast heB) (by exact_mod_cast hwB) (by exact_mod_cast h10) l).trans h5R

private theorem multiUnitNormBound_le_framePrimeCutoff (N q d t u : ℕ) :
    d * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 1 + 2 * frameHeightScale N q d t) +
        3 * d * N + 2 + q * d * (N * N + N) ≤
      framePrimeCutoff N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h10⟩ := framePrimeCutoffBase_lower_bounds N q d t u
  exact (degSumBound_le_twenty_mul_pow_four hN hq hd hA he h10).trans
    (twenty_mul_framePrimeCutoffBase_pow_four_le N q d t u)

section Field

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M60423 · lines 241–336
private theorem ringIntLogHouse_mul_prod_multiUnit_le {N q d t : ℕ} (_hN : 1 ≤ N) {J : ℝ} (hJ : 0 ≤ J)
    {ψ : 𝓞 F} {u : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F}
    (hψ : ringIntLogHouse ψ ≤ ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) *
        frameScaleExponent N q d t + 2 * frameHeightScale N q d t) * J)
    (hu : ∀ g, ringIntLogHouse (u g) ≤ (8 * d * N + 8) * J) :
    ringIntLogHouse (ψ * ∏ g, u g ^ frameUnitPower N q t g) ≤ (frameLargeWeightBound N q d t : ℝ) * J := by
  have hsum : ∑ g, ringIntLogHouse (u g ^ frameUnitPower N q t g) ≤
      (frameUnitIndexCard N q t : ℝ) * frameTotalShiftBound N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, ringIntLogHouse (u g ^ frameUnitPower N q t g)
        ≤ ∑ _g : UnitExponentIndex N q (frameMaxExponent N t),
            (frameTotalShiftBound N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (ringIntLogHouse_pow_le _ _).trans
            (mul_le_mul (by exact_mod_cast frameUnitPower_le_frameTotalShiftBound N q t g)
              (hu g) (ringIntLogHouse_nonneg _) (Nat.cast_nonneg _))
      _ = (frameUnitIndexCard N q t : ℝ) * frameTotalShiftBound N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [UnitExponentIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, frameUnitIndexCard]
          push_cast
          ring
  have hle := (ringIntLogHouse_mul_le ψ _).trans (add_le_add hψ ((ringIntLogHouse_prod_le _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := inv_two_mul_frameScaleExponent_bounds N q d t
  have hw : ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) *
        frameScaleExponent N q d t + 2 * frameHeightScale N q d t : ℝ) +
      (frameUnitIndexCard N q t : ℝ) * frameTotalShiftBound N q t * (8 * d * N + 8) ≤
      frameLargeWeightBound N q d t := by
    unfold frameLargeWeightBound
    push_cast
    have hA0 : (0 : ℝ) ≤ frameHeightScale N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ frameScaleExponent N q d t := Nat.cast_nonneg _
    have hAe : (0 : ℝ) ≤ frameHeightScale N q d t * frameScaleExponent N q d t := mul_nonneg hA0 he0
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc ringIntLogHouse (ψ * ∏ g, u g ^ frameUnitPower N q t g)
      ≤ ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
          2 * frameHeightScale N q d t) * J +
        (frameUnitIndexCard N q t : ℝ) * frameTotalShiftBound N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
          2 * frameHeightScale N q d t : ℝ) +
        (frameUnitIndexCard N q t : ℝ) * frameTotalShiftBound N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (frameLargeWeightBound N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hJ

private theorem ringIntLogHouse_multiUnitWitnessMap_le {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {fI : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F} {c : InfinitePlace F → Fin N → ℝ} {J : ℝ}
    {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (hJ : 0 ≤ J) (hI : MultiUnitArchimedeanData N q d t B fI y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ}
    {u' : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F}
    {y' : UnitExponentIndex N q (frameMaxExponent N t) × Fin N × Fin (N - 1) → 𝓞 F}
    {A : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F} {M : ℤ}
    (hF : MultiUnitFinitePlaceData N q d t B T a y o J u' y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {s : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : MultiUnitMinorData N q d t u y o' J j₁ j₂ s M₀ a' cc gg s₀ t₀ h')
    (l : MultiUnitElimVar N q d (frameMaxExponent N t)) :
    ringIntLogHouse (multiUnitWitnessMap B (multiUnitFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀ l) ≤
      frameVarWeight N q d t (multiUnitPlaceWeight num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hBound : ((8 * d * N + 8 : ℕ) : ℝ) ≤ frameLargeWeightBound N q d t := by
    exact_mod_cast eight_mul_finrank_mul_add_eight_le_frameLargeWeightBound (q := q) (t := t) (by omega)
  push_cast at hBound
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show ringIntLogHouse (y b i) ≤ 2 * J
    have hInv : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.yHeight b i]
  · exact hI.epsHeight ρ
  · show ringIntLogHouse (ε ρ * ∑ j, B (multiUnitFrameSel num fI ρ) i j * y b j) ≤
      (2 * frameHeightScale N q d t + multiUnitPlaceWeight num c ρ i + 1 / (2 * frameScaleExponent N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [multiUnitFrameSel_apply hI.inj, multiUnitPlaceWeight_apply hI.inj]
      exact hI.epsFormHeight w i b
    · rw [hI.zero ρ hρ, zero_mul, ringIntLogHouse_zero, multiUnitPlaceWeight_eq_zero_of_notMem c hρ, add_zero]
      exact mul_nonneg (by positivity) hJ
  · show ringIntLogHouse (ε ρ * θ) ≤
      (3 * frameHeightScale N q d t -
          (frameSeriesShift N q t * ∑ i, multiUnitPlaceWeight num c ρ i + N * frameOverheadParam N q) +
          1 / (2 * frameScaleExponent N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [multiUnitPlaceWeight_apply hI.inj]
      exact hI.epsThetaHeight w
    · rw [hI.zero ρ hρ, zero_mul, ringIntLogHouse_zero]
      simp only [multiUnitPlaceWeight_eq_zero_of_notMem c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * frameOverheadParam N q : ℕ) : ℝ) ≤ frameHeightScale N q d t := by
        exact_mod_cast mul_frameOverheadParam_le_frameHeightScale (t := t) hd
      push_cast at hA
      have t0 := (inv_two_mul_frameScaleExponent_bounds N q d t).1
      have hA0 : (0 : ℝ) ≤ frameHeightScale N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hJ
  · show ringIntLogHouse (u' g) ≤ (frameLargeWeightBound N q d t : ℝ) * J
    exact (hF.uHeight g).trans (mul_le_mul_of_nonneg_right hBound hJ)
  · exact hF.yPrimeHeight x
  · exact hF.coeffHeight g
  · fin_cases k
    · exact hI.thetaHeight
    · exact hI.prodHeight
    · exact ringIntLogHouse_mul_prod_multiUnit_le (by omega) hJ hI.prodHeight hF.uHeight
    · exact hP.aHeight
    · exact hP.ccHeight
    · exact hP.gHeight
    · exact hP.s0Height
    · exact hP.t0Height

end Field

end MultiUnitAssemblyHelpers

-- Project 11 · P.M60423 · lines 350–549
theorem multiUnitWitnessAssemblySpec : MultiUnitWitnessAssemblySpec := by
  intro cI cN cM hArch hFin hMin hSlack0 hSlackH hNorm N q d t u hN F _ _ hd B hB T fI fF y hli c a
      J hc1 hcFloor hFormNe hGe2 hLogNorm hTotalSum hinf hfin hvol hJ ξ hξ hDot hHeight
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (one_le_matrixEntryHouse B)
  have hOverGe1 : 1 ≤ integralMatrixOverhead B := by unfold integralMatrixOverhead; linarith
  have hLogBLeSub : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B - 1 := by
    unfold integralMatrixOverhead; linarith
  have hY : cI N q d t u + cN N q d t u + cM N q d t u + 1 ≤ multiUnitWitnessCutoff cI cN cM N q d t u := by
    unfold multiUnitWitnessCutoff; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFourLeConst : 4 ≤ multiUnitWitnessCutoff cI cN cM N q d t u := by
    unfold multiUnitWitnessCutoff
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ multiUnitWitnessCutoff cI cN cM N q d t u → (k : ℝ) * integralMatrixOverhead B ≤ J :=
    fun k hk => le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hJ
  have hFourLeJ : 4 ≤ J := by
    have hFourLeConstReal : (4 : ℝ) ≤ multiUnitWitnessCutoff cI cN cM N q d t u := by exact_mod_cast hFourLeConst
    nlinarith
  have hJNonneg : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := hArch N q d t u hN F hd B hB fI y hli c J hc1 hcFloor hinf (hcF _ (by omega))
  obtain ⟨u', y', A, M, hF⟩ :=
    hFin N q d t u hN F hd B hB T fF y hli a J hFormNe hGe2 hLogNorm hTotalSum hfin hI.yHeight (hcF _ (by omega))
  obtain ⟨j₁, j₂, s, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    hMin N q d t u hN F hd B y hli J hI.yHeight (hcF _ (by omega)) ξ hξ hDot hHeight
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hDenomPos : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hhNonneg : 0 ≤ h' := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hDenomPos.le hneg.le
    linarith [hP.h_pos]
  have hLogHeightMLe : integerLogHeight M ≤ J := hF.mHeight.trans (hcF _ (by omega))
  have hLogHeightMZeroLe : integerLogHeight M₀ ≤ J := hP.m0Height.trans (hcF _ (by omega))
  have hsize := ringIntLogHouse_multiUnitWitnessMap_le hN hdPos hJNonneg hI hF hP
  refine ⟨multiUnitWitnessMap B (multiUnitFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀,
      multiUnitFrameSel num fI, M, M₀, s, j₁, j₂, multiUnitPlaceWeight num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      cBounds := multiUnitPlaceWeight_bounds num hc1 hcFloor
      hNonneg := hhNonneg
      shiftLe := hP.shiftLe
      jNe := hP.jNe
      normTargetBounds := ?_
      ne := ?_
      small := ?_ }
  · exact eval_multiUnitSystem_eq_zero B (multiUnitFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀ M M₀ s
      j₁ j₂ hF.scaledFormEq hF.bezoutEq hP.firstMinorEq hP.combMinorEq hP.bezoutEq
  · intro x m
    refine ringIntLogHouse_le_of_house_le_exp _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_polyHouseNorm _ m).trans
      ((polyHouseNorm_multiUnitSystem_le hN B (multiUnitFrameSel num fI) M M₀ s hP.shiftLe j₁ j₂ x).trans
        ((two_mul_multiUnitCoeffBound_le_exp (by omega) B M M₀).trans (Real.exp_le_exp.2
          (multiUnitCoeffLogBound_le_cutoff cI cN cM (by omega) hOverGe1 hLogBLeSub hF.mHeight hP.m0Height))))
  · exact frameVarWeight_le_framePrimeCutoff hN hdPos (multiUnitPlaceWeight_bounds num hc1 hcFloor) hhNonneg hP.h_le
  · have hMulJLe : ∀ n : ℕ, n ≤ framePrimeCutoff N q d t u → (n : ℝ) * J ≤ framePrimeCutoff N q d t u * J :=
      fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg
    obtain ⟨hNB, -, hDB, -, -, hwB, h10⟩ := framePrimeCutoffBase_lower_bounds N q d t u
    have hdConstLe : d * frameLargeWeightBound N q d t ≤ framePrimeCutoff N q d t u := by
      have := twenty_mul_framePrimeCutoffBase_pow_four_le N q d t u
      have h2 : d * frameLargeWeightBound N q d t ≤
          framePrimeCutoffBase N q d t u * framePrimeCutoffBase N q d t u := Nat.mul_le_mul hDB hwB
      have h3 : framePrimeCutoffBase N q d t u * framePrimeCutoffBase N q d t u ≤
          framePrimeCutoffBase N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hTwoDNLe : 2 * d * N ≤ framePrimeCutoff N q d t u := by
      have := twenty_mul_framePrimeCutoffBase_pow_four_le N q d t u
      have h2 : d * N ≤ framePrimeCutoffBase N q d t u * framePrimeCutoffBase N q d t u :=
        Nat.mul_le_mul hDB hNB
      have h3 : framePrimeCutoffBase N q d t u * framePrimeCutoffBase N q d t u ≤
          framePrimeCutoffBase N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : multiUnitWitnessMap B (multiUnitFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀
          (multiUnitElimTargetVar 0) =
          (∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ * ∏ g, u' g ^ frameUnitPower N q t g := rfl
      rw [hz]
      have hφ : ringIntLogHouse ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ *
          ∏ g, u' g ^ frameUnitPower N q t g) ≤ (frameLargeWeightBound N q d t : ℝ) * J :=
        hsize (MultiUnitElimVar.prodScale)
      have hNormProdNeZero : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) ≠ 0 :=
        Algebra.norm_ne_zero_iff.2 hI.prodNeZero
      have hu0 : ∀ g, Algebra.norm ℤ (u' g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.uNeZero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ *
          ∏ g, u' g ^ frameUnitPower N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (u' g) : ℤ) : ℝ) ^ frameUnitPower N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) : ℝ)| +
          ∑ g, (frameUnitPower N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u' g) : ℝ)| ≤
          integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ *
            ∏ g, u' g ^ frameUnitPower N q t g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_integerLogHeight _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast hNormProdNeZero)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, hSlack0 N q d t u _ _ _ _ _ J hN hdPos (by linarith) hvol hI.normLower hF.normSumLower hsum⟩
      calc integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ *
              ∏ g, u' g ^ frameUnitPower N q t g))
          ≤ d * ringIntLogHouse ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ *
              ∏ g, u' g ^ frameUnitPower N q t g) := (hNorm d F hd _).1
        _ ≤ d * ((frameLargeWeightBound N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * frameLargeWeightBound N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hMulJLe _ hdConstLe
    | succ j =>
      have hz : multiUnitWitnessMap B (multiUnitFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀
          (multiUnitElimTargetVar (j + 1)) = cc := rfl
      rw [hz]
      have hNormCcNeZero : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.ccNeZero
      refine ⟨?_, hSlackH N q d t u h' _ J hN hdPos (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_integerLogHeight _)) (j + 1) (by omega) hj⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg
      calc integerLogHeight (Algebra.norm ℤ cc) ≤ d * ringIntLogHouse cc := (hNorm d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.ccHeight.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hMulJLe _ hTwoDNLe
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M * M₀ * ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.mNeZero)
        hP.m0NeZero) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.prodNeZero
    · exact Algebra.norm_ne_zero_iff.2 hP.gNeZero
    · exact Algebra.norm_ne_zero_iff.2 hP.ccNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hB f)
  · show integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M * M₀ * ∏ f, Algebra.norm ℤ (B f).det) ≤ framePrimeCutoff N q d t u * J
    have h1 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc * M) M₀
    have h3 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) * Algebra.norm ℤ gg *
        Algebra.norm ℤ cc) M
    have h4 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) * Algebra.norm ℤ gg)
      (Algebra.norm ℤ cc)
    have h5 := integerLogHeight_mul_le
      (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ)) (Algebra.norm ℤ gg)
    have hDetNormBound := integerLogHeight_prod_le Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
    obtain ⟨-, -, t2⟩ := inv_two_mul_frameScaleExponent_bounds N q d t
    have hHeightNormProdLe : integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ)) ≤
        d * ((2 * frameHeightScale N q d t * frameScaleExponent N q d t + 1 + 2 * frameHeightScale N q d t) * J) := by
      refine (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.prodHeight.trans ?_) hd0)
      refine mul_le_mul_of_nonneg_right ?_ hJNonneg
      nlinarith
    have hHeightNormGgLe : integerLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.gHeight hd0)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hHeightNormCcLe : integerLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.ccHeight.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg)) hd0)
    have hLogBLeJ : Real.log (matrixEntryHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have hSumHeightDetLe : ∑ f, integerLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, integerLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hNorm d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((ringIntLogHouse_matrixDet_le B f).trans (by
                have := mul_le_mul_of_nonneg_left hLogBLeJ (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hd0)
        _ = _ := by simp
    have hCoeffSumLe : (d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 1 +
          2 * frameHeightScale N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤ framePrimeCutoff N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (multiUnitNormBound_le_framePrimeCutoff N q d t u)
      have e : ((d * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 1 +
            2 * frameHeightScale N q d t) + 3 * d * N + 2 + q * d * (N * N + N) : ℕ) : ℝ) =
          (d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 1 + 2 * frameHeightScale N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hCoeffSumLe hJNonneg
    linarith only [h1, h2, h3, h4, h5, hDetNormBound, hHeightNormProdLe, hHeightNormGgLe, hHeightNormCcLe,
      hSumHeightDetLe, hLogHeightMLe, hLogHeightMZeroLe, e1, e2]

/-! ## Multi-Unit Stage Zero Slack (`P.M49346`) -/

-- Project 11 · P.M49346 · lines 6–49
theorem multiUnit_stageZero_weightedSum_le {N q d t : ℕ} {S E xI xF x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    (hJ : 0 < J) (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t) -
        frameSeriesShift N q t * S - d * N * frameOverheadParam N q - d) * J ≤ xI)
    (hu : frameSeriesShift N q t * E - frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) -
        6 * d * N * frameOverheadParam N q * J ≤ xF)
    (hx : xI + xF ≤ x) :
    ((d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (frameSeriesShift N q t : ℝ) = 16 * N * frameOverheadParam N q * ((t : ℝ) + 1) := by
    simp only [frameSeriesShift]; push_cast; ring
  have hOv1 : (1 : ℝ) ≤ frameOverheadParam N q := by
    have : 0 < frameOverheadParam N q := by unfold frameOverheadParam; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (frameSeriesShift N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ frameSeriesShift N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (frameSeriesShift N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * frameOverheadParam N q * d * J := by
    rw [hl]; field_simp
  have h3 : (frameSeriesShift N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) =
      4 * N * frameOverheadParam N q * d * J := by
    rw [hl]; field_simp; ring
  have hNOv : (2 : ℝ) ≤ N * frameOverheadParam N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * frameOverheadParam N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right hNOv (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem multiUnit_stageZeroSlackSpec : MultiUnitStageZeroSlackSpec := by
  intro N q d t u S E xI xF x J hN hd hJ hvol hψ hu hx
  have hSum := multiUnit_stageZero_weightedSum_le hN hd hJ hvol hψ hu hx
  have hT : (1 : ℝ) ≤ frameInitialExponent N q d t := by
    have : 0 < frameInitialExponent N q d t := by unfold frameInitialExponent; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ framePrimeCutoff N q d t u := by
    have : 0 < framePrimeCutoff N q d t u := by unfold framePrimeCutoff; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t + 1) +
      1 ≤ x / J := by
    rw [le_div_iff₀ hJ]; exact hSum
  have hInvLe : 1 / (framePrimeCutoff N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ frameInitialExponent N q d t)
  refine ⟨by simp only [frameStageTargetWeight]; positivity, ?_⟩
  simp only [frameStageTargetWeight, frameStageExponent]
  nlinarith [hm, hInvLe, hT]

/-! ## Multi-Unit Higher-Stage Recursive Slacks (`P.M46913`) -/

-- Project 11 · P.M46913 · lines 6–88
theorem multiUnit_frameStageExponentNext_succ (N q d t u j : ℕ) :
    frameStageExponent N q d t u (j + 1) =
      4 * (frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t) + 2 +
        frameStageWeightGap N q d t u := rfl

theorem multiUnit_frameStageWeight_succ_succ (N q d t u j : ℕ) :
    frameStageWeight N q d t u (j + 2) =
      frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t +
        (d - 1) * frameStageExponent N q d t u (j + 1) := rfl

theorem multiUnit_frameStageWeightGap_cast (N q d t u : ℕ) (_hd : 1 ≤ d) :
    (frameStageWeightGap N q d t u : ℝ) =
      2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (frameInitialExponent N q d t *
        ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
          2 * frameHeightScale N q d t) + frameMinorDegreeBound N q d t * N)) := by
  have he : 0 < frameScaleExponent N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hDenomNeZero : (frameScaleExponent N q d t : ℝ) ≠ 0 := by positivity
  simp only [frameStageWeightGap]; push_cast; field_simp; ring

theorem multiUnit_frameStageTargetWeight_succ (N q d t u j : ℕ) (h' : ℝ) :
    frameStageTargetWeight N q d t u h' (j + 1) =
      (d : ℝ) * (frameInitialExponent N q d t * ((2 * frameHeightScale N q d t +
          1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t + 2 * frameHeightScale N q d t) +
        frameMinorDegreeBound N q d t * N) + (1 + 1 / (4 * d)) * h' * frameStageWeight N q d t u (j + 2) :=
  rfl

theorem multiUnit_stageBase_nonneg (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem multiUnit_succ_mul_le_framePrimeCutoff (N q d t u : ℕ) :
    (u + 1) * N ≤ framePrimeCutoff N q d t u := by
  unfold framePrimeCutoff
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem multiUnit_higherStage_slack_step {d N u h' X γ E κ G K : ℝ} (_hd : 1 ≤ d) (hGamma : 0 ≤ γ)
    (hEK : 0 ≤ E + κ) (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (hProd : 1 ≤ N * (u + 1) * h')
    (hInvK : 1 / K ≤ h') (hhPos : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hGNonneg : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have hGammaMul : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left hGamma hProd
  have hFactorLeTwo : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hTermNonneg : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have hGMulLe : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hGNonneg
  rw [e1]
  nlinarith [e2, hGammaMul, hFactorLeTwo, hTermNonneg, hGMulLe, hInvK]

theorem multiUnit_higherStageSlackSpec : MultiUnitHigherStageSlackSpec := by
  intro N q d t u h' x J hN hd hJ hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hhPos : 0 < h' := by nlinarith
  have hProd : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ framePrimeCutoff N q d t u := by
    exact_mod_cast multiUnit_succ_mul_le_framePrimeCutoff N q d t u
  have hKPos : (0 : ℝ) < framePrimeCutoff N q d t u := by nlinarith
  have hInvK : 1 / (framePrimeCutoff N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ hKPos]; nlinarith [mul_le_mul_of_nonneg_left hK hhPos.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ hJ]; exact hx
  have hWeightCast : (frameStageWeight N q d t u (j + 2) : ℝ) =
      frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t +
        ((d : ℝ) - 1) * frameStageExponent N q d t u (j + 1) := by
    rw [multiUnit_frameStageWeight_succ_succ]; push_cast [Nat.cast_sub hd]; ring
  have hExpCast : (frameStageExponent N q d t u (j + 1) : ℝ) =
      4 * ((frameStageWeight N q d t u (j + 1) : ℝ) + frameMinorDegreeBound N q d t) + 2 +
        frameStageWeightGap N q d t u := by
    rw [multiUnit_frameStageExponentNext_succ]; push_cast; ring
  rw [multiUnit_frameStageWeightGap_cast N q d t u hd] at hExpCast
  refine ⟨?_, ?_⟩
  · rw [multiUnit_frameStageTargetWeight_succ]
    exact add_nonneg (multiUnit_stageBase_nonneg _ _ _ _ _ _) (mul_nonneg (mul_nonneg (by positivity) hhPos.le)
        (Nat.cast_nonneg _))
  · rw [multiUnit_frameStageTargetWeight_succ, hWeightCast]
    exact multiUnit_higherStage_slack_step hd' (multiUnit_stageBase_nonneg _ _ _ _ _ _)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hExpCast.trans (by ring)) hProd hInvK hhPos hxJ

/-! ## Number-Field Bezout Height Bound (`P.M09804`) -/

-- Project 11 · P.M09804 · lines 9–58
theorem mem_ideal_span_of_finitePlace_le {F : Type} [Field F] [NumberField F] {ι : Type}
    (W : ι → 𝓞 F) (hW : ∀ g, W g ≠ 0) (x : 𝓞 F)
    (h : ∀ v : FinitePlace F, ∃ g, v (x : F) ≤ v (W g : F)) :
    x ∈ Ideal.span (Set.range W) := by
  by_contra hx
  have hColonNeTop : (Ideal.span (Set.range W)).colon {x} ≠ ⊤ := by
    intro hTop
    apply hx
    have h1 : (1 : 𝓞 F) ∈ (Ideal.span (Set.range W)).colon {x} := hTop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨P, hPMax, hJP⟩ := Ideal.exists_le_maximal _ hColonNeTop
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPMax (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, hPMax.isPrime, hP0⟩
  obtain ⟨g, hg⟩ := h (FinitePlace.mk v)
  have hle : v.intValuation x ≤ v.intValuation (W g) := by
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_embedding_int, FinitePlace.norm_embedding_int,
      NNReal.coe_le_coe] at hg
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.mp hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuation (W g) = WithZero.exp (-(n : ℤ)) :=
    ⟨_, v.intValuation_if_neg (hW g)⟩
  have hdx : v.asIdeal ^ n ∣ Ideal.span {x} :=
    (v.intValuation_le_pow_iff_dvd x n).mp (hle.trans hn.le)
  have hDvdWg : v.asIdeal ^ n ∣ Ideal.span {W g} :=
    (v.intValuation_le_pow_iff_dvd (W g) n).mp hn.le
  have hNotDvdSucc : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {W g} := by
    intro h'
    have h2 := (v.intValuation_le_pow_iff_dvd (W g) (n + 1)).mpr h'
    rw [hn, WithZero.exp_le_exp] at h2
    omega
  obtain ⟨Q, hQ⟩ := hDvdWg
  have hQP : ¬ Q ≤ P := by
    intro hQP
    apply hNotDvdSucc
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hQP)
  obtain ⟨r, hrMem, hrNotMem⟩ := SetLike.not_le_iff_exists.mp hQP
  apply hrNotMem
  apply hJP
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdvd : Ideal.span {W g} ∣ Ideal.span {r * x} := by
    rw [hQ, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {r})]
    exact mul_dvd_mul hdx (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hrMem)))
  obtain ⟨c, hc⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rw [hc]
  exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨g, rfl⟩)

-- Project 11 · P.M09804 · lines 60–85
private theorem infinitePlace_nonneg {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (y : F) :
    0 ≤ w y := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_nonneg _

private theorem infinitePlace_le_exp_ringIntLogHouse {F : Type} [Field F] [NumberField F] (a : 𝓞 F)
    (w : InfinitePlace F) : w (a : F) ≤ Real.exp (ringIntLogHouse a) := by
  unfold ringIntLogHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

private theorem ringIntLogHouse_le_of_infinitePlace_le_exp {F : Type} [Field F] [NumberField F] (a : 𝓞 F)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp t) :
    ringIntLogHouse a ≤ t := by
  have hh : house (a : F) ≤ Real.exp t := by
    unfold house
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  have h1 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  unfold ringIntLogHouse
  rw [← Real.log_exp t]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hh)

-- Project 11 · P.M09804 · lines 87–242
theorem bezoutHeightBound_of_specs (hR : IntegerRoundingSpec) (hN : NormAndPlaceLowerBoundsSpec) :
    BezoutHeightBoundSpec := by
  intro d F _ _ hd ι _ _ V x hV hx hloc
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
    linarith
  have hS1 : 1 ≤ discLogBound F d := by
    unfold discLogBound discLogScale
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have hLogD : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
    have hScale1 : (1 : ℝ) ≤ ((16 * (d + 1) ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 16 * (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have := mul_le_mul hScale1 (show (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith) zero_le_one
      (by positivity)
    linarith
  have hHouseNonneg : ∀ a : 𝓞 F, 0 ≤ ringIntLogHouse a := fun a => Real.log_nonneg (le_max_left _ _)
  have hHeightXNonneg : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ g, ringIntLogHouse (V g) := ⟨_, rfl⟩
  have hLNonneg : 0 ≤ L := hL ▸ Finset.sum_nonneg fun g _ => hHouseNonneg _
  obtain ⟨W, hWDef⟩ : ∃ W : ι → 𝓞 F, ∀ g, W g = ∏ g' ∈ Finset.univ.erase g, V g' := ⟨_, fun _ => rfl⟩
  have hW : ∀ g, W g ≠ 0 := fun g => by
    rw [hWDef]
    exact Finset.prod_ne_zero_iff.mpr fun g' _ => hV g'
  have hVW : ∀ g, V g * W g = ∏ g', V g' := fun g => by
    rw [hWDef]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ g)
  have hWPlace : ∀ g (w : InfinitePlace F),
      w (W g : F) ≤ Real.exp (∑ g' ∈ Finset.univ.erase g, ringIntLogHouse (V g')) := by
    intro g w
    rw [hWDef, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun g' _ => infinitePlace_nonneg _ _)
      fun g' _ => infinitePlace_le_exp_ringIntLogHouse (V g') w
  obtain ⟨B, hB⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (mem_ideal_span_of_finitePlace_le W hW (x : 𝓞 F) fun v => by
      obtain ⟨g, hg⟩ := hloc v
      exact ⟨g, by rw [hWDef]; exact hg⟩)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hB
    exact hx (by exact_mod_cast hB.symm)
  have hRound : ∀ g, ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
      w ((B g : F) - (θ : F) * (V g : F)) ≤ Real.exp (discLogBound F d + ringIntLogHouse (V g)) := by
    intro g
    obtain ⟨β, hβ⟩ := hR d F hd ((B g : F) / (V g : F))
    refine ⟨β, fun w => ?_⟩
    have hVgNe : (V g : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hV g)
    have heq : (B g : F) - (β : F) * (V g : F) = (V g : F) * ((B g : F) / (V g : F) - (β : F)) := by
      field_simp
    rw [heq, map_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (infinitePlace_le_exp_ringIntLogHouse (V g) w) (hβ w)
      (infinitePlace_nonneg _ _) (Real.exp_pos _).le
  choose θ hθ using hRound
  obtain ⟨A, hAg0, hAg⟩ : ∃ A : ι → 𝓞 F,
      A g₀ = B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ ∧
      ∀ g, g ≠ g₀ → A g = B g - θ g * V g :=
    ⟨fun g => if g = g₀ then B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ else B g - θ g * V g,
      by simp, fun g hg => by simp [hg]⟩
  have hsum : ∑ g, A g * W g = (x : 𝓞 F) := by
    rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
      ← Finset.add_sum_erase _ (fun g => B g * W g) (Finset.mem_univ g₀)]
    have h1 : ∑ g ∈ Finset.univ.erase g₀, A g * W g =
        ∑ g ∈ Finset.univ.erase g₀, (B g * W g - θ g * ∏ g', V g') :=
      Finset.sum_congr rfl fun g hg => by
        rw [hAg g (Finset.ne_of_mem_erase hg), sub_mul, mul_assoc, hVW]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hAg0, add_mul, mul_assoc, hVW]
    ring
  have hAPlace : ∀ g, g ≠ g₀ → ∀ w : InfinitePlace F,
      w (A g : F) ≤ Real.exp (discLogBound F d + ringIntLogHouse (V g)) := by
    intro g hg w
    rw [hAg g hg]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using hθ g w
  have hAg0Place : ∀ w : InfinitePlace F, w (A g₀ : F) ≤
      Real.exp (integerLogHeight x + discLogBound F d + L + (Fintype.card ι : ℝ) + ((d : ℝ) - 1) * L) := by
    intro w
    let ψ : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)
    have hψ : ∀ a : 𝓞 F, w (a : F) = ‖ψ a‖ := fun a => (InfinitePlace.norm_embedding_eq w _).symm
    have hsplit : A g₀ * W g₀ = (x : 𝓞 F) - ∑ g ∈ Finset.univ.erase g₀, A g * W g := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      ring
    have hnorm : ‖ψ (A g₀)‖ * ‖ψ (W g₀)‖ ≤
        Real.exp (integerLogHeight x) + (Fintype.card ι : ℝ) * Real.exp (discLogBound F d + L) := by
      rw [← norm_mul, ← map_mul, hsplit, map_sub, map_sum]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [map_intCast, Complex.norm_intCast]
        unfold integerLogHeight
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        exact le_max_right _ _
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (discLogBound F d + L)) fun g hg => ?_).trans ?_
        · rw [map_mul, norm_mul, ← hψ (A g), ← hψ (W g)]
          calc w (A g : F) * w (W g : F) ≤ Real.exp (discLogBound F d + ringIntLogHouse (V g)) *
                Real.exp (∑ g' ∈ Finset.univ.erase g, ringIntLogHouse (V g')) :=
                mul_le_mul (hAPlace g (Finset.ne_of_mem_erase hg) w) (hWPlace g w) (infinitePlace_nonneg _ _)
                  (Real.exp_pos _).le
            _ = Real.exp (discLogBound F d + L) := by
                rw [← Real.exp_add, add_assoc,
                  Finset.add_sum_erase _ (fun g' => ringIntLogHouse (V g')) (Finset.mem_univ g), hL]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (Real.exp_pos _).le
    have hWLower : Real.exp (-(((d : ℝ) - 1) * L)) ≤ ‖ψ (W g₀)‖ := by
      have hWHouse : ringIntLogHouse (W g₀) ≤ L := by
        refine (ringIntLogHouse_le_of_infinitePlace_le_exp (W g₀) (Finset.sum_nonneg fun g _ => hHouseNonneg _)
            (hWPlace g₀)).trans ?_
        rw [hL]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun g _ _ => hHouseNonneg _
      have hpos : 0 < w (W g₀ : F) := InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hW g₀))
      have h1 := (hN d F hd (W g₀)).2 (hW g₀) w
      rw [← hψ, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hWHouse hdm)) h1)
    have hSumExp : Real.exp (integerLogHeight x) + (Fintype.card ι : ℝ) * Real.exp (discLogBound F d + L) ≤
        Real.exp (integerLogHeight x + discLogBound F d + L + (Fintype.card ι : ℝ)) := by
      have e1 : Real.exp (integerLogHeight x) ≤ Real.exp (integerLogHeight x + discLogBound F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp (discLogBound F d + L) ≤ Real.exp (integerLogHeight x + discLogBound F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have hCardExp : 1 + (Fintype.card ι : ℝ) ≤ Real.exp (Fintype.card ι : ℝ) := by
        linarith [Real.add_one_le_exp (Fintype.card ι : ℝ)]
      calc Real.exp (integerLogHeight x) + (Fintype.card ι : ℝ) * Real.exp (discLogBound F d + L)
          ≤ Real.exp (integerLogHeight x + discLogBound F d + L) +
              (Fintype.card ι : ℝ) * Real.exp (integerLogHeight x + discLogBound F d + L) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
        _ = Real.exp (integerLogHeight x + discLogBound F d + L) * (1 + (Fintype.card ι : ℝ)) := by ring
        _ ≤ Real.exp (integerLogHeight x + discLogBound F d + L) * Real.exp (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left hCardExp (Real.exp_pos _).le
        _ = Real.exp (integerLogHeight x + discLogBound F d + L + (Fintype.card ι : ℝ)) := by rw [← Real.exp_add]
    have key : ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) ≤
        Real.exp (integerLogHeight x + discLogBound F d + L + (Fintype.card ι : ℝ)) :=
      (mul_le_mul_of_nonneg_left hWLower (norm_nonneg _)).trans (hnorm.trans hSumExp)
    rw [hψ]
    calc ‖ψ (A g₀)‖ = ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) * Real.exp (((d : ℝ) - 1) * L) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (integerLogHeight x + discLogBound F d + L + (Fintype.card ι : ℝ)) *
            Real.exp (((d : ℝ) - 1) * L) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hn : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * discLogBound F d :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hS1
  have hCardNonneg : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  refine ⟨A, ?_, fun g => ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun g _ => by rw [hWDef]
  · by_cases hg : g = g₀
    · rw [hg]
      refine (ringIntLogHouse_le_of_infinitePlace_le_exp (A g₀) (by nlinarith) hAg0Place).trans ?_
      rw [← hL]
      nlinarith
    · refine (ringIntLogHouse_le_of_infinitePlace_le_exp (A g) (by linarith [hHouseNonneg (V g)])
          (hAPlace g hg)).trans ?_
      have hVgLeL : ringIntLogHouse (V g) ≤ L :=
        hL ▸ Finset.single_le_sum (fun g' _ => hHouseNonneg (V g')) (Finset.mem_univ g)
      rw [← hL]
      nlinarith

/-! ## Cofactor Proportionality (`P.M71213`) -/

-- Project 11 · P.M71213 · lines 8–87
theorem skipIndex_eq_succAbove {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    skipIndex (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [skipIndex, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all

theorem sum_signedMaximalMinor_mul_eq_det {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, signedMaximalMinor (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (skipIndex (N := m + 1) j i) := by
    ext b i
    simp [skipIndex_eq_succAbove]
  rw [h]
  simp only [signedMaximalMinor, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem signedMaximalMinor_dotProduct {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : signedMaximalMinor (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, sum_signedMaximalMinor_mul_eq_det]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem signedMaximalMinor_ne_zero {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : signedMaximalMinor (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push Not at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, hv⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have hDetNeZero : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply hDetNeZero
  rw [← sum_signedMaximalMinor_mul_eq_det, h0]
  simp

theorem cofactorProportionalSpec : CofactorProportionalSpec := by
  intro N F _ hN y hy ξ hξ hDot
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have hKerRank : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v hv
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact hv b
  have hXiMem := hmem ξ hDot
  have hxk := hmem (signedMaximalMinor (N := m + 1) y) (signedMaximalMinor_dotProduct y)
  have hXiKerNe : (⟨ξ, hXiMem⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hXiKerNe).1 hKerRank ⟨_, hxk⟩
  have hc' : c • ξ = signedMaximalMinor (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply signedMaximalMinor_ne_zero y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

/-! ## Two-Coordinate Height Control (`P.M40421`) -/

-- Project 11 · P.M40421 · lines 9–77
theorem mulHeight_le_prod_two_coord {N : ℕ} {F : Type} [Field F] [NumberField F]
    (ξ : Fin N → F) (j₁ : Fin N) (h₁ : ξ j₁ ≠ 0) :
    Height.mulHeight ξ ≤
      ∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F) := by
  have hc : (ξ j₁)⁻¹ ≠ 0 := inv_ne_zero h₁
  let x : {j : Fin N // j ≠ j₁} → Fin 2 → F := fun a => ![1, (ξ j₁)⁻¹ * ξ a]
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 0)
  let f : Fin N → {j : Fin N // j ≠ j₁} → Fin 2 := fun i a => if (a : Fin N) = i then 1 else 0
  have hy : (ξ j₁)⁻¹ • ξ = (fun I : {j : Fin N // j ≠ j₁} → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, f, x]
    by_cases hi : i = j₁
    · subst hi
      rw [Finset.prod_eq_one]
      · exact inv_mul_cancel₀ h₁
      · intro a _
        simp [a.2]
    · rw [Finset.prod_eq_single (⟨i, hi⟩ : {j : Fin N // j ≠ j₁})]
      · simp
      · intro a _ ha
        have hai : (a : Fin N) ≠ i := fun h => ha (Subtype.ext h)
        simp [hai]
      · intro h
        exact absurd (Finset.mem_univ _) h
  calc Height.mulHeight ξ = Height.mulHeight ((ξ j₁)⁻¹ • ξ) :=
        (Height.mulHeight_smul_eq_mulHeight ξ hc).symm
    _ ≤ Height.mulHeight (fun I : {j : Fin N // j ≠ j₁} → Fin 2 => ∏ a, x a (I a)) := by
        rw [hy]
        exact Height.mulHeight_comp_le _ _
    _ = ∏ a, Height.mulHeight (x a) := Height.mulHeight_fun_prod_eq hx
    _ = ∏ a : {j : Fin N // j ≠ j₁}, Height.mulHeight (![ξ j₁, ξ a] : Fin 2 → F) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Height.mulHeight_smul_eq_mulHeight (![ξ j₁, ξ a] : Fin 2 → F) hc]
        congr 1
        funext k
        fin_cases k <;> simp [x, h₁]
    _ = ∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F) :=
        (Finset.prod_subtype (Finset.univ.erase j₁) (fun j => by simp)
          (fun j => Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F))).symm

theorem twoCoordHeightSpec : TwoCoordHeightSpec := by
  intro N F _ _ hN ξ hξ
  obtain ⟨j₁, h₁⟩ := Function.ne_iff.mp hξ
  have hcard : (Finset.univ.erase j₁).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hEraseNonempty : (Finset.univ.erase j₁).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j₂, hj₂, hmax⟩ := (Finset.univ.erase j₁).exists_max_image
    (fun j => affineHeight (![ξ j₁, ξ j] : Fin 2 → F)) hEraseNonempty
  refine ⟨j₁, j₂, (Finset.ne_of_mem_erase hj₂).symm, h₁, ?_⟩
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hrel : ∀ {m : ℕ} (x : Fin m → F), x ≠ 0 → relativeLogHeight x = Height.mulHeight x := by
    intro m x hx
    rw [NumberField.mulHeight_eq hx]
    rfl
  have hPairNeZero : ∀ j, (![ξ j₁, ξ j] : Fin 2 → F) ≠ 0 := fun j h => h₁ (by simpa using congrFun h 0)
  have hLogSumEq : ∑ j ∈ Finset.univ.erase j₁, Real.log (relativeLogHeight (![ξ j₁, ξ j] : Fin 2 → F)) =
      Real.log (∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F)) := by
    rw [Real.log_prod (fun j _ => Height.mulHeight_ne_zero _)]
    exact Finset.sum_congr rfl fun j _ => by rw [hrel _ (hPairNeZero j)]
  have hsum : affineHeight ξ ≤ ∑ j ∈ Finset.univ.erase j₁, affineHeight (![ξ j₁, ξ j] : Fin 2 → F) := by
    unfold affineHeight
    rw [← Finset.sum_div, hLogSumEq, hrel ξ hξ]
    exact (div_le_div_iff_of_pos_right hd).2
      (Real.log_le_log (Height.mulHeight_pos _) (mulHeight_le_prod_two_coord ξ j₁ h₁))
  calc affineHeight ξ ≤ ∑ j ∈ Finset.univ.erase j₁, affineHeight (![ξ j₁, ξ j] : Fin 2 → F) := hsum
    _ ≤ (Finset.univ.erase j₁).card • affineHeight (![ξ j₁, ξ j₂] : Fin 2 → F) :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ = ((N : ℝ) - 1) * affineHeight (![ξ j₁, ξ j₂] : Fin 2 → F) := by
        rw [nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one]

/-! ## Normalized-to-Excess Reduction (`P.M16913`) -/

-- Project 11 · P.M16913 · lines 114–356
theorem normalizedToExcessReduction : NormalizedToExcessReduction := by
  classical
  intro bound hR N q d t u hN K _ _ hd B hB T fI fF y hy c a J hc1 hw hv hvol hJ ξ hξ hDot
  have hdPos : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hHouseGe1 := one_le_matrixEntryHouse B
  have hℓ : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg hHouseGe1
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hHouseLeOver : 1 + Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B := by
    unfold integralMatrixOverhead; linarith
  have hJExpanded : ((bound N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) *
      integralMatrixOverhead B ≤ J := by
    have h := hJ
    simp only [excessBoundShift] at h
    push_cast at h
    linarith
  have hBoundNonneg : (0 : ℝ) ≤ bound N q d t u := Nat.cast_nonneg _
  have hOverNonneg : 0 ≤ integralMatrixOverhead B := by linarith
  have huOverLeJ : ((u : ℝ) + 1) * integralMatrixOverhead B ≤ J := by
    nlinarith [mul_nonneg hBoundNonneg hOverNonneg, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hOverNonneg]
  have hQuadOverLeJ : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * integralMatrixOverhead B ≤ J := by
    nlinarith [mul_nonneg hBoundNonneg hOverNonneg, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hOverNonneg]
  have hBoundOverLeJ : (bound N q d t u : ℝ) * integralMatrixOverhead B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hOverNonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hOverNonneg]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hJPos : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ integralMatrixOverhead B) zero_le_one (by linarith)]
  by_cases hDegenerate : ∃ f i, ∀ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := hDegenerate
    have key := affineHeight_le_log_matrixEntryHouse_of_zero_form hN B hB y hy f i hfi ξ hξ hDot
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push Not at hDegenerate
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = frameTransferConst N d (matrixEntryHouse B) := ⟨_, rfl⟩
  have hQGe1 : 1 ≤ Q := hQ ▸ one_le_frameTransferConst (by omega) d hHouseGe1
  have hQPowLeExp : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (frameTransferConst_pow_le_exp hN hdPos hHouseGe1).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left hHouseLeOver (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (evalIntegralForm B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact infinitePlace_evalIntegralForm_change_frame B (fI w) (hB (fI w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left hJPos.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le hQGe1 (Real.one_le_exp hJPos.le)
  have hRExpLe : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right hQPowLeExp (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have hcFloor : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb⟩ := hDegenerate (fI w) i
    obtain ⟨x₀, hxo⟩ := exists_ringInt_evalIntegralForm B (fI w) i (y b)
    have hx₀Ne : x₀ ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have hcJNonpos : c w i * J ≤ 0 := by nlinarith
    have hwx : w (x₀ : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have hwxLe1 : w (x₀ : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 hcJNonpos)
    have h1 := one_le_infinitePlace_mul_pow_finrank x₀ hx₀Ne hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (fI w) i b)
      w hwxLe1
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx hRExpLe (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have hSmall : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left hN2 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) hJPos,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) hJPos.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', ha'Le, ha'Vol, ha'Sum⟩ := Nat.find_spec hex
  have ha'Min : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [ha'Sum]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have ha'Tight : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → finitePlaceExcessSum T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v hvMem h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have hrSum : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_update_pred_add_one _ hi
    have ha''Le : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (ha'Le _ _)
        · rw [Function.update_of_ne hj]
          exact ha'Le _ _
      · rw [Function.update_of_ne hx]
        exact ha'Le x j
    have ha''Sum : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_update_add_eq T (fun _ n => n) a' hvMem r
      rw [← ha''] at h
      omega
    have ha''Excess : finitePlaceExcessSum T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        finitePlaceExcessSum T a' := by
      have h := sum_update_add_eq T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' hvMem r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold finitePlaceExcessSum
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        finitePlaceExcessSum T a'' ≤ -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := ha'Min a'' ha''Le hV
      omega
    push Not at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have hMemT' : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have hExcessT' : finitePlaceExcessSum T' a' = finitePlaceExcessSum T a' := by
    rw [hT']
    unfold finitePlaceExcessSum
    refine Finset.sum_filter_of_ne fun v _ hv => ?_
    by_contra h
    push Not at h
    apply hv
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have hNormGe1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hLogNormLe : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨hvMem, h2⟩ := (hMemT' v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := hDegenerate (fF v) i
    obtain ⟨x₀, hxo⟩ := exists_ringInt_evalIntegralForm B (fF v) i (y b)
    have hx₀Ne : x₀ ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hNormPos : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [hNormGe1 v]
    have hai : a v i ≠ 0 := by have := ha'Le v i; omega
    have hvx : v (x₀ : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (hv v hvMem i b).trans (inv_anti₀ hNormPos (le_self_pow₀ (hNormGe1 v) hai))
    have h1 := one_le_pow_finrank_mul_finitePlace x₀ hx₀Ne hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (fF v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul hRExpLe hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 hNormPos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hNormPos.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp hNormPos).2 h4
  have hCSumLe : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : finitePlaceTotalSum T' a' ≤ 6 * (d : ℝ) * N * J := by
    have hTotLe2Exc : finitePlaceTotalSum T' a' ≤ 2 * finitePlaceExcessSum T' a' := by
      unfold finitePlaceTotalSum finitePlaceExcessSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have h2 := ((hMemT' v).1 hv).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have hsGe2 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases hNonempty : T'.Nonempty
    · obtain ⟨v, hv⟩ := hNonempty
      obtain ⟨hvMem, h2⟩ := (hMemT' v).1 hv
      have hk := ha'Tight v hvMem h2
      have hNormV := hLogNormLe v hv
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) hJPos.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have hCSumJ := mul_le_mul_of_nonneg_right hCSumLe hJPos.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left hN2
              (mul_nonneg (Nat.cast_nonneg _) hJPos.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right hd1 hJPos.le
      have hdNJNonneg : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) hJPos.le
      rw [hExcessT'] at hTotLe2Exc
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hNonempty
      rw [hNonempty]
      simp only [finitePlaceTotalSum, Finset.sum_empty]
      exact mul_nonneg (by positivity) hJPos.le
  have hv' : ∀ v ∈ T', ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have hvMem := ((hMemT' v).1 hvm).1
    exact (hv v hvMem i b).trans
      (inv_anti₀ (pow_pos (by linarith [hNormGe1 v]) _) (pow_le_pow_right₀ (hNormGe1 v) (ha'Le v i)))
  have hVolT' : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [hExcessT']; exact ha'Vol
  exact hR N q d t u hN K hd B hB T' fI fF y hy c a' J hc1 hcFloor hDegenerate
    (fun v hv => ((hMemT' v).1 hv).2) hLogNormLe horder hw hv' hVolT' hBoundOverLeJ ξ hξ hDot

/-! ## Excess-to-Integral Orthogonal Reduction (`P.M52765`) -/

-- Project 11 · P.M52765 · lines 39–74
theorem excessToIntegralOrthogonalReduction : ExcessToIntegralOrthogonalReduction := by
  intro bound hExc N q d t u hN F _ _ hd B hB T fI fF y hy c a J hc hw hv hvol hJ ξ hξ hDot
  simp only [orthogonalBoundShift] at hJ
  push_cast at hJ
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := log_placeNormProduct_nonneg T
  have hB1 : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (le_max_left _ _)
  have hOverNonneg : 0 ≤ integralFrameOverhead T B := by unfold integralFrameOverhead; linarith
  have hMatLeOver : integralMatrixOverhead B ≤ integralFrameOverhead T B := by
    unfold integralMatrixOverhead integralFrameOverhead; linarith
  have hTLeOver : Real.log (placeNormProduct T) ≤ integralFrameOverhead T B := by
    unfold integralFrameOverhead; linarith
  have hd1 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (bound N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA hOverNonneg
  have h2 := mul_le_mul_of_nonneg_left hTLeOver (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left hMatLeOver hA
  have hJNonneg : 0 ≤ J := by nlinarith
  have hJLeDJ : J ≤ (d : ℝ) * J := le_mul_of_one_le_left hJNonneg hd1
  have hLogTLe : Real.log (placeNormProduct T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) hOverNonneg
  refine hExc N q d (2 * t + 1) u hN F hd B hB T fI fF y hy c a J hc hw hv ?_ (by linarith) ξ hξ hDot
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := finitePlace_sum_sub_log_placeNormProduct_le T a
    linarith

/-! ## Uniform Number-Field Prime Selection Reduction (`P.M67618`) -/

-- Project 11 · P.M67618 · lines 9–34
theorem numberFieldPrimeSelection_mono {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : NumberFieldPrimeSelection d ι κ n s k J₀ Q) (hJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    NumberFieldPrimeSelection d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 hJ).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk

theorem uniformNFPrimeSelectionReduction : UniformNFPrimeSelectionReduction := by
  intro B shift hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 h6
  have hsq : k * k ≤ shift k := by rw [← pow_two]; exact hO.1 k
  have hKLeShift : k ≤ shift k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (shift k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans hKLeShift) (h6.trans hKLeShift)
  refine numberFieldPrimeSelection_mono (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 h6 hC) ?_ ?_
  · unfold combinedPrimeBound
    nlinarith [Nat.zero_le (B (shift k)), Nat.zero_le (shift k)]
  · unfold combinedPrimeBound
    nlinarith [Nat.zero_le (B (shift k)), Nat.zero_le (shift k)]

/-! ## Quadratic Number-Field Prime Selection Degree Relaxation (`P.M12414`) -/

-- Project 11 · P.M12414 · lines 10–35
theorem nfPrimeDegreeRelaxation : NFPrimeDegreeRelaxation := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M hJ0 hD hz hρ hu hM hMk
  have hkOne : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hkNe : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJ0
  have hkLeFive : k ≤ 5 * k ^ 2 := by nlinarith
  have hJLeScaled : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, hpDvd, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (hJ0.trans hJLeScaled) (hD.trans hJLeScaled)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans hkLeFive, fun a => ((hρ i).2.1 a).trans hJLeScaled, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans hkLeFive, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMk.trans (mul_le_mul (Nat.cast_le.2 hkLeFive) hJLeScaled hJNonneg (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, hpDvd, hkLeFive.trans_lt hkp, hσ, fun G hG' =>
    hG G (nullFiltration_mono_scale p _ n hkLeFive hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end EffectiveSubspaceReading
