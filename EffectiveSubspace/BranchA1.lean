import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB
import EffectiveSubspace.SpineA
import EffectiveSubspace.BranchA1Helpers
import RationalAbc.Height
import RationalAbc.Growth

/-!
# Effective Subspace Branch A1: Root Theorems

Reading edition of project 11 root modules:
- `P.M52901` (lines 6–60): `placeRescalingSumSpec : PlaceRescalingSumSpec`
- `P.M06841` (lines 7–50): `unitForm_stageZeroSlackSpec : UnitFormStageZeroSlackSpec`
- `P.M84643` (lines 7–87): `unitForm_higherStageSlackSpec : UnitFormHigherStageSlackSpec`
- `P.M19411` (lines 13–190): `multiUnitParamBounds : MultiUnitParamBounds` and
  `integralOverheadLowerBound : IntegralOverheadLowerBound`
- `P.M33001` (lines 11–529): `unitForm_archimedeanExistence_of_integerApprox` and
  `unitForm_archimedeanExistence : UnitFormArchimedeanExistence unitFormArchimedeanCutoff`
- `P.M39781` (lines 9–540):
  `unitForm_finitePlaceExistence_of_bezout : BezoutHeightBoundSpec → UnitFormFinitePlaceExistence unitFormFinitePlaceCutoff`
- `P.M67325` (lines 9–515):
  `multiUnit_finitePlaceExistence_of_bezout : BezoutHeightBoundSpec → PlaceRescalingSumSpec → MultiUnitFinitePlaceExistence multiUnitFinitePlaceCutoff`
- `P.M64457` (lines 12–284): explicit binary bounds and
  `unitFormFinalExponent_le` (`P.M64457` root theorem `w348999`)
-/

open scoped BigOperators
open MvPolynomial NumberField
open RationalAbcReading RationalAbcReading.Auxiliary

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Re-exported Branch A1 Downstream Helpers -/

theorem unitForm_paramBounds : UnitFormParamBounds :=
  BranchA1.unitFormParamBounds

def unitForm_witnessCutoff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  BranchA1.unitFormExplicitWitnessCutoff

/-! ## Place Rescaling Sum Bound (`P.M52901`) -/

-- Project 11 · P.M52901 · lines 6–35
private theorem placeRescalingSum_term_le {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ w : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hw : 0 ≤ w) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * w -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) * w) ≤
      max 0 (l * (((∑ i, scaledPlaceExp r a i : ℕ) : ℝ) - 1) - s₃) *
        (placeScaleDivisor r a : ℝ) * w := by
  obtain ⟨-, hRescale, -, hDivLe⟩ := placeRescalingSpec N r a hr
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hkNonneg : (0 : ℝ) ≤ placeScaleDivisor r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, scaledPlaceExp r a i : ℕ) : ℝ) - 1) - s₃) *
      (placeScaleDivisor r a : ℝ) * w :=
    mul_nonneg (mul_nonneg (le_max_left _ _) hkNonneg) hw
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * w - (l * ((N : ℝ) + 1) / r + s₃) * (0 * w) = -(l * w) := by ring
    rw [e0]
    linarith [mul_nonneg hl hw]
  · have hkLe : (placeScaleDivisor r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by
      exact_mod_cast hDivLe hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, scaledPlaceExp r a i : ℕ) : ℝ)
    set k : ℝ := (placeScaleDivisor r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * w ≤ max 0 (l * (E - 1) - s₃) * k * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hkNonneg) hw
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * w ≤ l * (k * (E - 1)) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRescale hl) hw
    have h3 : s₃ * k * w ≤ s₃ * A * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkLe hs) hw
    have e1 : (l * (E - 1) - s₃) * k * w = l * (k * (E - 1)) * w - s₃ * k * w := by ring
    have e2 : l * (A - 1) * w - (l * ((N : ℝ) + 1) / r + s₃) * (A * w) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * w - s₃ * A * w := by ring
    rw [e2]
    linarith

-- Project 11 · P.M52901 · lines 37–60
theorem placeRescalingSumSpec : PlaceRescalingSumSpec := by
  intro N d r l s₃ Δ J ι _ a w hr hl hs hΔ hJ hw hScale hSum
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    placeRescalingSum_term_le hr (a P) hl hs (hw P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * w P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * w P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * w P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * w P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have hScaled := mul_le_mul_of_nonneg_left hSum hc
  have hFrac : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ hrPos]
    nlinarith
  have hldJ : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right hFrac hldJ
  have hSplit : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have hQuad : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

/-! ## Single-Unit Stage Zero Slack (`P.M06841`) -/

-- Project 11 · P.M06841 · lines 7–32
private theorem unitForm_stageZero_slack_ineq {N q d t : ℕ} {S E xI xF x J : ℝ} (hN : 2 ≤ N)
    (hd : 1 ≤ d) (hJ : 0 < J) (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hxI : ((d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + frameHeightScale N q d t) -
        frameSeriesShift N q t * S - d * N * frameOverheadParam N q - d) * J ≤ xI)
    (hxF : frameSeriesShift N q t * E - frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) -
        6 * d * N * frameOverheadParam N q * J ≤ xF)
    (hx : xI + xF ≤ x) :
    ((d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + frameHeightScale N q d t + 1) + 1) * J ≤
      x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (frameSeriesShift N q t : ℝ) = 16 * N * frameOverheadParam N q * ((t : ℝ) + 1) := by
    simp only [frameSeriesShift]; push_cast; ring
  have hOver : (1 : ℝ) ≤ frameOverheadParam N q := by
    have : 0 < frameOverheadParam N q := by unfold frameOverheadParam; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (frameSeriesShift N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ frameSeriesShift N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (frameSeriesShift N q t : ℝ) * (d * J / ((t : ℝ) + 1)) =
      16 * N * frameOverheadParam N q * d * J := by
    rw [hl]; field_simp
  have h3 : (frameSeriesShift N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) =
      4 * N * frameOverheadParam N q * d * J := by
    rw [hl]; field_simp; ring
  have hNO : (2 : ℝ) ≤ N * frameOverheadParam N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * frameOverheadParam N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right hNO (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

-- Project 11 · P.M06841 · lines 34–50
theorem unitForm_stageZeroSlackSpec : UnitFormStageZeroSlackSpec := by
  intro N q d t u S E xI xF x J hN hd hJ hvol hxI hxF hx
  have hBound := unitForm_stageZero_slack_ineq hN hd hJ hvol hxI hxF hx
  have hInit : (1 : ℝ) ≤ auxInitialExponent N q d t := by
    have : 0 < auxInitialExponent N q d t := by unfold auxInitialExponent; positivity
    exact_mod_cast this
  have hCut : (1 : ℝ) ≤ auxPrimeCutoff N q d t u := by
    have : 0 < auxPrimeCutoff N q d t u := by unfold auxPrimeCutoff; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * frameHeightScale N q d t * auxScaleExponent N q d t +
      frameHeightScale N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ hJ]; exact hBound
  have hInv : 1 / (auxPrimeCutoff N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hCut
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ auxInitialExponent N q d t)
  refine ⟨by simp only [auxStageTargetWeight]; positivity, ?_⟩
  simp only [auxStageTargetWeight, auxStageExponent]
  nlinarith [hm, hInv, hInit]

/-! ## Single-Unit Higher Stage Slack (`P.M84643`) -/

-- Project 11 · P.M84643 · lines 7–58
private theorem auxStageExponent_succ_eq (N q d t u j : ℕ) :
    auxStageExponent N q d t u (j + 1) =
      4 * (auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t) + 2 +
        auxStageWeightGap N q d t u := rfl

private theorem auxStageWeight_succ_succ_eq (N q d t u j : ℕ) :
    auxStageWeight N q d t u (j + 2) =
      auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t +
        (d - 1) * auxStageExponent N q d t u (j + 1) := rfl

private theorem auxStageWeightGap_eq_real (N q d t u : ℕ) (hd : 1 ≤ d) :
    (auxStageWeightGap N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) *
      (auxInitialExponent N q d t * ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) *
        auxScaleExponent N q d t + 2 * frameHeightScale N q d t) + auxMinorDegreeBound N q d t * N)) := by
  have he : 0 < auxScaleExponent N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have heR : (auxScaleExponent N q d t : ℝ) ≠ 0 := by positivity
  simp only [auxStageWeightGap]; push_cast; field_simp; ring

private theorem auxStageTargetWeight_succ_eq (N q d t u j : ℕ) (h' : ℝ) :
    auxStageTargetWeight N q d t u h' (j + 1) =
      (d : ℝ) * (auxInitialExponent N q d t * ((2 * frameHeightScale N q d t +
        1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t + 2 * frameHeightScale N q d t) +
        auxMinorDegreeBound N q d t * N) + (1 + 1 / (4 * d)) * h' * auxStageWeight N q d t u (j + 2) :=
  rfl

private theorem stage_base_nonneg (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

private theorem mul_succ_le_auxPrimeCutoff (N q d t u : ℕ) : (u + 1) * N ≤ auxPrimeCutoff N q d t u := by
  unfold auxPrimeCutoff
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

private theorem higher_stage_slack_ineq {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hEκ : 0 ≤ E + κ) (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (hNu : 1 ≤ N * (u + 1) * h')
    (hK : 1 / K ≤ h') (hh' : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hGnonneg : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have hγ' : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left hγ hNu
  have h2E : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have h4dG : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have hGX : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hGnonneg
  rw [e1]
  nlinarith [e2, hγ', h2E, h4dG, hGX, hK]

-- Project 11 · P.M84643 · lines 60–87
theorem unitForm_higherStageSlackSpec : UnitFormHigherStageSlackSpec := by
  intro N q d t u h' x J hN hd hJ hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hh'Pos : 0 < h' := by nlinarith
  have hNu : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ auxPrimeCutoff N q d t u := by
    exact_mod_cast mul_succ_le_auxPrimeCutoff N q d t u
  have hCutPos : (0 : ℝ) < auxPrimeCutoff N q d t u := by nlinarith
  have hInv : 1 / (auxPrimeCutoff N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ hCutPos]; nlinarith [mul_le_mul_of_nonneg_left hK hh'Pos.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ hJ]; exact hx
  have hStep : (auxStageWeight N q d t u (j + 2) : ℝ) =
      auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t +
        ((d : ℝ) - 1) * auxStageExponent N q d t u (j + 1) := by
    rw [auxStageWeight_succ_succ_eq]; push_cast [Nat.cast_sub hd]; ring
  have hExp : (auxStageExponent N q d t u (j + 1) : ℝ) =
      4 * ((auxStageWeight N q d t u (j + 1) : ℝ) + auxMinorDegreeBound N q d t) + 2 +
        auxStageWeightGap N q d t u := by
    rw [auxStageExponent_succ_eq]; push_cast; ring
  rw [auxStageWeightGap_eq_real N q d t u hd] at hExp
  refine ⟨?_, ?_⟩
  · rw [auxStageTargetWeight_succ_eq]
    exact add_nonneg (stage_base_nonneg _ _ _ _ _ _)
      (mul_nonneg (mul_nonneg (by positivity) hh'Pos.le) (Nat.cast_nonneg _))
  · rw [auxStageTargetWeight_succ_eq, hStep]
    exact higher_stage_slack_ineq hd' (stage_base_nonneg _ _ _ _ _ _)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by rw [hExp]) hNu hInv hh'Pos hxJ

/-! ## Multi-Unit Parameter Bounds and Overhead Lower Bound (`P.M19411`) -/

section MultiUnitDegreeBounds

variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

-- Project 11 · P.M19411 · lines 13–108
private theorem totalDegree_multiUnitLinearFormPoly_le (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q)
    (i : Fin N) (b : Fin (N - 1)) :
    (multiUnitLinearFormPoly (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact BranchA1.totalDegree_X_le_one _)

private theorem totalDegree_multiUnitMinorDetPoly_le (j : Fin N) :
    (multiUnitMinorDetPoly (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (MultiUnitElimVar N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [BranchA1.totalDegree_intCast, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => BranchA1.totalDegree_X_le_one _
    _ = N - 1 := by simp

private theorem totalDegree_prod_unitDenom_le {G : UnitExponentIndex N q r₁ → ℕ} {Gmax : ℕ}
    (hG : ∀ g, G g ≤ Gmax) (s : Finset (UnitExponentIndex N q r₁)) :
    (∏ g ∈ s, (X (MultiUnitElimVar.unitDenom g) : MvPolynomial (MultiUnitElimVar N q d r₁) R) ^
        G g).totalDegree ≤ Fintype.card (UnitExponentIndex N q r₁) * Gmax := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (BranchA1.totalDegree_X_le_one _)).trans
          (by rw [mul_one]))
    _ ≤ ∑ g : UnitExponentIndex N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : UnitExponentIndex N q r₁, Gmax := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (UnitExponentIndex N q r₁) * Gmax := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem totalDegree_multiUnitElimEquations_le (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (e : ℕ)
    (G : UnitExponentIndex N q r₁ → ℕ) (totalShift Gmax : ℕ) (hG : ∀ g, G g ≤ Gmax)
    (x : MultiUnitElimEqIdx N q d r₁) :
    (multiUnitElimEquations R B frameSel M M₀ s j₁ j₂ e G totalShift x).totalDegree ≤
      Fintype.card (UnitExponentIndex N q r₁) * Gmax + e + r₁ + N + 3 := by
  have hX : ∀ l : MultiUnitElimVar N q d r₁,
      (X l : MvPolynomial (MultiUnitElimVar N q d r₁) R).totalDegree ≤ 1 :=
    BranchA1.totalDegree_X_le_one
  have hXX : ∀ l l' : MultiUnitElimVar N q d r₁,
      (X l * X l' : MvPolynomial (MultiUnitElimVar N q d r₁) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (MultiUnitElimVar N q d r₁) R).totalDegree = 0 :=
    fun a => totalDegree_C a
  have hCpow : ∀ (a : R) (n : ℕ),
      ((C a) ^ n : MvPolynomial (MultiUnitElimVar N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (multiUnitMinorDetPoly (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    totalDegree_multiUnitMinorDetPoly_le
  have hP := totalDegree_prod_unitDenom_le (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (MultiUnitElimVar.scale ρ)
    have := totalDegree_multiUnitLinearFormPoly_le (d := d) (r₁ := r₁) B (frameSel ρ) i b
    omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((hXX _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (MultiUnitElimVar.scale ρ) :
          MvPolynomial (MultiUnitElimVar N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (MultiUnitElimVar.scale ρ) :
          MvPolynomial (MultiUnitElimVar N q d r₁) R)) e).trans (Nat.mul_le_mul_left e hs)
      have := hX MultiUnitElimVar.baseScale
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX MultiUnitElimVar.powScale
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hCpow (M : R) r₁
      have := totalDegree_multiUnitLinearFormPoly_le (d := d) (r₁ := r₁) B g.1 i b
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (MultiUnitElimVar.unitDenom g) :
          MvPolynomial (MultiUnitElimVar N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (MultiUnitElimVar.unitCoord g i b)
      omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hCpow]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (MultiUnitElimVar.coprimeCoeff g)
      have hw : (multiUnitOtherProdPoly (d := d) R G g).totalDegree ≤
          Fintype.card (UnitExponentIndex N q r₁) * Gmax := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hXX _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hXX _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((hXX _ _).trans (by omega)) ((hXX _ _).trans (by omega)))

end MultiUnitDegreeBounds

-- Project 11 · P.M19411 · lines 111–190
private theorem frameUnitPower_le_bound (N q t : ℕ) (g : UnitExponentIndex N q (frameMaxExponent N t)) :
    frameUnitPower N q t g ≤ frameTotalShiftBound N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * frameMaxExponent N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, frameMaxExponent N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * frameMaxExponent N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold frameUnitPower frameTotalShiftBound
  calc frameSeriesShift N q t * (∑ i, (g.2 i : ℕ) - 1) - frameOverheadParam N q ≤
        frameSeriesShift N q t * (∑ i, (g.2 i : ℕ) - 1) := Nat.sub_le _ _
    _ ≤ frameSeriesShift N q t * (N * frameMaxExponent N t) := Nat.mul_le_mul_left _ (by omega)
    _ = frameSeriesShift N q t * N * frameMaxExponent N t := by rw [mul_assoc]

private theorem monotone_frameStageWeight (N q d t u : ℕ) : Monotone (frameStageWeight N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [frameStageWeight]
  · show frameStageWeight N q d t u (j + 1) ≤ frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t +
      (d - 1) * (4 * (frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t) + 2 +
        frameStageWeightGap N q d t u)
    omega

private theorem framePrimeCutoff_decomp (N q d t u : ℕ) :
    ∃ S : ℕ, framePrimeCutoff N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
      frameWittDepth N q t ≤ S ∧ frameMaxExponent N t ≤ S ∧ frameInitialExponent N q d t ≤ S ∧
      frameScaleExponent N q d t ≤ S ∧ frameTotalShiftBound N q t ≤ S ∧
      frameUnitIndexCard N q t ≤ S ∧ frameStageExponentNext N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem multiUnitParamBounds : MultiUnitParamBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := framePrimeCutoff_decomp N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdNN : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hTNN : frameUnitIndexCard N q t * (N * (N - 1)) ≤ S ^ 3 :=
    (Nat.mul_le_mul hT hNN').trans (by rw [pow_three])
  have hcard : Fintype.card (UnitExponentIndex N q (frameMaxExponent N t)) = frameUnitIndexCard N q t := by
    simp [UnitExponentIndex, frameUnitIndexCard]
  have hL : Fintype.card (MultiUnitElimVar N q d (frameMaxExponent N t)) =
      (N - 1) * N + d + d * (N * (N - 1)) + d + frameUnitIndexCard N q t +
        frameUnitIndexCard N q t * (N * (N - 1)) + frameUnitIndexCard N q t + 8 := by
    simp only [MultiUnitElimVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (MultiUnitElimEqIdx N q d (frameMaxExponent N t)) =
      d * (N * (N - 1)) + d + 2 + frameUnitIndexCard N q t * (N * (N - 1)) + 4 := by
    simp only [MultiUnitElimEqIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨BranchA1.le_pow_eight_of_le_nine_mul_cube hS ?_,
    BranchA1.le_pow_eight_of_le_nine_mul_cube hS ?_,
    BranchA1.le_pow_eight_of_le_nine_mul_cube hS (by omega),
    BranchA1.le_pow_eight_of_le_nine_mul_cube hS (by omega),
    fun j hj => BranchA1.le_pow_eight_of_le_nine_mul_cube hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [frameStageExponent]; omega
    · have hj' : frameStageWeight N q d t u (j + 1) ≤ frameStageWeight N q d t u d :=
        monotone_frameStageWeight N q d t u (by omega)
      have : frameStageExponent N q d t u (j + 1) ≤ frameStageExponentNext N q d t u (d + 1) := by
        simp only [frameStageExponent, frameStageExponentNext, Nat.add_sub_cancel,
          show j + 2 - 1 = j + 1 by omega]
        omega
      omega
  · intro R _ B frameSel M M₀ s j₁ j₂ x
    refine (totalDegree_multiUnitElimEquations_le B frameSel M M₀ s j₁ j₂ _ _ _ _
      (frameUnitPower_le_bound N q t) x).trans (BranchA1.le_pow_eight_of_le_nine_mul_cube hS ?_)
    have hTG : frameUnitIndexCard N q t * frameTotalShiftBound N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem integralOverheadLowerBound : IntegralOverheadLowerBound := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold integralMatrixOverhead
  linarith

/-! ## Single-Unit Archimedean Existence (`P.M33001`) -/

-- Project 11 · P.M33001 · lines 11–23
private theorem exp_add_exp_le_exp_add_one {a b : ℝ} (h : b ≤ a) :
    Real.exp a + Real.exp b ≤ Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_sub_one_le_sub {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section ArchimedeanHelpers

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M33001 · lines 28–151
private theorem ringIntLogHouse_le_of_infinitePlace_le {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : ringIntLogHouse x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

omit [NumberField F] in
private theorem infinitePlace_ringInt_mul (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

omit [NumberField F] in
private theorem infinitePlace_sub_le_add (v : InfinitePlace F) (a b : F) :
    v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem house_entry_le_matrixEntryHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (f : Fin q) (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ matrixEntryHouse B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

omit [NumberField F] in
private theorem infinitePlace_det_le {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F))
    {H : ℝ} (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [NumberField F] in
private theorem infinitePlace_adjugate_le {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F))
    {H : ℝ} (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine infinitePlace_det_le w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

omit [NumberField F] in
private theorem infinitePlace_evalIntegralForm_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (f : Fin q) (i : Fin N) (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H)
    (hB : ∀ j, v (B f i j : F) ≤ H) (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (evalIntegralForm B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold evalIntegralForm
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem infinitePlace_vec_le_of_mulVec_le {d N : ℕ} (hd : Module.finrank ℚ F = d)
    (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hMLe : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← hP]
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hN : 0 < N := Fin.pos j
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := hP ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hDetLe : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, hP]
    exact infinitePlace_det_le v M (hMLe v)
  have hlh : ringIntLogHouse M.det ≤ Real.log P :=
    ringIntLogHouse_le_of_infinitePlace_le (Real.log_nonneg hP1) hDetLe
  have hDetLower := (normAndPlaceLowerBoundsSpec d F hd M.det).2 hM w
  have hwPos : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have hDetExp : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log hwPos, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * ringIntLogHouse M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have hCramer : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hMulLe : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← infinitePlace_ringInt_mul, hCramer]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [infinitePlace_ringInt_mul, hP]
          exact mul_le_mul (infinitePlace_adjugate_le w M hH (hMLe w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← hP]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right hDetExp (apply_nonneg _ _)).trans hMulLe
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log hNR]
      ring

omit [NumberField F] in
private theorem infinitePlace_pow_mul (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

omit [NumberField F] in
private theorem coe_sum_ringInt {d : ℕ} (s : Fin d → 𝓞 F) :
    ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end ArchimedeanHelpers

-- Project 11 · P.M33001 · lines 156–529
set_option maxHeartbeats 1000000 in
theorem unitForm_archimedeanExistence_of_integerApprox (hC : IntegerApproxRealPlacesSpec) :
    UnitFormArchimedeanExistence unitFormArchimedeanCutoff := by
  intro N q d t u hN F _ _ hd B hB fI y _hy c J hc1 hcFloor hL hJ
  classical
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hH1 : 1 ≤ matrixEntryHouse B := le_max_left _ _
  have hHPos : 0 < matrixEntryHouse B := lt_of_lt_of_le one_pos hH1
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hDiscLog : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have hHLog : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg hH1
  have hOverEq : integralMatrixOverhead B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B) := rfl
  have hOver1 : 1 ≤ integralMatrixOverhead B := by linarith
  have hDiscBoundEq : discLogBound F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [discLogBound, discLogScale]
  have hDiscBoundLe : discLogBound F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B := by
    rw [hDiscBoundEq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hDiscBound0 : 0 ≤ discLogBound F d := by rw [hDiscBoundEq]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * matrixEntryHouse B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH1)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hNLeOver : (N : ℝ) ≤ N * integralMatrixOverhead B := le_mul_of_one_le_right hNPos.le hOver1
  have hdLeOver : (d : ℝ) ≤ d * integralMatrixOverhead B := le_mul_of_one_le_right (by linarith) hOver1
  have hLogNLe : Real.log N ≤ N * integralMatrixOverhead B := by
    have := Real.log_le_sub_one_of_pos hNPos
    linarith
  have hLogHLe : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B := by linarith
  have hLogdLe : Real.log d ≤ d * integralMatrixOverhead B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have hLogPLe : Real.log P ≤ ((N : ℝ) ^ 2 + N) * integralMatrixOverhead B := by
    have hPLePow : P ≤ ((N : ℝ) * matrixEntryHouse B) ^ N := by
      rw [hP, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N)
        (pow_nonneg hHPos.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (matrixEntryHouse B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * matrixEntryHouse B) ^ N) := Real.log_le_log hP0 hPLePow
        _ = N * (Real.log N + Real.log (matrixEntryHouse B)) := by
          rw [Real.log_pow, Real.log_mul hNPos.ne' hHPos.ne']
    have h2 : Real.log N + Real.log (matrixEntryHouse B) ≤ N * integralMatrixOverhead B + integralMatrixOverhead B := by
      linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (matrixEntryHouse B)) := h1
      _ ≤ N * (N * integralMatrixOverhead B + integralMatrixOverhead B) := mul_le_mul_of_nonneg_left h2 hNPos.le
      _ = ((N : ℝ) ^ 2 + N) * integralMatrixOverhead B := by ring
  have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLogd0 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYLe : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * integralMatrixOverhead B := by
    have := mul_le_mul_of_nonneg_left hLogPLe (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [hY]
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (minorAuxOverhead N d : ℝ) * integralMatrixOverhead B := ⟨_, rfl⟩
  have hsum : discLogBound F d + Y + Real.log N + Real.log (matrixEntryHouse B) + Real.log d + 2 ≤ Z := by
    have hW : (minorAuxOverhead N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 +
        ((d : ℝ) + 1) * N + 2 * N + d + 3 := by simp [minorAuxOverhead]
    rw [hZ, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (auxScaleExponent N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ auxScaleExponent N q d t := by
      unfold auxScaleExponent
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have hCutoffLeJ : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (unitFormArchimedeanCutoff N q d t u : ℝ) =
        8 * ((N : ℝ) + 1) * (e + 1) * (minorAuxOverhead N d : ℝ) := by
      simp [unitFormArchimedeanCutoff, he]
    rw [hc] at hJ
    rw [hZ]
    linarith
  have hNeZ : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg hNPos.le (by linarith)) (by linarith)
  have heZ : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have hNZ : 0 ≤ (N : ℝ) * Z := mul_nonneg hNPos.le (by linarith)
  have h8NZ : 8 * (N : ℝ) * Z ≤ J := by linarith
  have h2eZ : 2 * e * Z ≤ J := by linarith
  have hZLeJ : Z ≤ J := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have heInv0 : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have hYSmall : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith
  set l : ℝ := (frameSeriesShift N q t : ℝ) with hl
  set s : ℝ := (frameOverheadParam N q : ℝ) with hs
  set A : ℝ := (frameHeightScale N q d t : ℝ) with hA
  have hAEq : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, frameHeightScale]
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hs4 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (frameOverheadParam N q : ℝ) := by
      unfold frameOverheadParam; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (frameLogParam N q), Nat.cast_nonneg (α := ℝ) (frameAuxParam N q)]
    linarith
  have hg : ∀ w, infinitePlaceWeightShift q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have hcSumUpper : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcSumLower : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => hcFloor w i
  have hNLeSq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hSqLedSq : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have hdN20 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have hNls : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) :=
    mul_le_mul_of_nonneg_right hN2 (by linarith)
  have hlN : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 hl0
  have h4dN2 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hs4 hdN20
    linarith
  have hdN2l0 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg hdN20 hl0
  have hdNLe : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left hNLeSq (by linarith)
  have hNs0 : 0 ≤ (N : ℝ) * s := mul_nonneg hNPos.le (by linarith)
  have hA1 : 1 ≤ A := by rw [hAEq]; linarith
  have hASub : ∀ w, 1 ≤ A - infinitePlaceWeightShift q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hcSumUpper w) hl0
    rw [hg, hAEq]
    linarith
  have hAAdd : ∀ w, 1 ≤ A + infinitePlaceWeightShift q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hcSumLower w) hl0
    rw [hg, hAEq]
    linarith
  have hDiffShift : ∀ w v, infinitePlaceWeightShift q t (c w) - infinitePlaceWeightShift q t (c v) ≤
      2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (hcSumUpper w) hl0
    have h2 := mul_le_mul_of_nonneg_left (hcSumLower v) hl0
    rw [hg, hg, hAEq]
    linarith
  have h2Ac : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := hcFloor w i
    rw [hAEq]
    linarith
  have hJSub : ∀ w, J ≤ (A - infinitePlaceWeightShift q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (hASub w)) hJ0
    linarith
  have hJAdd : ∀ w, J ≤ (A + infinitePlaceWeightShift q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (hAAdd w)) hJ0
    linarith
  have hJDiff : ∀ w v, (infinitePlaceWeightShift q t (c w) - infinitePlaceWeightShift q t (c v)) * J ≤
      (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (hDiffShift w v) hJ0
  have h2J : ∀ w i, 2 * J ≤ (2 * A + c w i) * J :=
    fun w i => mul_le_mul_of_nonneg_right (h2Ac w i) hJ0
  have hJA : J ≤ A * J := le_mul_of_one_le_left hJ0 hA1
  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, hθApprox⟩ := hC d F hd (fun w => Real.exp ((A - infinitePlaceWeightShift q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J)| ≤
      Real.exp (discLogBound F d) := fun v => hθApprox v
  have hEpsEx : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (discLogBound F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose ε₀ hε₀ using hEpsEx
  obtain ⟨ε, hεDef⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then ε₀ ρ else 0 := ⟨_, rfl⟩
  have hεZero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by
    simp only [hεDef, ite_eq_right_iff]; exact fun h' => absurd h' h
  have hεDiag : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤
      Real.exp (discLogBound F d) := fun v => by
    have h := hε₀ (num v) v
    simp only [↓reduceIte] at h
    rw [hεDef]
    simp only [Set.mem_range_self, ↓reduceIte]
    exact h
  have hεOff : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (discLogBound F d) :=
    fun ρ v h => by
    rw [hεDef]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [hρ, ↓reduceIte]
      have h2 := hε₀ ρ v
      simp only [h, ↓reduceIte, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [hρ, ↓reduceIte, map_zero]
      exact (Real.exp_pos _).le
  have h2AJLower : discLogBound F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have hεDiagUpper : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hεDiag v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (discLogBound F d)).trans
      (exp_add_exp_le_exp_add_one (by linarith))
  have hεDiagLower : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hεDiag v)).2
    exact (exp_sub_one_le_sub (b := discLogBound F d) (by linarith)).trans (by linarith)
  have hεUpper : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact hεDiagUpper v
    · exact (hεOff ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have hθUpper : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J + 1) :=
    fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by linarith : v (θ : F) ≤ Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J) +
        Real.exp (discLogBound F d)).trans (exp_add_exp_le_exp_add_one (by linarith [hJSub v]))
  have hθLower : ∀ v : InfinitePlace F, Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J - 1) ≤ v (θ : F) :=
    fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_sub_one_le_sub (b := discLogBound F d) (by linarith [hJSub v])).trans (by linarith)
  have hBPlace : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ matrixEntryHouse B :=
    fun v f i j => (infinitePlace_le_house v _).trans (house_entry_le_matrixEntryHouse B f i j)
  have hEvalFormEq : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) =
      evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [evalIntegralForm, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := infinitePlace_vec_le_of_mulVec_le hd v (B (fI v)) (hB (fI v)) hH1
      (fun v' => hBPlace v' (fI v)) (y b)
      (R := J) (fun i => by
        rw [hEvalFormEq]
        have := mul_le_mul_of_nonneg_right (hc1 v i) hJ0
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← hP] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [hY]; linarith))
  have hSumEpsUpper : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤
      Real.exp (2 * A * J + 1 + Real.log d) := fun v => by
    rw [coe_sum_ringInt]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ _ρ : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => hεUpper ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.exp_add (2 * A * J + 1), Real.exp_log (by linarith)]
        ring
  have hSumEpsLower : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) :=
    fun v => by
    rw [coe_sum_ringInt, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have hRest : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤
        Real.exp (discLogBound F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ _ρ ∈ Finset.univ.erase (num v), Real.exp (discLogBound F d) :=
            Finset.sum_le_sum fun ρ hρ => hεOff ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (discLogBound F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (discLogBound F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := infinitePlace_sub_le_add v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_sub_one_le_sub (a := 2 * A * J - 1) (b := discLogBound F d + Real.log d) (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [hεDiagLower v]
  have hProdVal : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ auxScaleExponent N q d t * v (θ : F) := fun v =>
    infinitePlace_pow_mul v _ _ _
  have hProdPos : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ : 𝓞 F) : F) :=
    fun v => by
    rw [hProdVal]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (hSumEpsLower v)) _)
      ((Real.exp_pos _).trans_le (hθLower v))
  refine ⟨num, ε, θ, ⟨num.injective, hεZero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b i
    refine ringIntLogHouse_le_of_infinitePlace_le (mul_nonneg (by positivity) hJ0)
      fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  · intro ρ
    refine ringIntLogHouse_le_of_infinitePlace_le (mul_nonneg (by linarith) hJ0)
      fun v => (hεUpper ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  · refine ringIntLogHouse_le_of_infinitePlace_le (mul_nonneg (by linarith) hJ0)
      fun v => (hθUpper v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [hJAdd v])
  · intro w i b
    refine ringIntLogHouse_le_of_infinitePlace_le (mul_nonneg (by linarith [h2Ac w i]) hJ0) fun v => ?_
    rw [infinitePlace_ringInt_mul, hEvalFormEq]
    by_cases hvw : v = w
    · subst hvw
      calc v (ε (num v) : F) * v (evalIntegralForm B (fI v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (hεDiagUpper v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hne : num v ≠ num w := fun h => hvw (num.injective h)
      calc v (ε (num w) : F) * v (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (discLogBound F d) * ((N : ℝ) * matrixEntryHouse B * Real.exp (J + Y)) :=
            mul_le_mul (hεOff _ v hne)
              (infinitePlace_evalIntegralForm_le B (fI w) i v (y b) hHPos.le (fun j => hBPlace v _ i j)
                (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (discLogBound F d + Real.log N + Real.log (matrixEntryHouse B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log hNPos, Real.exp_log hHPos]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h2J w i])
  · intro w
    refine ringIntLogHouse_le_of_infinitePlace_le (mul_nonneg (by linarith [hASub w]) hJ0) fun v => ?_
    rw [infinitePlace_ringInt_mul]
    by_cases hvw : v = w
    · subst hvw
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J + 1) :=
            mul_le_mul (hεDiagUpper v) (hθUpper v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hne : num v ≠ num w := fun h => hvw (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (discLogBound F d) * Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J + 1) :=
            mul_le_mul (hεOff _ v hne) (hθUpper v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [hJDiff w v]
  · have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have hHalfJ : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have heLogd : e * (1 + Real.log d) ≤ e * Z :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine ringIntLogHouse_le_of_infinitePlace_le (mul_nonneg (add_nonneg (mul_nonneg (by linarith)
      (by linarith)) (by linarith)) hJ0) fun v => ?_
    rw [hProdVal]
    have hθ2AJ : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (hθUpper v).trans (Real.exp_le_exp.mpr (by linarith [hJAdd v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ auxScaleExponent N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ auxScaleExponent N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hSumEpsUpper v) _) hθ2AJ (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := hProdPos v
    rw [h0] at hpos
    simp at hpos
  · have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have hPlaceLower : ∀ v : InfinitePlace F,
        (2 * A * J - 2) * e + ((A - infinitePlaceWeightShift q t (c v)) * J - 1) ≤
          Real.log (v (((∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (hSumEpsLower v)
      have hθ0 := (Real.exp_pos _).trans_le (hθLower v)
      rw [hProdVal, Real.log_mul (pow_pos hs0 _).ne' hθ0.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (hSumEpsLower v)
      have h2 : (A - infinitePlaceWeightShift q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le hθ0).mpr (hθLower v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have hMultSum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult : ℝ) *
          ((2 * A * J - 2) * e + ((A - infinitePlaceWeightShift q t (c v)) * J - 1)) =
        ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ) -
          l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have h2e1LeJ : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have hd2e1 : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left h2e1LeJ (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (hProdPos v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) *
          ((2 * A * J - 2) * e + ((A - infinitePlaceWeightShift q t (c v)) * J - 1)) := by
          rw [hsplit, hMultSum]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hPlaceLower v) (Nat.cast_nonneg _)

theorem unitForm_archimedeanExistence : UnitFormArchimedeanExistence unitFormArchimedeanCutoff :=
  unitForm_archimedeanExistence_of_integerApprox integerApproxRealPlacesSpec

/-! ## Single-Unit Finite-Place Existence (`P.M39781`) -/

-- Project 11 · P.M39781 · lines 9–73
private def unitFormGroupIdeal {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ)
    (T : Finset (FinitePlace F)) (fF : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ)
    (g : Fin q × Fin N) : Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => fF v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

private theorem auxUnitPower_floor_le {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
      (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
      (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

private theorem auxLargeWeightBound_ineqs (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * auxUnitPower N q t + 1 ≤ auxLargeWeightBound N q d t ∧
    3 + 6 * N * auxPowerParam N q t * d ≤ auxLargeWeightBound N q d t := by
  have hr : 0 < auxPowerParam N q t := by unfold auxPowerParam; positivity
  have hl : 1 ≤ frameSeriesShift N q t := by
    show 0 < _
    unfold frameSeriesShift
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
      (by unfold frameOverheadParam; omega)) (by omega)
  have h4 : 2 ≤ auxUnitIndexCard N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : auxTotalShiftBound N q t = frameSeriesShift N q t * N * auxPowerParam N q t := rfl
  have hw : auxTotalShiftBound N q t * auxUnitIndexCard N q t * (8 * d * N + 8) + 4 * N + 4 ≤
      auxLargeWeightBound N q d t := by
    unfold auxLargeWeightBound; omega
  constructor
  · have hG : 2 * auxUnitPower N q t ≤ auxTotalShiftBound N q t :=
      calc _ ≤ N * (auxPowerParam N q t * frameSeriesShift N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * auxUnitPower N q t ≤
        auxTotalShiftBound N q t * auxUnitIndexCard N q t * (8 * d * N + 8) :=
      calc _ = 2 * auxUnitPower N q t * (3 * N * (d + 2)) := by ring
        _ ≤ auxTotalShiftBound N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * auxPowerParam N q t * d ≤ N * auxPowerParam N q t * (8 * d * N) := by
      have h0 : 6 * (N * auxPowerParam N q t * d) ≤ (8 * N) * (N * auxPowerParam N q t * d) :=
        Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * auxPowerParam N q t * d = 6 * (N * auxPowerParam N q t * d) := by ring
        _ ≤ (8 * N) * (N * auxPowerParam N q t * d) := h0
        _ = N * auxPowerParam N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * auxPowerParam N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ frameSeriesShift N q t * auxUnitIndexCard N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * auxPowerParam N q t * d ≤
        auxTotalShiftBound N q t * auxUnitIndexCard N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * auxPowerParam N q t * d ≤
            N * auxPowerParam N q t * (8 * d * N) + N * auxPowerParam N q t * 8 := by omega
        _ = N * auxPowerParam N q t * (8 * d * N + 8) := by ring
        _ ≤ (frameSeriesShift N q t * auxUnitIndexCard N q t) *
            (N * auxPowerParam N q t * (8 * d * N + 8)) := Nat.le_mul_of_pos_left _ hln
        _ = auxTotalShiftBound N q t * auxUnitIndexCard N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

-- Project 11 · P.M39781 · lines 75–540
theorem unitForm_finitePlaceExistence_of_bezout (hBezout : BezoutHeightBoundSpec) :
    UnitFormFinitePlaceExistence unitFormFinitePlaceCutoff := by
  classical
  intro N q d t u hN F _ _ hd B _hB T fF y _hy a J hFormNe hGe2 hLogNorm hTotalSum hv hYHeight hJ hVolT
  have hN1 : 1 ≤ N := by omega
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = auxUnitIndexCard N q t := by simp [auxUnitIndexCard]
  obtain ⟨v₀⟩ := nonempty_finitePlace (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (fF v₀).elim0)
  have hAbsNormGt1 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (hAbsNormGt1 v).le
  have hGroupNormEq : ∀ g, (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => fF v = g.1),
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (a v g.2 / auxPowerParam N q t) := by
    intro g
    simp only [unitFormGroupIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have hGroupNormPos : ∀ g, (0 : ℝ) < Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) := by
    intro g
    rw [hGroupNormEq]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [hAbsNormGt1 v]) _
  have hGroupNorm1 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) := by
    intro g
    have h : 0 < Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) := by
      exact_mod_cast hGroupNormPos g
    exact_mod_cast h
  have hGroupNeBot : ∀ g, unitFormGroupIdeal (auxPowerParam N q t) T fF a g ≠ ⊥ := by
    intro g h
    have h1 := hGroupNormPos g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have hGroupLog : ∀ g, Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) =
      ∑ v ∈ T.filter (fun v => fF v = g.1),
      ((a v g.2 / auxPowerParam N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [hGroupNormEq, Real.log_prod (fun v _ => (pow_pos (by linarith [hAbsNormGt1 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hSumGroupLog : ∑ g, Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) =
      ∑ v ∈ T, ((∑ i, a v i / auxPowerParam N q t : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [hGroupLog, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T fF fun v =>
      ((a v i / auxPowerParam N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hSumGroupLe : ∑ g, Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) ≤
      6 * (d : ℝ) * N * J :=
    hSumGroupLog.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) hTotalSum)
  have hEachGroupLe : ∀ g, Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (hGroupNorm1 g')) (Finset.mem_univ g)).trans
      hSumGroupLe
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hH1 : 1 ≤ matrixEntryHouse B := le_max_left _ _
  have hHLog : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg hH1
  have hOverEq : integralMatrixOverhead B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B) := rfl
  have hOver1 : 1 ≤ integralMatrixOverhead B := by rw [hOverEq]; linarith
  have hDiscBound0 : 0 ≤ discLogBound F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hDiscBoundLe : discLogBound F d ≤ discLogScale d * integralMatrixOverhead B :=
    mul_le_mul_of_nonneg_left (by rw [hOverEq]; linarith) (Nat.cast_nonneg _)
  have hJ0 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hJ
  have hCutoffParts : ∀ X Y : ℕ, X ≤ 2 + auxUnitIndexCard N q t * d +
      (d + 2) * auxTotalShiftBound N q t * auxUnitIndexCard N q t +
      auxTotalShiftBound N q t * auxUnitIndexCard N q t * d + auxUnitIndexCard N q t +
      auxPowerParam N q t * auxUnitIndexCard N q t * d + auxPowerParam N q t * d →
      Y ≤ N + 1 → discLogScale d * X + Y ≤ unitFormFinitePlaceCutoff N q d t u := by
    intro X Y hX hY
    unfold unitFormFinitePlaceCutoff
    have := Nat.mul_le_mul_left (discLogScale d) hX
    omega
  have hCombineBounds : ∀ X Y : ℕ, discLogScale d * X + Y ≤ unitFormFinitePlaceCutoff N q d t u →
      (X : ℝ) * discLogBound F d + Y * integralMatrixOverhead B ≤
        (unitFormFinitePlaceCutoff N q d t u : ℝ) * integralMatrixOverhead B := by
    intro X Y h
    have h1 : ((discLogScale d * X + Y : ℕ) : ℝ) * integralMatrixOverhead B ≤
        (unitFormFinitePlaceCutoff N q d t u : ℝ) * integralMatrixOverhead B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * discLogBound F d ≤ X * (discLogScale d * integralMatrixOverhead B) :=
      mul_le_mul_of_nonneg_left hDiscBoundLe (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have hDiscBoundLeJ : discLogBound F d ≤ J := by
    have h := hCombineBounds 1 0 (hCutoffParts 1 0 (by omega) (by omega))
    push_cast at h
    linarith
  have hsg : ∀ g, ∃ x ∈ unitFormGroupIdeal (auxPowerParam N q t) T fF a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (discLogBound F d) *
        (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) : ℝ) ^ ((1 : ℝ) / d) :=
    fun g => smallIdealElementSpec d F hd (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) (hGroupNeBot g)
  choose u' huMem huNe huPlace using hsg
  have hDivIdeal : ∀ g, ∃ m : Ideal (𝓞 F),
      Ideal.span {u' g} = unitFormGroupIdeal (auxPowerParam N q t) T fF a g * m := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem
      (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)).mpr (huMem g))
  choose m hm using hDivIdeal
  have hmNeBot : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact huNe g h1
  have hmNormPos : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => hmNeBot g (Ideal.absNorm_eq_zero_iff.mp h)
  have hmNorm1 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast hmNormPos g
  obtain ⟨M, hMDef⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have hMPos : 0 < M := by
    rw [hMDef]
    exact Finset.prod_pos fun g _ => by exact_mod_cast hmNormPos g
  have hmDvdNorm : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
      (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (hmDvdNorm g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [hMDef]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (u' g) : ℝ)| =
      (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (u' g)).natAbs : ℝ) = |(Algebra.norm ℤ (u' g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have huHouse : ∀ g, ringIntLogHouse (u' g) ≤ discLogBound F d +
      Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (discLogBound F d) *
        (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g) : ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hDiscBound0)
        (Real.one_le_rpow (hGroupNorm1 g) (by positivity))
    refine (ringIntLogHouse_le_of_norm_le (u' g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact huPlace g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hGroupNormPos g) _).ne', Real.log_exp,
        Real.log_rpow (hGroupNormPos g)]
      ring
  have huHouseLe : ∀ g, ringIntLogHouse (u' g) ≤ discLogBound F d + 6 * N * J := by
    intro g
    have h1 := huHouse g
    have h2 : Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) / d ≤
        6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hEachGroupLe g]
    linarith
  have huHouseSum : ∑ g, ringIntLogHouse (u' g) ≤
      auxUnitIndexCard N q t * discLogBound F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g))) / d ≤
        6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hSumGroupLe]
    calc ∑ g, ringIntLogHouse (u' g) ≤ ∑ g, (discLogBound F d + Real.log
          (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) / d) :=
          Finset.sum_le_sum fun g _ => huHouse g
      _ = auxUnitIndexCard N q t * discLogBound F d + (∑ g, Real.log
          (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have hmLogLe : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * discLogBound F d := by
    intro g
    have h1 := (normAndPlaceLowerBoundsSpec d F hd (u' g)).1
    have hpos : 0 < |(Algebra.norm ℤ (u' g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (hGroupNormPos g) (by linarith [hmNorm1 g])
    have h2 : Real.log |(Algebra.norm ℤ (u' g) : ℝ)| ≤ integerLogHeight (Algebra.norm ℤ (u' g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (hGroupNormPos g).ne' (by linarith [hmNorm1 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (huHouse g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (discLogBound F d + Real.log
        (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) / d) =
        d * discLogBound F d +
          Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) := by
      field_simp
    linarith
  have hMLogLe : Real.log (M : ℝ) ≤ auxUnitIndexCard N q t * d * discLogBound F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [hMDef, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (hmNormPos g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * discLogBound F d :=
          Finset.sum_le_sum fun g _ => hmLogLe g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hMHeightEq : integerLogHeight M = Real.log M := by
    unfold integerLogHeight
    rw [abs_of_pos (by linarith), max_eq_right hM1]
  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ auxPowerParam N q t * ∑ j, B g i j * y b j =
        u' (g, i) ^ auxPowerParam N q t * z := by
    intro g i b
    have hPowDvd : unitFormGroupIdeal (auxPowerParam N q t) T fF a (g, i) ^ auxPowerParam N q t ∣
        Ideal.span {∑ j, B g i j * y b j} := by
      unfold unitFormGroupIdeal
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ hne
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          hne ((FinitePlace.maximalIdeal_inj v v').mp
            (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v hvMem
        obtain ⟨hvT, hfv⟩ := Finset.mem_filter.mp hvMem
        apply maximalIdeal_pow_dvd_span_of_finitePlace_le
        have hf : fF v = g := hfv
        have h1 := hv v hvT i b
        rw [hf] at h1
        have hFormCoe : evalIntegralForm B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [evalIntegralForm, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [hFormCoe] at h1
        have hDivMul : a v i / auxPowerParam N q t * auxPowerParam N q t ≤ a v i :=
          Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [hAbsNormGt1 v]) _)
          (pow_le_pow_right₀ (hAbsNormGt1 v).le hDivMul))
    have hmPowDvd : m (g, i) ^ auxPowerParam N q t ∣ Ideal.span {(M : 𝓞 F) ^ auxPowerParam N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have huPowDvd : Ideal.span {u' (g, i) ^ auxPowerParam N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ auxPowerParam N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (unitFormGroupIdeal (auxPowerParam N q t) T fF a (g, i) ^ _)]
      exact mul_dvd_mul hmPowDvd hPowDvd
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp huPowDvd
  choose y' hy' using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ auxTotalShiftBound N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, u' (f', i) ^ auxUnitPower N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨fF v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => u' (f', i) ^ auxUnitPower N q t)]
    generalize hs : Finset.univ.erase (fF v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, unitFormGroupIdeal (auxPowerParam N q t) T fF a g ^ auxUnitPower N q t) ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have hvMem := mem_of_prod_maximalIdeal_pow_le v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
        (Finset.mem_filter.mp hvMem).2.symm
    obtain ⟨z, hzMem, hzNot⟩ := SetLike.not_le_iff_exists.mp hnot
    apply finitePlace_le_of_mul_mem_span v z _ _ hzNot
    have e1 : ∀ g, Ideal.span {u' g ^ auxUnitPower N q t} =
        unitFormGroupIdeal (auxPowerParam N q t) T fF a g ^ auxUnitPower N q t *
          m g ^ auxUnitPower N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have hProdDvd : Ideal.span {∏ g ∈ s, u' g ^ auxUnitPower N q t} ∣
        (∏ g ∈ s, unitFormGroupIdeal (auxPowerParam N q t) T fF a g ^ auxUnitPower N q t) *
          Ideal.span {((M ^ auxTotalShiftBound N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ auxUnitPower N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ auxTotalShiftBound N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (hmDvdNorm g) _).trans
                (pow_dvd_pow _ (auxUnitPower_le_auxTotalShiftBound q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ auxTotalShiftBound N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ auxTotalShiftBound N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, hMDef]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp hProdDvd (Ideal.mul_mem_mul hzMem (Ideal.mem_span_singleton_self _))
  obtain ⟨A, hBezoutEq, hABound⟩ := hBezout d F hd (Fin q)
    (fun f => ∏ i, u' (f, i) ^ auxUnitPower N q t) (M ^ auxTotalShiftBound N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (huNe _))
    (pow_ne_zero _ hMPos.ne') hW
  have huNonneg : ∀ g, 0 ≤ ringIntLogHouse (u' g) := fun g => ringIntLogHouse_nonneg (u' g)
  have hwb := auxLargeWeightBound_ineqs N q d t hN hq hd1
  have hMHeightBound : integerLogHeight M ≤ (unitFormFinitePlaceCutoff N q d t u : ℝ) * integralMatrixOverhead B := by
    have h := hCombineBounds (auxUnitIndexCard N q t * d) 0 (hCutoffParts _ 0 (by omega) (by omega))
    push_cast at h
    rw [hMHeightEq]
    linarith
  have huHeightBound : ∀ g, ringIntLogHouse (u' g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := huHouseLe g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
      (mul_nonneg (by positivity) hJ0) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) hJ0
    linarith
  have hABoundJ : ∀ g, ringIntLogHouse (A g) ≤ auxLargeWeightBound N q d t * J := by
    intro g
    have h1 := hABound g
    have hV : ∑ f, ringIntLogHouse (∏ i, u' (f, i) ^ auxUnitPower N q t) ≤
        auxTotalShiftBound N q t * (auxUnitIndexCard N q t * discLogBound F d) +
          auxUnitPower N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (auxUnitPower N q t : ℝ) * ringIntLogHouse (u' (f, i)) :=
            Finset.sum_le_sum fun f _ =>
              (ringIntLogHouse_prod_le _ _).trans (Finset.sum_le_sum fun i _ =>
                ringIntLogHouse_pow_le _ _)
        _ = auxUnitPower N q t * ∑ g', ringIntLogHouse (u' g') := by
            rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ auxUnitPower N q t * (auxUnitIndexCard N q t * discLogBound F d) +
            auxUnitPower N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left huHouseSum (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (auxUnitPower_le_auxTotalShiftBound q t hN1)) (by positivity)) le_rfl
    have hqLeCard := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ auxUnitIndexCard N q t from Nat.le_mul_of_pos_right q hN1))
      hDiscBound0
    have hx : integerLogHeight (M ^ auxTotalShiftBound N q t) ≤
        auxTotalShiftBound N q t * (auxUnitIndexCard N q t * d * discLogBound F d) := by
      have hMPow1 : (1 : ℝ) ≤ ((M ^ auxTotalShiftBound N q t : ℤ) : ℝ) := by
        push_cast; exact one_le_pow₀ hM1
      unfold integerLogHeight
      rw [abs_of_pos (by linarith), max_eq_right hMPow1]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hMLogLe (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := hCombineBounds ((d + 2) * auxTotalShiftBound N q t * auxUnitIndexCard N q t +
        auxTotalShiftBound N q t * auxUnitIndexCard N q t * d + auxUnitIndexCard N q t + 1) 0
      (hCutoffParts _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * auxUnitPower N q t + 1 : ℕ) : ℝ) * J ≤
        auxLargeWeightBound N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) hJ0
    push_cast at h5
    linarith
  have hyPrimeBound : ∀ g i b, ringIntLogHouse (y' g i b) ≤ auxLargeWeightBound N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
      fun b' j => (le_max_right _ _).trans ((Real.log_le_iff_le_exp
        (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (hYHeight b' j))
    have hBEntry : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ matrixEntryHouse B := fun j => by
      unfold matrixEntryHouse
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have hFormHouse : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (hBEntry j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * ringIntLogHouse (u' (g, i)))) with hc0
    have hc0Pos : 0 < c0 := Real.exp_pos _
    have huPlaceLower := (normAndPlaceLowerBoundsSpec d F hd (u' (g, i))).2 (huNe (g, i))
    set Q := (M : ℝ) ^ auxPowerParam N q t *
      (N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (auxPowerParam N q t * (((d : ℝ) - 1) * ringIntLogHouse (u' (g, i)))) with hE
    have hc0E : c0 ^ auxPowerParam N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have hQ1 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        one_le_mul_of_one_le_of_one_le hH1 e1
      have hNe2 : (1 : ℝ) ≤ N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hNe2
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by linarith) (huNonneg (g, i))))
    have hEmbBound : ∀ φ : F →+* ℂ, ‖φ ((y' g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((u' (g, i) : 𝓞 F) : F)‖ := by
        have h := huPlaceLower (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((u' (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
            ((RingOfIntegers.coe_ne_zero_iff).mpr (huNe (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((u' (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have hCoeEq : ((M : ℤ) : F) ^ auxPowerParam N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((u' (g, i) : 𝓞 F) : F) ^ auxPowerParam N q t * ((y' g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (hy' g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) hCoeEq
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ auxPowerParam N q t ≤ ‖φ ((u' (g, i) : 𝓞 F) : F)‖ ^ auxPowerParam N q t :=
        pow_le_pow_left₀ hc0Pos.le hw _
      have hMAbs : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [hMAbs] at hn
      have hy'Norm := norm_nonneg (φ ((y' g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((y' g i b : 𝓞 F) : F)‖ * c0 ^ auxPowerParam N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((y' g i b : 𝓞 F) : F)‖ * c0 ^ auxPowerParam N q t ≤
              ‖φ ((y' g i b : 𝓞 F) : F)‖ * ‖φ ((u' (g, i) : 𝓞 F) : F)‖ ^ auxPowerParam N q t :=
              mul_le_mul_of_nonneg_left hce hy'Norm
          _ = (M : ℝ) ^ auxPowerParam N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hFormHouse) (pow_nonneg (by linarith) _)
      calc ‖φ ((y' g i b : 𝓞 F) : F)‖ = ‖φ ((y' g i b : 𝓞 F) : F)‖ * (c0 ^ auxPowerParam N q t * E) := by
            rw [hc0E, mul_one]
        _ = (‖φ ((y' g i b : 𝓞 F) : F)‖ * c0 ^ auxPowerParam N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have hLogQE := ringIntLogHouse_le_of_norm_le (y' g i b) (Q * E)
      (one_le_mul_of_one_le_of_one_le hQ1 hE1) hEmbBound
    have hLogQEEq : Real.log (Q * E) = auxPowerParam N q t * Real.log M +
        (Real.log N + (Real.log (matrixEntryHouse B) + (1 + 1 / (8 * (N : ℝ))) * J)) +
        auxPowerParam N q t * (((d : ℝ) - 1) * ringIntLogHouse (u' (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ auxPowerParam N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        mul_pos (by linarith) (Real.exp_pos _)
      have hNBe : (0 : ℝ) < N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr hNBe).ne' (Real.exp_pos _).ne',
        Real.log_mul hMr.ne' hNBe.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
        Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [hLogQEEq] at hLogQE
    have hMLogMul : (auxPowerParam N q t : ℝ) * Real.log M ≤
        auxPowerParam N q t * (auxUnitIndexCard N q t * d * discLogBound F d) :=
      mul_le_mul_of_nonneg_left hMLogLe (Nat.cast_nonneg _)
    have hLogNLeN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hLogHLeOver : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B := by rw [hOverEq]; linarith
    have h8NInv : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h8NJ := mul_le_mul_of_nonneg_right h8NInv hJ0
    have hYJ : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have huMulLe : ((d : ℝ) - 1) * ringIntLogHouse (u' (g, i)) ≤ d * (discLogBound F d + 6 * N * J) :=
      mul_le_mul (by linarith) (huHouseLe (g, i)) (huNonneg (g, i)) (by positivity)
    have huPowerMul := mul_le_mul_of_nonneg_left huMulLe (Nat.cast_nonneg (auxPowerParam N q t))
    have hNLeOver' : (N : ℝ) ≤ N * integralMatrixOverhead B := le_mul_of_one_le_right (by positivity) hOver1
    have h4 := hCombineBounds (auxPowerParam N q t * auxUnitIndexCard N q t * d + auxPowerParam N q t * d)
      (N + 1) (hCutoffParts _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * auxPowerParam N q t * d : ℕ) : ℝ) * J ≤ auxLargeWeightBound N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) hJ0
    push_cast at h5
    linarith
  have hNormSumLower : (frameSeriesShift N q t : ℝ) * finitePlaceExcessSum T a -
      frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * frameOverheadParam N q * J ≤
      ∑ g, (auxUnitPower N q t : ℝ) * Real.log |(Algebra.norm ℤ (u' g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ frameSeriesShift N q t := Nat.cast_nonneg _
    have hT : Real.log (placeNormProduct T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (hAbsNormGt1 v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * finitePlaceTotalSum T a -
        N * auxPowerParam N q t * Real.log (placeNormProduct T) ≤
        ((auxPowerParam N q t - auxWittDepth N q t : ℕ) : ℝ) * ∑ g,
          Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) := by
      rw [hSumGroupLog, hT, finitePlaceTotalSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        auxUnitPower_floor_le (c := 48 * N * (t + 1)) (a v i) (by positivity)
          (by unfold auxPowerParam; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : finitePlaceExcessSum T a ≤ finitePlaceTotalSum T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * finitePlaceTotalSum T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left hTotalSum (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * auxPowerParam N q t * Real.log (placeNormProduct T) ≤ d * J / (8 * (t + 1)) := by
      have h := hVolT
      simp only [auxVolumeCutoff, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left hJ0 hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (unitFormGroupIdeal (auxPowerParam N q t) T fF a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (u' g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (hGroupNormPos g) (le_mul_of_one_le_right (hGroupNormPos g).le (hmNorm1 g))
    calc _ ≤ frameSeriesShift N q t * (finitePlaceExcessSum T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ frameSeriesShift N q t * (((auxPowerParam N q t - auxWittDepth N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (u' g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, auxUnitPower, Nat.cast_mul]; ring
  refine ⟨u', fun x => y' x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { mNeZero := hMPos.ne'
      mHeight := hMHeightBound
      uNeZero := huNe
      scaledFormEq := fun g i b => hy' g i b
      bezoutEq := by
        have h := hBezoutEq
        push_cast at h
        exact h
      uHeight := huHeightBound
      yPrimeHeight := fun x => hyPrimeBound x.1 x.2.1 x.2.2
      coeffHeight := hABoundJ
      normSumLower := hNormSumLower }

/-! ## Multi-Unit Finite-Place Existence (`P.M67325`) -/

-- Project 11 · P.M67325 · lines 9–515
theorem multiUnit_finitePlaceExistence_of_bezout (hBezout : BezoutHeightBoundSpec)
    (hRescale : PlaceRescalingSumSpec) :
    MultiUnitFinitePlaceExistence multiUnitFinitePlaceCutoff := by
  classical
  intro N q d t u hN F _ _ hd B _hB T fF y _hy a J hFormNe hGe2 hLogNorm hTotalSum hv hYHeight hJ
  have hN1 : 1 ≤ N := by omega
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hScaleFactor : 2 ≤ frameScaleFactor N t := two_le_frameScaleFactor hN1
  obtain ⟨v₀⟩ := nonempty_finitePlace (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (fF v₀).elim0)
  have hAbsNormGt1 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (hAbsNormGt1 v).le
  have hGroupNormEq : ∀ g, (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => finitePlaceGroupIndex N q t hN1 fF a v = g),
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ placeScaleDivisor (frameScaleFactor N t) (a v) := by
    intro g
    simp only [finitePlaceGroupIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have hGroupNormPos : ∀ g, (0 : ℝ) < Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) := by
    intro g
    rw [hGroupNormEq]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [hAbsNormGt1 v]) _
  have hGroupNorm1 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) := by
    intro g
    have h : 0 < Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) := by
      exact_mod_cast hGroupNormPos g
    exact_mod_cast h
  have hGroupNeBot : ∀ g, finitePlaceGroupIdeal N q t hN1 T fF a g ≠ ⊥ := by
    intro g h
    have h1 := hGroupNormPos g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have hGroupLog : ∀ g, Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) =
      ∑ v ∈ T.filter (fun v => finitePlaceGroupIndex N q t hN1 fF a v = g),
        (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [hGroupNormEq, Real.log_prod (fun v _ => (pow_pos (by linarith [hAbsNormGt1 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hDivisorLeSum : ∀ v ∈ T, (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) ≤
      ((∑ i, a v i : ℕ) : ℝ) := fun v hvMem => by
    have h2 := hGe2 v hvMem
    exact_mod_cast (placeRescalingSpec N (frameScaleFactor N t) (a v) hScaleFactor).2.2.2 (by omega)
  have hSumGroupLe : ∑ g, Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) ≤
      6 * (d : ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) = ∑ v ∈ T,
          (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [hGroupLog]
          exact Finset.sum_fiberwise T (finitePlaceGroupIndex N q t hN1 fF a) _
      _ ≤ finitePlaceTotalSum T a := Finset.sum_le_sum fun v hvMem =>
          mul_le_mul_of_nonneg_right (hDivisorLeSum v hvMem) (hlg v)
      _ ≤ _ := hTotalSum
  have hEachGroupLe : ∀ g, Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (hGroupNorm1 g')) (Finset.mem_univ g)).trans
      hSumGroupLe
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hH1 : 1 ≤ matrixEntryHouse B := le_max_left _ _
  have hHLog : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg hH1
  have hOverEq : integralMatrixOverhead B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B) := rfl
  have hOver1 : 1 ≤ integralMatrixOverhead B := by rw [hOverEq]; linarith
  have hDiscBound0 : 0 ≤ discLogBound F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hDiscBoundLe : discLogBound F d ≤ discLogScale d * integralMatrixOverhead B :=
    mul_le_mul_of_nonneg_left (by rw [hOverEq]; linarith) (Nat.cast_nonneg _)
  have hJ0 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hJ
  have hCutoffParts : ∀ X Y : ℕ, X ≤ 2 + frameUnitIndexCard N q t * d +
      (d + 2) * frameTotalShiftBound N q t * frameUnitIndexCard N q t +
      frameTotalShiftBound N q t * frameUnitIndexCard N q t * d + frameUnitIndexCard N q t +
      frameMaxExponent N t * frameUnitIndexCard N q t * d + frameMaxExponent N t * d →
      Y ≤ N + 1 → discLogScale d * X + Y ≤ multiUnitFinitePlaceCutoff N q d t u := by
    intro X Y hX hY
    unfold multiUnitFinitePlaceCutoff
    have := Nat.mul_le_mul_left (discLogScale d) hX
    omega
  have hCombineBounds : ∀ X Y : ℕ, discLogScale d * X + Y ≤ multiUnitFinitePlaceCutoff N q d t u →
      (X : ℝ) * discLogBound F d + Y * integralMatrixOverhead B ≤
        (multiUnitFinitePlaceCutoff N q d t u : ℝ) * integralMatrixOverhead B := by
    intro X Y h
    have h1 : ((discLogScale d * X + Y : ℕ) : ℝ) * integralMatrixOverhead B ≤
        (multiUnitFinitePlaceCutoff N q d t u : ℝ) * integralMatrixOverhead B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * discLogBound F d ≤ X * (discLogScale d * integralMatrixOverhead B) :=
      mul_le_mul_of_nonneg_left hDiscBoundLe (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have hDiscBoundLeJ : discLogBound F d ≤ J := by
    have h := hCombineBounds 1 0 (hCutoffParts 1 0 (by omega) (by omega))
    push_cast at h
    linarith
  have hsg : ∀ g, ∃ x ∈ finitePlaceGroupIdeal N q t hN1 T fF a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (discLogBound F d) *
        (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) : ℝ) ^ ((1 : ℝ) / d) :=
    fun g => smallIdealElementSpec d F hd (finitePlaceGroupIdeal N q t hN1 T fF a g) (hGroupNeBot g)
  choose u' huMem huNe huPlace using hsg
  have hDivIdeal : ∀ g, ∃ m : Ideal (𝓞 F),
      Ideal.span {u' g} = finitePlaceGroupIdeal N q t hN1 T fF a g * m := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem
      (finitePlaceGroupIdeal N q t hN1 T fF a g)).mpr (huMem g))
  choose m hm using hDivIdeal
  have hmNeBot : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact huNe g h1
  have hmNormPos : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => hmNeBot g (Ideal.absNorm_eq_zero_iff.mp h)
  have hmNorm1 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast hmNormPos g
  obtain ⟨M, hMDef⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have hMPos : 0 < M := by
    rw [hMDef]
    exact Finset.prod_pos fun g _ => by exact_mod_cast hmNormPos g
  have hmDvdNorm : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
      (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (hmDvdNorm g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [hMDef]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (u' g) : ℝ)| =
      (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (u' g)).natAbs : ℝ) = |(Algebra.norm ℤ (u' g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have huHouse : ∀ g, ringIntLogHouse (u' g) ≤ discLogBound F d +
      Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (discLogBound F d) *
        (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g) : ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hDiscBound0)
        (Real.one_le_rpow (hGroupNorm1 g) (by positivity))
    refine (ringIntLogHouse_le_of_norm_le (u' g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact huPlace g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hGroupNormPos g) _).ne', Real.log_exp,
        Real.log_rpow (hGroupNormPos g)]
      ring
  have huHouseLe : ∀ g, ringIntLogHouse (u' g) ≤ discLogBound F d + 6 * N * J := by
    intro g
    have h1 := huHouse g
    have h2 : Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) / d ≤
        6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hEachGroupLe g]
    linarith
  have huHouseSum : ∑ g, ringIntLogHouse (u' g) ≤
      frameUnitIndexCard N q t * discLogBound F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g))) / d ≤
        6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hSumGroupLe]
    calc ∑ g, ringIntLogHouse (u' g) ≤ ∑ g, (discLogBound F d + Real.log
          (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) / d) :=
          Finset.sum_le_sum fun g _ => huHouse g
      _ = frameUnitIndexCard N q t * discLogBound F d + (∑ g, Real.log
          (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_unitExponentIndex_eq,
            Finset.sum_div, nsmul_eq_mul]
      _ ≤ _ := by linarith
  have hmLogLe : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * discLogBound F d := by
    intro g
    have h1 := (normAndPlaceLowerBoundsSpec d F hd (u' g)).1
    have hpos : 0 < |(Algebra.norm ℤ (u' g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (hGroupNormPos g) (by linarith [hmNorm1 g])
    have h2 : Real.log |(Algebra.norm ℤ (u' g) : ℝ)| ≤ integerLogHeight (Algebra.norm ℤ (u' g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (hGroupNormPos g).ne' (by linarith [hmNorm1 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (huHouse g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (discLogBound F d + Real.log
        (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) / d) =
        d * discLogBound F d +
          Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) := by
      field_simp
    linarith
  have hMLogLe : Real.log (M : ℝ) ≤ frameUnitIndexCard N q t * d * discLogBound F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [hMDef, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (hmNormPos g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤
          ∑ _g : UnitExponentIndex N q (frameMaxExponent N t), (d : ℝ) * discLogBound F d :=
          Finset.sum_le_sum fun g _ => hmLogLe g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_unitExponentIndex_eq, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hMHeightEq : integerLogHeight M = Real.log M := by
    unfold integerLogHeight
    rw [abs_of_pos (by linarith), max_eq_right hM1]
  have hrel : ∀ (g : UnitExponentIndex N q (frameMaxExponent N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ frameMaxExponent N t * ∑ j, B g.1 i j * y b j = u' g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have hPowDvd : finitePlaceGroupIdeal N q t hN1 T fF a g ^ (g.2 i : ℕ) ∣
        Ideal.span {∑ j, B g.1 i j * y b j} := by
      unfold finitePlaceGroupIdeal
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ hne
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          hne ((FinitePlace.maximalIdeal_inj v v').mp
            (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v hvMem
        obtain ⟨hvT, hgv⟩ := Finset.mem_filter.mp hvMem
        apply maximalIdeal_pow_dvd_span_of_finitePlace_le
        have hf : fF v = g.1 := by rw [← hgv]; rfl
        have he : (g.2 i : ℕ) = scaledPlaceExp (frameScaleFactor N t) (a v) i := by rw [← hgv]; rfl
        have h1 := hv v hvT i b
        rw [hf] at h1
        have hFormCoe : evalIntegralForm B g.1 i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) := by
          simp only [evalIntegralForm, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [hFormCoe] at h1
        have hDivMul : placeScaleDivisor (frameScaleFactor N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [hAbsNormGt1 v]) _)
          (pow_le_pow_right₀ (hAbsNormGt1 v).le hDivMul))
    have hmPowDvd : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ frameMaxExponent N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have huPowDvd : Ideal.span {u' g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ frameMaxExponent N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (finitePlaceGroupIdeal N q t hN1 T fF a g ^ _)]
      exact mul_dvd_mul hmPowDvd hPowDvd
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp huPowDvd
  choose y' hy' using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ frameTotalShiftBound N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, u' g' ^ frameUnitPower N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨finitePlaceGroupIndex N q t hN1 fF a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (finitePlaceGroupIndex N q t hN1 fF a v),
        finitePlaceGroupIdeal N q t hN1 T fF a g' ^ frameUnitPower N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have hvMem := mem_of_prod_maximalIdeal_pow_le v
        (T.filter (fun v' => finitePlaceGroupIndex N q t hN1 fF a v' = g'))
        (fun v' => placeScaleDivisor (frameScaleFactor N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp hvMem).2.symm
    obtain ⟨z, hzMem, hzNot⟩ := SetLike.not_le_iff_exists.mp hnot
    apply finitePlace_le_of_mul_mem_span v z _ _ hzNot
    have e1 : ∀ g', Ideal.span {u' g' ^ frameUnitPower N q t g'} =
        finitePlaceGroupIdeal N q t hN1 T fF a g' ^ frameUnitPower N q t g' *
          m g' ^ frameUnitPower N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have hProdDvd : Ideal.span {∏ g' ∈ Finset.univ.erase (finitePlaceGroupIndex N q t hN1 fF a v),
        u' g' ^ frameUnitPower N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (finitePlaceGroupIndex N q t hN1 fF a v),
          finitePlaceGroupIdeal N q t hN1 T fF a g' ^ frameUnitPower N q t g') *
          Ideal.span {((M ^ frameTotalShiftBound N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (finitePlaceGroupIndex N q t hN1 fF a v), m g' ^ frameUnitPower N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (finitePlaceGroupIndex N q t hN1 fF a v),
            Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ frameTotalShiftBound N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (hmDvdNorm g') _).trans
                (pow_dvd_pow _ (frameUnitPower_le_frameTotalShiftBound N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ frameTotalShiftBound N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ frameTotalShiftBound N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, hMDef]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp hProdDvd (Ideal.mul_mem_mul hzMem (Ideal.mem_span_singleton_self _))
  obtain ⟨A, hBezoutEq, hABound⟩ := hBezout d F hd (UnitExponentIndex N q (frameMaxExponent N t))
    (fun g => u' g ^ frameUnitPower N q t g) (M ^ frameTotalShiftBound N q t)
    (fun g => pow_ne_zero _ (huNe g)) (pow_ne_zero _ hMPos.ne') hW
  have huNonneg : ∀ g, 0 ≤ ringIntLogHouse (u' g) := fun g => ringIntLogHouse_nonneg (u' g)
  have hwb := frameLargeWeightBound_ineqs N q d t hN hq hd1
  have hMHeightBound : integerLogHeight M ≤
      (multiUnitFinitePlaceCutoff N q d t u : ℝ) * integralMatrixOverhead B := by
    have h := hCombineBounds (frameUnitIndexCard N q t * d) 0 (hCutoffParts _ 0 (by omega) (by omega))
    push_cast at h
    rw [hMHeightEq]
    linarith
  have huHeightBound : ∀ g, ringIntLogHouse (u' g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := huHouseLe g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity) hJ0) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) hJ0
    linarith
  have hABoundJ : ∀ g, ringIntLogHouse (A g) ≤ frameLargeWeightBound N q d t * J := by
    intro g
    have h1 := hABound g
    have hV : ∑ g', ringIntLogHouse (u' g' ^ frameUnitPower N q t g') ≤
        frameTotalShiftBound N q t * (frameUnitIndexCard N q t * discLogBound F d + 6 * N * J) := by
      calc ∑ g', ringIntLogHouse (u' g' ^ frameUnitPower N q t g') ≤
            ∑ g', (frameTotalShiftBound N q t : ℝ) * ringIntLogHouse (u' g') :=
            Finset.sum_le_sum fun g' _ => (ringIntLogHouse_pow_le _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast frameUnitPower_le_frameTotalShiftBound N q t g')
                (huNonneg g'))
        _ = frameTotalShiftBound N q t * ∑ g', ringIntLogHouse (u' g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left huHouseSum (Nat.cast_nonneg _)
    have hx : integerLogHeight (M ^ frameTotalShiftBound N q t) ≤
        frameTotalShiftBound N q t * (frameUnitIndexCard N q t * d * discLogBound F d) := by
      have hMPow1 : (1 : ℝ) ≤ ((M ^ frameTotalShiftBound N q t : ℤ) : ℝ) := by
        push_cast; exact one_le_pow₀ hM1
      unfold integerLogHeight
      rw [abs_of_pos (by linarith), max_eq_right hMPow1]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hMLogLe (Nat.cast_nonneg _)
    simp only [card_unitExponentIndex_eq] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := hCombineBounds ((d + 2) * frameTotalShiftBound N q t * frameUnitIndexCard N q t +
        frameTotalShiftBound N q t * frameUnitIndexCard N q t * d + frameUnitIndexCard N q t + 1) 0
      (hCutoffParts _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * frameTotalShiftBound N q t + 1 : ℕ) : ℝ) * J ≤
        frameLargeWeightBound N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) hJ0
    push_cast at h5
    linarith
  have hyPrimeBound : ∀ g i b, ringIntLogHouse (y' g i b) ≤ frameLargeWeightBound N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
      fun b' j => (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos
        (le_max_left _ _))).mp (hYHeight b' j))
    have hBEntry : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ matrixEntryHouse B := fun j => by
      unfold matrixEntryHouse
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have hFormHouse : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (hBEntry j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * ringIntLogHouse (u' g))) with hc0
    have hc0Pos : 0 < c0 := Real.exp_pos _
    have hc0Le1 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [huNonneg g])
    have huPlaceLower := (normAndPlaceLowerBoundsSpec d F hd (u' g)).2 (huNe g)
    set Q := (M : ℝ) ^ frameMaxExponent N t *
      (N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (frameMaxExponent N t * (((d : ℝ) - 1) * ringIntLogHouse (u' g))) with hE
    have hc0E : c0 ^ frameMaxExponent N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have hQ1 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        one_le_mul_of_one_le_of_one_le hH1 e1
      have hNe2 : (1 : ℝ) ≤ N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hNe2
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
      (huNonneg g)))
    have hEmbBound : ∀ φ : F →+* ℂ, ‖φ ((y' g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((u' g : 𝓞 F) : F)‖ := by
        have h := huPlaceLower (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((u' g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (huNe g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((u' g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have hCoeEq : ((M : ℤ) : F) ^ frameMaxExponent N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((u' g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((y' g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (hy' g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) hCoeEq
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ frameMaxExponent N t ≤ ‖φ ((u' g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one hc0Pos.le hc0Le1 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ hc0Pos.le hw _)
      have hMAbs : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [hMAbs] at hn
      have hy'Norm := norm_nonneg (φ ((y' g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((y' g i b : 𝓞 F) : F)‖ * c0 ^ frameMaxExponent N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((y' g i b : 𝓞 F) : F)‖ * c0 ^ frameMaxExponent N t ≤
              ‖φ ((y' g i b : 𝓞 F) : F)‖ * ‖φ ((u' g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce hy'Norm
          _ = (M : ℝ) ^ frameMaxExponent N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hFormHouse) (pow_nonneg (by linarith) _)
      calc ‖φ ((y' g i b : 𝓞 F) : F)‖ = ‖φ ((y' g i b : 𝓞 F) : F)‖ * (c0 ^ frameMaxExponent N t * E) := by
            rw [hc0E, mul_one]
        _ = (‖φ ((y' g i b : 𝓞 F) : F)‖ * c0 ^ frameMaxExponent N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have hLogQE := ringIntLogHouse_le_of_norm_le (y' g i b) (Q * E) (one_le_mul_of_one_le_of_one_le hQ1 hE1)
      hEmbBound
    have hLogQEEq : Real.log (Q * E) = frameMaxExponent N t * Real.log M +
        (Real.log N + (Real.log (matrixEntryHouse B) + (1 + 1 / (8 * (N : ℝ))) * J)) +
        frameMaxExponent N t * (((d : ℝ) - 1) * ringIntLogHouse (u' g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ frameMaxExponent N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        mul_pos (by linarith) (Real.exp_pos _)
      have hNBe : (0 : ℝ) < N * (matrixEntryHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr hNBe).ne' (Real.exp_pos _).ne',
        Real.log_mul hMr.ne' hNBe.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
        Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [hLogQEEq] at hLogQE
    have hMLogMul : (frameMaxExponent N t : ℝ) * Real.log M ≤
        frameMaxExponent N t * (frameUnitIndexCard N q t * d * discLogBound F d) :=
      mul_le_mul_of_nonneg_left hMLogLe (Nat.cast_nonneg _)
    have hLogNLeN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hLogHLeOver : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B := by rw [hOverEq]; linarith
    have h8NInv : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h8NJ := mul_le_mul_of_nonneg_right h8NInv hJ0
    have hYJ : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have huMulLe : ((d : ℝ) - 1) * ringIntLogHouse (u' g) ≤ d * (discLogBound F d + 6 * N * J) :=
      mul_le_mul (by linarith) (huHouseLe g) (huNonneg g) (by positivity)
    have huMaxMul := mul_le_mul_of_nonneg_left huMulLe (Nat.cast_nonneg (frameMaxExponent N t))
    have hNLeOver' : (N : ℝ) ≤ N * integralMatrixOverhead B := le_mul_of_one_le_right (by positivity) hOver1
    have h4 := hCombineBounds (frameMaxExponent N t * frameUnitIndexCard N q t * d + frameMaxExponent N t * d)
      (N + 1) (hCutoffParts _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * frameMaxExponent N t * d : ℕ) : ℝ) * J ≤ frameLargeWeightBound N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) hJ0
    push_cast at h5
    linarith
  have hNormSumLower : (frameSeriesShift N q t : ℝ) * finitePlaceExcessSum T a -
      frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * frameOverheadParam N q * J ≤
      ∑ g, (frameUnitPower N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u' g) : ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (frameScaleFactor N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (frameScaleFactor N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold frameScaleFactor
        push_cast
        ring
      rw [e]
    have hTotalSumSort : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) ≤ 6 * (d : ℝ) * N * J :=
      (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le hTotalSum
    have h1 := hRescale N d (frameScaleFactor N t) (frameSeriesShift N q t) (frameOverheadParam N q)
      (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) hScaleFactor (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by positivity) hJ0 (fun P => hlg P.1) hΔ hTotalSumSort
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((frameSeriesShift N q t : ℝ) *
          (((∑ i, scaledPlaceExp (frameScaleFactor N t) (a P.1) i : ℕ) : ℝ) - 1) - frameOverheadParam N q) *
          (placeScaleDivisor (frameScaleFactor N t) (a P.1) : ℝ) *
          Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((frameSeriesShift N q t : ℝ) *
          (((∑ i, scaledPlaceExp (frameScaleFactor N t) (a v) i : ℕ) : ℝ) - 1) - frameOverheadParam N q) *
          (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((frameSeriesShift N q t : ℝ) *
        (((∑ i, scaledPlaceExp (frameScaleFactor N t) (a v) i : ℕ) : ℝ) - 1) - frameOverheadParam N q) *
        (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : finitePlaceExcessSum T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      unfold finitePlaceExcessSum
      refine Finset.sum_congr rfl fun v hvMem => ?_
      have h2 := hGe2 v hvMem
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hWeightCast : ∀ v, (frameUnitPower N q t (finitePlaceGroupIndex N q t hN1 fF a v) : ℝ) =
        max 0 ((frameSeriesShift N q t : ℝ) *
          (((∑ i, scaledPlaceExp (frameScaleFactor N t) (a v) i : ℕ) : ℝ) - 1) -
          frameOverheadParam N q) := fun v =>
      nat_cast_mul_sub_sub_eq_max_zero (frameSeriesShift N q t)
        (∑ i, scaledPlaceExp (frameScaleFactor N t) (a v) i) (frameOverheadParam N q)
    have hPowerGroupSum : ∑ g, (frameUnitPower N q t g : ℝ) *
          Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) =
        ∑ v ∈ T, max 0 ((frameSeriesShift N q t : ℝ) *
          (((∑ i, scaledPlaceExp (frameScaleFactor N t) (a v) i : ℕ) : ℝ) - 1) - frameOverheadParam N q) *
          (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (frameUnitPower N q t g : ℝ) *
            Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) =
            ∑ g, ∑ v ∈ T.filter (fun v => finitePlaceGroupIndex N q t hN1 fF a v = g),
              (frameUnitPower N q t (finitePlaceGroupIndex N q t hN1 fF a v) : ℝ) *
                (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hGroupLog g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hvMem => ?_
            rw [(Finset.mem_filter.mp hvMem).2]
            ring
        _ = ∑ v ∈ T, (frameUnitPower N q t (finitePlaceGroupIndex N q t hN1 fF a v) : ℝ) *
              (placeScaleDivisor (frameScaleFactor N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
            Finset.sum_fiberwise T (finitePlaceGroupIndex N q t hN1 fF a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [hWeightCast v]
    have hLogGroupLeNorm : ∑ g, (frameUnitPower N q t g : ℝ) *
          Real.log (Ideal.absNorm (finitePlaceGroupIdeal N q t hN1 T fF a g)) ≤
        ∑ g, (frameUnitPower N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u' g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (hGroupNormPos g) (le_mul_of_one_le_right (hGroupNormPos g).le (hmNorm1 g))
    have hDivEq : (frameSeriesShift N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 =
        frameSeriesShift N q t * d * J / (4 * ((t : ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨u', fun x => y' x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { mNeZero := hMPos.ne'
      mHeight := hMHeightBound
      uNeZero := huNe
      scaledFormEq := fun g i b => hy' g i b
      bezoutEq := by
        have h := hBezoutEq
        push_cast at h
        exact h
      uHeight := huHeightBound
      yPrimeHeight := fun x => hyPrimeBound x.1 x.2.1 x.2.2
      coeffHeight := hABoundJ
      normSumLower := hNormSumLower }

/-! ## Explicit Binary Bounds and Cutoff Upper Bound (`P.M64457`) -/

section BinaryExponentHelpers

variable {x y a b : ℕ}

private theorem mul_le_two_pow' (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm

private theorem pow_le_two_pow' (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm

private theorem raise_exponent' (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)

private theorem add_le_two_pow' (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := raise_exponent' h' hab
  rw [pow_succ]
  omega

private theorem succ_le_two_pow' (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_two_pow' h (b := 0) le_rfl (Nat.zero_le a)

private theorem add_two_pow_sum_le (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  add_le_two_pow' (raise_exponent' h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)

private theorem self_le_two_pow' (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

end BinaryExponentHelpers

-- Project 11 · P.M64457 · lines 30–51
def unitFormLogScale (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (frameSeriesShift N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def unitFormVarCubeBound (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def unitFormDepthScale (N q d t u : ℕ) : ℕ :=
  1024 * (unitFormLogScale N q d t u * (d + 1)) * unitFormVarCubeBound N q

def unitFormFinalExponent (N q d t u : ℕ) : ℕ :=
  2 ^ 86 * (unitFormDepthScale N q d t u ^ 7 * (auxWittDepth N q t + 1) ^ 3)

structure UnitFormBinaryBounds (N q d t u z : ℕ) : Prop where
  z_ge : 64 ≤ z
  n_le_depth : N ≤ auxWittDepth N q t + 1
  n_le : N ≤ 2 ^ z
  q_le : q ≤ 2 ^ z
  d_succ_le : d + 1 ≤ 2 ^ z
  t_le : t ≤ 2 ^ z
  u_le : u ≤ 2 ^ z
  l_le : frameSeriesShift N q t ≤ 2 ^ z
  s_le : frameOverheadParam N q ≤ 2 ^ z
  r_le : auxPowerParam N q t ≤ 2 ^ (2 * z)
  order : auxWittDepth N q t + 1 ≤ 2 ^ (2 * z)
  types : auxUnitIndexCard N q t ≤ 2 ^ (2 * z)

section ExplicitCutoffBounds

variable {N q d t u z P : ℕ}

-- Project 11 · P.M64457 · lines 55–226
theorem auxWittDepth_succ_eq (hN : 1 ≤ N) :
    auxWittDepth N q t + 1 = auxXParam N t ^ 2 * (2 * frameLogParam N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold auxXParam; positivity) (by unfold frameLogParam; omega))

theorem unitFormBinaryBounds_of_logScale (hN : 1 ≤ N) :
    UnitFormBinaryBounds N q d t u (unitFormLogScale N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : frameLogParam N q + 4 ≤ frameOverheadParam N q := by unfold frameOverheadParam; omega
  have hX : auxXParam N t ≤ frameSeriesShift N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ auxXParam N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ auxXParam N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * frameOverheadParam N q ≤ frameSeriesShift N q t :=
    le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (frameSeriesShift N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (auxWittDepth_succ_eq (q := q) (t := t) hN).trans_le
    (mul_le_two_pow' (pow_le_two_pow' (hX.trans hl) 2) ((show 2 * frameLogParam N q ≤ _ by omega).trans hl))
  have hr : auxPowerParam N q t ≤ auxXParam N t * (auxWittDepth N q t + 1) := by
    rw [auxPowerParam, auxXParam, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ frameSeriesShift N q t by omega).trans hl
  unfold unitFormLogScale
  refine ⟨by omega, ?_, raise_exponent' hN' (by omega), raise_exponent' hq (by omega),
    raise_exponent' (log _) (by omega), raise_exponent' ((show t ≤ _ by omega).trans hl) (by omega),
    raise_exponent' (Nat.le_of_succ_le (log (u + 1))) (by omega),
    raise_exponent' hl (by omega), raise_exponent' ((show frameOverheadParam N q ≤ _ by omega).trans hl) (by omega),
    raise_exponent' (hr.trans (mul_le_two_pow' (hX.trans hl) hm)) (by omega), raise_exponent' hm (by omega),
    raise_exponent' (mul_le_two_pow' hq hN') (by omega)⟩
  rw [auxWittDepth_succ_eq hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold frameLogParam; omega))

theorem auxStageWeight_add_le {V : ℕ} (hV : auxMinorDegreeBound N q d t + 2 + auxStageWeightGap N q d t u ≤ V) :
    ∀ j, auxStageWeight N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [auxStageWeight]
  | 1 => by
    have := Nat.mul_le_mul_left d (show auxMinorDegreeBound N q d t ≤ V by omega)
    rw [auxStageWeight]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (auxStageWeight_add_le hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1)
      (show 4 * (auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t) + 2 +
          auxStageWeightGap N q d t u ≤ 4 * (auxStageWeight N q d t u (j + 1) + V) by omega)
    rw [auxStageWeight, pow_succ', mul_assoc]
    nlinarith

theorem UnitFormBinaryBounds.cutoff_le (h : UnitFormBinaryBounds N q d t u z)
    (hP : 1024 * (z * (d + 1)) ≤ P) :
    auxPrimeCutoff N q d t u ≤ 2 ^ (2 ^ 9 * (P * (auxWittDepth N q t + 1))) ∧
      BranchA1.unitFormExplicitWitnessCutoff N q d t u ≤ 2 ^ (P * (auxWittDepth N q t + 1)) := by
  obtain ⟨hz, hnLeDepth, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : frameHeightScale N q d t ≤ 2 ^ (6 * z) := raise_exponent'
    (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 2) hd)
      (pow_le_two_pow' hN 2)) (add_two_pow_sum_le hl hs)) (self_le_two_pow' 1)) (by omega)
  have hT : auxInitialExponent N q d t ≤ 2 ^ (13 * z) := raise_exponent'
    (add_two_pow_sum_le (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow'
      (add_two_pow_sum_le (mul_le_two_pow' (self_le_two_pow' 4) hm) (self_le_two_pow' 4))
      (add_two_pow_sum_le hm (self_le_two_pow' 1))) (add_two_pow_sum_le hr (self_le_two_pow' 1)))
      (mul_le_two_pow' (self_le_two_pow' 8) ha)) (self_le_two_pow' 5)) (by omega)
  have he : auxScaleExponent N q d t ≤ 2 ^ (7 * z) := raise_exponent'
    (mul_le_two_pow' hd (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow'
      (add_two_pow_sum_le hm (self_le_two_pow' 1)) hN) (add_two_pow_sum_le hl hs)) (self_le_two_pow' 1)))
    (by omega)
  have hg : auxTotalShiftBound N q t ≤ 2 ^ (4 * z) := raise_exponent'
    (mul_le_two_pow' (mul_le_two_pow' hl hN) hr) (by omega)
  generalize hn : auxWittDepth N q t + 1 = n at hnLeDepth ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
    (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := raise_exponent' ((Nat.factorial_le_pow N).trans (pow_le_two_pow' hN N))
      (Nat.mul_le_mul_left z hnLeDepth)
    exact raise_exponent'
      (mul_le_two_pow' (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le hg hr)
        (mul_le_two_pow' he hd)) hd) (self_le_two_pow' 4))
        (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
          (mul_le_two_pow' (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 8) (add_two_pow_sum_le hN (self_le_two_pow' 1)))
            (add_two_pow_sum_le he (self_le_two_pow' 1)))
            (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
              (add_two_pow_sum_le (add_two_pow_sum_le (mul_le_two_pow' (self_le_two_pow' 16)
                (pow_le_two_pow' (add_two_pow_sum_le hd (self_le_two_pow' 1)) 2))
                (mul_le_two_pow' (add_two_pow_sum_le hd (self_le_two_pow' 1)) (pow_le_two_pow' hN 2)))
                (mul_le_two_pow' (add_two_pow_sum_le hd (self_le_two_pow' 1)) hN))
                (mul_le_two_pow' (self_le_two_pow' 2) hN)) hd) (self_le_two_pow' 3)))
          (add_two_pow_sum_le (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 16)
            (pow_le_two_pow' (add_two_pow_sum_le hd (self_le_two_pow' 1)) 2))
            (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
              (add_two_pow_sum_le (add_two_pow_sum_le (self_le_two_pow' 2) (mul_le_two_pow' hy hd))
                (mul_le_two_pow' (mul_le_two_pow' (add_two_pow_sum_le hd (self_le_two_pow' 2)) hg) hy))
                (mul_le_two_pow' (mul_le_two_pow' hg hy) hd)) hy)
              (mul_le_two_pow' (mul_le_two_pow' hr hy) hd)) (mul_le_two_pow' hr hd))) hN) (self_le_two_pow' 1)))
          (add_two_pow_sum_le (mul_le_two_pow' (self_le_two_pow' 2) hw)
            (mul_le_two_pow' (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 64)
              (pow_le_two_pow' (add_two_pow_sum_le hd (self_le_two_pow' 1)) 3))
              (add_two_pow_sum_le hu (self_le_two_pow' 1))) hN)))
          (self_le_two_pow' 1))) (by omega)
  have hD : auxPolyDegreeBound N q d t ≤ 2 ^ (17 * z) := raise_exponent'
    (mul_le_two_pow' (mul_le_two_pow' hN (add_two_pow_sum_le hl hs)) hT) (by omega)
  have hw : (auxPolyDegreeBound N q d t + 2 * auxWittDepth N q t + 4) ^ (4 * auxWittDepth N q t + 2) ≤
      2 ^ (80 * (z * n)) :=
    raise_exponent' (pow_le_two_pow' (raise_exponent' (b := 20 * z)
      (add_two_pow_sum_le (add_two_pow_sum_le hD (mul_le_two_pow' (self_le_two_pow' 2) hm))
        (self_le_two_pow' 4)) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : auxMinorDegreeBound N q d t ≤ 2 ^ (100 * (z * n)) := raise_exponent'
    (add_two_pow_sum_le hw (mul_le_two_pow' (add_two_pow_sum_le hm (self_le_two_pow' 1)) hD)) (by omega)
  have hc : auxStageWeightGap N q d t u ≤ 2 ^ (150 * (z * n)) := raise_exponent'
    (mul_le_two_pow' (mul_le_two_pow' (mul_le_two_pow' hd hN) (add_two_pow_sum_le hu (self_le_two_pow' 1)))
      (add_two_pow_sum_le (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 2) hT)
        (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 2) ha) he)
          (mul_le_two_pow' (self_le_two_pow' 2) ha))) hT)
        (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 2) hκ) hN))) (by omega)
  have hE : auxStageWeight N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
      (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact raise_exponent' (((Nat.le_add_right _ _).trans (auxStageWeight_add_le le_rfl (d + 1))).trans
      (mul_le_two_pow' (pow_le_two_pow' (mul_le_two_pow' (show 4 ≤ 2 ^ 2 by norm_num) hd') _)
        (add_two_pow_sum_le (add_two_pow_sum_le hκ (self_le_two_pow' 2)) hc))) (by omega)
  have hStageMono := (BranchA1.monotone_auxStageWeight N q d t u (Nat.le_succ d)).trans hE
  have hG : auxStageExponentNext N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := raise_exponent'
    (add_two_pow_sum_le (add_two_pow_sum_le (mul_le_two_pow' (self_le_two_pow' 4)
      (add_two_pow_sum_le hStageMono hκ)) (self_le_two_pow' 2)) hc) (by omega)
  replace hw : auxLargeWeightBound N q d t ≤ 2 ^ (30 * z) := raise_exponent'
    (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
      (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 4) ha) he)
      (mul_le_two_pow' (self_le_two_pow' 4) ha))
      (mul_le_two_pow' (mul_le_two_pow' hg hy)
        (add_two_pow_sum_le (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 8) hd) hN)
          (self_le_two_pow' 8))))
      (mul_le_two_pow' (self_le_two_pow' 4) hN)) (self_le_two_pow' 4)) (by omega)
  exact raise_exponent'
    (pow_le_two_pow' (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
      (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
      (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
      (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le (add_two_pow_sum_le
      (add_two_pow_sum_le (add_two_pow_sum_le hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
      hE) hG) hw) hy) (self_le_two_pow' 10)) 8) (by omega)

theorem unitFormLogScale_mul_le_depthScale :
    1024 * (unitFormLogScale N q d t u * (d + 1)) ≤ unitFormDepthScale N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem card_elimVar_mul_finrank_le (hN : 1 ≤ N) :
    Fintype.card (ElimVar N q d) * d ≤ 2 ^ 15 * unitFormDepthScale N q d t u ^ 3 := by
  have e : Fintype.card (ElimVar N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
      Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ unitFormVarCubeBound N q ^ 3 :=
    (raise_exponent' (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * unitFormVarCubeBound N q ≤ unitFormDepthScale N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold unitFormLogScale; omega)).trans
      (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * unitFormVarCubeBound N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * unitFormVarCubeBound N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem unitFormDepthScale_mul_le (_hN : 1 ≤ N) :
    unitFormLogScale N q d t u * 1024 ≤ unitFormDepthScale N q d t u * (auxWittDepth N q t + 1) ∧
      unitFormDepthScale N q d t u * (auxWittDepth N q t + 1) ≤
        unitFormDepthScale N q d t u ^ 7 * (auxWittDepth N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      unitFormLogScale_mul_le_depthScale).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem heightEnvelope_unitFormCutoff_le (hN : 1 ≤ N) :
    (heightEnvelope explicitGrowth (Fintype.card (ElimVar N q d) * d) (d + 1) (auxWittDepth N q t + 1)
        (BranchA1.nfPrimeShift (5 * auxPrimeCutoff N q d t u ^ 2)) + 1) *
        BranchA1.nfPrimeShift (5 * auxPrimeCutoff N q d t u ^ 2) ≤
      2 ^ unitFormFinalExponent N q d t u := by
  have h := unitFormBinaryBounds_of_logScale (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.z_ge
  have hP := unitFormLogScale_mul_le_depthScale (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : unitFormLogScale N q d t u ≤ unitFormLogScale N q d t u * (d + 1) :=
    Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ unitFormLogScale N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := unitFormDepthScale_mul_le (q := q) (d := d) (t := t) (u := u) hN
  have hk := raise_exponent' (b := 2 ^ 17 * (unitFormDepthScale N q d t u * (auxWittDepth N q t + 1)))
    (BranchA1.nfPrimeShift_le_two_pow (by omega)
      (mul_le_two_pow' (show 5 ≤ 2 ^ 3 by norm_num) (pow_le_two_pow' (h.cutoff_le hP).1 2))) (by omega)
  have hB := BranchA1.heightEnvelope_explicitGrowth_le (s := d + 1) (by omega) (by omega)
    (card_elimVar_mul_finrank_le hN) (Nat.succ_pos _)
    (raise_exponent' (mul_le_two_pow' (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine raise_exponent' (mul_le_two_pow' (succ_le_two_pow' hB) hk) ?_
  rw [unitFormFinalExponent, mul_assoc (_ ^ 7), ← pow_succ]
  generalize unitFormDepthScale N q d t u ^ 7 * (auxWittDepth N q t + 1) ^ 3 = w at s₂ ⊢
  omega

-- Project 11 · P.M64457 · lines 228–284
theorem unitFormFinalExponent_le {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    unitFormFinalExponent N (R ^ n) d t' u ≤
      2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
        ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := pow_le_two_pow' (self_le_two_pow' R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : frameLogParam N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (mul_le_two_pow' (mul_le_two_pow' (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_two_pow' hR)) hN)
    unfold frameLogParam
    omega
  have hρ := self_le_two_pow' (n + R + 1)
  have hb' := hb.trans (pow_le_two_pow' hρ 2)
  have ht' := ht.trans (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 4) hρ)
    (mul_le_two_pow' (pow_le_two_pow' (self_le_two_pow' n) 2) ht₀))
  have hl := log (x := frameSeriesShift N (R ^ n) t') (mul_le_two_pow'
    (mul_le_two_pow' (mul_le_two_pow' (show 16 ≤ 2 ^ 4 by norm_num) hN)
      (add_two_pow_sum_le (add_two_pow_sum_le hb'
        (mul_le_two_pow' (self_le_two_pow' 2)
          (add_two_pow_sum_le (add_two_pow_sum_le hN (mul_le_two_pow' (succ_le_two_pow' hb') hN)) hb')))
        (self_le_two_pow' 4))) ht')
  have hu' := log (succ_le_two_pow' (hu.trans (mul_le_two_pow' (mul_le_two_pow'
    (mul_le_two_pow' (mul_le_two_pow' (self_le_two_pow' 2) hR)
      (pow_le_two_pow' (self_le_two_pow' n) 2)) hρ) ht₀)))
  have hY : unitFormVarCubeBound N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) :=
          raise_exponent' (pow_le_two_pow' le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
            (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (succ_le_two_pow' hR)
  have hd' := log hd
  have hnLe : n ≤ n + R + 1 := by omega
  rw [unitFormFinalExponent, unitFormDepthScale, unitFormLogScale, auxWittDepth_succ_eq h₁, auxXParam]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : unitFormVarCubeBound N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
      (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (unitFormVarCubeBound _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t + 1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end ExplicitCutoffBounds

end EffectiveSubspaceReading
