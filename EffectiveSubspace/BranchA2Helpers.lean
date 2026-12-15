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
# Effective Subspace Branch A2 Helpers

Reading edition of project 11 helper modules in topological order:
- `P.M70668` (lines 15–336): multi-unit polynomial coefficient house bounds and prime cutoff
  (`multiUnitCoeffBound`, `polyHouseNorm_multiUnitSystem_le`, `two_mul_multiUnitCoeffBound_le_exp`,
  `framePrimeCutoffBase`, `framePrimeCutoff_eq_pow_eight`, `framePrimeCutoffBase_lower_bounds`,
  `twenty_mul_framePrimeCutoffBase_pow_four_le`)
- `P.M47068` (lines 11–72): multi-unit auxiliary point assignment setup (`multiUnitFrameSel`,
  `multiUnitPlaceWeight`, `multiUnitWitnessMap`, `eval_multiUnitMinorDetPoly`)
- `P.M71633` (lines 15–306): single-unit relation coefficient house bounds and prime cutoff
  (`unitFormCoeffBound`, `polyHouseNorm_unitFormSystem_le`, `two_mul_unitFormCoeffBound_le_exp`,
  `auxPrimeCutoffBase`, `auxPrimeCutoff_eq_pow_eight`, `auxPrimeCutoffBase_lower_bounds`,
  `twenty_mul_auxPrimeCutoffBase_pow_four_le`)
- `P.M97086` (lines 11–390): single-unit arithmetic evaluation and height bounds
  (`unitFormFrameSel`, `unitFormPlaceWeight`, `unitFormWitnessMap`, `eval_minorDetPoly`,
  `eval_unitFormSystem_eq_zero`, `auxVarWeight_le_auxPrimeCutoff`,
  `ringIntLogHouse_unitFormWitnessMap_le`, `ringIntLogHouse_matrixDet_le`)
- `P.M74175` (lines 9–12): uniform existential prime selection specification
  (`UniformPrimeSelectionExists`)
- `P.M81623` (lines 10–84): rescaled Witt prime selection (`PrimeSelectionWithDeg`,
  `nullFiltration_mono_scale`, `primeSelectionWithDeg_of_quad`)
-/

open scoped BigOperators
open MvPolynomial NumberField
open RationalAbcReading RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading.BranchA2

/-! ## Shared Polynomial House Norm Helpers (`P.M70668` / `P.M71633`) -/

section PolyHouseHelpers

variable {F : Type} [Field F] [NumberField F] {σ : Type}

-- Project 11 · P.M70668 · lines 15–38 · P.M71633 · lines 15–38
theorem polyHouseNorm_mul_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : polyHouseNorm p ≤ a)
    (hq : polyHouseNorm q ≤ b) : polyHouseNorm (p * q) ≤ a * b :=
  (polyHouseNorm_mul_le p q).trans (mul_le_mul hp hq (polyHouseNorm_nonneg q) ((polyHouseNorm_nonneg p).trans hp))

theorem polyHouseNorm_add_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : polyHouseNorm p ≤ a)
    (hq : polyHouseNorm q ≤ b) : polyHouseNorm (p + q) ≤ a + b :=
  (polyHouseNorm_add_le p q).trans (add_le_add hp hq)

theorem polyHouseNorm_sub_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : polyHouseNorm p ≤ a)
    (hq : polyHouseNorm q ≤ b) : polyHouseNorm (p - q) ≤ a + b :=
  (polyHouseNorm_sub_le p q).trans (add_le_add hp hq)

theorem polyHouseNorm_pow_le_of_le {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : polyHouseNorm p ≤ a) (n : ℕ) :
    polyHouseNorm (p ^ n) ≤ a ^ n :=
  (polyHouseNorm_pow_le p n).trans (pow_le_pow_left₀ (polyHouseNorm_nonneg p) hp n)

theorem polyHouseNorm_X_pow_le_one (v : σ) (n : ℕ) : polyHouseNorm ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (polyHouseNorm_pow_le_of_le (polyHouseNorm_X_le v) n).trans (by rw [one_pow])

theorem polyHouseNorm_C_intCast_le (M : ℤ) :
    polyHouseNorm (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤ Real.exp (integerLogHeight M) := by
  rw [polyHouseNorm_C]
  exact house_intCast_le_exp_integerLogHeight M

end PolyHouseHelpers

/-! ## Multi-Unit Presentation Coefficient House Bounds (`P.M70668`) -/

section MultiUnitCoeffBounds

variable {F : Type} [Field F] [NumberField F] {N q d r₁ : ℕ}

-- Project 11 · P.M70668 · lines 56–88
private theorem polyHouseNorm_multiUnitLinearFormPoly_le (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    polyHouseNorm (multiUnitLinearFormPoly (𝓞 F) B f i b : MvPolynomial (MultiUnitElimVar N q d r₁) (𝓞 F)) ≤
      N * matrixEntryHouse B := by
  unfold multiUnitLinearFormPoly
  refine (polyHouseNorm_sum_le _ _).trans ?_
  calc ∑ j : Fin N, polyHouseNorm (C (B f i j) * X (MultiUnitElimVar.y b j) :
          MvPolynomial (MultiUnitElimVar N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixEntryHouse B * 1 := Finset.sum_le_sum fun j _ =>
        polyHouseNorm_mul_le_of_le (by rw [polyHouseNorm_C]; exact house_matrixEntry_le B f i j)
          (polyHouseNorm_X_le _)
    _ = N * matrixEntryHouse B := by simp

private theorem polyHouseNorm_multiUnitMinorDetPoly_le (j : Fin N) :
    polyHouseNorm (multiUnitMinorDetPoly (𝓞 F) j : MvPolynomial (MultiUnitElimVar N q d r₁) (𝓞 F)) ≤
      (N - 1).factorial := by
  unfold multiUnitMinorDetPoly
  have h1 : polyHouseNorm ((-1 : MvPolynomial (MultiUnitElimVar N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (polyHouseNorm_pow_le_of_le (a := 1) (by rw [polyHouseNorm_neg]; exact polyHouseNorm_one_le) _).trans
      (by rw [one_pow])
  have h2 := polyHouseNorm_det_le (Matrix.of fun b i : Fin (N - 1) =>
    (X (MultiUnitElimVar.y b (skipIndex j i)) : MvPolynomial (MultiUnitElimVar N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact polyHouseNorm_X_le _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := polyHouseNorm_mul_le_of_le h1 h2
    _ = _ := one_mul _

private theorem polyHouseNorm_multiUnitOtherProd_le (G : UnitExponentIndex N q r₁ → ℕ)
    (g : UnitExponentIndex N q r₁) :
    polyHouseNorm (X (MultiUnitElimVar.coprimeCoeff g) * multiUnitOtherProdPoly (𝓞 F) G g :
        MvPolynomial (MultiUnitElimVar N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold multiUnitOtherProdPoly
  calc _ ≤ 1 * 1 := polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le _)
        ((polyHouseNorm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => polyHouseNorm_nonneg _)
          (fun g' _ => polyHouseNorm_X_pow_le_one _ _)))
    _ = 1 := one_mul 1

-- Project 11 · P.M70668 · lines 90–310
def multiUnitCoeffBound (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) * ((frameUnitIndexCard N q t : ℝ) + 1) *
    matrixEntryHouse B * Real.exp (integerLogHeight M) ^ (frameMaxExponent N t + frameTotalShiftBound N q t) *
    Real.exp (integerLogHeight M₀)

theorem polyHouseNorm_multiUnitSystem_le {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (hsLe : s ≤ d) (j₁ j₂ : Fin N)
    (x : MultiUnitElimEqIdx N q d (frameMaxExponent N t)) :
    polyHouseNorm (multiUnitSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x) ≤
      2 * multiUnitCoeffBound N q d t B M M₀ := by
  have hH : 1 ≤ matrixEntryHouse B := one_le_matrixEntryHouse B
  have hExpM : 1 ≤ Real.exp (integerLogHeight M) := Real.one_le_exp (integerLogHeight_nonneg M)
  have hExpM0 : 1 ≤ Real.exp (integerLogHeight M₀) := Real.one_le_exp (integerLogHeight_nonneg M₀)
  have hFact1 : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hNFact : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hFact2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) hNFact
  have hPredFact : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) := one_le_pow₀ (by linarith)
  have hDPow : (d : ℝ) ^ frameScaleExponent N q d t ≤ ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) :=
    (pow_le_pow_left₀ hd0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hsPow : (s : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) :=
    (by have : (s : ℝ) ≤ d := by exact_mod_cast hsLe
        linarith : (s : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hCard0 : (0 : ℝ) ≤ frameUnitIndexCard N q t := Nat.cast_nonneg _
  have hCard1 : (1 : ℝ) ≤ (frameUnitIndexCard N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (integerLogHeight M) ^ frameMaxExponent N t ≤
      Real.exp (integerLogHeight M) ^ (frameMaxExponent N t + frameTotalShiftBound N q t) :=
    pow_le_pow_right₀ hExpM (Nat.le_add_right _ _)
  have hMg : Real.exp (integerLogHeight M) ^ frameTotalShiftBound N q t ≤
      Real.exp (integerLogHeight M) ^ (frameMaxExponent N t + frameTotalShiftBound N q t) :=
    pow_le_pow_right₀ hExpM (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (integerLogHeight M) ^ (frameMaxExponent N t + frameTotalShiftBound N q t) :=
    one_le_pow₀ hExpM
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) →
      a₃ ≤ (frameUnitIndexCard N q t : ℝ) + 1 → a₄ ≤ matrixEntryHouse B →
      a₅ ≤ Real.exp (integerLogHeight M) ^ (frameMaxExponent N t + frameTotalShiftBound N q t) →
      a₆ ≤ Real.exp (integerLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ multiUnitCoeffBound N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ k₅ k₆
    unfold multiUnitCoeffBound
    gcongr
  have hP1 : 1 ≤ multiUnitCoeffBound N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
      hFact1 hD1 hCard1 hH hM1 hExpM0
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show polyHouseNorm (X (MultiUnitElimVar.scaledCoord ρ i b) -
        X (MultiUnitElimVar.scale ρ) * multiUnitLinearFormPoly (𝓞 F) B (frameSel ρ) i b :
        MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
    have hb := polyHouseNorm_sub_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.scaledCoord ρ i b :
        MultiUnitElimVar N q d (frameMaxExponent N t)))
      (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.scale ρ :
        MultiUnitElimVar N q d (frameMaxExponent N t)))
        (polyHouseNorm_multiUnitLinearFormPoly_le (d := d) (r₁ := frameMaxExponent N t) B (frameSel ρ) i b))
    have := hP N 1 1 (matrixEntryHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
      zero_le_one zero_le_one hNFact hD1 hCard1 le_rfl hM1 hExpM0
    exact hb.trans (by nlinarith)
  · show polyHouseNorm (X (MultiUnitElimVar.scaledScalar ρ) -
        X (MultiUnitElimVar.scale ρ) * X MultiUnitElimVar.baseScale :
        MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
    have hb := polyHouseNorm_sub_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.scaledScalar ρ :
        MultiUnitElimVar N q d (frameMaxExponent N t)))
      (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.scale ρ :
        MultiUnitElimVar N q d (frameMaxExponent N t)))
        (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.baseScale :
          MultiUnitElimVar N q d (frameMaxExponent N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show polyHouseNorm (X MultiUnitElimVar.powScale -
          (∑ ρ : Fin d, X (MultiUnitElimVar.scale ρ)) ^ frameScaleExponent N q d t * X MultiUnitElimVar.baseScale :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
      have hs : polyHouseNorm (∑ ρ : Fin d, X (MultiUnitElimVar.scale ρ) :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ d :=
        (polyHouseNorm_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => polyHouseNorm_X_le _).trans (by simp))
      have hb := polyHouseNorm_sub_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.powScale :
          MultiUnitElimVar N q d (frameMaxExponent N t)))
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_pow_le_of_le hs (frameScaleExponent N q d t))
          (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.baseScale :
            MultiUnitElimVar N q d (frameMaxExponent N t))))
      have := hP 1 ((d : ℝ) ^ frameScaleExponent N q d t) 1 1 1 1 zero_le_one (pow_nonneg hd0 _)
        zero_le_one zero_le_one zero_le_one zero_le_one hFact1 hDPow hCard1 hH hM1 hExpM0
      exact hb.trans (by nlinarith)
    · show polyHouseNorm (X MultiUnitElimVar.prodScale - X MultiUnitElimVar.powScale *
          ∏ g : UnitExponentIndex N q (frameMaxExponent N t),
            X (MultiUnitElimVar.unitDenom g) ^ frameUnitPower N q t g :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
      have hp : polyHouseNorm (∏ g : UnitExponentIndex N q (frameMaxExponent N t),
          X (MultiUnitElimVar.unitDenom g) ^ frameUnitPower N q t g :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ 1 :=
        (polyHouseNorm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => polyHouseNorm_nonneg _)
          (fun g _ => polyHouseNorm_X_pow_le_one _ _))
      have hb := polyHouseNorm_sub_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.prodScale :
          MultiUnitElimVar N q d (frameMaxExponent N t)))
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.powScale :
          MultiUnitElimVar N q d (frameMaxExponent N t))) hp)
      exact hb.trans (by nlinarith)
  · show polyHouseNorm (C (M : 𝓞 F) ^ frameMaxExponent N t *
        multiUnitLinearFormPoly (𝓞 F) B g.1 i b -
        X (MultiUnitElimVar.unitDenom g) ^ (g.2 i : ℕ) * X (MultiUnitElimVar.unitCoord g i b) :
        MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
    have hb := polyHouseNorm_sub_le_of_le
      (polyHouseNorm_mul_le_of_le (polyHouseNorm_pow_le_of_le
        (polyHouseNorm_C_intCast_le (σ := MultiUnitElimVar N q d (frameMaxExponent N t)) M) (frameMaxExponent N t))
        (polyHouseNorm_multiUnitLinearFormPoly_le (d := d) (r₁ := frameMaxExponent N t) B g.1 i b))
      (polyHouseNorm_mul_le_of_le
        (polyHouseNorm_X_pow_le_one (F := F) (MultiUnitElimVar.unitDenom g :
          MultiUnitElimVar N q d (frameMaxExponent N t)) (g.2 i : ℕ))
        (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.unitCoord g i b :
          MultiUnitElimVar N q d (frameMaxExponent N t))))
    have := hP N 1 1 (matrixEntryHouse B) (Real.exp (integerLogHeight M) ^ frameMaxExponent N t) 1
      (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith) (pow_nonneg (Real.exp_pos _).le _)
      zero_le_one hNFact hD1 hCard1 le_rfl hMr hExpM0
    have e : Real.exp (integerLogHeight M) ^ frameMaxExponent N t * (N * matrixEntryHouse B) =
        (N : ℝ) * 1 * 1 * matrixEntryHouse B * Real.exp (integerLogHeight M) ^ frameMaxExponent N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show polyHouseNorm ((∑ g : UnitExponentIndex N q (frameMaxExponent N t),
          X (MultiUnitElimVar.coprimeCoeff g) * multiUnitOtherProdPoly (𝓞 F) (frameUnitPower N q t) g) -
          C (M : 𝓞 F) ^ frameTotalShiftBound N q t :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
      have hs : polyHouseNorm (∑ g : UnitExponentIndex N q (frameMaxExponent N t),
          X (MultiUnitElimVar.coprimeCoeff g) * multiUnitOtherProdPoly (𝓞 F) (frameUnitPower N q t) g :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ frameUnitIndexCard N q t :=
        (polyHouseNorm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ =>
            polyHouseNorm_multiUnitOtherProd_le _ _).trans
          (by simp [frameUnitIndexCard, UnitExponentIndex, Fintype.card_prod]))
      have hb := polyHouseNorm_sub_le_of_le hs (polyHouseNorm_pow_le_of_le
        (polyHouseNorm_C_intCast_le (σ := MultiUnitElimVar N q d (frameMaxExponent N t)) M)
        (frameTotalShiftBound N q t))
      have h1 := hP 1 1 (frameUnitIndexCard N q t) 1 1 1 zero_le_one zero_le_one hCard0 zero_le_one
        zero_le_one zero_le_one hFact1 hD1 (by linarith) hH hM1 hExpM0
      have h2 := hP 1 1 1 1 (Real.exp (integerLogHeight M) ^ frameTotalShiftBound N q t) 1
        zero_le_one zero_le_one zero_le_one zero_le_one (pow_nonneg (Real.exp_pos _).le _) zero_le_one
        hFact1 hD1 hCard1 hH hMg hExpM0
      exact hb.trans (by nlinarith)
    · show polyHouseNorm (C (M₀ : 𝓞 F) * multiUnitMinorDetPoly (𝓞 F) j₁ -
          X MultiUnitElimVar.gcdVal * X MultiUnitElimVar.detOne :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_C_intCast_le
          (σ := MultiUnitElimVar N q d (frameMaxExponent N t)) M₀)
          (polyHouseNorm_multiUnitMinorDetPoly_le (F := F) (q := q) (d := d) (r₁ := frameMaxExponent N t) j₁))
        (polyHouseNorm_mul_le_of_le
          (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.gcdVal :
            MultiUnitElimVar N q d (frameMaxExponent N t)))
          (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.detOne :
            MultiUnitElimVar N q d (frameMaxExponent N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (integerLogHeight M₀))
        (Nat.cast_nonneg _) zero_le_one zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le
        hPredFact hD1 hCard1 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show polyHouseNorm (C (M₀ : 𝓞 F) * (multiUnitMinorDetPoly (𝓞 F) j₂ +
          C (s : 𝓞 F) * multiUnitMinorDetPoly (𝓞 F) j₁) -
          X MultiUnitElimVar.gcdVal * X MultiUnitElimVar.detTwo :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
      have hx := polyHouseNorm_add_le_of_le
        (polyHouseNorm_multiUnitMinorDetPoly_le (F := F) (q := q) (d := d) (r₁ := frameMaxExponent N t) j₂)
        (polyHouseNorm_mul_le_of_le
          (p := (C (s : 𝓞 F) : MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)))
          (a := (s : ℝ))
          (by rw [polyHouseNorm_C]; exact house_natCast_le (F := F) s)
          (polyHouseNorm_multiUnitMinorDetPoly_le (F := F) (q := q) (d := d) (r₁ := frameMaxExponent N t) j₁))
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_C_intCast_le
          (σ := MultiUnitElimVar N q d (frameMaxExponent N t)) M₀) hx)
        (polyHouseNorm_mul_le_of_le
          (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.gcdVal :
            MultiUnitElimVar N q d (frameMaxExponent N t)))
          (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.detTwo :
            MultiUnitElimVar N q d (frameMaxExponent N t))))
      have := hP ((N - 1).factorial) ((s : ℝ) + 1) 1 1 1 (Real.exp (integerLogHeight M₀))
        (Nat.cast_nonneg _) (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le
        hPredFact hsPow hCard1 hH hM1 le_rfl
      have e : Real.exp (integerLogHeight M₀) * (((N - 1).factorial : ℝ) + (s : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((s : ℝ) + 1) * 1 * 1 * 1 * Real.exp (integerLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show polyHouseNorm (X MultiUnitElimVar.bezoutOne * X MultiUnitElimVar.detOne +
          X MultiUnitElimVar.bezoutTwo * X MultiUnitElimVar.detTwo - C (M₀ : 𝓞 F) :
          MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) (𝓞 F)) ≤ _
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_add_le_of_le
          (polyHouseNorm_mul_le_of_le
            (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.bezoutOne :
              MultiUnitElimVar N q d (frameMaxExponent N t)))
            (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.detOne :
              MultiUnitElimVar N q d (frameMaxExponent N t))))
          (polyHouseNorm_mul_le_of_le
            (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.bezoutTwo :
              MultiUnitElimVar N q d (frameMaxExponent N t)))
            (polyHouseNorm_X_le (F := F) (MultiUnitElimVar.detTwo :
              MultiUnitElimVar N q d (frameMaxExponent N t)))))
        (polyHouseNorm_C_intCast_le (σ := MultiUnitElimVar N q d (frameMaxExponent N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (integerLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
        zero_le_one (Real.exp_pos _).le hFact2 hD1 hCard1 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem two_mul_multiUnitCoeffBound_le_exp {t : ℕ} (hN : 1 ≤ N)
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) :
    2 * multiUnitCoeffBound N q d t B M M₀ ≤
      Real.exp (1 + (N : ℝ) * N + ((frameScaleExponent N q d t + 1 : ℕ) : ℝ) * d +
        (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * frameMaxExponent N t) +
        Real.log (matrixEntryHouse B) +
        ((frameMaxExponent N t + frameTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M +
        integerLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactExp : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) ≤
      Real.exp (((frameScaleExponent N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ frameLogParam N q := by
    have hqLe : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt hqLe (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (frameUnitIndexCard N q t : ℝ) + 1 ≤
      Real.exp (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * frameMaxExponent N t) := by
    have hr : ((frameMaxExponent N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * frameMaxExponent N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (frameMaxExponent N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((frameMaxExponent N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (frameMaxExponent N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((frameLogParam N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ frameLogParam N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ frameLogParam N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (frameUnitIndexCard N q t : ℝ) = q * ((frameMaxExponent N t : ℝ) + 1) ^ N := by
      unfold frameUnitIndexCard; push_cast; ring
    rw [hn, Real.exp_add]
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((frameMaxExponent N t : ℝ) + 1) ^ N + 1 ≤
          ((q : ℝ) + 1) * ((frameMaxExponent N t : ℝ) + 1) ^ N := by nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : matrixEntryHouse B ≤ Real.exp (Real.log (matrixEntryHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrixEntryHouse B))).ge
  have hB0 : 0 ≤ matrixEntryHouse B := le_trans zero_le_one (one_le_matrixEntryHouse B)
  have hMk : Real.exp (integerLogHeight M) ^ (frameMaxExponent N t + frameTotalShiftBound N q t) =
      Real.exp (((frameMaxExponent N t + frameTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M) :=
    (Real.exp_nat_mul _ _).symm
  unfold multiUnitCoeffBound
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (frameScaleExponent N q d t + 1) *
        ((frameUnitIndexCard N q t : ℝ) + 1) * matrixEntryHouse B *
        Real.exp (((frameMaxExponent N t + frameTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M) *
        Real.exp (integerLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) *
        Real.exp (((frameScaleExponent N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * frameMaxExponent N t) *
        Real.exp (Real.log (matrixEntryHouse B)) *
        Real.exp (((frameMaxExponent N t + frameTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M) *
        Real.exp (integerLogHeight M₀)) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

end MultiUnitCoeffBounds

-- Project 11 · P.M70668 · lines 312–334
def framePrimeCutoffBase (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + frameWittDepth N q t + frameMaxExponent N t + frameHeightScale N q d t +
    frameInitialExponent N q d t + frameScaleExponent N q d t + frameTotalShiftBound N q t +
    framePolyDegreeBound N q d t + frameMinorDegreeBound N q d t + frameStageWeightGap N q d t u +
    frameStageWeight N q d t u (d + 1) + frameStageExponentNext N q d t u (d + 1) +
    frameLargeWeightBound N q d t + frameUnitIndexCard N q t + 10

theorem framePrimeCutoff_eq_pow_eight (N q d t u : ℕ) :
    framePrimeCutoff N q d t u = framePrimeCutoffBase N q d t u ^ 8 := rfl

theorem framePrimeCutoffBase_lower_bounds (N q d t u : ℕ) :
    N ≤ framePrimeCutoffBase N q d t u ∧ q ≤ framePrimeCutoffBase N q d t u ∧
      d ≤ framePrimeCutoffBase N q d t u ∧ frameHeightScale N q d t ≤ framePrimeCutoffBase N q d t u ∧
      frameScaleExponent N q d t ≤ framePrimeCutoffBase N q d t u ∧
      frameLargeWeightBound N q d t ≤ framePrimeCutoffBase N q d t u ∧
      10 ≤ framePrimeCutoffBase N q d t u := by
  unfold framePrimeCutoffBase
  omega

theorem twenty_mul_framePrimeCutoffBase_pow_four_le (N q d t u : ℕ) :
    20 * framePrimeCutoffBase N q d t u ^ 4 ≤ framePrimeCutoff N q d t u := by
  rw [framePrimeCutoff_eq_pow_eight]
  have h := (framePrimeCutoffBase_lower_bounds N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ framePrimeCutoffBase N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * framePrimeCutoffBase N q d t u ^ 4 ≤
        framePrimeCutoffBase N q d t u ^ 4 * framePrimeCutoffBase N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = framePrimeCutoffBase N q d t u ^ 8 := by ring

/-! ## Multi-Unit Auxiliary Point Assignment Setup (`P.M47068`) -/

section MultiUnitSetup

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M47068 · lines 11–72
def multiUnitFrameSel {d q : ℕ} (num : InfinitePlace F → Fin d) (fI : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  fI (Function.invFun num ρ)

open Classical in
def multiUnitPlaceWeight {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) : ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem multiUnitFrameSel_apply {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (fI : InfinitePlace F → Fin q) (w : InfinitePlace F) :
    multiUnitFrameSel num fI (num w) = fI w := by
  unfold multiUnitFrameSel
  rw [Function.leftInverse_invFun hnum w]

theorem multiUnitPlaceWeight_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) :
    multiUnitPlaceWeight num c (num w) i = c w i := by
  unfold multiUnitPlaceWeight
  simp [Function.leftInverse_invFun hnum w]

theorem multiUnitPlaceWeight_eq_zero_of_notMem {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d} (hρ : ρ ∉ Set.range num) (i : Fin N) :
    multiUnitPlaceWeight num c ρ i = 0 := by
  unfold multiUnitPlaceWeight
  simp [hρ]

theorem multiUnitPlaceWeight_bounds {d N : ℕ} (num : InfinitePlace F → Fin d)
    {c : InfinitePlace F → Fin N → ℝ} (hc1 : ∀ w i, c w i ≤ 1)
    (hcFloor : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ multiUnitPlaceWeight num c ρ i ∧ multiUnitPlaceWeight num c ρ i ≤ 1 := by
  unfold multiUnitPlaceWeight
  split_ifs
  · exact ⟨hcFloor _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def multiUnitWitnessMap {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F)
    (u : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F)
    (y' : UnitExponentIndex N q (frameMaxExponent N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : UnitExponentIndex N q (frameMaxExponent N t) → 𝓞 F) (a cc gg s₀ t₀ : 𝓞 F) :
    MultiUnitElimVar N q d (frameMaxExponent N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (frameSel ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => u g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ,
      (∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ * ∏ g, u g ^ frameUnitPower N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_multiUnitMinorDetPoly {N q d r₁ : ℕ} (z : MultiUnitElimVar N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (multiUnitMinorDetPoly (𝓞 F) j) = signedMaximalMinor (fun b i => z (MultiUnitElimVar.y b i)) j := by
  unfold multiUnitMinorDetPoly signedMaximalMinor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end MultiUnitSetup

/-! ## Single-Unit Relation Coefficient House Bounds (`P.M71633`) -/

section UnitFormCoeffBounds

variable {F : Type} [Field F] [NumberField F] {N q d : ℕ}

-- Project 11 · P.M71633 · lines 56–91
private theorem polyHouseNorm_linearFormPoly_le (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    polyHouseNorm (linearFormPoly (𝓞 F) B f i b : MvPolynomial (ElimVar N q d) (𝓞 F)) ≤
      N * matrixEntryHouse B := by
  unfold linearFormPoly
  refine (polyHouseNorm_sum_le _ _).trans ?_
  calc ∑ j : Fin N, polyHouseNorm (C (B f i j) * X (ElimVar.y b j) : MvPolynomial (ElimVar N q d) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixEntryHouse B * 1 := Finset.sum_le_sum fun j _ =>
        polyHouseNorm_mul_le_of_le (by rw [polyHouseNorm_C]; exact house_matrixEntry_le B f i j)
          (polyHouseNorm_X_le _)
    _ = N * matrixEntryHouse B := by simp

private theorem polyHouseNorm_minorDetPoly_le (j : Fin N) :
    polyHouseNorm (minorDetPoly (𝓞 F) j : MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold minorDetPoly
  have h1 : polyHouseNorm ((-1 : MvPolynomial (ElimVar N q d) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (polyHouseNorm_pow_le_of_le (a := 1) (by rw [polyHouseNorm_neg]; exact polyHouseNorm_one_le) _).trans
      (by rw [one_pow])
  have h2 := polyHouseNorm_det_le (Matrix.of fun b i : Fin (N - 1) =>
    (X (ElimVar.y b (skipIndex j i)) : MvPolynomial (ElimVar N q d) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact polyHouseNorm_X_le _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := polyHouseNorm_mul_le_of_le h1 h2
    _ = _ := one_mul _

private theorem polyHouseNorm_prod_unitFormProdPoly_le (G : ℕ) (s : Finset (Fin q)) :
    polyHouseNorm (∏ f ∈ s, unitFormProdPoly (𝓞 F) G f : MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ 1 :=
  (polyHouseNorm_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => polyHouseNorm_nonneg _) fun _ _ =>
    (polyHouseNorm_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => polyHouseNorm_nonneg _) fun _ _ =>
      polyHouseNorm_X_pow_le_one _ _

private theorem polyHouseNorm_unitForm_coprime_otherProd_le (G : ℕ) (g : Fin q) :
    polyHouseNorm (X (ElimVar.coprimeCoeff g) * otherUnitFormProdPoly (𝓞 F) G g :
        MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ 1 :=
  (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le _)
    (polyHouseNorm_prod_unitFormProdPoly_le G _)).trans_eq (one_mul 1)

-- Project 11 · P.M71633 · lines 93–281
def unitFormCoeffBound (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) * ((auxUnitIndexCard N q t : ℝ) + 1) *
    matrixEntryHouse B * Real.exp (integerLogHeight M) ^ (auxPowerParam N q t + auxTotalShiftBound N q t) *
    Real.exp (integerLogHeight M₀)

theorem polyHouseNorm_unitFormSystem_le {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (hsLe : s ≤ d) (j₁ j₂ : Fin N) (x : ElimEqIdx N q d) :
    polyHouseNorm (unitFormSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x) ≤
      2 * unitFormCoeffBound N q d t B M M₀ := by
  have hH : 1 ≤ matrixEntryHouse B := one_le_matrixEntryHouse B
  have hExpM : 1 ≤ Real.exp (integerLogHeight M) := Real.one_le_exp (integerLogHeight_nonneg M)
  have hExpM0 : 1 ≤ Real.exp (integerLogHeight M₀) := Real.one_le_exp (integerLogHeight_nonneg M₀)
  have hFact1 : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hNFact : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hFact2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) hNFact
  have hPredFact : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) := one_le_pow₀ (by linarith)
  have hDPow : (d : ℝ) ^ auxScaleExponent N q d t ≤ ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) :=
    (pow_le_pow_left₀ hd0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hsPow : (s : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) :=
    (by have : (s : ℝ) ≤ d := by exact_mod_cast hsLe
        linarith : (s : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hqLeCard : q ≤ auxUnitIndexCard N q t := Nat.le_mul_of_pos_right q (by omega)
  have hCard0 : (0 : ℝ) ≤ auxUnitIndexCard N q t := Nat.cast_nonneg _
  have hCard1 : (1 : ℝ) ≤ (auxUnitIndexCard N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (integerLogHeight M) ^ auxPowerParam N q t ≤
      Real.exp (integerLogHeight M) ^ (auxPowerParam N q t + auxTotalShiftBound N q t) :=
    pow_le_pow_right₀ hExpM (Nat.le_add_right _ _)
  have hMg : Real.exp (integerLogHeight M) ^ auxTotalShiftBound N q t ≤
      Real.exp (integerLogHeight M) ^ (auxPowerParam N q t + auxTotalShiftBound N q t) :=
    pow_le_pow_right₀ hExpM (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (integerLogHeight M) ^ (auxPowerParam N q t + auxTotalShiftBound N q t) :=
    one_le_pow₀ hExpM
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) →
      a₃ ≤ (auxUnitIndexCard N q t : ℝ) + 1 → a₄ ≤ matrixEntryHouse B →
      a₅ ≤ Real.exp (integerLogHeight M) ^ (auxPowerParam N q t + auxTotalShiftBound N q t) →
      a₆ ≤ Real.exp (integerLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ unitFormCoeffBound N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ k₅ k₆
    unfold unitFormCoeffBound
    gcongr
  have hP1 : 1 ≤ unitFormCoeffBound N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
      hFact1 hD1 hCard1 hH hM1 hExpM0
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show polyHouseNorm (X (ElimVar.scaledCoord ρ i b) -
        X (ElimVar.scale ρ) * linearFormPoly (𝓞 F) B (frameSel ρ) i b :
        MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
    have hb := polyHouseNorm_sub_le_of_le
      (polyHouseNorm_X_le (F := F) (ElimVar.scaledCoord ρ i b : ElimVar N q d))
      (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.scale ρ : ElimVar N q d))
        (polyHouseNorm_linearFormPoly_le (d := d) B (frameSel ρ) i b))
    have := hP N 1 1 (matrixEntryHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
      zero_le_one zero_le_one hNFact hD1 hCard1 le_rfl hM1 hExpM0
    exact hb.trans (by nlinarith)
  · show polyHouseNorm (X (ElimVar.scaledScalar ρ) - X (ElimVar.scale ρ) * X ElimVar.baseScale :
        MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
    have hb := polyHouseNorm_sub_le_of_le
      (polyHouseNorm_X_le (F := F) (ElimVar.scaledScalar ρ : ElimVar N q d))
      (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.scale ρ : ElimVar N q d))
        (polyHouseNorm_X_le (F := F) (ElimVar.baseScale : ElimVar N q d)))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show polyHouseNorm (X ElimVar.powScale -
          (∑ ρ : Fin d, X (ElimVar.scale ρ)) ^ auxScaleExponent N q d t * X ElimVar.baseScale :
          MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
      have hs : polyHouseNorm (∑ ρ : Fin d, X (ElimVar.scale ρ) : MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ d :=
        (polyHouseNorm_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => polyHouseNorm_X_le _).trans (by simp))
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_X_le (F := F) (ElimVar.powScale : ElimVar N q d))
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_pow_le_of_le hs (auxScaleExponent N q d t))
          (polyHouseNorm_X_le (F := F) (ElimVar.baseScale : ElimVar N q d)))
      have := hP 1 ((d : ℝ) ^ auxScaleExponent N q d t) 1 1 1 1 zero_le_one (pow_nonneg hd0 _)
        zero_le_one zero_le_one zero_le_one zero_le_one hFact1 hDPow hCard1 hH hM1 hExpM0
      exact hb.trans (by nlinarith)
    · show polyHouseNorm (X ElimVar.prodScale -
          X ElimVar.powScale * ∏ f : Fin q, unitFormProdPoly (𝓞 F) (auxUnitPower N q t) f :
          MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
      have hp := polyHouseNorm_prod_unitFormProdPoly_le (F := F) (N := N) (q := q) (d := d)
        (auxUnitPower N q t) Finset.univ
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_X_le (F := F) (ElimVar.prodScale : ElimVar N q d))
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.powScale : ElimVar N q d)) hp)
      exact hb.trans (by nlinarith)
  · show polyHouseNorm (C (M : 𝓞 F) ^ auxPowerParam N q t * linearFormPoly (𝓞 F) B g i b -
        X (ElimVar.unitDenom g i) ^ auxPowerParam N q t * X (ElimVar.unitCoord g i b) :
        MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
    have hb := polyHouseNorm_sub_le_of_le
      (polyHouseNorm_mul_le_of_le
        (polyHouseNorm_pow_le_of_le (polyHouseNorm_C_intCast_le (σ := ElimVar N q d) M) (auxPowerParam N q t))
        (polyHouseNorm_linearFormPoly_le (d := d) B g i b))
      (polyHouseNorm_mul_le_of_le
        (polyHouseNorm_X_pow_le_one (F := F) (ElimVar.unitDenom g i : ElimVar N q d) (auxPowerParam N q t))
        (polyHouseNorm_X_le (F := F) (ElimVar.unitCoord g i b : ElimVar N q d)))
    have := hP N 1 1 (matrixEntryHouse B) (Real.exp (integerLogHeight M) ^ auxPowerParam N q t) 1
      (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith) (pow_nonneg (Real.exp_pos _).le _)
      zero_le_one hNFact hD1 hCard1 le_rfl hMr hExpM0
    have e : Real.exp (integerLogHeight M) ^ auxPowerParam N q t * (N * matrixEntryHouse B) =
        (N : ℝ) * 1 * 1 * matrixEntryHouse B * Real.exp (integerLogHeight M) ^ auxPowerParam N q t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show polyHouseNorm ((∑ g : Fin q, X (ElimVar.coprimeCoeff g) *
          otherUnitFormProdPoly (𝓞 F) (auxUnitPower N q t) g) - C (M : 𝓞 F) ^ auxTotalShiftBound N q t :
          MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
      have hs : polyHouseNorm (∑ g : Fin q, X (ElimVar.coprimeCoeff g) *
          otherUnitFormProdPoly (𝓞 F) (auxUnitPower N q t) g :
          MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ auxUnitIndexCard N q t :=
        (polyHouseNorm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ =>
          polyHouseNorm_unitForm_coprime_otherProd_le _ _).trans (by simpa using hqLeCard))
      have hb := polyHouseNorm_sub_le_of_le hs
        (polyHouseNorm_pow_le_of_le (polyHouseNorm_C_intCast_le (σ := ElimVar N q d) M)
          (auxTotalShiftBound N q t))
      have h1 := hP 1 1 (auxUnitIndexCard N q t) 1 1 1 zero_le_one zero_le_one hCard0 zero_le_one
        zero_le_one zero_le_one hFact1 hD1 (by linarith) hH hM1 hExpM0
      have h2 := hP 1 1 1 1 (Real.exp (integerLogHeight M) ^ auxTotalShiftBound N q t) 1
        zero_le_one zero_le_one zero_le_one zero_le_one (pow_nonneg (Real.exp_pos _).le _) zero_le_one
        hFact1 hD1 hCard1 hH hMg hExpM0
      exact hb.trans (by nlinarith)
    · show polyHouseNorm (C (M₀ : 𝓞 F) * minorDetPoly (𝓞 F) j₁ - X ElimVar.gcdVal * X ElimVar.detOne :
          MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_C_intCast_le (σ := ElimVar N q d) M₀)
          (polyHouseNorm_minorDetPoly_le (F := F) (q := q) (d := d) j₁))
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.gcdVal : ElimVar N q d))
          (polyHouseNorm_X_le (F := F) (ElimVar.detOne : ElimVar N q d)))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (integerLogHeight M₀))
        (Nat.cast_nonneg _) zero_le_one zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le
        hPredFact hD1 hCard1 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show polyHouseNorm (C (M₀ : 𝓞 F) * (minorDetPoly (𝓞 F) j₂ + C (s : 𝓞 F) * minorDetPoly (𝓞 F) j₁) -
          X ElimVar.gcdVal * X ElimVar.detTwo : MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
      have hx := polyHouseNorm_add_le_of_le (polyHouseNorm_minorDetPoly_le (F := F) (q := q) (d := d) j₂)
        (polyHouseNorm_mul_le_of_le (p := (C (s : 𝓞 F) : MvPolynomial (ElimVar N q d) (𝓞 F)))
          (a := (s : ℝ)) (by rw [polyHouseNorm_C]; exact house_natCast_le (F := F) s)
          (polyHouseNorm_minorDetPoly_le (F := F) (q := q) (d := d) j₁))
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_C_intCast_le (σ := ElimVar N q d) M₀) hx)
        (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.gcdVal : ElimVar N q d))
          (polyHouseNorm_X_le (F := F) (ElimVar.detTwo : ElimVar N q d)))
      have := hP ((N - 1).factorial) ((s : ℝ) + 1) 1 1 1 (Real.exp (integerLogHeight M₀))
        (Nat.cast_nonneg _) (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le
        hPredFact hsPow hCard1 hH hM1 le_rfl
      have e : Real.exp (integerLogHeight M₀) * (((N - 1).factorial : ℝ) + (s : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((s : ℝ) + 1) * 1 * 1 * 1 * Real.exp (integerLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show polyHouseNorm (X ElimVar.bezoutOne * X ElimVar.detOne +
          X ElimVar.bezoutTwo * X ElimVar.detTwo - C (M₀ : 𝓞 F) : MvPolynomial (ElimVar N q d) (𝓞 F)) ≤ _
      have hb := polyHouseNorm_sub_le_of_le
        (polyHouseNorm_add_le_of_le
          (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.bezoutOne : ElimVar N q d))
            (polyHouseNorm_X_le (F := F) (ElimVar.detOne : ElimVar N q d)))
          (polyHouseNorm_mul_le_of_le (polyHouseNorm_X_le (F := F) (ElimVar.bezoutTwo : ElimVar N q d))
            (polyHouseNorm_X_le (F := F) (ElimVar.detTwo : ElimVar N q d))))
        (polyHouseNorm_C_intCast_le (σ := ElimVar N q d) M₀)
      have := hP 2 1 1 1 1 (Real.exp (integerLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
        zero_le_one (Real.exp_pos _).le hFact2 hD1 hCard1 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem two_mul_unitFormCoeffBound_le_exp {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) :
    2 * unitFormCoeffBound N q d t B M M₀ ≤
      Real.exp (1 + (N : ℝ) * N + ((auxScaleExponent N q d t + 1 : ℕ) : ℝ) * d +
        (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * auxPowerParam N q t) +
        Real.log (matrixEntryHouse B) +
        ((auxPowerParam N q t + auxTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M +
        integerLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactExp : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) ≤
      Real.exp (((auxScaleExponent N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hT : (auxUnitIndexCard N q t : ℝ) + 1 ≤
      Real.exp (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * auxPowerParam N q t) := by
    have hq : auxUnitIndexCard N q t + 1 ≤ 2 ^ frameLogParam N q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _)
    refine le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hq) (pow_le_pow_left₀ (by norm_num) e2 _)
  have hH : matrixEntryHouse B ≤ Real.exp (Real.log (matrixEntryHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrixEntryHouse B))).ge
  have hB0 : 0 ≤ matrixEntryHouse B := le_trans zero_le_one (one_le_matrixEntryHouse B)
  have hMk : Real.exp (integerLogHeight M) ^ (auxPowerParam N q t + auxTotalShiftBound N q t) =
      Real.exp (((auxPowerParam N q t + auxTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M) :=
    (Real.exp_nat_mul _ _).symm
  unfold unitFormCoeffBound
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (auxScaleExponent N q d t + 1) *
        ((auxUnitIndexCard N q t : ℝ) + 1) * matrixEntryHouse B *
        Real.exp (((auxPowerParam N q t + auxTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M) *
        Real.exp (integerLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((auxScaleExponent N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * auxPowerParam N q t) *
        Real.exp (Real.log (matrixEntryHouse B)) *
        Real.exp (((auxPowerParam N q t + auxTotalShiftBound N q t : ℕ) : ℝ) * integerLogHeight M) *
        Real.exp (integerLogHeight M₀)) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

end UnitFormCoeffBounds

-- Project 11 · P.M71633 · lines 283–303
def auxPrimeCutoffBase (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + auxWittDepth N q t + auxPowerParam N q t + frameHeightScale N q d t +
    auxInitialExponent N q d t + auxScaleExponent N q d t + auxTotalShiftBound N q t +
    auxPolyDegreeBound N q d t + auxMinorDegreeBound N q d t + auxStageWeightGap N q d t u +
    auxStageWeight N q d t u (d + 1) + auxStageExponentNext N q d t u (d + 1) +
    auxLargeWeightBound N q d t + auxUnitIndexCard N q t + 10

theorem auxPrimeCutoff_eq_pow_eight (N q d t u : ℕ) :
    auxPrimeCutoff N q d t u = auxPrimeCutoffBase N q d t u ^ 8 := rfl

theorem auxPrimeCutoffBase_lower_bounds (N q d t u : ℕ) :
    N ≤ auxPrimeCutoffBase N q d t u ∧ q ≤ auxPrimeCutoffBase N q d t u ∧
      d ≤ auxPrimeCutoffBase N q d t u ∧ frameHeightScale N q d t ≤ auxPrimeCutoffBase N q d t u ∧
      auxScaleExponent N q d t ≤ auxPrimeCutoffBase N q d t u ∧
      auxLargeWeightBound N q d t ≤ auxPrimeCutoffBase N q d t u ∧
      10 ≤ auxPrimeCutoffBase N q d t u := by
  unfold auxPrimeCutoffBase
  omega

theorem twenty_mul_auxPrimeCutoffBase_pow_four_le (N q d t u : ℕ) :
    20 * auxPrimeCutoffBase N q d t u ^ 4 ≤ auxPrimeCutoff N q d t u := by
  rw [auxPrimeCutoff_eq_pow_eight]
  have h := (auxPrimeCutoffBase_lower_bounds N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ auxPrimeCutoffBase N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * auxPrimeCutoffBase N q d t u ^ 4 ≤
        auxPrimeCutoffBase N q d t u ^ 4 * auxPrimeCutoffBase N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = auxPrimeCutoffBase N q d t u ^ 8 := by ring

/-! ## Single-Unit Arithmetic Evaluation and Height Bounds (`P.M97086`) -/

section UnitFormEvalAndBounds

section Field

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M97086 · lines 11–98
def unitFormFrameSel {d q : ℕ} (num : InfinitePlace F → Fin d) (fI : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  fI (Function.invFun num ρ)

open Classical in
def unitFormPlaceWeight {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) : ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem unitFormFrameSel_apply {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (fI : InfinitePlace F → Fin q) (w : InfinitePlace F) :
    unitFormFrameSel num fI (num w) = fI w := by
  unfold unitFormFrameSel
  rw [Function.leftInverse_invFun hnum w]

theorem unitFormPlaceWeight_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) :
    unitFormPlaceWeight num c (num w) i = c w i := by
  unfold unitFormPlaceWeight
  simp [Function.leftInverse_invFun hnum w]

theorem unitFormPlaceWeight_eq_zero_of_notMem {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d} (hρ : ρ ∉ Set.range num) (i : Fin N) :
    unitFormPlaceWeight num c ρ i = 0 := by
  unfold unitFormPlaceWeight
  simp [hρ]

theorem unitFormPlaceWeight_bounds {d N : ℕ} (num : InfinitePlace F → Fin d)
    {c : InfinitePlace F → Fin N → ℝ} (hc1 : ∀ w i, c w i ≤ 1)
    (hcFloor : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ unitFormPlaceWeight num c ρ i ∧ unitFormPlaceWeight num c ρ i ≤ 1 := by
  unfold unitFormPlaceWeight
  split_ifs
  · exact ⟨hcFloor _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def unitFormWitnessMap {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : ElimVar N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (frameSel ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => u g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ,
      (∑ ρ, ε ρ) ^ auxScaleExponent N q d t * θ * ∏ g, u g ^ auxUnitPower N q t,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_minorDetPoly {N q d : ℕ} (z : ElimVar N q d → 𝓞 F) (j : Fin N) :
    eval z (minorDetPoly (𝓞 F) j) = signedMaximalMinor (fun b i => z (ElimVar.y b i)) j := by
  unfold minorDetPoly signedMaximalMinor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

omit [NumberField F] in
theorem eval_unitFormSystem_eq_zero {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ auxPowerParam N q t * ∑ j, B g i j * y b j =
      u (g, i) ^ auxPowerParam N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, u (g', i) ^ auxUnitPower N q t =
      (M : 𝓞 F) ^ auxTotalShiftBound N q t)
    (h₁ : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = gg * a)
    (h₂ : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (s : 𝓞 F) * signedMaximalMinor y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : ElimEqIdx N q d) :
    eval (unitFormWitnessMap (t := t) B frameSel y ε θ u y' A a cc gg s₀ t₀)
      (unitFormSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [unitFormSystem, unitFormElimEquations, linearFormPoly, unitFormWitnessMap]
  · simp [unitFormSystem, unitFormElimEquations, unitFormWitnessMap]
  · fin_cases k
    · simp [unitFormSystem, unitFormElimEquations, unitFormWitnessMap]
    · simp [unitFormSystem, unitFormElimEquations, unitFormWitnessMap, unitFormProdPoly, Fintype.prod_prod_type]
  · simp only [unitFormSystem, unitFormElimEquations, linearFormPoly, map_sub, map_mul, map_pow, map_sum,
      eval_C, eval_X, unitFormWitnessMap]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [unitFormSystem, unitFormElimEquations, otherUnitFormProdPoly, unitFormProdPoly, Fin.zero_eta,
        Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum, map_prod, eval_C, eval_X, unitFormWitnessMap]
      exact sub_eq_zero.2 hA
    · simp [unitFormSystem, unitFormElimEquations, unitFormWitnessMap, eval_minorDetPoly, h₁]
    · simp [unitFormSystem, unitFormElimEquations, unitFormWitnessMap, eval_minorDetPoly, h₂]
    · simp [unitFormSystem, unitFormElimEquations, unitFormWitnessMap, hb]

end Field

-- Project 11 · P.M97086 · lines 102–278
theorem inv_two_mul_auxScaleExponent_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (auxScaleExponent N q d t : ℝ)) ∧ 1 / (2 * (auxScaleExponent N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (auxScaleExponent N q d t : ℝ)) * auxScaleExponent N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (auxScaleExponent N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ auxScaleExponent N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith

theorem mul_frameOverheadParam_le_frameHeightScale {N q d t : ℕ} (hd : 1 ≤ d) :
    N * frameOverheadParam N q ≤ frameHeightScale N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * frameOverheadParam N q ≤ 2 * d * N ^ 2 * frameOverheadParam N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ frameHeightScale N q d t := Nat.le_succ _

theorem two_mul_finrank_mul_sq_mul_frameSeriesShift_le_frameHeightScale (N q d t : ℕ) :
    2 * d * N ^ 2 * frameSeriesShift N q t ≤ frameHeightScale N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem two_mul_finrank_mul_le_frameHeightScale {N q d t : ℕ} :
    2 * d * N ≤ frameHeightScale N q d t := by
  have hs : 1 ≤ frameSeriesShift N q t + frameOverheadParam N q := by unfold frameOverheadParam; omega
  have h1 : N ≤ N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q)) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) := by ring
    _ ≤ frameHeightScale N q d t := Nat.le_succ _

theorem eight_mul_finrank_mul_add_eight_le_auxLargeWeightBound {N q d t : ℕ} (_hN : 1 ≤ N) :
    8 * d * N + 8 ≤ auxLargeWeightBound N q d t := by
  have hA : 2 * d * N ≤ frameHeightScale N q d t := two_mul_finrank_mul_le_frameHeightScale
  unfold auxLargeWeightBound
  nlinarith [Nat.zero_le (frameHeightScale N q d t * auxScaleExponent N q d t),
    Nat.zero_le (auxTotalShiftBound N q t * auxUnitIndexCard N q t * (8 * d * N + 8))]

theorem unitFormExpLogSum_le_auxTotalShiftBound {N q t : ℕ} (hN : 1 ≤ N) :
    N * N + frameLogParam N q + N * auxPowerParam N q t ≤ auxTotalShiftBound N q t := by
  have hs : frameLogParam N q + 4 ≤ frameOverheadParam N q := by unfold frameOverheadParam; omega
  have hr : 0 < auxPowerParam N q t := by unfold auxPowerParam; positivity
  have hs1 : 0 < frameOverheadParam N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (frameOverheadParam N q * auxPowerParam N q t) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : frameLogParam N q ≤ N * N * (frameOverheadParam N q * auxPowerParam N q t) :=
    le_trans (by omega : frameLogParam N q ≤ frameOverheadParam N q)
      (le_trans (Nat.le_mul_of_pos_right _ hr) (Nat.le_mul_of_pos_left _ hNN))
  have hNp : N * auxPowerParam N q t ≤ N * N * (frameOverheadParam N q * auxPowerParam N q t) :=
    calc N * auxPowerParam N q t ≤ N * auxPowerParam N q t * (N * frameOverheadParam N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (frameOverheadParam N q * auxPowerParam N q t) := by ring
  unfold auxTotalShiftBound frameSeriesShift
  calc N * N + frameLogParam N q + N * auxPowerParam N q t ≤
        3 * (N * N * (frameOverheadParam N q * auxPowerParam N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (frameOverheadParam N q * auxPowerParam N q t)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 16 * N * frameOverheadParam N q * (t + 1) * N * auxPowerParam N q t := by ring

theorem unitFormCoeffLogBound_le_cutoff (cI cN cM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ} (hHh : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh)
    (h₁ : x₁ ≤ cM N q d t u * hh) :
    1 + (N : ℝ) * N + ((auxScaleExponent N q d t + 1 : ℕ) : ℝ) * d +
        (((frameLogParam N q : ℕ) : ℝ) * 1 + (N : ℝ) * auxPowerParam N q t) + L +
      ((auxPowerParam N q t + auxTotalShiftBound N q t : ℕ) : ℝ) * x₀ + x₁ ≤
      unitFormWitnessCutoff cI cN cM N q d t u * hh := by
  have hg := unitFormExpLogSum_le_auxTotalShiftBound (q := q) (t := t) hN
  have hSum : N * N + (auxScaleExponent N q d t + 1) * d + frameLogParam N q + N * auxPowerParam N q t + 1 +
      (auxPowerParam N q t + auxTotalShiftBound N q t) * cN N q d t u + cM N q d t u ≤
      unitFormWitnessCutoff cI cN cM N q d t u := by
    unfold unitFormWitnessCutoff
    nlinarith [Nat.zero_le (auxScaleExponent N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((auxTotalShiftBound N q t + auxPowerParam N q t + auxScaleExponent N q d t * d + d) *
        cM N q d t u),
      Nat.zero_le ((auxTotalShiftBound N q t + auxPowerParam N q t + auxScaleExponent N q d t * d + d + 4) *
        cI N q d t u)]
  have hSumR : ((N * N + (auxScaleExponent N q d t + 1) * d + frameLogParam N q + N * auxPowerParam N q t + 1 +
      (auxPowerParam N q t + auxTotalShiftBound N q t) * cN N q d t u + cM N q d t u : ℕ) : ℝ) ≤
      unitFormWitnessCutoff cI cN cM N q d t u := by exact_mod_cast hSum
  push_cast at hSumR ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((auxScaleExponent N q d t : ℝ) + 1) * d + frameLogParam N q +
      N * auxPowerParam N q t := by positivity
  have hCh := le_mul_of_one_le_right hC hHh
  have hMx := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (auxPowerParam N q t : ℝ) + auxTotalShiftBound N q t)
  have hRh := mul_le_mul_of_nonneg_right hSumR (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem factorial_le_exp_mul_self (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem auxVarWeight_le_five_mul_sq {N q d t : ℕ} (_hN : 2 ≤ N) (hd : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {B : ℝ} (hNB : (N : ℝ) ≤ B) (hAB : (frameHeightScale N q d t : ℝ) ≤ B)
    (heB : (auxScaleExponent N q d t : ℝ) ≤ B) (hwB : (auxLargeWeightBound N q d t : ℝ) ≤ B)
    (h10 : 10 ≤ B) (l : ElimVar N q d) :
    auxVarWeight N q d t c' h' l ≤ 5 * B ^ 2 := by
  have hA0 : (0 : ℝ) ≤ frameHeightScale N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ auxScaleExponent N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := inv_two_mul_auxScaleExponent_bounds N q d t
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hAe : (frameHeightScale N q d t : ℝ) * auxScaleExponent N q d t ≤ B ^ 2 := by
    rw [sq]; exact mul_le_mul hAB heB he0 (by linarith)
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _; nlinarith
  · show 2 * (frameHeightScale N q d t : ℝ) + 1 / (2 * auxScaleExponent N q d t) ≤ _; nlinarith
  · show 2 * (frameHeightScale N q d t : ℝ) + c' ρ i + 1 / (2 * auxScaleExponent N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (frameHeightScale N q d t : ℝ) -
        (frameSeriesShift N q t * ∑ i, c' ρ i + N * frameOverheadParam N q) +
        1 / (2 * auxScaleExponent N q d t) ≤ _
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
  · show (auxLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
  · show (auxLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
  · show (auxLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
  · fin_cases k
    · show 2 * (frameHeightScale N q d t : ℝ) ≤ _; nlinarith
    · show (2 * (frameHeightScale N q d t : ℝ) + 1 / (2 * auxScaleExponent N q d t)) *
          auxScaleExponent N q d t + 2 * frameHeightScale N q d t ≤ _
      nlinarith
    · show (auxLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _; nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _; nlinarith
    · show (N : ℝ) ≤ _; nlinarith
    · show (auxLargeWeightBound N q d t : ℝ) ≤ _; nlinarith
    · show (auxLargeWeightBound N q d t : ℝ) ≤ _; nlinarith

theorem auxVarWeight_le_auxPrimeCutoff {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    {c' : Fin d → Fin N → ℝ} (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1)
    {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N) (l : ElimVar N q d) :
    auxVarWeight N q d t c' h' l ≤ auxPrimeCutoff N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h10⟩ := auxPrimeCutoffBase_lower_bounds N q d t u
  have h5 : 5 * auxPrimeCutoffBase N q d t u ^ 2 ≤ 20 * auxPrimeCutoffBase N q d t u ^ 4 := by
    have : auxPrimeCutoffBase N q d t u ^ 2 ≤ auxPrimeCutoffBase N q d t u ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h5R : 5 * (auxPrimeCutoffBase N q d t u : ℝ) ^ 2 ≤ auxPrimeCutoff N q d t u := by
    exact_mod_cast h5.trans (twenty_mul_auxPrimeCutoffBase_pow_four_le N q d t u)
  exact (auxVarWeight_le_five_mul_sq hN hd hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
    (by exact_mod_cast heB) (by exact_mod_cast hwB) (by exact_mod_cast h10) l).trans h5R

theorem degSumBound_le_twenty_mul_pow_four {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B)
    (hA : A ≤ B) (he : e ≤ B) (h10 : 10 ≤ B) :
    d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have hb3 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have hb4 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem unitFormNormBound_le_auxPrimeCutoff (N q d t u : ℕ) :
    d * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 1 + 2 * frameHeightScale N q d t) +
        3 * d * N + 2 + q * d * (N * N + N) ≤
      auxPrimeCutoff N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h10⟩ := auxPrimeCutoffBase_lower_bounds N q d t u
  exact (degSumBound_le_twenty_mul_pow_four hN hq hd hA he h10).trans
    (twenty_mul_auxPrimeCutoffBase_pow_four_le N q d t u)

section Field

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M97086 · lines 283–387
theorem ringIntLogHouse_mul_prod_unitForm_le {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : 0 ≤ J)
    {ψ : 𝓞 F} {u : Fin q × Fin N → 𝓞 F}
    (hψ : ringIntLogHouse ψ ≤ ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) *
        auxScaleExponent N q d t + 2 * frameHeightScale N q d t) * J)
    (hu : ∀ g, ringIntLogHouse (u g) ≤ (8 * d * N + 8) * J) :
    ringIntLogHouse (ψ * ∏ g, u g ^ auxUnitPower N q t) ≤ (auxLargeWeightBound N q d t : ℝ) * J := by
  have hsum : ∑ g, ringIntLogHouse (u g ^ auxUnitPower N q t) ≤
      (auxUnitIndexCard N q t : ℝ) * auxTotalShiftBound N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, ringIntLogHouse (u g ^ auxUnitPower N q t)
        ≤ ∑ _g : Fin q × Fin N, (auxTotalShiftBound N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (ringIntLogHouse_pow_le _ _).trans
            (mul_le_mul (by exact_mod_cast auxUnitPower_le_auxTotalShiftBound q t hN)
              (hu g) (ringIntLogHouse_nonneg _) (Nat.cast_nonneg _))
      _ = (auxUnitIndexCard N q t : ℝ) * auxTotalShiftBound N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, auxUnitIndexCard]
          push_cast
          ring
  have hle := (ringIntLogHouse_mul_le ψ _).trans (add_le_add hψ ((ringIntLogHouse_prod_le _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := inv_two_mul_auxScaleExponent_bounds N q d t
  have hw : ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
        2 * frameHeightScale N q d t : ℝ) +
      (auxUnitIndexCard N q t : ℝ) * auxTotalShiftBound N q t * (8 * d * N + 8) ≤ auxLargeWeightBound N q d t := by
    unfold auxLargeWeightBound
    push_cast
    have hA0 : (0 : ℝ) ≤ frameHeightScale N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ auxScaleExponent N q d t := Nat.cast_nonneg _
    have hAe : (0 : ℝ) ≤ frameHeightScale N q d t * auxScaleExponent N q d t := mul_nonneg hA0 he0
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc ringIntLogHouse (ψ * ∏ g, u g ^ auxUnitPower N q t)
      ≤ ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
          2 * frameHeightScale N q d t) * J +
        (auxUnitIndexCard N q t : ℝ) * auxTotalShiftBound N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
          2 * frameHeightScale N q d t : ℝ) +
        (auxUnitIndexCard N q t : ℝ) * auxTotalShiftBound N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (auxLargeWeightBound N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hJ

theorem ringIntLogHouse_unitFormWitnessMap_le {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {fI : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F} {c : InfinitePlace F → Fin N → ℝ} {J : ℝ}
    {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (hJ : 0 ≤ J) (hI : UnitFormArchimedeanData N q d t B fI y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {u' : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : UnitFormFinitePlaceData N q d t B T a y o J u' y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {s : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : UnitFormMinorData N q d t u y o' J j₁ j₂ s M₀ a' cc gg s₀ t₀ h') (l : ElimVar N q d) :
    ringIntLogHouse (unitFormWitnessMap (t := t) B (unitFormFrameSel num fI) y ε θ u' y' A a' cc gg s₀ t₀ l) ≤
      auxVarWeight N q d t (unitFormPlaceWeight num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hBound : ((8 * d * N + 8 : ℕ) : ℝ) ≤ auxLargeWeightBound N q d t := by
    exact_mod_cast eight_mul_finrank_mul_add_eight_le_auxLargeWeightBound (q := q) (t := t) (by omega)
  push_cast at hBound
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show ringIntLogHouse (y b i) ≤ 2 * J
    have hInv : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.yHeight b i]
  · exact hI.epsHeight ρ
  · show ringIntLogHouse (ε ρ * ∑ j, B (unitFormFrameSel num fI ρ) i j * y b j) ≤
      (2 * frameHeightScale N q d t + unitFormPlaceWeight num c ρ i + 1 / (2 * auxScaleExponent N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [unitFormFrameSel_apply hI.inj, unitFormPlaceWeight_apply hI.inj]
      exact hI.epsFormHeight w i b
    · rw [hI.zero ρ hρ, zero_mul, ringIntLogHouse_zero, unitFormPlaceWeight_eq_zero_of_notMem c hρ, add_zero]
      exact mul_nonneg (by positivity) hJ
  · show ringIntLogHouse (ε ρ * θ) ≤
      (3 * frameHeightScale N q d t -
          (frameSeriesShift N q t * ∑ i, unitFormPlaceWeight num c ρ i + N * frameOverheadParam N q) +
          1 / (2 * auxScaleExponent N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [unitFormPlaceWeight_apply hI.inj]
      exact hI.epsThetaHeight w
    · rw [hI.zero ρ hρ, zero_mul, ringIntLogHouse_zero]
      simp only [unitFormPlaceWeight_eq_zero_of_notMem c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * frameOverheadParam N q : ℕ) : ℝ) ≤ frameHeightScale N q d t := by
        exact_mod_cast mul_frameOverheadParam_le_frameHeightScale (t := t) hd
      push_cast at hA
      have t0 := (inv_two_mul_auxScaleExponent_bounds N q d t).1
      have hA0 : (0 : ℝ) ≤ frameHeightScale N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hJ
  · show ringIntLogHouse (u' g) ≤ (auxLargeWeightBound N q d t : ℝ) * J
    exact (hF.uHeight g).trans (mul_le_mul_of_nonneg_right hBound hJ)
  · exact hF.yPrimeHeight x
  · exact hF.coeffHeight g
  · fin_cases k
    · exact hI.thetaHeight
    · exact hI.prodHeight
    · exact ringIntLogHouse_mul_prod_unitForm_le (by omega) hJ hI.prodHeight hF.uHeight
    · exact hP.aHeight
    · exact hP.ccHeight
    · exact hP.gHeight
    · exact hP.s0Height
    · exact hP.t0Height

theorem ringIntLogHouse_matrixDet_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    ringIntLogHouse (B f).det ≤ (N : ℝ) * N + N * Real.log (matrixEntryHouse B) := by
  have hHPos : 0 < matrixEntryHouse B := lt_of_lt_of_le one_pos (one_le_matrixEntryHouse B)
  have hLogH : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (one_le_matrixEntryHouse B)
  refine ringIntLogHouse_le_of_house_le_exp _ (by positivity) ?_
  have h := house_det_le (B f) (fun i j => house_matrixEntry_le B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (matrixEntryHouse B)) N, Real.exp_log hHPos]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_mul_self N) (pow_nonneg hHPos.le _)

end Field

end UnitFormEvalAndBounds

/-! ## Uniform Prime Selection Existential Spec (`P.M74175`) -/

-- Project 11 · P.M74175 · lines 9–12
def UniformPrimeSelectionExists : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k →
    0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, PrimeSelection terminalVanishing ι κ φ n s k J₀ Q

/-! ## Rescaled Witt Prime Selection (`P.M81623`) -/

-- Project 11 · P.M81623 · lines 10–83
def PrimeSelectionWithDeg (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, PolynomialBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, PolynomialBound k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        integerLogHeight (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ nullFiltration p (PrimeFieldClosure p) n k
          (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ i)) τ γ
          (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeFieldClosure p) z) F = 0

theorem nullFiltration_mono_scale (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c)
    (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → WittCoordinatePolynomial K fun _ : ι => n) (j : ℕ) :
    nullFiltration p K n k r τ γ U j ≤
      nullFiltration p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type},
      weightAtMost p (fun _ : ν => n) K 1 k ≤ weightAtMost p (fun _ : ν => n) K 1 k' :=
    fun h => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      weightAtMost p (fun _ : ι => n) K τ x ≤
        weightAtMost p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have e : indexWeight p (fun l => τ l / c) a = indexWeight p τ a / c := by
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_weightAtMost_iff.1 h a ha) hc.le
  have base : relationSpace p K n k r ≤ relationSpace p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem primeSelectionWithDeg_of_quad {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : PrimeSelection terminalVanishing ι κ φ n s (4 * k ^ 2) J₀ Q) :
    PrimeSelectionWithDeg ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hJ0 hz hρ hu hM hMk
  have hc : (0 : ℝ) < 4 * k := by positivity
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJ0
  have hkLeSq : k ≤ 4 * k ^ 2 := by nlinarith
  have hJLeScaled : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have hEnlargeBound {F : MvPolynomial ι ℤ} (hF : PolynomialBound k Q J F) :
      PolynomialBound (4 * k ^ 2) Q (4 * k * J) F :=
    ⟨hF.1.trans hkLeSq, fun a => (hF.2 a).trans hJLeScaled⟩
  obtain ⟨p, hp, hpDvd, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (hJ0.trans hJLeScaled)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨hEnlargeBound (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨hEnlargeBound (h₁ f).1, (h₁ f).2.1.trans hkLeSq, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (hMk.trans (mul_le_mul (Nat.cast_le.2 hkLeSq) hJLeScaled hJNonneg (Nat.cast_nonneg _)))
  exact ⟨p, hp, hpDvd, hkLeSq.trans_lt hkp,
    fun F hF' => hF F (nullFiltration_mono_scale p _ n hkLeSq hc _ τ γ _ s hF')⟩

end EffectiveSubspaceReading.BranchA2
