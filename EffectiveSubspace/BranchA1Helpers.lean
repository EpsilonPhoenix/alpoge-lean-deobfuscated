import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SpineA
import RationalAbc.Height
import RationalAbc.Growth
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing

/-!
# Effective Subspace Branch A1 Helpers

Reading edition of project 11 helper modules in topological order:
- `P.M86343` (lines 6–55): baseline elimination parameter and weight definitions
- `P.M53779` (lines 9–36): baseline null-space, determinant product, and `ElimParamBounds`
- `P.M32123` (lines 8–163): degree bounds and proof of `elimParamBounds : ElimParamBounds`
- `P.M86761` (lines 12–158): single-unit degree bounds and proof of
  `unitFormParamBounds : UnitFormParamBounds`
- `P.M29243` (line 7): explicit single-unit witness cutoff `unitFormExplicitWitnessCutoff`
- Private arithmetic bounds from `P.M82765` / `P.M45407` reused by `P.M64457`
-/

open scoped BigOperators
open MvPolynomial NumberField
open RationalAbcReading RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading.BranchA1

/-! ## Baseline Elimination Parameters (`P.M86343`) -/

-- Project 11 · P.M86343 · lines 6–55
def elimXParam (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def elimLogParam (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def elimWittDepth (N q t : ℕ) : ℕ := elimXParam N t ^ 2 * elimLogParam N q - 1
def elimSeriesShift (N q t : ℕ) : ℕ :=
  elimXParam N t ^ 2 * elimLogParam N q - elimXParam N t * elimLogParam N q - 1
def elimOverheadParam (N q t : ℕ) : ℕ := 3 * elimXParam N t * elimLogParam N q + 1
def elimHeightScale (N q d t : ℕ) : ℕ :=
  2 * d * N ^ 2 * (elimSeriesShift N q t + elimOverheadParam N q t) + 1
def elimInitialExponent (N q d t : ℕ) : ℕ :=
  4 * elimWittDepth N q t + 8 * elimHeightScale N q d t + 5
def elimScaleExponent (N q d t : ℕ) : ℕ :=
  d * (N * (elimSeriesShift N q t + elimOverheadParam N q t) ^ 2 + 1)
def elimPolyDegreeBound (N q d t : ℕ) : ℕ :=
  N * (elimSeriesShift N q t + elimOverheadParam N q t) * elimInitialExponent N q d t
def elimPowerParam (N q t : ℕ) : ℕ := 16 * N * elimWittDepth N q t * (t + 1)
def elimUnitPower (N q t : ℕ) : ℕ :=
  (elimPowerParam N q t - elimWittDepth N q t) * elimSeriesShift N q t
def elimMinorDegreeBound (N q d t : ℕ) : ℕ :=
  (2 * elimPolyDegreeBound N q d t) ^ 4 ^ elimWittDepth N q t +
    (elimWittDepth N q t + 1) * elimPolyDegreeBound N q d t
def elimStageWeightGap (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) *
    (2 * elimInitialExponent N q d t *
        (2 * elimHeightScale N q d t * elimScaleExponent N q d t + 2 * elimHeightScale N q d t) +
      elimInitialExponent N q d t + 2 * elimMinorDegreeBound N q d t * N)
def elimStageWeight (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * elimMinorDegreeBound N q d t
  | j + 2 =>
    elimStageWeight N q d t u (j + 1) + elimMinorDegreeBound N q d t +
      (d - 1) *
        (4 * (elimStageWeight N q d t u (j + 1) + elimMinorDegreeBound N q d t) + 2 +
          elimStageWeightGap N q d t u)
def elimStageExponentNext (N q d t u j : ℕ) : ℕ :=
  4 * (elimStageWeight N q d t u (j - 1) + elimMinorDegreeBound N q d t) + 2 +
    elimStageWeightGap N q d t u
def elimStageExponent (N q d t u : ℕ) : ℕ → ℕ
  | 0 => elimInitialExponent N q d t
  | j + 1 => elimStageExponentNext N q d t u (j + 2)
def elimLargeWeightBound (N q d t : ℕ) : ℕ :=
  4 * elimHeightScale N q d t * elimScaleExponent N q d t +
    elimUnitPower N q t * q * N + 4 * elimHeightScale N q d t + 4 * N + 4
def elimPrimeCutoff (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + elimWittDepth N q t + elimPowerParam N q t + elimHeightScale N q d t +
    elimInitialExponent N q d t + elimScaleExponent N q d t + elimUnitPower N q t +
    elimPolyDegreeBound N q d t + elimMinorDegreeBound N q d t + elimStageWeightGap N q d t u +
    elimStageWeight N q d t u (d + 1) + elimStageExponentNext N q d t u (d + 1) +
    elimLargeWeightBound N q d t + 10) ^ 8

def elimVarWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : ElimVar N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * elimHeightScale N q d t + 1 / (2 * elimScaleExponent N q d t)
  | .inr (.inr (.inl (ρ, i, _))) =>
    2 * elimHeightScale N q d t + c ρ i + 1 / (2 * elimScaleExponent N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * elimHeightScale N q d t - (elimSeriesShift N q t * ∑ i, c ρ i + N * elimOverheadParam N q t) +
      1 / (2 * elimScaleExponent N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * elimHeightScale N q d t : ℝ),
        (2 * elimHeightScale N q d t + 1 / (2 * elimScaleExponent N q d t)) * elimScaleExponent N q d t +
          2 * elimHeightScale N q d t,
        elimLargeWeightBound N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N,
        elimLargeWeightBound N q d t, elimLargeWeightBound N q d t] : Fin 8 → ℝ) k
  | _ => elimLargeWeightBound N q d t

def elimStageTargetWeight (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * elimHeightScale N q d t * elimScaleExponent N q d t + elimHeightScale N q d t + 1) *
      elimInitialExponent N q d t
  | j + 1 =>
    d * (elimInitialExponent N q d t *
          ((2 * elimHeightScale N q d t + 1 / (2 * elimScaleExponent N q d t)) * elimScaleExponent N q d t +
            2 * elimHeightScale N q d t) +
        elimMinorDegreeBound N q d t * N) +
      (1 + 1 / (4 * d)) * h' * elimStageWeight N q d t u (j + 2)

/-! ## Baseline Null Space and Parameter Bounds Spec (`P.M53779`) -/

-- Project 11 · P.M53779 · lines 9–36
def elimNullSpace (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (m k : ℕ)
    (ρ : ElimEqIdx N q d → MvPolynomial (ElimVar N q d) R)
    (τ : ElimVar N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => m) :=
  nullFiltration (ι := ElimVar N q d × Fin d) (κ := ElimEqIdx N q d × Fin d) (φ := Unit) p
    (PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : ElimVar N q d × Fin d => m) (PrimeFieldClosure p) (l, x.2))
      (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, liftForm p _ _ (X (elimTargetVar j, i))) ^ g j)

section ElimDetProd

variable {F : Type} [Field F] [NumberField F]

def elimDeterminantProd {N q d : ℕ} (z : ElimVar N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z ElimVar.powScale) * Algebra.norm ℤ (z ElimVar.gcdVal) * Algebra.norm ℤ (z ElimVar.detTwo) *
    M * M₀ * ∏ f, Algebra.norm ℤ (B f).det

end ElimDetProd

def ElimParamBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (ElimVar N q d) ≤ elimPrimeCutoff N q d t u ∧
    Fintype.card (ElimEqIdx N q d) ≤ elimPrimeCutoff N q d t u ∧
    d + 1 ≤ elimPrimeCutoff N q d t u ∧
    elimWittDepth N q t + 1 ≤ elimPrimeCutoff N q d t u ∧
    (∀ j ≤ d, elimStageExponent N q d t u j ≤ elimPrimeCutoff N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q)
      (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (x : ElimEqIdx N q d),
      (elimEquations R B frameSel M M₀ s j₁ j₂ (elimScaleExponent N q d t) (elimUnitPower N q t)
        (elimPowerParam N q t) x).totalDegree ≤ elimPrimeCutoff N q d t u

/-! ## Degree Bounds and Baseline Parameter Bounds (`P.M32123`) -/

-- Project 11 · P.M32123 · lines 8–15
theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem totalDegree_intCast {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section DegreeBounds

variable {R : Type} [CommRing R] {N q d : ℕ}

-- Project 11 · P.M32123 · lines 19–108
private theorem totalDegree_linearFormPoly_le (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (linearFormPoly (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one _)

private theorem totalDegree_minorDetPoly_le (j : Fin N) :
    (minorDetPoly (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (ElimVar N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_intCast, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le_one _
    _ = N - 1 := by simp

private theorem totalDegree_otherUnitProdPoly_le (f : Fin q) :
    (otherUnitProdPoly (d := d) R f : MvPolynomial (ElimVar N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => totalDegree_X_le_one _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

private theorem totalDegree_elimEquations_le (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q)
    (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : ElimEqIdx N q d) :
    (elimEquations R B frameSel M M₀ s j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : ElimVar N q d, (X l : MvPolynomial (ElimVar N q d) R).totalDegree ≤ 1 :=
    totalDegree_X_le_one
  have hXX : ∀ l l' : ElimVar N q d, (X l * X l' : MvPolynomial (ElimVar N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (ElimVar N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (minorDetPoly (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    totalDegree_minorDetPoly_le
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (ElimVar.scale ρ); have := totalDegree_linearFormPoly_le (d := d) B (frameSel ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((hXX _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (ElimVar.scale ρ) : MvPolynomial (ElimVar N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (ElimVar.scale ρ) : MvPolynomial (ElimVar N q d) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX ElimVar.baseScale
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (ElimVar.unitDenom f i) : MvPolynomial (ElimVar N q d) R) ^
          G).totalDegree ≤ q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX ElimVar.powScale
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (ElimVar N q d) R) r
      rw [hC, mul_zero] at hp
      have := totalDegree_linearFormPoly_le (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (ElimVar.unitDenom f i) : MvPolynomial (ElimVar N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (ElimVar.unitCoord f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (ElimVar.coprimeCoeff f); have := totalDegree_otherUnitProdPoly_le (R := R) (N := N) (d := d) f; omega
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

end DegreeBounds

-- Project 11 · P.M32123 · lines 112–163
private theorem monotone_elimStageWeight (N q d t u : ℕ) : Monotone (elimStageWeight N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [elimStageWeight]
  · show elimStageWeight N q d t u (j + 1) ≤ elimStageWeight N q d t u (j + 1) + elimMinorDegreeBound N q d t +
      (d - 1) * (4 * (elimStageWeight N q d t u (j + 1) + elimMinorDegreeBound N q d t) + 2 +
        elimStageWeightGap N q d t u)
    omega

private theorem elimPrimeCutoff_decomp (N q d t u : ℕ) :
    ∃ S : ℕ, elimPrimeCutoff N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
      elimWittDepth N q t ≤ S ∧ elimPowerParam N q t ≤ S ∧ elimInitialExponent N q d t ≤ S ∧
      elimScaleExponent N q d t ≤ S ∧ elimUnitPower N q t ≤ S ∧
      elimStageExponentNext N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem le_pow_eight_of_le_nine_mul_cube {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem elimParamBounds : ElimParamBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := elimPrimeCutoff_decomp N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hqN : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdNN : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hqNN : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨le_pow_eight_of_le_nine_mul_cube hS ?_, le_pow_eight_of_le_nine_mul_cube hS ?_,
    le_pow_eight_of_le_nine_mul_cube hS (by omega),
    le_pow_eight_of_le_nine_mul_cube hS (by omega), fun j hj => le_pow_eight_of_le_nine_mul_cube hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [elimStageExponent]; omega
    · have hj' : elimStageWeight N q d t u (j + 1) ≤ elimStageWeight N q d t u d :=
        monotone_elimStageWeight N q d t u (by omega)
      have : elimStageExponent N q d t u (j + 1) ≤ elimStageExponentNext N q d t u (d + 1) := by
        simp only [elimStageExponent, elimStageExponentNext, Nat.add_sub_cancel,
          show j + 2 - 1 = j + 1 by omega]
        omega
      omega
  · intro R _ B frameSel M M₀ s j₁ j₂ x
    refine (totalDegree_elimEquations_le B frameSel M M₀ s j₁ j₂ _ _ _ x).trans
      (le_pow_eight_of_le_nine_mul_cube hS ?_)
    have hqNG : q * N * elimUnitPower N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

/-! ## Single-Unit Degree and Parameter Bounds (`P.M86761`) -/

section UnitFormDegreeBounds

variable {R : Type} [CommRing R] {N q d : ℕ}

-- Project 11 · P.M86761 · lines 12–100
private theorem totalDegree_prod_unitFormProdPoly_le (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, unitFormProdPoly (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (unitFormProdPoly (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (totalDegree_X_le_one _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ => h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

private theorem totalDegree_unitFormElimEquations_le (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (e G totalShift r : ℕ)
    (x : ElimEqIdx N q d) :
    (unitFormElimEquations R B frameSel M M₀ s j₁ j₂ e G totalShift r x).totalDegree ≤
      q * N * G + e + r + N + 3 := by
  have hX : ∀ l : ElimVar N q d, (X l : MvPolynomial (ElimVar N q d) R).totalDegree ≤ 1 :=
    totalDegree_X_le_one
  have hXX : ∀ l l' : ElimVar N q d, (X l * X l' : MvPolynomial (ElimVar N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (ElimVar N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hCpow : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (ElimVar N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (minorDetPoly (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    totalDegree_minorDetPoly_le
  have hP := totalDegree_prod_unitFormProdPoly_le (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (ElimVar.scale ρ); have := totalDegree_linearFormPoly_le (d := d) B (frameSel ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((hXX _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (ElimVar.scale ρ) : MvPolynomial (ElimVar N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (ElimVar.scale ρ) : MvPolynomial (ElimVar N q d) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX ElimVar.baseScale
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX ElimVar.powScale
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hCpow (M : R) r
      have := totalDegree_linearFormPoly_le (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (ElimVar.unitDenom g i) : MvPolynomial (ElimVar N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (ElimVar.unitCoord g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hCpow]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (ElimVar.coprimeCoeff g)
      have hw : (otherUnitFormProdPoly (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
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

end UnitFormDegreeBounds

-- Project 11 · P.M86761 · lines 104–158
theorem monotone_auxStageWeight (N q d t u : ℕ) : Monotone (auxStageWeight N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [auxStageWeight]
  · show auxStageWeight N q d t u (j + 1) ≤ auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t +
      (d - 1) * (4 * (auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t) + 2 +
        auxStageWeightGap N q d t u)
    omega

private theorem auxPrimeCutoff_decomp (N q d t u : ℕ) :
    ∃ S : ℕ, auxPrimeCutoff N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
      auxWittDepth N q t ≤ S ∧ auxPowerParam N q t ≤ S ∧ auxInitialExponent N q d t ≤ S ∧
      auxScaleExponent N q d t ≤ S ∧ auxTotalShiftBound N q t ≤ S ∧
      auxUnitIndexCard N q t ≤ S ∧ auxStageExponentNext N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem unitFormParamBounds : UnitFormParamBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := auxPrimeCutoff_decomp N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdNN : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq' : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have hqNN : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq' hNN').trans (by rw [pow_three])
  have hL : Fintype.card (ElimVar N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      auxUnitIndexCard N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [ElimVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, auxUnitIndexCard]
    ring
  have hR : Fintype.card (ElimEqIdx N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [ElimEqIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨le_pow_eight_of_le_nine_mul_cube hS ?_, le_pow_eight_of_le_nine_mul_cube hS ?_,
    le_pow_eight_of_le_nine_mul_cube hS (by omega),
    le_pow_eight_of_le_nine_mul_cube hS (by omega), fun j hj => le_pow_eight_of_le_nine_mul_cube hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [auxStageExponent]; omega
    · have hj' : auxStageWeight N q d t u (j + 1) ≤ auxStageWeight N q d t u d :=
        monotone_auxStageWeight N q d t u (by omega)
      have : auxStageExponent N q d t u (j + 1) ≤ auxStageExponentNext N q d t u (d + 1) := by
        simp only [auxStageExponent, auxStageExponentNext, Nat.add_sub_cancel,
          show j + 2 - 1 = j + 1 by omega]
        omega
      omega
  · intro R _ B frameSel M M₀ s j₁ j₂ x
    refine (totalDegree_unitFormElimEquations_le B frameSel M M₀ s j₁ j₂ _ _ _ _ x).trans
      (le_pow_eight_of_le_nine_mul_cube hS ?_)
    have hqNG : q * N * auxUnitPower N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul hT ((auxUnitPower_le_auxTotalShiftBound q t (by omega)).trans hG)).trans h2
    omega

/-! ## Single-Unit Witness Cutoff (`P.M29243`) -/

-- Project 11 · P.M29243 · line 7
def unitFormExplicitWitnessCutoff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  unitFormWitnessCutoff unitFormArchimedeanCutoff unitFormFinitePlaceCutoff minorCutoff

/-! ## Explicit Shift and Height Envelope Bounds for `P.M64457` (`P.M82765`, `P.M45407`) -/

-- Project 11 · P.M82765 · lines 22–30
def nfPrimeShift (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3)

section BinaryHelpers

variable {x y a b : ℕ}

private theorem mul_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm

private theorem pow_le_two_pow (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm

private theorem raise_exponent (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)

private theorem add_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := raise_exponent h' hab
  rw [pow_succ]
  omega

private theorem succ_le_two_pow (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_two_pow h (b := 0) le_rfl (Nat.zero_le a)

private theorem self_le_two_pow (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

end BinaryHelpers

-- Project 11 · P.M45407 · lines 24–30
theorem nfPrimeShift_le_two_pow {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) :
    nfPrimeShift k ≤ 2 ^ (9 * x + 23) := by
  have hk2 : k + 2 ≤ 2 ^ (x + 1) := add_le_two_pow hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have hk1 : k + 1 ≤ 2 ^ (x + 1) := succ_le_two_pow hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact raise_exponent (mul_le_two_pow (mul_le_two_pow (show 32 ≤ 2 ^ 5 by norm_num) (pow_le_two_pow hk1 2))
    (add_le_two_pow (add_le_two_pow
      (mul_le_two_pow (mul_le_two_pow (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow hk2 2))
        (pow_le_two_pow hk2 5))
      (mul_le_two_pow c (pow_le_two_pow hk2 5)) (by omega))
      (mul_le_two_pow c (pow_le_two_pow hk1 3)) (by omega))) (by omega)

-- Project 11 · P.M45407 · lines 67–116
theorem heightEnvelope_explicitGrowth_le {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P)
    (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n) (hn' : 4 * n ≤ 2 ^ (800 * P))
    (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    heightEnvelope explicitGrowth a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [heightEnvelope, squareEnvelope, amplifiedGrowth, scaledGrowth, amplificationFactor, inputScale]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have hnPow : n ≤ 2 ^ (800 * P) := by omega
  have hPn : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have hPnP : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have hk8 := pow_le_two_pow hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    raise_exponent (add_le_two_pow (mul_le_two_pow (show 2 ≤ 2 ^ 1 by norm_num)
      (mul_le_two_pow (show 1000 ≤ 2 ^ 10 by norm_num) hk8))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤
      2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact raise_exponent (pow_le_two_pow hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : (2 * (1000 * k ^ 8) + 2) ^ (4 * s + 12) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    raise_exponent (pow_le_two_pow hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have hPos : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : auxiliaryHeight c n ((2 * (1000 * k ^ 8) + 2) ^ (4 * s + 12)) ≤
      2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := mul_le_two_pow (c₁.trans (mul_le_two_pow (le_refl (2 ^ 20)) (pow_le_two_pow (self_le_two_pow P) 5)))
      hnPow
    have hd : logRadius (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (logRadius_sq_le (mul_le_two_pow (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) hnPow).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := raise_exponent (b := 2 ^ 28 * (P * n * P)) (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow
      (mul_le_two_pow (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow hnPow 3)) (hd.trans (self_le_two_pow _)))
      (pow_le_two_pow hb 4)) (pow_le_two_pow hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact raise_exponent (mul_le_two_pow (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num)
      (Nat.pow_le_pow_right two_pos h₁)) (pow_le_two_pow h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize auxiliaryHeight c n ((2 * (1000 * k ^ 8) + 2) ^ (4 * s + 12)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := raise_exponent (b := 2 ^ 62 * W) (mul_le_two_pow (pow_le_two_pow (mul_le_two_pow
    (show 100 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow (mul_le_two_pow (succ_le_two_pow hR)
    (pow_le_two_pow hD 2)) 3)) 200) (pow_le_two_pow (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : explicitGrowth n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    raise_exponent (pow_le_two_pow hQ _) ((Nat.mul_le_mul_left _ (growthExponent_le_linear hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact raise_exponent (pow_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hk8)
    (succ_le_two_pow (mul_le_two_pow (succ_le_two_pow hL) hR))) 2) (by omega)

end EffectiveSubspaceReading.BranchA1
