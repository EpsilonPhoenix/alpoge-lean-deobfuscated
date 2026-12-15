import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import RationalAbc.Auxiliary.Calculus
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing

/-!
# Early Subspace Branch A: Volume-Filtered Excess Reduction and Unit-Form Elimination

Reading edition of project 11:
- `P.M29253` (lines 10–75): `placeNormProduct` nonnegativity and `volumeFilteredExcessReduction`
  (`VolumeFilteredExcessReduction`)
- `P.M73054` (lines 9–38), plus helpers from `P.M56484`, `P.M98778`, `P.M23309`, `P.M95527`:
  number-field prime selection with bounded degree (`NumberFieldPrimeSelection`,
  `NumberFieldPrimeSelectionWithDeg`, `UniformNFPrimeSelection`, `NFPrimeDegreeRelaxation`,
  `UniformNFPrimeSelectionReduction`)
- `P.M97191` (lines 11–108): multi-unit Witt system, algebraic membership, integral witness, and
  parameter bounds
- `P.M42423` (lines 10–98): single-unit Witt system, algebraic membership, integral witness, and
  parameter bounds
- `P.M28830` (lines 10–80), plus helpers from `P.M59609`: `volumeFilteredNormalized_of_unitForm_specs`
  deriving `VolumeFilteredNormalizedExcessBound` from the single-unit elimination specs
-/

open scoped BigOperators
open MvPolynomial NumberField
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Number-Field Prime Selection Helpers (`P.M95527`, `P.M56484`, `P.M98778`, `P.M23309`, `P.M59609`) -/

-- Project 11 · P.M95527 · lines 76–76
def ringIntLogHouse {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log (max 1 (house (x : F)))

-- Project 11 · P.M56484 · lines 103–119
def NumberFieldPrimeSelection (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeFieldClosure p))) ∧
      ∀ G ∈ nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (l, q.2)) (ρ q.1))
        (fun q => τ q.1) γ
        (fun j _ => (∏ i, liftForm p _ _ (X (u j, i))) ^ g j) s,
        evalWitt (PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

-- Project 11 · P.M98778 · lines 11–13
def UniformPrimeSelectionBound (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k →
    0 < n → n ≤ k → s ≤ k → PrimeSelection terminalVanishing ι κ φ n s k (B k) (B k)

-- Project 11 · P.M23309 · lines 9–13
def PrimeDegreeShiftBound (shift : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ shift k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    PrimeSelection terminalVanishing (ι × Fin d) (κ × Fin d) Unit n s (shift k) J₀ Q →
    NumberFieldPrimeSelection d ι κ n s k J₀ ((Q + 1) * shift k)

-- Project 11 · P.M59609 · lines 10–23
private theorem evalWitt_liftForm_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}
    (ζ : WittFamily p ι K) (x : ι) :
    evalWitt K (fun _ : ι => m + 1) ζ (liftForm p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have h0 : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [liftForm, aeval_X, h0, map_pow]
  exact congrArg (· ^ p ^ m) (evalWitt_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem coeff_zero_ne_zero_of_prod_eq_intCast {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {d : ℕ} {a : Fin d → WittVector p K} {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N)
    (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

/-! ## Volume-Filtered Excess Reduction (`P.M29253`) -/

section PlaceNormLogs

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M29253 · lines 10–36
theorem placeNorm_ne_zero (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem log_placeNormProduct (T : Finset (FinitePlace F)) :
    Real.log (placeNormProduct T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold placeNormProduct
  exact Real.log_prod fun v _ => placeNorm_ne_zero v

theorem log_placeNormProduct_nonneg (T : Finset (FinitePlace F)) : 0 ≤ Real.log (placeNormProduct T) := by
  rw [log_placeNormProduct]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem finitePlace_sum_sub_log_placeNormProduct_le {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (placeNormProduct T) ≤ finitePlaceExcessSum T a := by
  rw [log_placeNormProduct, ← Finset.sum_sub_distrib]
  unfold finitePlaceExcessSum
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

end PlaceNormLogs

-- Project 11 · P.M29253 · lines 38–75
theorem volumeFilteredExcessReduction : VolumeFilteredExcessReduction := by
  intro bound hVolBound N q d t u hN F _ _ hd B hB T fI fF y hy c a J hc hw hv hvol hJ ξ hξ hDot
  simp only [volumeFilteredOrthogonalShift, orthogonalBoundShift] at hJ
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
  have h5 := mul_le_mul_of_nonneg_left hTLeOver (Nat.cast_nonneg (α := ℝ) (auxVolumeCutoff N q (2 * t + 1)))
  have h6 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (auxVolumeCutoff N q (2 * t + 1))) hOverNonneg
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) hOverNonneg
  have hJNonneg : 0 ≤ J := by linarith
  have hJLeDJ : J ≤ (d : ℝ) * J := le_mul_of_one_le_left hJNonneg hd1
  have hLogTLe : Real.log (placeNormProduct T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine hVolBound N q d (2 * t + 1) u hN F hd B hB T fI fF y hy c a J hc hw hv ?_ (by linarith)
      (by linarith) ξ hξ hDot
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := finitePlace_sum_sub_log_placeNormProduct_le T a
    linarith

/-! ## Number-Field Prime Selection Specs (`P.M73054`) -/

-- Project 11 · P.M73054 · lines 9–38
def NumberFieldPrimeSelectionWithDeg (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ k * J ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeFieldClosure p))) ∧
      ∀ G ∈ nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (l, q.2)) (ρ q.1))
        (fun q => τ q.1) γ
        (fun j _ => (∏ i, liftForm p _ _ (X (u j, i))) ^ g j) s,
        evalWitt (PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def UniformNFPrimeSelection (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    NumberFieldPrimeSelection d ι κ n s k (B k) (B k)

def NFPrimeDegreeRelaxation : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    NumberFieldPrimeSelection d ι κ n s (5 * k ^ 2) J₀ Q → NumberFieldPrimeSelectionWithDeg d ι κ n s k J₀ Q

def combinedPrimeBound (B shift : ℕ → ℕ) (k : ℕ) : ℕ := (B (shift k) + 1) * (shift k + 1)

def UniformNFPrimeSelectionReduction : Prop :=
  ∀ B shift : ℕ → ℕ, UniformPrimeSelectionBound B → PrimeDegreeShiftBound shift →
    UniformNFPrimeSelection (combinedPrimeBound B shift)

/-! ## Multi-Unit Witt System and Witness Specs (`P.M97191`) -/

-- Project 11 · P.M97191 · lines 11–41
def multiUnitSystem (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) :
    MultiUnitElimEqIdx N q d (frameMaxExponent N t) → MvPolynomial (MultiUnitElimVar N q d (frameMaxExponent N t)) R :=
  multiUnitElimEquations R B frameSel M M₀ s j₁ j₂ (frameScaleExponent N q d t) (frameUnitPower N q t)
    (frameTotalShiftBound N q t)

def multiUnitNullSpace (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (m k : ℕ)
    (ρ : MultiUnitElimEqIdx N q d r₁ → MvPolynomial (MultiUnitElimVar N q d r₁) R)
    (τ : MultiUnitElimVar N q d r₁ → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : MultiUnitElimVar N q d r₁ × Fin d => m) :=
  nullFiltration (ι := MultiUnitElimVar N q d r₁ × Fin d) (κ := MultiUnitElimEqIdx N q d r₁ × Fin d) (φ := Unit) p
    (PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : MultiUnitElimVar N q d r₁ × Fin d => m) (PrimeFieldClosure p) (l, x.2))
      (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, liftForm p _ _ (X (multiUnitElimTargetVar j, i))) ^ g j)

def MultiUnitAlgebraicMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], framePrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    s ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    liftForm p _ (PrimeFieldClosure p)
        (∏ i, X (MultiUnitElimVar.powScale, i) ^ frameInitialExponent N q d t *
          X (MultiUnitElimVar.gcdVal, i) ^ frameMinorDegreeBound N q d t *
          X (MultiUnitElimVar.detTwo, i) ^ ex i) ∈
      multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
        (framePrimeCutoff N q d t u)
        (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
        (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h') (frameStageExponent N q d t u) (d + 1)

section MultiUnitWitness

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M97191 · lines 46–68
def multiUnitDeterminantProd {N q d r₁ : ℕ} (z : MultiUnitElimVar N q d r₁ → 𝓞 F)
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z MultiUnitElimVar.powScale) * Algebra.norm ℤ (z MultiUnitElimVar.gcdVal) *
    Algebra.norm ℤ (z MultiUnitElimVar.detTwo) * M * M₀ * ∏ f, Algebra.norm ℤ (B f).det

structure MultiUnitIntegralWitness (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ)
    (z : MultiUnitElimVar N q d (frameMaxExponent N t) → 𝓞 F) : Prop where
  rel : ∀ x, eval z (multiUnitSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x) = 0
  coeff : ∀ x a, ringIntLogHouse ((multiUnitSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, ringIntLogHouse (z l) ≤ frameVarWeight N q d t c h' l * J
  weight : ∀ l, frameVarWeight N q d t c h' l ≤ framePrimeCutoff N q d t u
  cBounds : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hNonneg : 0 ≤ h'
  shiftLe : s ≤ d
  jNe : j₁ ≠ j₂
  normTargetBounds : ∀ j ≤ d,
    integerLogHeight (Algebra.norm ℤ (z (multiUnitElimTargetVar j))) ≤ (framePrimeCutoff N q d t u : ℝ) * J ∧
    0 ≤ frameStageTargetWeight N q d t u h' j ∧
    frameStageTargetWeight N q d t u h' j + 1 / (framePrimeCutoff N q d t u : ℝ) ≤
      frameStageExponent N q d t u j * (integerLogHeight (Algebra.norm ℤ (z (multiUnitElimTargetVar j))) / J)
  ne : multiUnitDeterminantProd z B M M₀ ≠ 0
  small : integerLogHeight (multiUnitDeterminantProd z B M M₀) ≤ (framePrimeCutoff N q d t u : ℝ) * J

end MultiUnitWitness

-- Project 11 · P.M97191 · lines 71–108
def MultiUnitWitnessExistence (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (fI : InfinitePlace F → Fin q) (fF : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finitePlaceTotalSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (z : MultiUnitElimVar N q d (frameMaxExponent N t) → 𝓞 F) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
      (j₁ j₂ : Fin N) (c' : Fin d → Fin N → ℝ) (h' : ℝ),
      MultiUnitIntegralWitness N q d t u B frameSel M M₀ s j₁ j₂ c' h'
        ((cF N q d t u : ℝ) * integralMatrixOverhead B) J z

def MultiUnitParamBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (MultiUnitElimVar N q d (frameMaxExponent N t)) ≤ framePrimeCutoff N q d t u ∧
    Fintype.card (MultiUnitElimEqIdx N q d (frameMaxExponent N t)) ≤ framePrimeCutoff N q d t u ∧
    d + 1 ≤ framePrimeCutoff N q d t u ∧
    frameWittDepth N q t + 1 ≤ framePrimeCutoff N q d t u ∧
    (∀ j ≤ d, frameStageExponent N q d t u j ≤ framePrimeCutoff N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ)
      (s : ℕ) (j₁ j₂ : Fin N) (x : MultiUnitElimEqIdx N q d (frameMaxExponent N t)),
      (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂ x).totalDegree ≤ framePrimeCutoff N q d t u

def IntegralOverheadLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ integralMatrixOverhead B

/-! ## Single-Unit Witt System and Witness Specs (`P.M42423`) -/

-- Project 11 · P.M42423 · lines 10–37
def unitFormSystem (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) :
    ElimEqIdx N q d → MvPolynomial (ElimVar N q d) R :=
  unitFormElimEquations R B frameSel M M₀ s j₁ j₂ (auxScaleExponent N q d t) (auxUnitPower N q t)
    (auxTotalShiftBound N q t) (auxPowerParam N q t)

def unitFormNullSpace (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (m k : ℕ)
    (ρ : ElimEqIdx N q d → MvPolynomial (ElimVar N q d) R) (τ : ElimVar N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => m) :=
  nullFiltration (ι := ElimVar N q d × Fin d) (κ := ElimEqIdx N q d × Fin d) (φ := Unit) p
    (PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : ElimVar N q d × Fin d => m) (PrimeFieldClosure p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, liftForm p _ _ (X (elimTargetVar j, i))) ^ g j)

def UnitFormAlgebraicMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], auxPrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    s ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    liftForm p _ (PrimeFieldClosure p)
        (∏ i, X (ElimVar.powScale, i) ^ auxInitialExponent N q d t *
          X (ElimVar.gcdVal, i) ^ auxMinorDegreeBound N q d t *
          X (ElimVar.detTwo, i) ^ ex i) ∈
      unitFormNullSpace p N q d σ (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
        (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h') (auxStageExponent N q d t u) (d + 1)

section UnitFormWitness

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M42423 · lines 42–63
def unitFormDeterminantProd {N q d : ℕ} (z : ElimVar N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z ElimVar.powScale) * Algebra.norm ℤ (z ElimVar.gcdVal) * Algebra.norm ℤ (z ElimVar.detTwo) *
    M * M₀ * ∏ f, Algebra.norm ℤ (B f).det

structure UnitFormIntegralWitness (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ)
    (z : ElimVar N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (unitFormSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x) = 0
  coeff : ∀ x a, ringIntLogHouse ((unitFormSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, ringIntLogHouse (z l) ≤ auxVarWeight N q d t c h' l * J
  weight : ∀ l, auxVarWeight N q d t c h' l ≤ auxPrimeCutoff N q d t u
  cBounds : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hNonneg : 0 ≤ h'
  shiftLe : s ≤ d
  jNe : j₁ ≠ j₂
  normTargetBounds : ∀ j ≤ d,
    integerLogHeight (Algebra.norm ℤ (z (elimTargetVar j))) ≤ (auxPrimeCutoff N q d t u : ℝ) * J ∧
    0 ≤ auxStageTargetWeight N q d t u h' j ∧
    auxStageTargetWeight N q d t u h' j + 1 / (auxPrimeCutoff N q d t u : ℝ) ≤
      auxStageExponent N q d t u j * (integerLogHeight (Algebra.norm ℤ (z (elimTargetVar j))) / J)
  ne : unitFormDeterminantProd z B M M₀ ≠ 0
  small : integerLogHeight (unitFormDeterminantProd z B M M₀) ≤ (auxPrimeCutoff N q d t u : ℝ) * J

end UnitFormWitness

-- Project 11 · P.M42423 · lines 66–98
def UnitFormWitnessExistence (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (fI : InfinitePlace F → Fin q) (fF : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finitePlaceTotalSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    (auxVolumeCutoff N q t : ℝ) * Real.log (placeNormProduct T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (z : ElimVar N q d → 𝓞 F) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ),
      UnitFormIntegralWitness N q d t u B frameSel M M₀ s j₁ j₂ c' h'
        ((cF N q d t u : ℝ) * integralMatrixOverhead B) J z

def UnitFormParamBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (ElimVar N q d) ≤ auxPrimeCutoff N q d t u ∧
    Fintype.card (ElimEqIdx N q d) ≤ auxPrimeCutoff N q d t u ∧
    d + 1 ≤ auxPrimeCutoff N q d t u ∧
    auxWittDepth N q t + 1 ≤ auxPrimeCutoff N q d t u ∧
    (∀ j ≤ d, auxStageExponent N q d t u j ≤ auxPrimeCutoff N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ)
      (s : ℕ) (j₁ j₂ : Fin N) (x : ElimEqIdx N q d),
      (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂ x).totalDegree ≤ auxPrimeCutoff N q d t u

/-! ## Combining Prime Selection and Unit-Form Elimination (`P.M28830`) -/

-- Project 11 · P.M28830 · lines 10–80
theorem volumeFilteredNormalized_of_unitForm_specs {bound cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d →
      NumberFieldPrimeSelection d (ElimVar N q d) (ElimEqIdx N q d) (auxWittDepth N q t + 1) (d + 1)
        (5 * auxPrimeCutoff N q d t u ^ 2) (bound N q d t u) (bound N q d t u))
    (hW : NFPrimeDegreeRelaxation) (hP : UnitFormParamBounds) (hD : IntegralOverheadLowerBound)
    (hF : UnitFormWitnessExistence cF) (hA : UnitFormAlgebraicMembership) :
    VolumeFilteredNormalizedExcessBound fun N q d t u => (bound N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd B hB T fI fF y hy c a J hc hFloor hFormNe hGe2 hLogNorm hTotalSum hw hv hvol
    hJ hVolT ξ hξ hDot
  by_contra hcon
  push Not at hcon
  have hdPos : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hCardVar, hCardEq, hDegSucc, hDepthSucc, hExpLe, hTotalDeg⟩ := hP N q d t u hN hdPos
  obtain ⟨hD0, hD1⟩ := hD F q N B
  have hCutPos : 0 < auxPrimeCutoff N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = bound N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * integralMatrixOverhead B := ⟨_, rfl⟩
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have hOverGe1 : (1 : ℝ) ≤ integralMatrixOverhead B := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * integralMatrixOverhead B ≤ J := by
    simp only [← hQ] at hJ
    push_cast at hJ
    exact hJ
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * integralMatrixOverhead B =
      Q * o + Q * integralMatrixOverhead B + o + integralMatrixOverhead B := by rw [ho]; ring
  have hoNonneg : 0 ≤ o := by rw [ho]; positivity
  have hQLe : (Q : ℝ) ≤ Q * integralMatrixOverhead B := le_mul_of_one_le_right hQNonneg hOverGe1
  have hQDiscr : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * integralMatrixOverhead B :=
    mul_le_mul_of_nonneg_left hD1 hQNonneg
  have hsum : Q * o + Q * integralMatrixOverhead B + o + integralMatrixOverhead B ≤ J := e1 ▸ hJ'
  have hQOverNonneg : 0 ≤ (Q : ℝ) * integralMatrixOverhead B := mul_nonneg hQNonneg (by linarith only [hOverGe1])
  have hQoNonneg : 0 ≤ (Q : ℝ) * o := mul_nonneg hQNonneg hoNonneg
  have hQoLeJ : (Q : ℝ) * o ≤ J := by linarith only [hsum, hQOverNonneg, hoNonneg, hOverGe1]
  have hQLeJ : (Q : ℝ) ≤ J := by linarith only [hsum, hQLe, hQoNonneg, hoNonneg, hOverGe1]
  have hQDiscrLeJ : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    linarith only [hsum, hQDiscr, hQoNonneg, hoNonneg, hOverGe1]
  have hoLeJ : o ≤ J := by linarith only [hsum, hQoNonneg, hQOverNonneg, hOverGe1]
  obtain ⟨z, frameSel, M, M₀, s, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd B hB T fI fF y hy c a J hc hFloor hFormNe hGe2 hLogNorm hTotalSum hw hv hvol
      (ho ▸ hoLeJ) hVolT ξ hξ hDot hcon
  rw [← ho] at fd
  have hON := hO N q d t u hN hdPos
  rw [← hQ] at hON
  obtain ⟨p, hp, σ, hpDet, hkp, hσ, hNull⟩ := hW d (ElimVar N q d) (ElimEqIdx N q d) (auxWittDepth N q t + 1)
    (d + 1) (auxPrimeCutoff N q d t u) Q Q hCutPos hON F hd J z
    (unitFormSystem N q d t (𝓞 F) B frameSel M M₀ s j₁ j₂) elimTargetVar (auxStageExponent N q d t u)
    (auxVarWeight N q d t c' h') (auxStageTargetWeight N q d t u h') (unitFormDeterminantProd z B M M₀)
    hQLeJ hQDiscrLeJ (fun l => ⟨fd.size l, fd.weight l⟩)
    (fun i => ⟨hTotalDeg _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hQNonneg).trans hQoLeJ, fd.rel i⟩)
    (fun j hj => ⟨hExpLe j (by omega), (fd.normTargetBounds j (by omega)).1, (fd.normTargetBounds j (by omega)).2.1,
      (fd.normTargetBounds j (by omega)).2.2⟩) fd.ne fd.small
  have hNotDvdDet : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ unitFormDeterminantProd z B M M₀) → False :=
    fun h1 h2 => hpDet (h1.trans h2)
  have hNotDvdM : ¬ (p : ℤ) ∣ M := fun h => hNotDvdDet h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hNotDvdM₀ : ¬ (p : ℤ) ∣ M₀ := fun h => hNotDvdDet h ((dvd_mul_left _ _).mul_right _)
  have hBDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0 := fun i f =>
    coeff_zero_ne_zero_of_prod_eq_intCast (hσ (B f).det)
      (fun h => hNotDvdDet h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hdPos p hkp
    (𝓞 F) σ B frameSel M M₀ s j₁ j₂ fd.shiftLe fd.jNe hNotDvdM hNotDvdM₀ hBDet
    c' h' fd.cBounds fd.hNonneg
  have hz := hNull _ hmem
  have hPowScale := coeff_zero_ne_zero_of_prod_eq_intCast (hσ (z ElimVar.powScale)) (fun h => hNotDvdDet h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hGcd := coeff_zero_ne_zero_of_prod_eq_intCast (hσ (z ElimVar.gcdVal)) (fun h => hNotDvdDet h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hDetTwo := coeff_zero_ne_zero_of_prod_eq_intCast (hσ (z ElimVar.detTwo)) (fun h => hNotDvdDet h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, evalWitt_liftForm_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hPowScale i)))
      (pow_ne_zero _ (pow_ne_zero _ (hGcd i)))) (pow_ne_zero _ (pow_ne_zero _ (hDetTwo i)))) hz

end EffectiveSubspaceReading
