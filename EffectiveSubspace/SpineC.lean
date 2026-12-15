import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import RationalAbc.Auxiliary.Basic
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.Certificates.Derivative
import RationalAbc.Certificates.Lift
import RationalAbc.Membership.Evaluation
import RationalAbc.Membership.FactorMembership
import RationalAbc.Membership.Weights
import RationalAbc.ProductCutoff
import RationalAbc.Weights.Coordinates
import RationalAbc.Weights.DegreeBound
import RationalAbc.Weights.Filtration
import RationalAbc.WeightedPoint.Vanishing

/-!
# Effective Subspace Spine C Core

Reading edition of project 11 Spine C core and helper modules:
- `P.M88377` (lines 9–41): `productNullFiltration`, `productDegAccum`, and `ProductSpecializationSpec`
- `P.M92893` (lines 15–136): multi-unit Witt certificate framework and assembly specifications
- `P.M23768` (lines 14–127): single-unit Witt certificate framework and assembly specifications
- `P.M38499` (lines 15–140): weight-filtration evaluation bounds and first-order Taylor remainder
- `P.M61058` (lines 8–79) & `P.M63321` (lines 57–79): Frobenius-lifted relation membership
- `P.M54303` (lines 8–49): homogenized Witt family and weight/substitution specification types
- `P.M44980` (lines 11–231): slot-degree and linear-combination weight bounds
- `P.M05810` (lines 13–127): exact-weight Teichmüller homogeneity and inverse matrix substitution
- `P.M92587` (lines 10–138) & `P.M57126` (lines 41–141): product-power span membership
-/

open scoped BigOperators
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Product Null Filtration and Specialization (`P.M88377`) -/

-- Project 11 · P.M88377 · lines 9–14
def productNullFiltration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : WittFamily p (κ × Fin d) (WittCoordinatePolynomial K fun _ : ι × Fin d => m + 1))
    (u : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : ι × Fin d => m + 1) :=
  nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, liftForm p _ K (X (u j, i))) ^ g j)

-- Project 11 · P.M88377 · lines 16–19
def productDegAccum (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => productDegAccum d κ G (j + 1) + κ + (d - 1) * G (j + 2)

-- Project 11 · P.M88377 · lines 21–41
def ProductSpecializationSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
    (d m k halfK integerShift kY : ℕ)
    (r : WittFamily p (κ × Fin d) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × Fin d => m + 1))
    (u : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ)
    (Y : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × Fin d => m + 1)
    (yWeight : ℝ) (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → u j = cc ∧ g j = G (j + 1) ∧
      yWeight + max (τ a) (τ cc) * productDegAccum d integerShift G (j + 1) ≤ γ j) →
    kY + 4 * (productDegAccum d integerShift G (d + 1) + G (d + 1) + integerShift + 2) ≤ halfK →
    2 * halfK ≤ k →
    (∀ i, liftForm p _ (PrimeFieldClosure p)
        (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ : PrimeFieldClosure p)) ∈
      relationSpace p (PrimeFieldClosure p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ integerShift) →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) 1 kY →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) (fun x => τ x.1) yWeight →
    Y * liftForm p _ (PrimeFieldClosure p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (productNullFiltration p (PrimeFieldClosure p) d m k r u τ γ g 1 ⊔
          relationSpace p (PrimeFieldClosure p) (m + 1) k r) *
        weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) 1 halfK →
    ∃ e : Fin d → ℕ, Y * liftForm p _ (PrimeFieldClosure p) (∏ i, X (cc, i) ^ e i) ∈
      productNullFiltration p (PrimeFieldClosure p) d m k r u τ γ g (d + 1)

/-! ## Multi-Unit Witt Certificate Framework (`P.M92893`) -/

section MultiUnitFramework

variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M92893 · lines 15–22
def multiUnitRelationFamily (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (m : ℕ) :
    WittFamily p (MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => wittVariables p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => m)
      (PrimeFieldClosure p) (l, x.2))
    (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂ x.1)

-- Project 11 · P.M92893 · lines 24–28
def multiUnitRowCombination (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => m) (a b) *
    wittVariables p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => m)
      (PrimeFieldClosure p) (MultiUnitElimVar.y b j, i)

-- Project 11 · P.M92893 · lines 30–34
def multiUnitScaledEval (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => m :=
  liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^ frameInitialExponent N q d t *
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m) (multiUnitRowCombination p N q d t m i a) P

-- Project 11 · P.M92893 · lines 36–39 · P.M23768 · lines 34–37
def inverseMappedMatrix (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d) (f : Fin q) :
    Matrix (Fin N) (Fin N) (WittVector p (PrimeFieldClosure p)) :=
  ((B f).map (σ i))⁻¹

end MultiUnitFramework

-- Project 11 · P.M92893 · lines 42–55
def multiUnitLiftedProd (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1 :=
  liftForm p _ (PrimeFieldClosure p)
    (∏ i : Fin d, X (MultiUnitElimVar.powScale, i) ^ frameInitialExponent N q d t *
      X (MultiUnitElimVar.gcdVal, i) ^ frameMinorDegreeBound N q d t)

def multiUnitLiftedBinaryProd (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) :
    WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1 :=
  liftForm p _ (PrimeFieldClosure p)
    (∏ i : Fin d, aeval ![X (MultiUnitElimVar.detOne, i), X (MultiUnitElimVar.detTwo, i)] (h i))

def multiUnitEvalWeightBound (N q d t : ℕ) : ℕ :=
  (frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) +
    framePolyDegreeBound N q d t + frameTotalShiftBound N q t + frameUnitIndexCard N q t + 4) ^ 4

def multiUnitHalfCutoff (N q d t u : ℕ) : ℕ := framePrimeCutoff N q d t u / 2

-- Project 11 · P.M92893 · lines 57–74
def MultiUnitWeightedEvalReduction : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], framePrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ framePolyDegreeBound N q d t →
    (∀ f j, evalWitt (PrimeFieldClosure p) _ (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N
        (inverseMappedMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight {j}) (frameSeriesShift N q t * frameInitialExponent N q d t)) →
    ∃ R' : WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1,
      R' ∈ weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t) ∧
      R' ∈ weightAtMost p _ _ (fun x => frameVarWeight N q d t c h' x.1)
        (frameStageTargetWeight N q d t u h' 0 / d) ∧
      multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a P - R' ∈
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
        weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t)

-- Project 11 · P.M92893 · lines 76–95
def MultiUnitExactWeightEvalReduction : Prop :=
  MonomialShiftDerivativeSpec → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], framePrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ framePolyDegreeBound N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ frameMaxExponent N t) →
      evalWitt (PrimeFieldClosure p) _ (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N e)
          (evalWitt (PrimeFieldClosure p) _ (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N
              (inverseMappedMatrix p N q d σ B i f)) P) ∈
        headExponentAtLeast p (PrimeFieldClosure p) (frameWittDepth N q t) N
          ((frameSeriesShift N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - frameOverheadParam N q) *
            frameInitialExponent N q d t +
          (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1))) →
    multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a P ∈
      (Submodule.span (PrimeFieldClosure p)
          {liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.prodScale, i)) ^ frameInitialExponent N q d t} ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
        weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t)

-- Project 11 · P.M92893 · lines 97–111
def MultiUnitBinaryFormCertExistence : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], framePrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    s ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ frameMinorDegreeBound N q d t) ∧
    multiUnitLiftedProd p N q d t * multiUnitLiftedBinaryProd p N q d t h ∈
      (multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h') (frameStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
        weightAtMost p _ _ 1 (multiUnitHalfCutoff N q d t u)

-- Project 11 · P.M92893 · lines 113–123
def MultiUnitLiftedRelationsMembership : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N)
    (x : MultiUnitElimEqIdx N q d (frameMaxExponent N t)) (i : Fin d), 1 ≤ framePrimeCutoff N q d t u →
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (map ((iterateFrobenius (PrimeFieldClosure p) p (frameWittDepth N q t)).comp
            ((WittVector.constantCoeff).comp (σ i)))
          (rename (fun l => (l, i)) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂ x))) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))

-- Project 11 · P.M92893 · lines 125–136
def MultiUnitBinaryFormCertAssembly : Prop :=
  FrameAuxiliaryPolySpec → MonomialShiftDerivativeSpec → FrameDerivativeSpec → MinorEliminationIdealSpec →
    MultiUnitLiftedRelationsMembership → MultiUnitWeightedEvalReduction →
    MultiUnitExactWeightEvalReduction → MultiUnitBinaryFormCertExistence

def MultiUnitHalfWeightBudgetBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (frameInitialExponent N q d t + frameMinorDegreeBound N q d t) : ℕ) +
        4 * (frameStageWeight N q d t u (d + 1) + frameStageExponentNext N q d t u (d + 1) +
          frameMinorDegreeBound N q d t + 2) ≤ multiUnitHalfCutoff N q d t u ∧
      2 * multiUnitHalfCutoff N q d t u ≤ framePrimeCutoff N q d t u

def MultiUnitProductClosureAssembly : Prop :=
  MultiUnitBinaryFormCertExistence → ProductSpecializationSpec → MultiUnitHalfWeightBudgetBounds →
    MultiUnitLiftedRelationsMembership → MultiUnitAlgebraicMembership

/-! ## Single-Unit Witt Certificate Framework (`P.M23768`) -/

section UnitFormFramework

variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M23768 · lines 14–20
def unitFormRelationFamily (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (m : ℕ) :
    WittFamily p (ElimEqIdx N q d × Fin d)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => wittVariables p (fun _ : ElimVar N q d × Fin d => m) (PrimeFieldClosure p) (l, x.2))
    (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂ x.1)

-- Project 11 · P.M23768 · lines 22–26
def unitFormRowCombination (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : ElimVar N q d × Fin d => m) (a b) *
    wittVariables p (fun _ : ElimVar N q d × Fin d => m) (PrimeFieldClosure p) (ElimVar.y b j, i)

-- Project 11 · P.M23768 · lines 28–32
def unitFormScaledEval (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => m :=
  liftForm p _ (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^ auxInitialExponent N q d t *
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m) (unitFormRowCombination p N q d m i a) P

end UnitFormFramework

-- Project 11 · P.M23768 · lines 40–52
def unitFormLiftedProd (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1 :=
  liftForm p _ (PrimeFieldClosure p)
    (∏ i : Fin d, X (ElimVar.powScale, i) ^ auxInitialExponent N q d t *
      X (ElimVar.gcdVal, i) ^ auxMinorDegreeBound N q d t)

def unitFormLiftedBinaryProd (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1 :=
  liftForm p _ (PrimeFieldClosure p)
    (∏ i : Fin d, aeval ![X (ElimVar.detOne, i), X (ElimVar.detTwo, i)] (h i))

def unitFormEvalWeightBound (N q d t : ℕ) : ℕ :=
  (auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) +
    auxPolyDegreeBound N q d t + auxTotalShiftBound N q t + auxUnitIndexCard N q t + 4) ^ 4

def unitFormHalfCutoff (N q d t u : ℕ) : ℕ := auxPrimeCutoff N q d t u / 2

-- Project 11 · P.M23768 · lines 54–71
def UnitFormWeightedEvalReduction : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], auxPrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ auxPolyDegreeBound N q d t →
    (∀ f j, evalWitt (PrimeFieldClosure p) _ (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N
        (inverseMappedMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight {j}) (frameSeriesShift N q t * auxInitialExponent N q d t)) →
    ∃ R' : WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1,
      R' ∈ weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t) ∧
      R' ∈ weightAtMost p _ _ (fun x => auxVarWeight N q d t c h' x.1)
        (auxStageTargetWeight N q d t u h' 0 / d) ∧
      unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a P - R' ∈
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
        weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t)

-- Project 11 · P.M23768 · lines 73–88
def UnitFormEvalDivisibilityReduction : Prop :=
  PowerSeriesSpec → FrameDerivativeSpec → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], auxPrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ auxPolyDegreeBound N q d t →
    (∀ f j, evalWitt (PrimeFieldClosure p) _ (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N
        (inverseMappedMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight {j}) (frameSeriesShift N q t * auxInitialExponent N q d t + 1)) →
    unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a P ∈
      (Submodule.span (PrimeFieldClosure p)
          {liftForm p _ (PrimeFieldClosure p) (X (ElimVar.prodScale, i)) ^ auxInitialExponent N q d t} ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
        weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t)

-- Project 11 · P.M23768 · lines 90–103
def UnitFormBinaryFormProductReduction : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], auxPrimeCutoff N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N),
    s ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ auxMinorDegreeBound N q d t) ∧
    unitFormLiftedProd p N q d t * unitFormLiftedBinaryProd p N q d t h ∈
      (unitFormNullSpace p N q d σ (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h') (auxStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
        weightAtMost p _ _ 1 (unitFormHalfCutoff N q d t u)

-- Project 11 · P.M23768 · lines 105–115
def UnitFormLiftedRelationMembership : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N)
    (x : ElimEqIdx N q d) (i : Fin d), 1 ≤ auxPrimeCutoff N q d t u →
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (map ((iterateFrobenius (PrimeFieldClosure p) p (auxWittDepth N q t)).comp
            ((WittVector.constantCoeff).comp (σ i)))
          (rename (fun l => (l, i)) (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂ x))) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))

-- Project 11 · P.M23768 · lines 117–127
def UnitFormBinaryFormReductionAssembly : Prop :=
  AuxiliarySpec → PowerSeriesSpec → FrameDerivativeSpec → MinorEliminationIdealSpec →
    UnitFormLiftedRelationMembership → UnitFormWeightedEvalReduction →
    UnitFormEvalDivisibilityReduction → UnitFormBinaryFormProductReduction

def UnitFormHalfWeightBudgetBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (auxInitialExponent N q d t + auxMinorDegreeBound N q d t) : ℕ) +
        4 * (auxStageWeight N q d t u (d + 1) + auxStageExponentNext N q d t u (d + 1) +
          auxMinorDegreeBound N q d t + 2) ≤ unitFormHalfCutoff N q d t u ∧
      2 * unitFormHalfCutoff N q d t u ≤ auxPrimeCutoff N q d t u

def UnitFormProductClosureAssembly : Prop :=
  UnitFormBinaryFormProductReduction → ProductSpecializationSpec → UnitFormHalfWeightBudgetBounds →
    UnitFormLiftedRelationMembership → UnitFormAlgebraicMembership

/-! ## Weight Filtration Evaluation and Taylor Remainder (`P.M38499`) -/

section WeightFiltrationEvaluation

variable {p : ℕ} [Fact p.Prime]

section Degrees

variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M38499 · lines 15–19
omit [Fact p.Prime] in
private theorem indexWeight_one_eq_sum_coordWeight (a : WittMultiIndex dep) :
    indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * coordWeight p v := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

-- Project 11 · P.M38499 · lines 21–25
private theorem one_mem_weightAtMost_zero : (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  simpa using pow_mem_weightAtMost (Submodule.zero_mem (weightAtMost p dep K 1 0)) 0

private theorem one_mem_exactWeight_zero : (1 : WittCoordinatePolynomial K dep) ∈ exactWeight p dep K 1 0 := by
  simpa using exactWeight_pow (Submodule.zero_mem (exactWeight p dep K 1 0)) 0

-- Project 11 · P.M38499 · lines 27–47
private theorem prod_pow_mem_weightAtMost {σ : Type} (s : Finset σ) (f : σ → WittCoordinatePolynomial K dep)
    (e : σ → ℕ) (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ weightAtMost p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ weightAtMost p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost_zero
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact mul_mem_weightAtMost (pow_mem_weightAtMost (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem prod_pow_mem_exactWeight {σ : Type} (s : Finset σ) (f : σ → WittCoordinatePolynomial K dep)
    (e : σ → ℕ) (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ exactWeight p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ exactWeight p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_exactWeight_zero
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact exactWeight_mul (exactWeight_pow (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

-- Project 11 · P.M38499 · lines 49–66
omit [Fact p.Prime] in
private theorem weightAtMost_one_mono {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K 1 γ) : Q ∈ weightAtMost p dep K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hγ

omit [Fact p.Prime] in
private theorem monomial_mem_exactWeight (I : WittMultiIndex dep) :
    (monomial I 1 : WittCoordinatePolynomial K dep) ∈ exactWeight p dep K 1 (indexWeight p 1 I) :=
  mem_exactWeight_iff.2 fun _ ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem eq_zero_of_mem_exactWeight_neg {γ : ℝ} (hγ : γ < 0) {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ exactWeight p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mem_exactWeight_iff.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)

end Degrees

section Values

variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (dep' : ι' → ℕ)

-- Project 11 · P.M38499 · lines 72–84
theorem evalWitt_mem_weightAtMost_of_scaled (z : WittFamily p ι (WittCoordinatePolynomial K dep')) {c : ℝ}
    (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ weightAtMost p dep' K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K 1 γ) :
    evalWitt K dep z Q ∈ weightAtMost p dep' K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [evalWitt, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (weightAtMost_one_mono ?_ (prod_pow_mem_weightAtMost a.support _ a
    (fun v => c * coordWeight p v) fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * coordWeight p v) = c * indexWeight p 1 a := by
        rw [indexWeight_one_eq_sum_coordWeight, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hc

-- Project 11 · P.M38499 · lines 86–99
theorem evalWitt_mem_exactWeight_of_scaled (z : WittFamily p ι (WittCoordinatePolynomial K dep')) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ exactWeight p dep' K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ exactWeight p dep K 1 γ) :
    evalWitt K dep z Q ∈ exactWeight p dep' K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [evalWitt, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prod_pow_mem_exactWeight a.support _ a (fun v => c * coordWeight p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * coordWeight p v) = c * γ := by
    rw [← mem_exactWeight_iff.1 hQ a ha, indexWeight_one_eq_sum_coordWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h

end Values

section Taylor

variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

-- Project 11 · P.M38499 · lines 105–140
theorem evalWitt_add_sub_lowOrder_mem_relationSpace_mul (Q : WittCoordinatePolynomial K fun _ : Fin N => n)
    {γ c : ℝ} (hQ : Q ∈ exactWeight p _ K 1 γ) (hγ : γ ≤ k) (hc : 0 ≤ c)
    (x ε : WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : ι => n))
    (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n))
    (E : WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : κ => n))
    (hx : ∀ j, ∀ l < n, (x j).coeff l ∈ weightAtMost p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ exactWeight p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (mapFamily (evalWitt K _ r).toRingHom E j)) :
    evalWitt K _ (x + ε) Q - ∑ I ∈ (expandAtSum p _ K Q).support with indexWeight p 1 I < 1,
        evalWitt K _ x (wittDerivative p K I Q) * evalWitt K _ ε (monomial I 1) ∈
      relationSpace p K n k r * weightAtMost p _ K 1 (c * γ) := by
  classical
  rw [evalWitt_add x ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => indexWeight p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := derivative_exactWeight I hQ
  by_cases hIγ : indexWeight p 1 I ≤ γ
  · have hεEq : evalWitt K _ ε (monomial I 1) = evalWitt K _ r (evalWitt K _ E (monomial I 1)) := by
      rw [evalWitt_congr (K := K) (dep := fun _ : Fin N => n) hε, AlgHom.toRingHom_eq_coe, ← map_evalWitt]
    have hEWeight : evalWitt K _ E (monomial I 1) ∈ exactWeight p (fun _ : κ => n) K 1 (indexWeight p 1 I) := by
      have h := evalWitt_mem_exactWeight_of_scaled (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomial_mem_exactWeight I)
      rwa [one_mul] at h
    rw [mul_comm (evalWitt K (fun _ : Fin N => n) x (wittDerivative p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [hεEq]
      refine Submodule.mem_map_of_mem (f := (evalWitt K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact mem_weightAtLeast_iff.2 fun a ha => (mem_exactWeight_iff.1 hEWeight a ha).symm ▸ hI.2
      · exact mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hEWeight a ha).trans_le (hIγ.trans hγ)
    · refine weightAtMost_one_mono ?_ (evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => n)
        (fun _ : ι => n) x hc hx (exactWeight_implies_upper_bound hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (indexWeight_nonneg (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [eq_zero_of_mem_exactWeight_neg (sub_neg.2 (not_le.1 hIγ)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _

end Taylor

end WeightFiltrationEvaluation

/-! ## Frobenius-Lifted Relation Membership (`P.M61058`, `P.M63321`) -/

section FrobeniusLiftedRelations

-- Project 11 · P.M61058 · lines 8–12
theorem wittConstantCoeff_map {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S') (w : WittVector p S) :
    WittVector.constantCoeff (WittVector.map f w) = f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

-- Project 11 · P.M61058 · line 14
def zerothCoordIdx {κ : Type} (m : ℕ) (l : κ) : WittCoordIdx fun _ : κ => m + 1 :=
  ⟨(l, 0), Nat.succ_pos m⟩

-- Project 11 · P.M61058 · lines 16–23
theorem indexWeight_zerothCoordIdx_pow (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    indexWeight p (1 : κ → ℝ) (Finsupp.single (zerothCoordIdx m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, zerothCoordIdx, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

-- Project 11 · P.M61058 · lines 25–55
theorem liftForm_frobenius_rename_eval₂ (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (PrimeFieldClosure p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    liftForm p (fun _ : ι × κ => m + 1) (PrimeFieldClosure p)
        (map ((iterateFrobenius (PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))
          (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => wittVariables p (fun _ : ι × κ => m + 1) (PrimeFieldClosure p) (l, i)) f)) ^ p ^ m := by
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  have : CharP (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  have : ExpChar (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × κ => m + 1) p :=
    ExpChar.prime (Fact.out : p.Prime)
  have h : (liftForm p (fun _ : ι × κ => m + 1) (PrimeFieldClosure p)).toRingHom.comp
      ((map ((iterateFrobenius (PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => wittVariables p (fun _ : ι × κ => m + 1) (PrimeFieldClosure p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, wittConstantCoeff_map, iterateFrobenius_def, liftForm, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, liftForm, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

private theorem liftForm_frobenius_eval₂_mem_relationSpace {p : ℕ} [Fact p.Prime] {ι κ : Type}
    (m k : ℕ) (hk : 1 ≤ k) (R : Type) [CommRing R] (σ : R →+* WittVector p (PrimeFieldClosure p))
    (x : κ) (i : Fin d) (f : MvPolynomial ι R)
    (rel : WittFamily p (κ × Fin d) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι × Fin d => m + 1))
    (hrel : rel (x, i) = eval₂ ((WittVector.map C).comp σ)
      (fun l => wittVariables p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p) (l, i)) f) :
    liftForm p (fun _ : ι × Fin d => m + 1) (PrimeFieldClosure p)
        (map ((iterateFrobenius (PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))
          (rename (fun l => (l, i)) f)) ∈
      relationSpace p (PrimeFieldClosure p) (m + 1) k rel := by
  classical
  let v := zerothCoordIdx m (x, i)
  have hsupp : (X v ^ p ^ m :
      WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : κ × Fin d => m + 1).support =
      {Finsupp.single v (p ^ m)} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hw := indexWeight_zerothCoordIdx_pow p m (x, i)
  refine Submodule.mem_map.2 ⟨(X v ^ p ^ m :
      WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : κ × Fin d => m + 1),
    Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightAtLeast_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hw.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hw]
    exact_mod_cast hk
  · rw [liftForm_frobenius_rename_eval₂]
    simp only [AlgHom.toLinearMap_apply, map_pow, evalWitt_X]
    show (rel (x, i)).coeff 0 ^ p ^ m = _
    rw [hrel]
    rfl

-- Project 11 · P.M61058 · lines 57–79
theorem multiUnit_liftedRelationsMembership : MultiUnitLiftedRelationsMembership := by
  intro N q d t u p _ R _ σ B frameSel M M₀ s j₁ j₂ x i hk
  exact liftForm_frobenius_eval₂_mem_relationSpace (frameWittDepth N q t) (framePrimeCutoff N q d t u)
    hk R (σ i) x i (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂ x)
    (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) rfl

-- Project 11 · P.M63321 · lines 57–79
theorem unitForm_liftedRelationMembership : UnitFormLiftedRelationMembership := by
  intro N q d t u p _ R _ σ B frameSel M M₀ s j₁ j₂ x i hk
  exact liftForm_frobenius_eval₂_mem_relationSpace (auxWittDepth N q t) (auxPrimeCutoff N q d t u)
    hk R (σ i) x i (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂ x)
    (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) rfl

end FrobeniusLiftedRelations

/-! ## Homogenized Witt Family and Weight/Substitution Specs (`P.M54303`) -/

-- Project 11 · P.M54303 · lines 8–11
def homogenizedWittFamily (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittPseudoInv p (m + 1) (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) *
    wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ

-- Project 11 · P.M54303 · lines 13–18
def LinearCombinationWeightSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : ι => n) (c b) *
        wittVariables p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ indexWeight p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

-- Project 11 · P.M54303 · lines 20–23
def HomogenizedSlotDegreeSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((homogenizedWittFamily p K m N i).coeff j).support,
      slotDegree p a 0 = m * p ^ j ∧ slotDegree p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → slotDegree p a k.succ = 0

-- Project 11 · P.M54303 · lines 25–33
def RelationSlotDegreeSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N → WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((wittVariables p (fun _ : ι => n) K u - wittVariables p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : ι => n) (c k) *
          wittVariables p (fun _ : ι => n) K (y k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      slotDegree p a u + slotDegree p a e = p ^ j ∧ slotDegree p a u + ∑ k, slotDegree p a (y k) = p ^ j

-- Project 11 · P.M54303 · lines 35–40
def ExactWeightHomogeneitySpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (γ : ℝ),
    P ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittFamily p (Fin N) S) (x : S),
        evalWitt K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * evalWitt K (fun _ : Fin N => m + 1) z P

-- Project 11 · P.M54303 · lines 42–49
def InverseSubstitutionSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (A : Matrix (Fin N) (Fin N) (WittVector p K)),
    A.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittFamily p (Fin N) S)
      (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1),
      evalWitt K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (A i j) * z j)
          (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N A⁻¹) P) =
        evalWitt K (fun _ : Fin N => m + 1) z P

/-! ## Witt Degree Bounds for Tuple Weights (`P.M44980`) -/

section TupleWeightBounds

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M44980 · lines 11–30
variable (p) in
private def scaledTupleWeight (f : ι → ℤ) (v : WittCoordIdx dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem weight_scaledTupleWeight_neg (f : ι → ℤ) (a : WittMultiIndex dep) :
    Finsupp.weight (scaledTupleWeight p (-f)) a = -Finsupp.weight (scaledTupleWeight p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, scaledTupleWeight, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem weight_indicator_eq_sum_slotDegree [DecidableEq ι] (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (scaledTupleWeight p fun l => if l ∈ T then (1 : ℤ) else 0) a =
      ∑ l ∈ T, (slotDegree p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [slotDegree, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [slotDegree, scaledTupleWeight, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

-- Project 11 · P.M44980 · lines 32–40
private theorem indexWeight_one_eq_scaled_weight [Fact p.Prime] {n : ℕ} (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (scaledTupleWeight p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [indexWeight_add, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, Pi.one_apply, one_mul, coordWeight,
      scaledTupleWeight, nsmul_eq_mul]
    push_cast
    ring

-- Project 11 · P.M44980 · lines 42–57
private theorem eq_zero_of_nonneg_weight_le_zero [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l)
    {a : WittMultiIndex dep} (ha : Finsupp.weight (scaledTupleWeight p f) a ≤ 0)
    {v : WittCoordIdx dep} (hv : v ∈ a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (scaledTupleWeight p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • scaledTupleWeight p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) hv
    simpa [nsmul_eq_mul, scaledTupleWeight] using this
  by_contra hne
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm hne)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

-- Project 11 · P.M44980 · lines 59–75
private theorem degreeBound_wittVariables [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    DegreeBound (weightFiltration K (scaledTupleWeight (dep := dep) p f)) (f l) m
      (wittVariables p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (wittVariables p dep K l).coeff j = X (⟨(l, j), hj⟩ : WittCoordIdx dep) := by
      rw [wittVariables, WittVector.coeff_mk]
      split_ifs
      rfl
    rw [h]
    exact variable_mem (scaledTupleWeight p f) _
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [h0]
    exact ((weightFiltration K (scaledTupleWeight p f)).F _).zero_mem

private theorem degreeBound_wittMap_C [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    DegreeBound (weightFiltration K (scaledTupleWeight (dep := dep) p f)) 0 m
      (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact constant_mem (scaledTupleWeight p f) (c.coeff j)

-- Project 11 · P.M44980 · lines 77–88
private theorem weight_eq_of_two_sided_bounds [Fact p.Prime] {x : WittVector p (WittCoordinatePolynomial K dep)}
    {f : ι → ℤ} {γ : ℤ} {m : ℕ}
    (h₁ : DegreeBound (weightFiltration K (scaledTupleWeight p f)) γ m x)
    {γ' : ℤ} (h₂ : DegreeBound (weightFiltration K (scaledTupleWeight p (-f))) γ' m x) (hγ : γ' = -γ)
    {j : ℕ} (hj : j ≤ m) {a : WittMultiIndex dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (scaledTupleWeight p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := mem_weightFiltration.1 (h₁ j hj) a ha
  have e₂ := mem_weightFiltration.1 (h₂ j hj) a ha
  rw [weight_scaledTupleWeight_neg] at e₂
  linarith

-- Project 11 · P.M44980 · lines 90–106
private theorem degreeBound_wittPseudoInv [Fact p.Prime] {S : Type} [CommRing S] {Φ : Filtration S}
    {s : ℤ} {m : ℕ} {y : WittVector p S} (hy : DegreeBound Φ s m y) (n : ℕ) :
    DegreeBound Φ (s * ((n - 1 : ℕ) : ℤ)) m (wittPseudoInv p n y) := by
  have ht : DegreeBound Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    DegreeBound.teichmuller (by simpa using hy 0 (Nat.zero_le m))
  have hv : DegreeBound Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.neg
  unfold wittPseudoInv
  refine DegreeBound.sum fun i hi => ((ht.pow _).mul (hv.pow _)).congr ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

-- Project 11 · P.M44980 · lines 108–114
private theorem degreeBound_linear_combination [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β]
    (c : β → WittVector p K) (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    DegreeBound (weightFiltration K (scaledTupleWeight p f)) γ m
      (∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : ι => n) (c b) *
        wittVariables p (fun _ : ι => n) K (l b)) :=
  DegreeBound.sum fun b _ =>
    ((degreeBound_wittMap_C f (c b) m).mul (degreeBound_wittVariables f (l b) m)).congr
      (by rw [hf, zero_add])

-- Project 11 · P.M44980 · lines 116–135
theorem linearCombinationWeight_spec : LinearCombinationWeightSpec := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v hv
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := degreeBound_linear_combination (K := K) (n := n) c l g (γ := 0)
      (fun b => ite_eq_left (Set.mem_range_self b)) j j le_rfl
    have hw := mem_weightFiltration.1 h a ha
    rw [zero_mul] at hw
    have h0 := eq_zero_of_nonneg_weight_le_zero hg hw hv
    by_contra hn
    simp only [g, ite_eq_right hn] at h0
    exact one_ne_zero h0
  · have h₁ := degreeBound_linear_combination (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := degreeBound_linear_combination (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := weight_eq_of_two_sided_bounds h₁ h₂ rfl le_rfl ha
    rw [indexWeight_one_eq_scaled_weight, hw]
    push_cast
    ring

-- Project 11 · P.M44980 · lines 137–142
private theorem degreeBound_homogenizedWittFamily [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N)
    (f : Fin (N + 1) → ℤ) :
    DegreeBound (weightFiltration K (scaledTupleWeight p f)) (f 0 * m + f i.succ) m (homogenizedWittFamily p K m N i) :=
  ((degreeBound_wittPseudoInv (degreeBound_wittVariables (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m)
      (m + 1)).mul
    (degreeBound_wittVariables f i.succ m)).congr (by simp)

-- Project 11 · P.M44980 · lines 144–169
theorem homogenizedSlotDegree_spec : HomogenizedSlotDegreeSpec := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (slotDegree p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := degreeBound_homogenizedWittFamily (p := p) (K := K) m N i
      fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0
    have h₂ := degreeBound_homogenizedWittFamily (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := weight_eq_of_two_sided_bounds h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [weight_indicator_eq_sum_slotDegree, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, ite_eq_right h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, ite_eq_right h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, ite_eq_right h1, ite_eq_right h2, zero_mul, add_zero] at h
    exact_mod_cast h

-- Project 11 · P.M44980 · lines 171–180
private theorem degreeBound_relation_comb [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι)
    (y : Fin N → ι) (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    DegreeBound (weightFiltration K (scaledTupleWeight p f)) (f u) m
      (wittVariables p (fun _ : ι => n) K u - wittVariables p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : ι => n) (c k) *
          wittVariables p (fun _ : ι => n) K (y k)) := by
  rw [sub_eq_add_neg]
  exact (degreeBound_wittVariables f u m).add (DegreeBound.neg (((degreeBound_wittVariables f e m).mul
    (degreeBound_linear_combination (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).congr
      (by ring)))

-- Project 11 · P.M44980 · lines 182–231
theorem relationSlotDegree_spec : RelationSlotDegreeSpec := by
  intro p _ K _ ι _ n N c u e y hue hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (slotDegree p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := degreeBound_relation_comb (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := degreeBound_relation_comb (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← weight_indicator_eq_sum_slotDegree]
    exact weight_eq_of_two_sided_bounds h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have huA : u ∈ A := Finset.mem_insert_self _ _
    have heA : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := degreeBound_relation_comb (n := n) c u e y g
      (fun k => by simp only [g, ite_eq_left huA, ite_eq_left heA, ite_eq_left (hyA k), add_zero])
      j j le_rfl
    have hw := mem_weightFiltration.1 h a ha
    simp only [g, ite_eq_left huA, zero_mul] at hw
    have h0 := eq_zero_of_nonneg_weight_le_zero hg hw hv
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, ite_eq_right hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [ite_eq_left (Finset.mem_insert_self _ _),
        ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        ite_eq_right (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair hue, ite_eq_left (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hue.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [ite_eq_left (Finset.mem_insert_self _ _),
        ite_eq_right he,
        ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab),
      ite_eq_left (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h

end TupleWeightBounds

/-! ## Homogeneity and Inverse Matrix Substitution (`P.M05810`) -/

section HomogeneityAndSubstitution

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M05810 · lines 13–23
private theorem evalWitt_teichmuller_scale_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (x : S) (z : WittFamily p ι S) (a : WittMultiIndex dep) :
    evalWitt K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : WittCoordIdx dep => p ^ v.1.2) a * evalWitt K dep z (monomial a 1) := by
  simp only [evalWitt, aeval_monomial, map_one, one_mul, teichmuller_mul_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

-- Project 11 · P.M05810 · lines 25–42
private theorem weight_pow_eq_indexWeight_mul_pow {ι : Type} {m : ℕ} (a : WittMultiIndex fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) =
      indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : indexWeight p 1 (a + b) = indexWeight p 1 a + indexWeight p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, coordWeight, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

-- Project 11 · P.M05810 · lines 44–51
private theorem wittMap_evalWitt_wittMap_C {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (w : WittFamily p ι S) (c : WittVector p K) :
    WittVector.map (evalWitt K dep w : WittCoordinatePolynomial K dep →+* S)
        (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (evalWitt K dep w).commutes (c.coeff n)

-- Project 11 · P.M05810 · lines 53–70
theorem evalWitt_matrixActionFamily {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K))
    {S : Type} [CommRing S] [Algebra K S] (w z : WittFamily p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l)
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) :
    evalWitt K (fun _ : Fin N => m + 1) w (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N A) P) =
      evalWitt K (fun _ : Fin N => m + 1) z P := by
  rw [map_evalWitt]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) P
  show WittVector.truncate (m + 1)
      (WittVector.map (evalWitt K (fun _ : Fin N => m + 1) w : WittCoordinatePolynomial K _ →+* S)
        (∑ j, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : Fin N => m + 1) (A l j) *
          wittVariables p (fun _ : Fin N => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, wittMap_evalWitt_wittMap_C]
  congr 1
  exact truncate_eval_variables (K := K) (dep := fun _ : Fin N => m + 1) w j

-- Project 11 · P.M05810 · lines 72–88
private theorem matrix_inv_mul_wittFamily {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)}
    (hAB : A * B = 1) {S : Type} [CommRing S] [Algebra K S] (z : WittFamily p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]

-- Project 11 · P.M05810 · lines 91–122
theorem exactWeightHomogeneity_spec : ExactWeightHomogeneitySpec := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : WittCoordIdx (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) =
        γ * (p : ℝ) ^ m := by
    intro a ha
    have hd : indexWeight p 1 a = γ := by
      rw [exactWeight, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [weight_pow_eq_indexWeight_mul_pow, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : WittCoordIdx (fun _ : Fin N => m + 1) => p ^ v.1.2) a =
          ⌊γ * (p : ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        evalWitt K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i)
            (monomial a (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ *
            evalWitt K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : WittCoordinatePolynomial K fun _ : Fin N => m + 1) =
          P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, evalWitt_teichmuller_scale_monomial, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

-- Project 11 · P.M05810 · lines 124–127
theorem inverseSubstitution_spec : InverseSubstitutionSpec := by
  intro p _ K _ _ m N A hA S _ _ z P
  have hu : IsUnit A.det := WittVector.isUnit_of_coeff_zero_ne_zero _ hA
  exact evalWitt_matrixActionFamily A⁻¹ _ z (matrix_inv_mul_wittFamily (Matrix.nonsing_inv_mul A hu) z) P

end HomogeneityAndSubstitution

/-! ## Product-Power Span Membership (`P.M92587`, `P.M57126`) -/

section ProductSpanMembership

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M92587 · lines 10–38
omit [Fact p.Prime] in
private theorem weightAtMost_one_le {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p dep K 1 γ ≤ weightAtMost p dep K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem C_mem_weightAtMost {γ : ℝ} (hγ : 0 ≤ γ) (k : K) :
    (C k : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K 1 γ := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [indexWeight] using hγ

private theorem prod_mem_weightAtMost_sum {α : Type} (s : Finset α)
    (f : α → WittCoordinatePolynomial K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K 1 (γ i)) :
    ∏ i ∈ s, f i ∈ weightAtMost p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using C_mem_weightAtMost p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem mul_mem_ideal_mul_weightAtMost (J : Submodule K (WittCoordinatePolynomial K dep))
    {D e D' : ℝ} (hle : D + e ≤ D') {z y : WittCoordinatePolynomial K dep}
    (hz : z ∈ weightAtMost p dep K 1 e) (hy : y ∈ J * weightAtMost p dep K 1 D) :
    z * y ∈ J * weightAtMost p dep K 1 D' := by
  have hle' : J * weightAtMost p dep K 1 D ≤
      (J * weightAtMost p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (weightAtMost_one_le p hle (mul_mem_weightAtMost hq hz))
  exact Submodule.mem_comap.1 (hle' hy)

-- Project 11 · P.M92587 · lines 40–138
theorem mem_span_prod_pow_of_mem_each {τ : Type} [Fintype τ] [DecidableEq τ]
    (J : Submodule K (WittCoordinatePolynomial K dep)) (v A : τ → WittCoordinatePolynomial K dep)
    (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0)
    (hv : ∀ g, v g ∈ weightAtMost p dep K 1 (G g))
    (hA : ∀ g, A g ∈ weightAtMost p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g') - C c ∈ J)
    {P : WittCoordinatePolynomial K dep} {D : ℝ} (hP0 : P ∈ weightAtMost p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g) ^ T} * weightAtMost p dep K 1
        (D + Fintype.card τ * T * (1 + ∑ g, G g)) ⊔
      J * weightAtMost p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, heEq⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← heEq]
  have hDe : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [heEq]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have hCc : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P) = P := by
      rw [mul_smul_comm, C_mul', smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul hCc (weightAtMost_one_le p hDe (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, hWDef⟩ : ∃ W : τ → WittCoordinatePolynomial K dep,
      W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' := ⟨_, rfl⟩
  obtain ⟨S, hSDef⟩ : ∃ S : WittCoordinatePolynomial K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have hSRel : S - C c ∈ J := by rw [hSDef, hWDef]; exact hrel
  have hWProd : ∀ g, W g * v g = ∏ g', v g' := by
    intro g; rw [hWDef]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ weightAtMost p dep K 1 (L - 1) := by
    intro g
    rw [hWDef]
    refine weightAtMost_one_le p ?_ (prod_mem_weightAtMost_sum p (Finset.univ.erase g) (fun g' => v g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => (mul_one (G g' : ℝ)).symm ▸ hv g')
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hAW : ∀ g, A g * W g ∈ weightAtMost p dep K 1 L := by
    intro g
    have h := mul_mem_weightAtMost (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ weightAtMost p dep K 1 L := by rw [hSDef]; exact sum_mem fun g _ => hAW g
  obtain ⟨R, hRDef⟩ : ∃ R : WittCoordinatePolynomial K dep,
      R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have hGeom : R * (S - C c) = S ^ n - C c ^ n := by rw [hRDef]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ weightAtMost p dep K 1 (n * L) := by
    rw [hRDef]
    refine sum_mem fun i hi => ?_
    have h1 := mul_mem_weightAtMost (pow_mem_weightAtMost hS i)
      (C_mem_weightAtMost p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine weightAtMost_one_le p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have hDiffMem : (S ^ n - C c ^ n) * P ∈ J * weightAtMost p dep K 1 e := by
    rw [← hGeom, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul hSRel (weightAtMost_one_le p (by rw [heEq]; linarith) (mul_mem_weightAtMost hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g) ^ T} * weightAtMost p dep K 1 e ⊔
      J * weightAtMost p dep K 1 e := by
    rw [hSDef, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, hFSub, hFCard⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (hFSub hi)).2
    have hProdF : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← hFCard, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [hFCard, Fintype.card_fin] at h
      exact_mod_cast h
    have hNL : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have hTL : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg T)
    have hQ := prod_mem_weightAtMost_sum p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => hAW (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, hProdF]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, hxq⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← hxq, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ T * q) =
          (W g * v g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by ring, hWProd g]
      refine Submodule.mem_span_singleton_mul.2
        ⟨_, weightAtMost_one_le p ?_ (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weightAtMost (hA g) T) hQ) hq),
          rfl⟩
      rw [heEq]; linarith
    · exact mul_mem_ideal_mul_weightAtMost p J (by rw [heEq]; linarith)
        (mul_mem_weightAtMost (pow_mem_weightAtMost (hAW g) T) hQ) hy
  have hCn : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g) ^ T} * weightAtMost p dep K 1 e ⊔
      J * weightAtMost p dep K 1 e := by
    rw [hCn]; exact sub_mem hSn (Submodule.mem_sup_right hDiffMem)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem

-- Project 11 · P.M57126 · lines 41–141
theorem mem_span_prod_pow_const_of_mem_each {τ : Type} [Fintype τ] [DecidableEq τ]
    (J : Submodule K (WittCoordinatePolynomial K dep)) (v A : τ → WittCoordinatePolynomial K dep)
    (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0)
    (hv : ∀ g, v g ∈ weightAtMost p dep K 1 1)
    (hA : ∀ g, A g ∈ weightAtMost p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J)
    {P : WittCoordinatePolynomial K dep} {D : ℝ} (hP0 : P ∈ weightAtMost p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weightAtMost p dep K 1
        (D + Fintype.card τ * T * (1 + ∑ g, G g)) ⊔
      J * weightAtMost p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  exact mem_span_prod_pow_of_mem_each p J (fun g => v g ^ G g) A G T c hc
    (fun g => by simpa using pow_mem_weightAtMost (hv g) (G g)) hA hrel hP0
    (fun g => by simpa only [pow_mul] using hP g)

end ProductSpanMembership

end EffectiveSubspaceReading
