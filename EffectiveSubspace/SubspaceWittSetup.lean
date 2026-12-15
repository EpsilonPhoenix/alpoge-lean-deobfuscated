import EffectiveSubspace.Basic

/-!
# Shared Witt-Subspace Setup and Orthogonal Reduction Specifications

Reading edition of project 11:
- `P.M17137` (lines 8–71): multi-index unit-denominator elimination system (`MultiUnitElimVar`,
  `MultiUnitElimEqIdx`, `multiUnitElimEquations`, `multiUnitElimTargetVar`)
- `P.M39043` (lines 8–28): single-index unit-denominator elimination system (`unitFormProdPoly`,
  `otherUnitFormProdPoly`, `unitFormElimEquations`)
- `P.M79881` (lines 7–63): explicit parameters, weight assignments, and prime cutoff for the
  multi-unit frame-auxiliary Witt system (`frameScaleFactor` through `frameStageTargetWeight`)
- `P.M09344` (lines 8–62): explicit parameters, weight assignments, and prime cutoff for the
  single-unit auxiliary/power-series Witt system (`auxXParam` through `auxStageTargetWeight`, plus
  `auxUnitPower_le_auxTotalShiftBound`)
- `P.M50334` (lines 11–83): excess-filtered and normalized integral orthogonal vector bounds,
  place-exponent rescaling specs, and reduction predicates
- `P.M65151` (lines 9–54): volume-filtered integral orthogonal vector specs and reductions
-/

open scoped BigOperators
open MvPolynomial NumberField

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Multi-Index Unit Elimination System (`P.M17137`) -/

-- Project 11 · P.M17137 · lines 8–36
abbrev UnitExponentIndex (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev MultiUnitElimVar (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ UnitExponentIndex N q r₁ ⊕
    (UnitExponentIndex N q r₁ × Fin N × Fin (N - 1)) ⊕ UnitExponentIndex N q r₁ ⊕ Fin 8

namespace MultiUnitElimVar
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : MultiUnitElimVar N q d r₁ := .inl (b, i)
abbrev scale (ρ : Fin d) : MultiUnitElimVar N q d r₁ := .inr (.inl ρ)
abbrev scaledCoord (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : MultiUnitElimVar N q d r₁ :=
  .inr (.inr (.inl (ρ, i, b)))
abbrev scaledScalar (ρ : Fin d) : MultiUnitElimVar N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev unitDenom (g : UnitExponentIndex N q r₁) : MultiUnitElimVar N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev unitCoord (g : UnitExponentIndex N q r₁) (i : Fin N) (b : Fin (N - 1)) : MultiUnitElimVar N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev coprimeCoeff (g : UnitExponentIndex N q r₁) : MultiUnitElimVar N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev aux (k : Fin 8) : MultiUnitElimVar N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev baseScale : MultiUnitElimVar N q d r₁ := aux 0
abbrev powScale : MultiUnitElimVar N q d r₁ := aux 1
abbrev prodScale : MultiUnitElimVar N q d r₁ := aux 2
abbrev detOne : MultiUnitElimVar N q d r₁ := aux 3
abbrev detTwo : MultiUnitElimVar N q d r₁ := aux 4
abbrev gcdVal : MultiUnitElimVar N q d r₁ := aux 5
abbrev bezoutOne : MultiUnitElimVar N q d r₁ := aux 6
abbrev bezoutTwo : MultiUnitElimVar N q d r₁ := aux 7
end MultiUnitElimVar

abbrev MultiUnitElimEqIdx (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (UnitExponentIndex N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section MultiUnitElim
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

-- Project 11 · P.M17137 · lines 41–66
def multiUnitLinearFormPoly (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (MultiUnitElimVar N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (MultiUnitElimVar.y b j)

def multiUnitMinorDetPoly (j : Fin N) : MvPolynomial (MultiUnitElimVar N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (MultiUnitElimVar.y b (skipIndex j i)) : MvPolynomial (MultiUnitElimVar N q d r₁) R))

def multiUnitOtherProdPoly (G : UnitExponentIndex N q r₁ → ℕ) (g : UnitExponentIndex N q r₁) :
    MvPolynomial (MultiUnitElimVar N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (MultiUnitElimVar.unitDenom g') ^ G g'

def multiUnitElimEquations (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (e : ℕ) (G : UnitExponentIndex N q r₁ → ℕ) (totalShift : ℕ) :
    MultiUnitElimEqIdx N q d r₁ → MvPolynomial (MultiUnitElimVar N q d r₁) R
  | .inl (ρ, i, b) =>
    X (MultiUnitElimVar.scaledCoord ρ i b) -
      X (MultiUnitElimVar.scale ρ) * multiUnitLinearFormPoly R B (frameSel ρ) i b
  | .inr (.inl ρ) => X (MultiUnitElimVar.scaledScalar ρ) - X (MultiUnitElimVar.scale ρ) * X MultiUnitElimVar.baseScale
  | .inr (.inr (.inl k)) =>
    ![X MultiUnitElimVar.powScale - (∑ ρ : Fin d, X (MultiUnitElimVar.scale ρ)) ^ e * X MultiUnitElimVar.baseScale,
      X MultiUnitElimVar.prodScale -
        X MultiUnitElimVar.powScale * ∏ g : UnitExponentIndex N q r₁, X (MultiUnitElimVar.unitDenom g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * multiUnitLinearFormPoly R B g.1 i b -
      X (MultiUnitElimVar.unitDenom g) ^ (g.2 i : ℕ) * X (MultiUnitElimVar.unitCoord g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : UnitExponentIndex N q r₁, X (MultiUnitElimVar.coprimeCoeff g) * multiUnitOtherProdPoly R G g) -
        C (M : R) ^ totalShift,
      C (M₀ : R) * multiUnitMinorDetPoly R j₁ - X MultiUnitElimVar.gcdVal * X MultiUnitElimVar.detOne,
      C (M₀ : R) * (multiUnitMinorDetPoly R j₂ + C (s : R) * multiUnitMinorDetPoly R j₁) -
        X MultiUnitElimVar.gcdVal * X MultiUnitElimVar.detTwo,
      X MultiUnitElimVar.bezoutOne * X MultiUnitElimVar.detOne +
        X MultiUnitElimVar.bezoutTwo * X MultiUnitElimVar.detTwo - C (M₀ : R)] k

end MultiUnitElim

-- Project 11 · P.M17137 · lines 69–71
def multiUnitElimTargetVar {N q d r₁ : ℕ} : ℕ → MultiUnitElimVar N q d r₁
  | 0 => MultiUnitElimVar.prodScale
  | _ + 1 => MultiUnitElimVar.detTwo

/-! ## Single-Index Unit Elimination System (`P.M39043`) -/

section UnitFormElim
variable (R : Type) [CommRing R] {N q d : ℕ}

-- Project 11 · P.M39043 · lines 10–28
def unitFormProdPoly (G : ℕ) (f : Fin q) : MvPolynomial (ElimVar N q d) R :=
  ∏ i : Fin N, X (ElimVar.unitDenom f i) ^ G

def otherUnitFormProdPoly (G : ℕ) (f : Fin q) : MvPolynomial (ElimVar N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, unitFormProdPoly R G f'

def unitFormElimEquations (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (e G totalShift r : ℕ) : ElimEqIdx N q d → MvPolynomial (ElimVar N q d) R
  | .inl (ρ, i, b) => X (ElimVar.scaledCoord ρ i b) - X (ElimVar.scale ρ) * linearFormPoly R B (frameSel ρ) i b
  | .inr (.inl ρ) => X (ElimVar.scaledScalar ρ) - X (ElimVar.scale ρ) * X ElimVar.baseScale
  | .inr (.inr (.inl k)) =>
    ![X ElimVar.powScale - (∑ ρ : Fin d, X (ElimVar.scale ρ)) ^ e * X ElimVar.baseScale,
      X ElimVar.prodScale - X ElimVar.powScale * ∏ f : Fin q, unitFormProdPoly R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) =>
    C (M : R) ^ r * linearFormPoly R B f i b - X (ElimVar.unitDenom f i) ^ r * X (ElimVar.unitCoord f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (ElimVar.coprimeCoeff f) * otherUnitFormProdPoly R G f) - C (M : R) ^ totalShift,
      C (M₀ : R) * minorDetPoly R j₁ - X ElimVar.gcdVal * X ElimVar.detOne,
      C (M₀ : R) * (minorDetPoly R j₂ + C (s : R) * minorDetPoly R j₁) - X ElimVar.gcdVal * X ElimVar.detTwo,
      X ElimVar.bezoutOne * X ElimVar.detOne + X ElimVar.bezoutTwo * X ElimVar.detTwo - C (M₀ : R)] k

end UnitFormElim

/-! ## Multi-Unit Frame-Auxiliary Parameters and Weights (`P.M79881`) -/

-- Project 11 · P.M79881 · lines 7–63
def frameScaleFactor (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def frameMaxExponent (N t : ℕ) : ℕ := frameScaleFactor N t ^ 2
def frameLogParam (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def frameAuxParam (N q : ℕ) : ℕ := N + (frameLogParam N q + 1) * N + frameLogParam N q
def frameOverheadParam (N q : ℕ) : ℕ := frameLogParam N q + 2 * frameAuxParam N q + 4
def frameSeriesShift (N q t : ℕ) : ℕ := 16 * N * frameOverheadParam N q * (t + 1)
def frameWittDepth (N q t : ℕ) : ℕ := 4 ^ ((frameSeriesShift N q t + 3 + frameLogParam N q + 1) / 2) - 1
def frameHeightScale (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) + 1
def frameInitialExponent (N q d t : ℕ) : ℕ :=
  (4 * frameWittDepth N q t + 4) * (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1) +
    8 * frameHeightScale N q d t + 5
def frameScaleExponent (N q d t : ℕ) : ℕ :=
  d * ((frameWittDepth N q t + 1) * N * (frameSeriesShift N q t + frameOverheadParam N q) + 1)
def framePolyDegreeBound (N q d t : ℕ) : ℕ :=
  N * (frameSeriesShift N q t + frameOverheadParam N q) * frameInitialExponent N q d t
def frameUnitPower (N q t : ℕ) (g : UnitExponentIndex N q (frameMaxExponent N t)) : ℕ :=
  frameSeriesShift N q t * ((∑ i, (g.2 i : ℕ)) - 1) - frameOverheadParam N q
def frameTotalShiftBound (N q t : ℕ) : ℕ := frameSeriesShift N q t * N * frameMaxExponent N t
def frameMinorDegreeBound (N q d t : ℕ) : ℕ :=
  minorHeightExpBound (frameWittDepth N q t) (framePolyDegreeBound N q d t)
def frameStageWeightGap (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) *
    (2 * frameInitialExponent N q d t *
        (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 2 * frameHeightScale N q d t) +
      frameInitialExponent N q d t + 2 * frameMinorDegreeBound N q d t * N)
def frameStageWeight (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * frameMinorDegreeBound N q d t
  | j + 2 =>
    frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t +
      (d - 1) *
        (4 * (frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t) + 2 + frameStageWeightGap N q d t u)
def frameStageExponentNext (N q d t u j : ℕ) : ℕ :=
  4 * (frameStageWeight N q d t u (j - 1) + frameMinorDegreeBound N q d t) + 2 + frameStageWeightGap N q d t u
def frameStageExponent (N q d t u : ℕ) : ℕ → ℕ
  | 0 => frameInitialExponent N q d t
  | j + 1 => frameStageExponentNext N q d t u (j + 2)
def frameUnitIndexCard (N q t : ℕ) : ℕ := q * (frameMaxExponent N t + 1) ^ N
def frameLargeWeightBound (N q d t : ℕ) : ℕ :=
  4 * frameHeightScale N q d t * frameScaleExponent N q d t + 4 * frameHeightScale N q d t +
    frameTotalShiftBound N q t * frameUnitIndexCard N q t * (8 * d * N + 8) + 4 * N + 4
def framePrimeCutoff (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + frameWittDepth N q t + frameMaxExponent N t + frameHeightScale N q d t +
    frameInitialExponent N q d t + frameScaleExponent N q d t + frameTotalShiftBound N q t +
    framePolyDegreeBound N q d t + frameMinorDegreeBound N q d t + frameStageWeightGap N q d t u +
    frameStageWeight N q d t u (d + 1) + frameStageExponentNext N q d t u (d + 1) +
    frameLargeWeightBound N q d t + frameUnitIndexCard N q t + 10) ^ 8

def frameVarWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) :
    MultiUnitElimVar N q d (frameMaxExponent N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * frameHeightScale N q d t + c ρ i + 1 / (2 * frameScaleExponent N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * frameHeightScale N q d t - (frameSeriesShift N q t * ∑ i, c ρ i + N * frameOverheadParam N q) +
      1 / (2 * frameScaleExponent N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * frameHeightScale N q d t : ℝ),
        (2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
          2 * frameHeightScale N q d t,
        frameLargeWeightBound N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N,
        frameLargeWeightBound N q d t, frameLargeWeightBound N q d t] : Fin 8 → ℝ) k
  | _ => frameLargeWeightBound N q d t

def frameStageTargetWeight (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t + 1) *
      frameInitialExponent N q d t
  | j + 1 =>
    d * (frameInitialExponent N q d t *
          ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
            2 * frameHeightScale N q d t) +
        frameMinorDegreeBound N q d t * N) +
      (1 + 1 / (4 * d)) * h' * frameStageWeight N q d t u (j + 2)

/-! ## Single-Unit Auxiliary Parameters and Weights (`P.M09344`) -/

-- Project 11 · P.M09344 · lines 8–62
def auxXParam (N t : ℕ) : ℕ := 64 * N * (t + 1)
def auxWittDepth (N q t : ℕ) : ℕ := auxXParam N t ^ 2 * (2 * frameLogParam N q) - 1
def auxPowerParam (N q t : ℕ) : ℕ := 48 * N * (auxWittDepth N q t + 1) * (t + 1)
def auxInitialExponent (N q d t : ℕ) : ℕ :=
  (4 * auxWittDepth N q t + 4) * (auxWittDepth N q t + 1) * (auxPowerParam N q t + 1) +
    8 * frameHeightScale N q d t + 5
def auxScaleExponent (N q d t : ℕ) : ℕ :=
  d * ((auxWittDepth N q t + 1) * N * (frameSeriesShift N q t + frameOverheadParam N q) + 1)
def auxPolyDegreeBound (N q d t : ℕ) : ℕ :=
  N * (frameSeriesShift N q t + frameOverheadParam N q) * auxInitialExponent N q d t
def auxUnitPower (N q t : ℕ) : ℕ := (auxPowerParam N q t - auxWittDepth N q t) * frameSeriesShift N q t
def auxTotalShiftBound (N q t : ℕ) : ℕ := frameSeriesShift N q t * N * auxPowerParam N q t
def auxMinorDegreeBound (N q d t : ℕ) : ℕ :=
  minorHeightExpBound (auxWittDepth N q t) (auxPolyDegreeBound N q d t)
def auxStageWeightGap (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) *
    (2 * auxInitialExponent N q d t *
        (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 2 * frameHeightScale N q d t) +
      auxInitialExponent N q d t + 2 * auxMinorDegreeBound N q d t * N)
def auxStageWeight (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * auxMinorDegreeBound N q d t
  | j + 2 =>
    auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t +
      (d - 1) *
        (4 * (auxStageWeight N q d t u (j + 1) + auxMinorDegreeBound N q d t) + 2 + auxStageWeightGap N q d t u)
def auxStageExponentNext (N q d t u j : ℕ) : ℕ :=
  4 * (auxStageWeight N q d t u (j - 1) + auxMinorDegreeBound N q d t) + 2 + auxStageWeightGap N q d t u
def auxStageExponent (N q d t u : ℕ) : ℕ → ℕ
  | 0 => auxInitialExponent N q d t
  | j + 1 => auxStageExponentNext N q d t u (j + 2)
def auxUnitIndexCard (N q _t : ℕ) : ℕ := q * N
def auxVolumeCutoff (N q t : ℕ) : ℕ := 8 * N * auxPowerParam N q t * (t + 1)
def auxLargeWeightBound (N q d t : ℕ) : ℕ :=
  4 * frameHeightScale N q d t * auxScaleExponent N q d t + 4 * frameHeightScale N q d t +
    auxTotalShiftBound N q t * auxUnitIndexCard N q t * (8 * d * N + 8) + 4 * N + 4
def auxPrimeCutoff (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + auxWittDepth N q t + auxPowerParam N q t + frameHeightScale N q d t +
    auxInitialExponent N q d t + auxScaleExponent N q d t + auxTotalShiftBound N q t +
    auxPolyDegreeBound N q d t + auxMinorDegreeBound N q d t + auxStageWeightGap N q d t u +
    auxStageWeight N q d t u (d + 1) + auxStageExponentNext N q d t u (d + 1) +
    auxLargeWeightBound N q d t + auxUnitIndexCard N q t + 10) ^ 8

def auxVarWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : ElimVar N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * frameHeightScale N q d t + c ρ i + 1 / (2 * auxScaleExponent N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * frameHeightScale N q d t - (frameSeriesShift N q t * ∑ i, c ρ i + N * frameOverheadParam N q) +
      1 / (2 * auxScaleExponent N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * frameHeightScale N q d t : ℝ),
        (2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
          2 * frameHeightScale N q d t,
        auxLargeWeightBound N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N,
        auxLargeWeightBound N q d t, auxLargeWeightBound N q d t] : Fin 8 → ℝ) k
  | _ => auxLargeWeightBound N q d t

def auxStageTargetWeight (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * frameHeightScale N q d t * auxScaleExponent N q d t + frameHeightScale N q d t + 1) *
      auxInitialExponent N q d t
  | j + 1 =>
    d * (auxInitialExponent N q d t *
          ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
            2 * frameHeightScale N q d t) +
        auxMinorDegreeBound N q d t * N) +
      (1 + 1 / (4 * d)) * h' * auxStageWeight N q d t u (j + 2)

theorem auxUnitPower_le_auxTotalShiftBound {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) :
    auxUnitPower N q t ≤ auxTotalShiftBound N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

/-! ## Integral Orthogonal Vector Reduction Specifications (`P.M50334`) -/

section OrthogonalSpecs

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M50334 · lines 11–83
def integralMatrixOverhead {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B)

def finitePlaceExcessSum {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, (((∑ i, a v i) - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def finitePlaceTotalSum {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def ExcessIntegralOrthogonalBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (fI : InfinitePlace F → Fin q) (fF : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (bound N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def NormalizedExcessIntegralOrthogonalBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (bound N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def excessBoundShift (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  bound N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

def NormalizedToExcessReduction : Prop :=
  ∀ bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    NormalizedExcessIntegralOrthogonalBound bound → ExcessIntegralOrthogonalBound (excessBoundShift bound)

def placeScaleDivisor {N : ℕ} (r : ℕ) (a : Fin N → ℕ) : ℕ :=
  if Finset.univ.sup a ≤ r ^ 2 then 1 else Finset.univ.sup a / r

def scaledPlaceExp {N : ℕ} (r : ℕ) (a : Fin N → ℕ) (i : Fin N) : ℕ := a i / placeScaleDivisor r a

def PlaceRescalingSpec : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ), 2 ≤ r →
    (∀ i, scaledPlaceExp r a i ≤ r ^ 2) ∧
    ((∑ i, a i : ℕ) : ℝ) - 1 - ((N : ℝ) + 1) * (∑ i, a i : ℕ) / r ≤
      (placeScaleDivisor r a : ℝ) * (((∑ i, scaledPlaceExp r a i : ℕ) : ℝ) - 1) ∧
    1 ≤ placeScaleDivisor r a ∧ (1 ≤ ∑ i, a i → placeScaleDivisor r a ≤ ∑ i, a i)

def orthogonalBoundShift (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  bound N q d (2 * t + 1) u + 2 * (t + 1)

def ExcessToIntegralOrthogonalReduction : Prop :=
  ∀ bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    ExcessIntegralOrthogonalBound bound → IntegralOrthogonalVectorBound (orthogonalBoundShift bound)

def PlaceRescalingSumSpec : Prop :=
  ∀ (N d r : ℕ) (l s₃ Δ J : ℝ) (ι : Type) [Fintype ι] (a : ι → Fin N → ℕ) (w : ι → ℝ), 2 ≤ r →
    0 ≤ l → 0 ≤ s₃ → 0 < Δ → 0 ≤ J → (∀ P, 0 ≤ w P) → 24 * (N : ℝ) * (N + 1) ≤ Δ * r →
    ∑ P, ((∑ i, a P i : ℕ) : ℝ) * w P ≤ 6 * (d : ℝ) * N * J →
    l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * w P - l * d * Δ * J / 4 - 6 * (d : ℝ) * N * s₃ * J ≤
      ∑ P, max 0 (l * (((∑ i, scaledPlaceExp r (a P) i : ℕ) : ℝ) - 1) - s₃) *
        (placeScaleDivisor r (a P) : ℝ) * w P

end OrthogonalSpecs

/-! ## Volume-Filtered Orthogonal Vector Specifications (`P.M65151`) -/

-- Project 11 · P.M65151 · lines 9–54
def VolumeFilteredExcessOrthogonalBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (fI : InfinitePlace F → Fin q) (fF : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (bound N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    (auxVolumeCutoff N q t : ℝ) * Real.log (placeNormProduct T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def VolumeFilteredNormalizedExcessBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (bound N q d t u : ℝ) * integralMatrixOverhead B ≤ J →
    (auxVolumeCutoff N q t : ℝ) * Real.log (placeNormProduct T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def VolumeFilteredNormalizedReduction : Prop :=
  ∀ bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    VolumeFilteredNormalizedExcessBound bound →
      VolumeFilteredExcessOrthogonalBound (excessBoundShift bound)

def volumeFilteredOrthogonalShift (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  orthogonalBoundShift bound N q d t u + auxVolumeCutoff N q (2 * t + 1)

def VolumeFilteredExcessReduction : Prop :=
  ∀ bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    VolumeFilteredExcessOrthogonalBound bound →
      IntegralOrthogonalVectorBound (volumeFilteredOrthogonalShift bound)

end EffectiveSubspaceReading
