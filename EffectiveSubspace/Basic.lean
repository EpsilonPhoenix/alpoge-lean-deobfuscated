import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Computability.Partrec
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.WittVector.Identities
import RationalAbc.Auxiliary.Basic
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Certificates.Lift
import RationalAbc.Weights.Coordinates

/-!
# Foundation definitions and specs for Effective Subspace Theorem

Reading edition of project 11:
- `Statements.EffectiveSubspace` (lines 1–75): heights, frames, explicit bound, and the public
  statement `EffectiveSubspaceStatement`
- `P.M47247` (lines 1–91) & `P.M55144` (lines 5–9): subspace theorem specifications over number
  fields and integer/archimedean variants, plus `SubspaceCoreBound`
- `P.M51821` (lines 1–50): integral and rational orthogonal vector bounds
- `P.M45749` (lines 1–75): elimination variable and equation indices and polynomial systems
- `P.M86354` (lines 1–58): Witt pseudo-inverse, binomial Taylor expansion, and minor elimination
  ideal specification
- `P.M78864` (lines 1–62): Witt matrix frames, monomial shift families, and derivative specs
- `P.M42929` (lines 1–61): partition series, counting margin, auxiliary polynomial spec, power
  series spec, and Witt power truncation spec
- `P.M76977` (lines 1–72): Witt vector Verschiebung helpers and `witt_pseudo_inv_spec`
-/

open scoped ENNReal BigOperators
open MvPolynomial NumberField
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Heights, Frames, and Subspace Statements (`Statements.EffectiveSubspace`, `P.M47247`, `P.M55144`) -/

section Heights

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · Statements.EffectiveSubspace · lines 20–40 · P.M47247 · lines 11–37
def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

-- Project 11 · P.M47247 · lines 24–28
def placeNormProduct (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def subspaceOverhead {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (placeNormProduct T)

-- Project 11 · Statements.EffectiveSubspace · lines 33–40 · P.M47247 · lines 30–37
def leftHandSide {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

end Heights

-- Project 11 · Statements.EffectiveSubspace · lines 50–51 · P.M55144 · lines 5–6
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

-- Project 11 · Statements.EffectiveSubspace · lines 61–73
set_option linter.unusedVariables false in
def EffectiveSubspaceStatement : Prop := ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * Module.finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (Module.finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)

-- Project 11 · P.M47247 · lines 39–69
def SubspaceBoundAt (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ x : Fin n → K, x ≠ 0 →
      leftHandSide L T fI fF x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) →
      (A : ℝ) * subspaceOverhead L T < affineHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ A * subspaceOverhead L T

def SubspaceExistentialBound : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceBoundAt n R d t A

def SubspaceExplicitBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → SubspaceBoundAt n R d t (A n R d t)

def SubspaceComputableBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ SubspaceExplicitBound fun n R d t => A (n, R, d, t)

def SubspaceDecoupledBoundAt (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ x : Fin n → K, x ≠ 0 →
      leftHandSide L T fI fF x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) →
      (A : ℝ) * subspaceOverhead L T < affineHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ B * (1 + listHeight L)

def SubspaceDecoupledExistentialBound : Prop :=
  ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceDecoupledBoundAt n R d t A (B n)

def SubspaceDecoupledBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → SubspaceDecoupledBoundAt n R d t (A n R d t) (B n)

def SubspaceDecoupledComputableBound : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    SubspaceDecoupledBound (fun n R d t => A (n, R, d, t)) B

-- Project 11 · P.M55144 · lines 8–8
def SubspaceCoreBound : Prop := SubspaceDecoupledBound singleBound fun n => 4 ^ n * (n + 1) ^ 2

-- Project 11 · P.M47247 · lines 71–90
def intSupNorm {n : ℕ} (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def archimedeanOverhead {n : ℕ} {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight L + Real.log |(discr F : ℝ)|

def ArchimedeanSubspaceBoundAt (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ intSupNorm x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * archimedeanOverhead L < Real.log (intSupNorm x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (intSupNorm y) ≤ A * archimedeanOverhead L

def ArchimedeanExistentialBound : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, ArchimedeanSubspaceBoundAt n R d t A

def ArchimedeanExplicitBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ArchimedeanSubspaceBoundAt n R d t (A n R d t)

def ArchimedeanComputableBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArchimedeanExplicitBound fun n R d t => A (n, R, d, t)

/-! ## Integral and Rational Orthogonal Vector Bounds (`P.M51821`) -/

section OrthogonalBounds

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M51821 · lines 11–48
def matrixEntryHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  max 1 (⨆ f : Fin q, ⨆ i : Fin N, ⨆ j : Fin N, house ((B f i j : 𝓞 F) : F))

def evalIntegralForm {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (x : Fin N → F) : F :=
  ∑ j : Fin N, ((B f i j : 𝓞 F) : F) * x j

def integralFrameOverhead {q N : ℕ} (T : Finset (FinitePlace F)) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (placeNormProduct T) + Real.log (matrixEntryHouse B)

def IntegralOrthogonalVectorBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (bound N q d t u : ℝ) * integralFrameOverhead T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def singleMatrixOverhead {N : ℕ} (B : Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse fun _ : Fin 1 => B)

def RationalOrthogonalVectorBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N D t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = D → ∀ (σ : F →+* ℂ)
    (B : Matrix (Fin N) (Fin N) (𝓞 F)), B.det ≠ 0 →
  ∀ (y : Fin (N - 1) → Fin N → ℤ), LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
  ∀ (c : Fin N → ℝ) (J : ℝ), (∀ i, c i ≤ 1) → ∑ i, c i ≤ -(1 / ((t : ℝ) + 1)) →
    (∀ i b, ‖σ (evalIntegralForm (fun _ : Fin 1 => B) 0 i fun j => (y b j : F))‖ ≤ Real.exp (c i * J)) →
    (bound N D t u : ℝ) * singleMatrixOverhead B ≤ J →
    ∃ ξ : Fin N → ℤ, ξ ≠ 0 ∧ (∀ b, ξ ⬝ᵥ y b = 0) ∧ Real.log (intSupNorm ξ) ≤ J / ((u : ℝ) + 1)

end OrthogonalBounds

/-! ## Elimination System (`P.M45749`) -/

-- Project 11 · P.M45749 · lines 9–35
abbrev ElimVar (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace ElimVar
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : ElimVar N q d := .inl (b, i)
abbrev scale (ρ : Fin d) : ElimVar N q d := .inr (.inl ρ)
abbrev scaledCoord (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : ElimVar N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev scaledScalar (ρ : Fin d) : ElimVar N q d := .inr (.inr (.inr (.inl ρ)))
abbrev unitDenom (f : Fin q) (i : Fin N) : ElimVar N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev unitCoord (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : ElimVar N q d := .inr (.inr (.inr (.inr (.inr
    (.inl (f, i, b))))))
abbrev coprimeCoeff (f : Fin q) : ElimVar N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev aux (k : Fin 8) : ElimVar N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev baseScale : ElimVar N q d := aux 0
abbrev powScale : ElimVar N q d := aux 1
abbrev prodScale : ElimVar N q d := aux 2
abbrev detOne : ElimVar N q d := aux 3
abbrev detTwo : ElimVar N q d := aux 4
abbrev gcdVal : ElimVar N q d := aux 5
abbrev bezoutOne : ElimVar N q d := aux 6
abbrev bezoutTwo : ElimVar N q d := aux 7
end ElimVar

abbrev ElimEqIdx (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

-- Project 11 · P.M45749 · lines 37–73
def skipIndex {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section ElimSystem
variable (R : Type) [CommRing R] {N q d : ℕ}

def linearFormPoly (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (ElimVar N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (ElimVar.y b j)

def minorDetPoly (j : Fin N) : MvPolynomial (ElimVar N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (ElimVar.y b (skipIndex j i)) :
      MvPolynomial (ElimVar N q d) R))

def otherUnitProdPoly (f : Fin q) : MvPolynomial (ElimVar N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (ElimVar.unitDenom f' i)

def elimEquations (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ :
    Fin N)
    (e G r : ℕ) : ElimEqIdx N q d → MvPolynomial (ElimVar N q d) R
  | .inl (ρ, i, b) => X (ElimVar.scaledCoord ρ i b) - X (ElimVar.scale ρ) * linearFormPoly R B (frameSel ρ) i b
  | .inr (.inl ρ) => X (ElimVar.scaledScalar ρ) - X (ElimVar.scale ρ) * X ElimVar.baseScale
  | .inr (.inr (.inl k)) =>
    ![X ElimVar.powScale - (∑ ρ : Fin d, X (ElimVar.scale ρ)) ^ e * X ElimVar.baseScale,
      X ElimVar.prodScale - X ElimVar.powScale * ∏ f : Fin q, ∏ i : Fin N, X (ElimVar.unitDenom f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * linearFormPoly R B f i b - X (ElimVar.unitDenom f
      i) ^ r * X (ElimVar.unitCoord f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (ElimVar.coprimeCoeff f) * otherUnitProdPoly R f) - C (M : R),
      C (M₀ : R) * minorDetPoly R j₁ - X ElimVar.gcdVal * X ElimVar.detOne,
      C (M₀ : R) * (minorDetPoly R j₂ + C (s : R) * minorDetPoly R j₁) - X ElimVar.gcdVal * X ElimVar.detTwo,
      X ElimVar.bezoutOne * X ElimVar.detOne + X ElimVar.bezoutTwo * X ElimVar.detTwo - C (M₀ : R)] k

end ElimSystem

def elimTargetVar {N q d : ℕ} : ℕ → ElimVar N q d
  | 0 => ElimVar.prodScale
  | _ + 1 => ElimVar.detTwo

/-! ## Witt Pseudo-Inverse, Binomial Taylor, and Elimination Ideals (`P.M86354`) -/

section WittHelpers

variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

-- Project 11 · P.M86354 · lines 12–25
def wittPseudoInv (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittBinomialTaylor (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i

end WittHelpers

def WittPseudoInvSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * wittPseudoInv p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section MinorIdeal

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

-- Project 11 · P.M86354 · lines 30–37
def frameWittFamily (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : ι => m + 1) (a b) * wittVariables p (fun _ : ι => m +
      1) K (y b i)

def minorDetVarPoly {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (skipIndex j i)) :
      MvPolynomial ι K))

end MinorIdeal

-- Project 11 · P.M86354 · lines 40–56
def minorHeightExpBound (m B : ℕ) : ℕ := (B + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * B

def minorIdealWeightBound (N m B : ℕ) : ℕ := 4 * N * (m + 1) * (minorHeightExpBound m B + B + 1)

def MinorEliminationIdealSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m B : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → minorHeightExpBound m B < p →
  ∀ (P₀ : WittCoordinatePolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ exactWeight p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ B →
  ∀ (J : Submodule K (WittCoordinatePolynomial K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : WittMultiIndex fun _ : Fin N => m + 1), indexWeight p 1 I ≤ 4 * m + 3 →
      evalWitt K (fun _ : Fin N => m + 1) (frameWittFamily p K m N y a) (wittDerivative p K I P₀) ∈ J) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ minorHeightExpBound m B ∧
      liftForm p (fun _ : ι => m + 1) K (aeval ![minorDetVarPoly K y j₁, minorDetVarPoly K y j₂] h) ∈
        J * weightAtMost p (fun _ : ι => m + 1) K 1 (minorIdealWeightBound N m B)

/-! ## Witt Matrix Frames and Derivative Specs (`P.M78864`) -/

section FrameSpecs

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

-- Project 11 · P.M78864 · lines 11–21
def wittMatrixFamily (m N : ℕ) (B : Matrix (Fin N) (Fin N) (WittVector p K)) :
    WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : Fin N => m + 1) (B i j) * wittVariables p (fun _ :
      Fin N => m + 1) K j

def monomialShiftFamily (m N : ℕ) (e : Fin N → ℕ) : WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * wittVariables p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def headExponentAtLeast (m N : ℕ) (s : ℝ) : Submodule K (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}

end FrameSpecs

-- Project 11 · P.M78864 · lines 24–60
def FrameAuxiliaryPolySpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (B : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : WittCoordinatePolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ exactWeight p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N (B f)) P₀ ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily
            p K m N (B f)) P₀) ∈
          headExponentAtLeast p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def MonomialShiftDerivativeSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (B : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) (σ : ℝ), B.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K
        m N B) P) ∈
      headExponentAtLeast p K m N σ →
    ∀ I : WittMultiIndex fun _ : Fin N => m + 1, indexWeight p 1 I ≤ c →
      evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e)
          (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N B) (wittDerivative p K I P)) ∈
        headExponentAtLeast p K m N (σ - (m + 1) * (r₁ + 1) * c)

def FrameDerivativeSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (B : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) (δ c : ℝ), B.det.coeff 0 ≠ 0 →
    (∀ j, evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N B) P ∈ weightAtLeast p (fun _ : Fin N => m + 1) K
        (indicatorWeight {j}) δ) →
    ∀ I : WittMultiIndex fun _ : Fin N => m + 1, indexWeight p 1 I ≤ c → ∀ j,
      evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N B) (wittDerivative p K I P) ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight {j}) (δ - c)

/-! ## Partition Series, Counting Margin, and Power Series Specs (`P.M42929`) -/

-- Project 11 · P.M42929 · lines 10–59
def digitWeightedDegree (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ :=
  ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def partitionSeries (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * digitWeightedDegree p α / (θ * p ^ m))))

def PartitionSeriesBoundSpec : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c →
  partitionSeries p m θ 1 ≠ 0 ∧ partitionSeries p m θ 1 ≠ ⊤ ∧
  partitionSeries p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * partitionSeries p m θ 1

def CountingMarginSpec : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
        (digitWeightedDegree p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S}

def AuxiliarySpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (B : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : WittCoordinatePolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N (B f)) P₀ ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight {i}) ((m + 1) * (1 - 1 / X) * θ)

def PowerSeriesSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : ι => m + 1))
    (Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight {k}) c) →
    ∃ Q' ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      evalWitt K (fun _ : Fin N => m + 1) (fun k => wittVariables p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, liftForm p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def WittPowerTruncationSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * wittBinomialTaylor p r m u).coeff j

def PowerSeriesReduction : Prop := WittPowerTruncationSpec → PowerSeriesSpec
def CountingReduction : Prop := PartitionSeriesBoundSpec → CountingMarginSpec
def AuxiliaryReduction : Prop := CountingMarginSpec → AuxiliarySpec

/-! ## Witt Pseudo-Inverse Verification (`P.M76977`) -/

-- Project 11 · P.M76977 · lines 6–62
theorem geom_sum_witt_helper {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h

section WittVerschiebung

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem sub_teichmuller_coeff_zero (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]

theorem neg_coeff_zero {x : WittVector p S} (hx : x.coeff 0 = 0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]

theorem exists_verschiebung_of_coeff_zero {v : WittVector p S} (hv : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [hv, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl

theorem pow_eq_iterate_verschiebung [CharP S p] {v : WittVector p S} (hv : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := exists_verschiebung_of_coeff_zero hv
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl

theorem pow_coeff_eq_zero_of_lt [CharP S p] {v : WittVector p S} (hv : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := pow_eq_iterate_verschiebung hv k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj

theorem sub_coeff_eq_of_lt (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by
    rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2

end WittVerschiebung

-- Project 11 · P.M76977 · lines 65–70
theorem witt_pseudo_inv_spec : WittPseudoInvSpec := by
  intro p _ S _ _ n y j hj
  have hv : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    neg_coeff_zero (sub_teichmuller_coeff_zero y)
  rw [wittPseudoInv, geom_sum_witt_helper]
  exact sub_coeff_eq_of_lt _ _ n (fun i hi => pow_coeff_eq_zero_of_lt hv hi) hj

end EffectiveSubspaceReading
