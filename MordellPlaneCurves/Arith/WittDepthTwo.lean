import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import MordellPlaneCurves.Arith.WittModelSpecs

/-!
# Three-Variable Depth-Two Witt Coordinate Polynomials

Reading edition of project 11, `P.M39600` (lines 1–136):
- Three-slot depth-two Witt polynomial ring `DepthTwoPoly` (`w292256`), depth-two Witt vector
  variables `depthTwoWittVars` (`w579048`), level-zero embedding `liftThreeVarToDepthTwo`
  (`v545052`), and weight profiles `threeVarWeights` (`w814969`), `depthTwoWeights` (`w804696`).
- Dehomogenization and homogenization maps connecting `BivariatePoly K`, `MvPolynomial (Fin 3) K`,
  `K[X][X]`, and `DepthTwoPoly K` (`homogenizeToThreeVars` `w324745`, `dehomogenizeBivariate`
  `w206176`, `dehomogenizeForm` `w295700`, `dehomogenizeThreeVar` `w087833`,
  `homogenizeWeightedBivariate` `w456546`).
- Depth-two Witt determinants `wittDet02` (`w916587`), `wittDet01` (`w730362`), lifted polynomial
  formula `depthTwoLiftFormula` (`w534477`), Taylor-lift operators (`iteratedBracket` `w267699`,
  `taylorLift` `w514587`, `depthTwoDeriv` `w388448`), input specification `DepthTwoLiftInput`
  (`w789119`), and nonvanishing specification `DepthTwoNonvanishingProp` (`w840739`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

-- Project 11 · P.M39600 · lines 7–24
/-- Polynomial ring in three depth-two Witt slots (`Fin 3 × Fin 2`) over `K`. (`w292256`) -/
abbrev DepthTwoPoly (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

/-- Three depth-two Witt vectors of coordinate variables in `DepthTwoPoly K`. (`w579048`) -/
def depthTwoWittVars (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (DepthTwoPoly K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

/-- Embed `MvPolynomial (Fin 3) K` into the level-zero variables `(j, 0)` of `DepthTwoPoly K`.
(`v545052`) -/
def liftThreeVarToDepthTwo (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] DepthTwoPoly K :=
  MvPolynomial.rename fun j => (j, 0)

/-- Weight vector `![1, a, 1]` on `Fin 3`. (`w814969`) -/
def threeVarWeights (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

/-- Depth-two weight vector assigning weight `threeVarWeights a j` at level `0` and
`p * threeVarWeights a j` at level `1`. (`w804696`) -/
def depthTwoWeights (a p : ℕ) : Fin 3 × Fin 2 → ℕ :=
  fun v => (if v.2 = 0 then 1 else p) * threeVarWeights a v.1

/-- Evaluate a univariate polynomial over `R[X₀, X₁]` at `(X₀, X₂)` and `X₁` in
`MvPolynomial (Fin 3) R`. (`w324745`) -/
def homogenizeToThreeVars {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

-- Project 11 · P.M39600 · lines 25–56
section PolynomialMaps

variable {K : Type} [Field K]

/-- Dehomogenize a bivariate polynomial `Δ : BivariatePoly K` by `(X₀, X₁) ↦ (1, X)`.
(`w206176`) -/
def dehomogenizeBivariate (Δ : BivariatePoly K) : K[X] :=
  MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ

/-- Dehomogenize coefficients of `G : (BivariatePoly K)[X]` into `K[X][X]`. (`w295700`) -/
def dehomogenizeForm (G : (BivariatePoly K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

/-- Dehomogenize a three-variable polynomial at `(1, s, t)` into `K[X][X]`. (`w087833`) -/
def dehomogenizeThreeVar (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0

/-- Homogenize `u : K[X][X]` of weighted degree at most `e` into `DepthTwoPoly K` in the
level-zero variables. (`w456546`) -/
def homogenizeWeightedBivariate (a e : ℕ) (u : K[X][X]) : DepthTwoPoly K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : DepthTwoPoly K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

/-- Depth-two Witt determinant `X_{0,0}^p X_{2,1} - X_{2,0}^p X_{0,1}`. (`w916587`) -/
def wittDet02 (p : ℕ) : DepthTwoPoly K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

/-- Weighted depth-two Witt determinant `X_{0,0}^p X_{1,1} - a X_{1,0}^p X_{0,1}`. (`w730362`) -/
def wittDet01 (p a : ℕ) : DepthTwoPoly K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : DepthTwoPoly K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

/-- Depth-two lifted polynomial assembled from `(q, qs, qt)`. (`w534477`) -/
def depthTwoLiftFormula (p a N : ℕ) (q qs qt : K[X][X]) : DepthTwoPoly K :=
  homogenizeWeightedBivariate a (targetWeight p a N) q +
    homogenizeWeightedBivariate a (targetWeight p a N - (a + 1) * p) qs * wittDet01 p a +
    homogenizeWeightedBivariate a (targetWeight p a N - 2 * p) qt * wittDet02 p

end PolynomialMaps

-- Project 11 · P.M39600 · lines 58–75
/-- Iterated twisted bracket operator used in the Taylor expansion lift. (`w267699`) -/
def iteratedBracket {B : Type} [CommRing B] (D : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => D u
  | j + 2 => g * D (iteratedBracket D g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (D g * iteratedBracket D g u (j + 1))

/-- Truncated characteristic-`p` Taylor lift operator on an algebra `B` over `K`. (`w514587`) -/
def taylorLift (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (D : Derivation K B B) (g h u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-h) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * iteratedBracket D g u j

/-- Derivation `∂_{(1,0)} - X_{(1,0)}^{p-1} ∂_{(1,1)}` on `DepthTwoPoly K`. (`w388448`) -/
def depthTwoDeriv (p : ℕ) (K : Type) [CommRing K] : Derivation K (DepthTwoPoly K) (DepthTwoPoly K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (DepthTwoPoly K)
    (DepthTwoPoly K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : DepthTwoPoly K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (DepthTwoPoly K)
        (DepthTwoPoly K))

-- Project 11 · P.M39600 · lines 77–94
/-- Input data for the depth-two Witt polynomial nonvanishing theorem. (`w789119`; renamed fields:
`form` = `w396925`, `modelData` = `w622568`, `nonzeroAt01` = `w246636`, `c0Hom` = `w986610`,
`wittCoeffOne` = `w147215`, `pderivC0` = `w589898`) -/
structure DepthTwoLiftInput (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : IsCommRingBivariateForm a N G
  modelData : ∃ (α β : K) (lam : BivariatePoly K),
    FieldModelData a N (G.map (MvPolynomial.map wittConstCoeff)) α β lam
  nonzeroAt01 : MvPolynomial.eval ![0, 1] (resultantNorm (G.map (MvPolynomial.map wittConstCoeff))
    (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0
  c0Hom : C0.IsWeightedHomogeneous (threeVarWeights a) (p * (a * N))
  wittCoeffOne : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K)
      (homogenizeToThreeVars G)).coeff 1 =
    ∑ j, liftThreeVarToDepthTwo K (MvPolynomial.pderiv j
        (MvPolynomial.map wittConstCoeff (homogenizeToThreeVars G)) ^ p) * MvPolynomial.X (j, 1) +
      liftThreeVarToDepthTwo K C0
  pderivC0 : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff (homogenizeToThreeVars G)) ^ p *
      MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittConstCoeff (homogenizeToThreeVars G) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff (homogenizeToThreeVars G))

-- Project 11 · P.M39600 · lines 96–134
/-- Depth-two Witt coordinate polynomial nonvanishing specification. (`w840739`) -/
def DepthTwoNonvanishingProp : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), DepthTwoLiftInput p K a N G C0 → 12 * a * N ^ 2 < p →
  CharPModelSpec p a N (dehomogenizeForm (G.map (MvPolynomial.map wittConstCoeff))) b
    (dehomogenizeThreeVar C0)
    (dehomogenizeBivariate (resultantNorm (G.map (MvPolynomial.map wittConstCoeff))
      (derivative (G.map (MvPolynomial.map wittConstCoeff))))) →
  ∀ q qs qt R R' : K[X][X],
    WittLiftCongruence p (dehomogenizeForm (G.map (MvPolynomial.map wittConstCoeff))) b
      (dehomogenizeThreeVar C0)
      (dehomogenizeBivariate (resultantNorm (G.map (MvPolynomial.map wittConstCoeff))
        (derivative (G.map (MvPolynomial.map wittConstCoeff))))) q qs qt R R' →
    RemainderWeightBound p a N (poleExcess p N : ℤ) R R' →
    WeightedDegLe a (targetWeight p a N : ℕ) q →
    WeightedDegLe a ((targetWeight p a N : ℤ) - (a + 1) * p) qs →
    WeightedDegLe a ((targetWeight p a N : ℤ) - 2 * p) qt →
    (depthTwoLiftFormula p a N q qs qt).IsWeightedHomogeneous (depthTwoWeights a p)
      (targetWeight p a N) ∧
    liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (resultantNorm (G.map (MvPolynomial.map wittConstCoeff))
          (derivative (G.map (MvPolynomial.map wittConstCoeff))))) ^ p *
        depthTwoLiftFormula p a N q qs qt ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (targetWeight p a N + poleExcess p N),
        liftThreeVarToDepthTwo K (homogenizeToThreeVars (G.map (MvPolynomial.map wittConstCoeff))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K)
          (homogenizeToThreeVars G)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (liftThreeVarToDepthTwo K (homogenizeToThreeVars (G.map
        (MvPolynomial.map wittConstCoeff)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (depthTwoWittVars p K) (homogenizeToThreeVars G)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (resultantNorm (G.map
        (MvPolynomial.map wittConstCoeff))
        (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
      evalBivariate R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        evalBivariate R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (wittDet02 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (depthTwoLiftFormula p a N q qs qt) ≠ 0

end MordellPlaneCurvesReading.Arith
