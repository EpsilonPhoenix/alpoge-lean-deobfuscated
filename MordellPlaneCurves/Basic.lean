import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Valuation.Basic

/-!
# Core definitions for Effective Mordell for Plane Curves

Reading edition of project 11:
- `Statements.MordellPlaneCurves` (lines 18–68) & `P.M71087` (line 20):
  normalized absolute logarithmic height `absoluteLogHeight` and the public bound
  `MordellPlaneCurvesStatement`
- `P.M10993` (lines 8–26): algebraic numbers `AlgebraicNumbers`, function-field places
  `Place`, Riemann–Roch genus `Genus`, and curve predicate `HasLargeHeight`
- `P.M40876` (lines 8–47) & `P.M97649` (lines 7–11) & `P.M92723` (lines 8–28):
  bivariate curve models `ModelData`, polynomial heights, `ArithmeticHeightProp`, and
  `CoordinateHeightBoundProp`
- `P.M39105` (lines 9–154): function-field curve models `CurveModel`, integral plane
  models `IntegralModel`, polynomial height bounds `polyHeightBound`, model evaluation
  `evalModel`, and the change-of-model specification `ChangeOfModelProp`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Height IsDedekindDomain Real Module
open MvPolynomial IntermediateField Polynomial
open scoped WithZero

-- Project 11 · Statements.MordellPlaneCurves · lines 16–18 · P.M71087 · lines 18–20
section

variable {F : Type} [Field F] [NumberField F]

/-- Normalized absolute logarithmic height on a number field `F`. -/
noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end

-- Project 11 · Statements.MordellPlaneCurves · lines 32–47 · P.M10993 · lines 8–26
/-- Algebraic closure of `ℚ`. -/
abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

/-- Surjective `ℤ`-valued valuations on `Ω` trivial on `AlgebraicNumbers`. -/
def Place :=
  {v : Valuation Ω ℤᵐ⁰ //
    Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

/-- Function field `Ω / AlgebraicNumbers` has Riemann–Roch genus `g`. -/
def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g =
      D.degree + 1

end

/-- An irreducible plane curve over `AlgebraicNumbers` whose function field has genus at least `2`. -/
def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

/-- Qualitative/polynomial-exponent height bound for plane curves from `P.M10993`. -/
def PlaneCurveHeightBound : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    finrank ℚ K = d → G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) →
    (∀ m, absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      absoluteLogHeight (P j) ≤
        (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) +
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

-- Project 11 · Statements.MordellPlaneCurves · lines 57–68
/-- Public Effective Mordell bound for plane curves of genus at least `2`. -/
def MordellPlaneCurvesStatement : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ), G.totalDegree ≤ δ →
    HasLargeHeight (MvPolynomial.map i G) → (∀ m, absoluteLogHeight (G.coeff m) ≤ η) →
    ∀ x y : K, MvPolynomial.eval ![x, y] G = 0 →
      max (absoluteLogHeight x) (absoluteLogHeight y) ≤
        (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
          (1 + η + Real.log |(discr K : ℝ)|) +
          (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)

-- Project 11 · P.M40876 · lines 8–47
/-- Bivariate polynomials over a field `F`. -/
abbrev BivariatePoly (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs

variable {F : Type} [Field F]

/-- Monic univariate polynomial of degree `N` over `F[X₀, X₁]` with homogeneous coefficients of weight `a * (N - i)`. -/
structure IsBivariateForm (a N : ℕ) (G : (BivariatePoly F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

/-- Algebraic norm of `AdjoinRoot.mk G H` over `F[X₀, X₁]`. -/
def resultantNorm (G H : (BivariatePoly F)[X]) : BivariatePoly F :=
  Algebra.norm (BivariatePoly F) (AdjoinRoot.mk G H)

/-- Coefficientwise partial derivative with respect to variable `i : Fin 2`. -/
def pderivPoly (i : Fin 2) (G : (BivariatePoly F)[X]) : (BivariatePoly F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

/-- Differential operator `α ∂₀ G + β ∂₁ G + λ ∂_Z G` used in the model-change criterion. -/
def diffForm (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F) : (BivariatePoly F)[X] :=
  Polynomial.C (MvPolynomial.C α) * pderivPoly 0 G +
    Polynomial.C (MvPolynomial.C β) * pderivPoly 1 G + Polynomial.C lam * derivative G

/-- Admissible bivariate curve model data with small common resultant degree. -/
structure ModelData (a N : ℕ) (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : IsBivariateForm a N G
  lamHom : lam.IsHomogeneous (a - 1)
  irred : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : BivariatePoly F, h ∣ resultantNorm G (derivative G) →
    h ∣ resultantNorm G (diffForm G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

end Defs

section Heights

variable {F : Type} [Field F] [NumberField F]

/-- Sum of `absoluteLogHeight` over coefficients of a multivariate polynomial. -/
def mvPolyHeight {σ : Type} (P : MvPolynomial σ F) : ℝ :=
  ∑ m ∈ P.support, absoluteLogHeight (P.coeff m)

/-- Sum of `mvPolyHeight` over coefficients of a univariate polynomial in `(BivariatePoly F)[X]`. -/
def bivariatePolyHeight (G : (BivariatePoly F)[X]) : ℝ :=
  ∑ i ∈ G.support, mvPolyHeight (G.coeff i)

/-- Sum of `absoluteLogHeight` over coefficients of a univariate polynomial `f : F[X]`. -/
def polyHeight (f : F[X]) : ℝ :=
  ∑ i ∈ f.support, absoluteLogHeight (f.coeff i)

end Heights

-- Project 11 · P.M97649 · lines 7–11
/-- Explicit arithmetic height bound for solutions `(s, t)` of an admissible `ModelData` equation. -/
def ArithmeticHeightBound (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        absoluteLogHeight t ≤
          A * (1 + bivariatePolyHeight G + absoluteLogHeight α + absoluteLogHeight β +
            mvPolyHeight lam + Real.log |(discr F : ℝ)|) + B

-- Project 11 · P.M92723 · lines 8–10 & 23–28
/-- Arithmetic height bound with the explicit constants from `P.M10611` (`w238596`). -/
def ArithmeticHeightProp : Prop :=
  ∀ a N d : ℕ,
    ArithmeticHeightBound a N d ((15 * a * N * d : ℝ) ^ (16 * 10 ^ 7 * d))
      ((15 * a * N * d : ℝ) ^ (31 * 10 ^ 14 * d))

/-- Coordinatewise height bound for rational points on a plane curve of genus at least `2`. -/
def CoordinateHeightBoundProp : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    finrank ℚ K = d → G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) →
    (∀ m, absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      absoluteLogHeight (P j) ≤
        (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
          (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

-- Project 11 · P.M39105 · lines 9–154
/-- Function field `Ω / AlgebraicNumbers` equipped with a transcendental parameter `t` and derivation `d` with `d t = 1`. -/
structure CurveModel (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] where
  t : Ω
  transcendental : Transcendental AlgebraicNumbers t
  finite : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω
  d : Derivation AlgebraicNumbers Ω Ω
  dtEqOne : d t = 1

namespace CurveModel

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω)

/-- Extension degree `[Ω : AlgebraicNumbers(t)]`. -/
def deg : ℕ := finrank AlgebraicNumbers⟮C.t⟯ Ω

/-- Place `v` lies over `t = b` with ramification index `e > 0`. -/
def Over (v : Place Ω) (b : AlgebraicNumbers) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap AlgebraicNumbers Ω b) = WithZero.exp (-e : ℤ)

/-- Every pole of `C.t` is unramified. -/
def unramifiedAtInf : Prop :=
  ∀ v : Place Ω, 1 < v.1 C.t → v.1 C.t = WithZero.exp (1 : ℤ)

/-- Primitive integral element `s` whose derivative has valuation `exp (e - 1)` at ramified places. -/
def GoodDifferentialElement (s : Ω) : Prop :=
  IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) s ∧
    AlgebraicNumbers⟮C.t, s⟯ = ⊤ ∧
    ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = WithZero.exp (e - 1 : ℤ)

/-- Iterated differential operator eliminating poles at ramified fibers. -/
def diffOp (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w

end CurveModel

section Model

variable {K : Type} [Field K] [NumberField K]

/-- Degree and log-house coefficient bound for polynomials in `(𝓞 K)[X][X]`. -/
def polyHeightBound (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
    ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

/-- Evaluate `P : (𝓞 K)[X][X]` at `(t, y)` via a ring homomorphism `φ : K →+* L`. -/
def evalModel {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
/-- Integral curve model `(g, B, Δ, R)` over `𝓞 K` with ramification divisor `Δ` and radical `R`. -/
structure IntegralModel (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  derivDiv : g ∣ B * derivative g - Polynomial.C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : polyHeightBound g (2 * δ ^ 3) Λ ∧ polyHeightBound B (2 * δ ^ 3) Λ ∧
    polyHeightBound (Polynomial.C Δ) (2 * δ ^ 3) Λ ∧
    polyHeightBound (Polynomial.C R) (2 * δ ^ 3) Λ

/-- Realization of an `IntegralModel` inside the function field `(Ω, C, y)`. -/
def IntegralModel.IsModel {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ) (i : K →+* AlgebraicNumbers)
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω) (y : Ω) : Prop :=
  evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y M.g = 0 ∧
    AlgebraicNumbers⟮C.t, y⟯ = ⊤ ∧ C.deg = M.g.natDegree

end Model

/-- Valuation and integrality properties over finite places of `AlgebraicNumbers[C.t]`. -/
def FunctionFieldOverPlacesProp : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω),
    (∀ v : Place Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ v b e, C.Over v b e → e ≤ C.deg) ∧
    (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.deg) ∧
    ∀ w : Ω, (∀ v : Place Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) →
      IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w

/-- Local expansion of the derivation `C.d` at a place `v` over `b`. -/
def DerivativeExpansionProp : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω) (v : Place Ω)
    (b : AlgebraicNumbers) (e : ℕ) (j : ℤ) (w : Ω),
    C.Over v b e → v.1 w = WithZero.exp (-j) →
    v.1 (e * (C.t - algebraMap AlgebraicNumbers Ω b) * C.d w - j * w) < v.1 w

/-- Pole-clearing property of `C.diffOp` at a simple root of `R`. -/
def DiffOpIntegralityProp : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω) (v : Place Ω)
    (b : AlgebraicNumbers) (e N M : ℕ) (R : AlgebraicNumbers[X]) (w : Ω),
    C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ WithZero.exp (M : ℤ) → v.1 (C.diffOp (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.diffOp (aeval C.t R) N M w) = v.1 w)

/-- Implication from `DerivativeExpansionProp` to `DiffOpIntegralityProp`. -/
def DiffOpSpecProp : Prop := DerivativeExpansionProp → DiffOpIntegralityProp

/-- Ramification behavior of an `IntegralModel` at places with `2 ≤ e`. -/
def ModelRamificationProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : IntegralModel K δ Λ)
    (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) (y : Ω) (v : Place Ω) (b : AlgebraicNumbers) (e : ℕ),
    M.IsModel i C y → C.Over v b e → 2 ≤ e →
    evalModel i b 0 (Polynomial.C M.Δ) = 0 ∧
      ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers,
        v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
          evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (Polynomial.C M.Δ)) =
          WithZero.exp (-1 : ℤ)

/-- Riemann–Roch lower bound on the degree of `(l + C.d s)`-relations for genus `≥ 2`. -/
def GenusDerivativeProp : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω) (g : ℕ) (s : Ω)
    (S : Finset AlgebraicNumbers),
    2 ≤ g → Genus Ω g → C.unramifiedAtInf → C.GoodDifferentialElement s →
    (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.deg ∧ ∃ l ≤ S.card * C.deg, ∀ A B : AlgebraicNumbers[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
        2 * C.deg < B.natDegree

/-- Resultant degree bound producing `ModelData` from a good differential element `s`. -/
def ResultantDegreeBoundProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω]
    [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω) (s : Ω) (a l : ℕ) (G : (BivariatePoly K)[X]),
    1 ≤ a → 2 ≤ C.deg → IsBivariateForm a C.deg G → AlgebraicNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgebraicNumbers[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
        2 * C.deg < B.natDegree) →
    ModelData a C.deg G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

/-- Existence of a bounded `IntegralModel` and function field `(Ω, C, y)` for a genus `≥ 2` plane curve. -/
def IntegralModelExistenceProp : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) →
    (∀ m, absoluteLogHeight (G.coeff m) ≤ H) →
    ∃ (M : IntegralModel K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
      (_ : Algebra AlgebraicNumbers Ω) (C : CurveModel Ω) (y : Ω) (g : ℕ),
      M.IsModel i C y ∧ C.unramifiedAtInf ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        absoluteLogHeight (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
          ∃ t₀ y₀ : K, evalModel (RingHom.id K) t₀ y₀ M.g = 0 ∧
            absoluteLogHeight (P j) ≤ (δ + 2) ^ 6 * (H + 1 + absoluteLogHeight t₀)

/-- Polynomial approximation for a single step of `C.diffOp`. -/
def DiffOpPolyApproxProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : IntegralModel K δ Λ)
    (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) (y : Ω) (A : (𝓞 K)[X][X]),
    M.IsModel i C y → polyHeightBound A (2 * δ ^ 3) L →
    ∃ A' : (𝓞 K)[X][X], polyHeightBound A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      C.diffOp (ev (Polynomial.C M.R)) δ (2 * δ ^ 4) (ev A / ev (Polynomial.C M.Δ)) =
        ev A' / ev (Polynomial.C M.Δ) ^ (2 * δ ^ 5 + 1)

/-- Existence of a `GoodDifferentialElement` expressed as `A / Δ ^ (2 * δ ^ 5 + 1)`. -/
def GoodElementExistenceProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : IntegralModel K δ Λ)
    (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) (y : Ω),
    M.IsModel i C y →
    ∃ A : (𝓞 K)[X][X], polyHeightBound A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      C.GoodDifferentialElement (ev A / ev (Polynomial.C M.Δ) ^ (2 * δ ^ 5 + 1))

/-- Reduction assembling `GoodElementExistenceProp`. -/
def GoodElementReductionProp : Prop :=
  FunctionFieldOverPlacesProp → DerivativeExpansionProp → DiffOpIntegralityProp →
    ModelRamificationProp → DiffOpPolyApproxProp → GoodElementExistenceProp

/-- Minimal polynomial relation over `BivariatePoly K` for `ev A / ev (C Δ) ^ n`. -/
def AlgebraicRelationProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ) (M : IntegralModel K δ Λ)
    (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) (y : Ω) (A : (𝓞 K)[X][X]),
    M.IsModel i C y → polyHeightBound A m L → n ≤ m →
    let ev := evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) (ev A / ev (Polynomial.C M.Δ) ^ n) →
    ∃ G : (BivariatePoly K)[X], IsBivariateForm (2 * δ * m) C.deg G ∧
      bivariatePolyHeight G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t])
        (ev A / ev (Polynomial.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, evalModel (RingHom.id K) t₀ y₀ M.g = 0 →
        absoluteLogHeight t₀ ≤ Λ + 1 ∨
          ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

/-- Change-of-model specification reducing plane curves of genus `≥ 2` to `ModelData`. -/
def ChangeOfModelProp : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) →
    (∀ m, absoluteLogHeight (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (BivariatePoly K)[X]) (α β : K) (lam : BivariatePoly K),
      ModelData (28 * δ ^ 9) N G' α β lam ∧
      bivariatePolyHeight G' + absoluteLogHeight α + absoluteLogHeight β + mvPolyHeight lam ≤
        (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        absoluteLogHeight (P j) ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
          ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
            absoluteLogHeight (P j) ≤ (δ + 2) ^ 6 * (H + 1 + absoluteLogHeight t)

/-- Assembly implication producing `ChangeOfModelProp` from the model-change components. -/
def ChangeOfModelReductionProp : Prop :=
  IntegralModelExistenceProp → ModelRamificationProp → GoodElementExistenceProp →
    AlgebraicRelationProp → GenusDerivativeProp → ResultantDegreeBoundProp → ChangeOfModelProp

end MordellPlaneCurvesReading
