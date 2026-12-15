import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.WittVector.Basic
import MordellPlaneCurves.Basic
import RationalAbc.Auxiliary.Basic
import RationalAbc.Certificates.Construction
import RationalAbc.Certificates.Lift
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing
import RationalAbc.Weights.Coordinates

/-!
# Arithmetic Witt-Curve Model Specifications

Reading edition of project 11:
- `P.M58935` (lines 1–155): five-variable Witt model encodings (`evalFiveVarForm`,
  `fiveVarRelation`), integral/field model data (`IsCommRingBivariateForm`, `FieldModelData`),
  auxiliary weight thresholds (`wittAuxBoundBase`, `wittWeightedThreshold`,
  `wittTotalWeightBound`, `wittPrimeCutoff`, `fiveVarWeight`, `depthTwo`, `wittConstCoeff`),
  single-place and product Witt auxiliary properties (`SinglePlaceWittAuxiliaryProp`,
  `ProductWittAuxiliaryProp`), and reduction specifications (`NumberFieldModelReductionProp`,
  `SuperellipticModelReductionProp`, `SmoothTernaryModelReductionProp`).
- `P.M21349` (lines 1–75): weighted bivariate degree predicate (`WeightedDegLe`),
  coefficientwise derivative (`coeffDeriv`), Jacobian bracket (`jacobianBracket`),
  characteristic-`p` curve model data (`CharPModelSpec`), Witt-lift congruences and remainder
  bounds (`WittLiftCongruence`, `RemainderWeightBound`), bivariate evaluation (`evalBivariate`),
  and algebraic specifications (`WeightedDegCalculusProp`, `WeightedDegFactorProp`,
  `MulLeftDimensionBoundProp`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

/-! ### Five-Variable Witt Encodings and Model Specifications (`P.M58935`) -/

-- Project 11 · P.M58935 · lines 13–23
section FiveVarEncoding

variable {R : Type} [CommRing R]

/-- Evaluate a univariate polynomial over `R[X₀, X₁]` at `(X₀, X₂)` in variables `0, 2` and `X₁`
as the univariate variable in `R[X₀, X₁, X₂, X₃, X₄]`. (`w263850`) -/
def evalFiveVarForm (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

/-- Two-component relation vector `(evalFiveVarForm G, m₀ - X₃ X₀ - X₄ X₂)` in
`R[X₀, ..., X₄]`. (`w611698`) -/
def fiveVarRelation (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![evalFiveVarForm G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end FiveVarEncoding

-- Project 11 · P.M58935 · lines 25–39
/-- Monic univariate polynomial of degree `N` over `R[X₀, X₁]` with homogeneous coefficients of
weight `a * (N - i)`. (`w603371`; field `hom` was `w607557`) -/
structure IsCommRingBivariateForm {R : Type} [CommRing R] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

/-- Admissible bivariate curve model data over an arbitrary field `K` (irreducibility over `K`
rather than `AlgebraicClosure K`). (`w037869`; fields `form` = `w981559`, `lamHom` = `w486456`,
`gcdDegLt` = `w852237`) -/
structure FieldModelData {K : Type} [Field K] (a N : ℕ) (G : (BivariatePoly K)[X]) (α β : K)
    (lam : BivariatePoly K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  form : IsBivariateForm a N G
  lamHom : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  gcdDegLt : ∀ h : BivariatePoly K, h ∣ resultantNorm G (derivative G) →
    h ∣ resultantNorm G (diffForm G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

-- Project 11 · P.M40876 · lines 34–36
/-- Smooth homogeneous ternary form of degree `N` over `F`. (`v374654`) -/
def IsSmoothTernaryForm {F : Type} [Field F] (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P
      (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

-- Project 11 · P.M58935 · lines 41–54
/-- Base parameter `8 a N²` for the Witt-auxiliary polynomial construction. (`w127343`) -/
def wittAuxBoundBase (a N : ℕ) : ℕ := 8 * a * N ^ 2

/-- Weighted threshold `wittAuxBoundBase a N * (a * N + 2) + 2 * a * (N - 1)`. (`w687239`) -/
def wittWeightedThreshold (a N : ℕ) : ℕ :=
  wittAuxBoundBase a N * (a * N + 2) + 2 * a * (N - 1)

/-- Total weight bound `wittWeightedThreshold a N + 100 * a² * N⁴ + 5`. (`w427858`) -/
def wittTotalWeightBound (a N : ℕ) : ℕ :=
  wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5

/-- Prime cutoff `2 * (d + 1) * wittTotalWeightBound a N` over a degree-`d` number field. (`w231904`) -/
def wittPrimeCutoff (a N d : ℕ) : ℕ := 2 * (d + 1) * wittTotalWeightBound a N

/-- Variable weights `![1, a, 1, 1, 1]` on the five-variable Witt model. (`w303618`) -/
def fiveVarWeight (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

/-- Constant depth-`2` profile on five Witt slots. (`w501759`) -/
abbrev depthTwo : Fin 5 → ℕ := constantDepth 5 2

/-- Constant coefficient ring homomorphism `WittVector p K →+* K`. (`w186276`) -/
def wittConstCoeff {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

-- Project 11 · P.M58935 · lines 56–77
/-- Single-place Witt auxiliary polynomial existence in `PrimeFieldClosure p`. (`w331805`) -/
def SinglePlaceWittAuxiliaryProp : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], wittTotalWeightBound a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (PrimeFieldClosure p)))[X])
    (m0 : WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p))
    (α β : PrimeFieldClosure p) (lam : BivariatePoly (PrimeFieldClosure p)),
    IsCommRingBivariateForm a N G →
    FieldModelData a N (G.map (MvPolynomial.map wittConstCoeff)) α β lam →
    MvPolynomial.eval ![0, 1] (resultantNorm (G.map (MvPolynomial.map wittConstCoeff))
      (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
    MvPolynomial.eval ![wittConstCoeff (ζ 0), wittConstCoeff (ζ 2)]
      (resultantNorm (G.map (MvPolynomial.map wittConstCoeff))
        (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
    wittConstCoeff (ζ 0) ≠ 0 → wittConstCoeff m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (fiveVarRelation G m0 q) = 0) →
    ∃ P : WittCoordinatePolynomial (PrimeFieldClosure p) depthTwo,
      P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 (wittTotalWeightBound a N) ∧
      P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) (fiveVarWeight a)
        (wittWeightedThreshold a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p)
            {liftForm p depthTwo (PrimeFieldClosure p) (MvPolynomial.X 0) ^
              (wittWeightedThreshold a N + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 (wittTotalWeightBound a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
              (wittVariables p depthTwo (PrimeFieldClosure p)) (fiveVarRelation G m0 q))) *
        weightAtMost p depthTwo (PrimeFieldClosure p) 1 (wittTotalWeightBound a N) ∧
      evalWitt (PrimeFieldClosure p) depthTwo ζ P ≠ 0

-- Project 11 · P.M58935 · lines 79–98
/-- Lifting single-place Witt auxiliary polynomials across `d` embeddings into the terminal
`nullFiltration` space. (`w502628`) -/
def ProductWittAuxiliaryProp : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (τ0 : ℝ), 0 ≤ τ0 →
    2 * d * wittTotalWeightBound a N ≤ k →
    (∀ i, ∃ P : WittCoordinatePolynomial (PrimeFieldClosure p) depthTwo,
      P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 (wittTotalWeightBound a N) ∧
      P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) (fiveVarWeight a)
        (wittWeightedThreshold a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p)
            {liftForm p depthTwo (PrimeFieldClosure p) (MvPolynomial.X 0) ^
              (wittWeightedThreshold a N + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 (wittTotalWeightBound a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
              (wittVariables p depthTwo (PrimeFieldClosure p))
              (fiveVarRelation (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weightAtMost p depthTwo (PrimeFieldClosure p) 1 (wittTotalWeightBound a N) ∧
      evalWitt (PrimeFieldClosure p) depthTwo (fun l => σ i (z l)) P ≠ 0) →
    ∃ Q ∈ nullFiltration (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit)
        p (PrimeFieldClosure p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : Fin 5 × Fin d => 2) (PrimeFieldClosure p) (l, q.2))
          (fiveVarRelation G m0 q.1))
        (fun q => (fun l => τ0 * fiveVarWeight a l) q.1)
        (fun _ => d * wittWeightedThreshold a N * τ0)
        (fun j _ => (∏ i, liftForm p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => wittWeightedThreshold a N + 1) j) 1,
      evalWitt (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2)
        (fun q => σ q.2 (z q.1)) Q ≠ 0

-- Project 11 · P.M58935 · lines 100–134
/-- Integral model and prime-avoidance reduction for large-height solutions of `ModelData` over a
number field `F` of degree `d`. (`w060578`) -/
def NumberFieldModelReductionProp (cBound : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((cBound a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + bivariatePolyHeight G + absoluteLogHeight α + absoluteLogHeight β +
          mvPolyHeight lam + Real.log |(discr F : ℝ)|) < absoluteLogHeight t →
    ∃ (J : ℝ) (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F)
      (τ0 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ τ0 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ0 * fiveVarWeight a l * J ∧
        τ0 * fiveVarWeight a l ≤ 1 / 5) ∧
      (∀ i, (fiveVarRelation G₀ m0 i).totalDegree ≤ wittPrimeCutoff a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((fiveVarRelation G₀ m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (fiveVarRelation G₀ m0 i) = 0) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * wittWeightedThreshold a N * τ0 : ℝ) + 1 / wittPrimeCutoff a N d ≤
        (wittWeightedThreshold a N + 1 : ℕ) * (integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ integerLogHeight M ≤ wittPrimeCutoff a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
        wittPrimeCutoff a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (lam' : BivariatePoly (PrimeFieldClosure p)),
          IsCommRingBivariateForm a N (G₀.map (MvPolynomial.map σ)) ∧
          FieldModelData a N ((G₀.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
            α' β' lam' ∧
          MvPolynomial.eval ![0, 1]
            (resultantNorm ((G₀.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
              (derivative ((G₀.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))))
                ≠ 0 ∧
          MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
            (resultantNorm ((G₀.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
              (derivative ((G₀.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))))
                ≠ 0 ∧
          wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (fiveVarRelation (G₀.map (MvPolynomial.map σ)) (σ m0) q) = 0

-- Project 11 · P.M58935 · lines 136–142
/-- Superelliptic curve reduction producing `ModelData` from `s ^ N = f(t)`. (`w040487`) -/
def SuperellipticModelReductionProp (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam ∧
        bivariatePolyHeight G + absoluteLogHeight α + absoluteLogHeight β + mvPolyHeight lam ≤
          cS N m * (1 + polyHeight f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

-- Project 11 · P.M58935 · lines 144–153
/-- Smooth ternary curve reduction producing `ModelData` from `IsSmoothTernaryForm`. (`w669579`) -/
def SmoothTernaryModelReductionProp (cTernary : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    IsSmoothTernaryForm N G →
    ∃ (G' : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData 1 N G' α β lam ∧
      bivariatePolyHeight G' + absoluteLogHeight α + absoluteLogHeight β + mvPolyHeight lam ≤
        cTernary N * (1 + mvPolyHeight G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        absoluteLogHeight (P j / P i) ≤ cTernary N * (1 + mvPolyHeight G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          absoluteLogHeight (P j / P i) ≤ cTernary N * (1 + mvPolyHeight G + absoluteLogHeight t)

/-! ### Weighted Bivariate Degree and Characteristic-`p` Model Specs (`P.M21349`) -/

-- Project 11 · P.M21349 · lines 8–46
section WeightedBivariateDefs

variable {K : Type} [Field K]

/-- Weighted degree bound `deg_t(u.coeff i) + a * i ≤ n` for all nonzero coefficients of
`u : K[X][X]`. (`w476273`) -/
def WeightedDegLe (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

/-- Coefficientwise `t`-derivative `∑ i, (u.coeff i)' X^i` on `K[X][X]`. (`w950630`) -/
def coeffDeriv (u : K[X][X]) : K[X][X] :=
  u.sum fun i c => monomial i (derivative c)

/-- Jacobian bracket `G_s * u_t - G_t * u_s` on `K[X][X]`. (`w780761`) -/
def jacobianBracket (G u : K[X][X]) : K[X][X] :=
  derivative G * coeffDeriv u - coeffDeriv G * derivative u

/-- Constant polynomial `C (X ^ (p - 1))` in `K[X][X]`. (`w556010`) -/
abbrev cXPowPred (p : ℕ) : K[X][X] := C (X ^ (p - 1))

/-- Characteristic-`p` curve model data `(G, b, c, Δ)` for the Witt-lift dimension and
nonvanishing arguments. (`w193718`; renamed fields: `weightedDeg_G` = `w344710`,
`disc_eq` = `w814102`, `disc_natDegree` = `w060258`, `weightedDeg_b` = `w303937`,
`dvd_disc_sub` = `w577594`, `weightedDeg_c` = `w480603`, `deriv_c` = `w023261`,
`coeffDeriv_c` = `w323688`, `small_common_gcd` = `w852237`) -/
structure CharPModelSpec (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  weightedDeg_G : WeightedDegLe a (a * N) G
  irreducible : Irreducible G
  disc_eq : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  disc_natDegree : Δ.natDegree = a * N * (N - 1)
  weightedDeg_b : WeightedDegLe a (a * (N - 1) * (N - 1)) b
  dvd_disc_sub : G ∣ C Δ - b * derivative G
  weightedDeg_c : WeightedDegLe a (p * a * N) c
  deriv_c : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  coeffDeriv_c : coeffDeriv c = coeffDeriv G ^ p * cXPowPred p - G ^ (p - 1) * coeffDeriv G
  small_common_gcd : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeffDeriv G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

/-- Congruence invariants modulo `G` connecting `(q, q_s, q_t)` and remainders `(R, R')`. (`w660772`) -/
def WittLiftCongruence (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs qt R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧
    G ∣ C (Δ ^ p) * qt - b ^ p * coeffDeriv G ^ p * qs - R'

/-- Weighted degree bounds on the congruence remainders `(R, R')`. (`w532386`) -/
def RemainderWeightBound (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  WeightedDegLe a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    WeightedDegLe a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

/-- Evaluate `u : K[X][X]` at `(t₀, s₀) ∈ K × K`. (`w640416`) -/
def evalBivariate (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end WeightedBivariateDefs

-- Project 11 · P.M21349 · lines 48–73
/-- Pole excess shift `⌈p / (4 N)⌉ = (p + 4 N - 1) / (4 N)`. (`w845526`) -/
def poleExcess (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

/-- Target weighted degree `p * (a * N + 2)`. (`w218196`) -/
def targetWeight (p a N : ℕ) : ℕ := p * (a * N + 2)

/-- Combined calculus specification for `WeightedDegLe` on `K[X][X]`. (`w399559`) -/
def WeightedDegCalculusProp : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), WeightedDegLe a n u → WeightedDegLe a m v →
    WeightedDegLe a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), WeightedDegLe a n u → WeightedDegLe a n v →
    WeightedDegLe a n (u + v) ∧ WeightedDegLe a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → WeightedDegLe a n u → WeightedDegLe a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), WeightedDegLe a n u → WeightedDegLe a (n - 1) (coeffDeriv u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), WeightedDegLe a n u → WeightedDegLe a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → WeightedDegLe a (a * N) G →
    WeightedDegLe a n u → WeightedDegLe a n (u %ₘ G) ∧ WeightedDegLe a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (WeightedDegLe a (n + h.natDegree) (C h * u) ↔ WeightedDegLe a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), WeightedDegLe a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

/-- Factorization preserves weighted degree bounds on monic factors of `G`. (`w958597`) -/
def WeightedDegFactorProp : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]),
  G = G₁ * G₂ → G₁.Monic → G₂.Monic → G.natDegree = N → WeightedDegLe a (a * N : ℕ) G →
  WeightedDegLe a (a * G₁.natDegree : ℕ) G₁ ∧ WeightedDegLe a (a * G₂.natDegree : ℕ) G₂

/-- Lower bound `p * (2 * N + 1)` on the rank of multiplication by `coeffDeriv G ^ p` modulo
`derivative G ^ p`. (`w003172`) -/
def MulLeftDimensionBoundProp : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ)
  [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  CharPModelSpec p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (coeffDeriv G ^ p)))))

end MordellPlaneCurvesReading.Arith
