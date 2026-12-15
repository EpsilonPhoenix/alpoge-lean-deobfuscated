import MordellPlaneCurves.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Model Specifications, Chart Shear Maps, and Companion Norm Homogeneity

Reading edition of project 11 `P.M10611` Layer 1–2 arithmetic modules:
- `P.M93716` (lines 1–36): `AdjoinRoot` left-multiplication matrix entries and base change of
  `Algebra.norm` (`leftMulMatrix_adjoinRoot_powerBasis'`, `map_norm_adjoinRoot`).
- `P.M02387` (lines 1–25) & `P.M40876` (lines 32–34): superelliptic and smooth plane curve
  model-change specifications (`IsSmoothPlaneCurve`, `SuperellipticModelSpec`,
  `SmoothPlaneModelSpec`).
- `P.M61093` (lines 1–24): ternary plane curve chart shear maps (`shearHom`, `normalizedShear`,
  `evalTernary`, `liftBivariateForm`).
- `P.M52566` (lines 1–144): weighted homogeneity of `(BivariatePoly K)[X]` polynomials modulo a
  monic form (`IsBivariateWeighted`, `resultantNorm_isHomogeneous`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial

/-! ### AdjoinRoot Norm Base Change (`P.M93716`) -/

section AdjoinRootNorm

-- Project 11 · P.M93716 · lines 6–34

/-- Entry `(i, j)` of the left-multiplication matrix of `AdjoinRoot.mk G H` in `AdjoinRoot.powerBasis' hG`. (`w513291`) -/
theorem leftMulMatrix_adjoinRoot_powerBasis' {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic)
    (H : R[X]) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G H) i j =
      ((H * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
    ← AdjoinRoot.mk_X]
  simp only [← map_pow, ← map_mul]
  change (AdjoinRoot.powerBasisAux' hG).repr _ i = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
    (congrArg (fun q => q.coeff i) (AdjoinRoot.modByMonicHom_mk hG _))

/-- Base change of `Algebra.norm` in `AdjoinRoot G` along a ring homomorphism `f : R →+* S`. (`w662468`) -/
theorem map_norm_adjoinRoot {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    f (Algebra.norm R (AdjoinRoot.mk G H)) =
      Algebra.norm S (AdjoinRoot.mk (G.map f) (H.map f)) := by
  nontriviality S
  have hG' : (G.map f).Monic := hG.map f
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG').basis, RingHom.map_det]
  let e : Fin (AdjoinRoot.powerBasis' hG).dim ≃ Fin (AdjoinRoot.powerBasis' hG').dim :=
    finCongr (hG.natDegree_map f).symm
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    leftMulMatrix_adjoinRoot_powerBasis', leftMulMatrix_adjoinRoot_powerBasis', ← coeff_map,
    map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rfl

end AdjoinRootNorm

/-! ### Smooth Plane Curve and Model-Change Specifications (`P.M02387`) -/

section ModelSpecs

-- Project 11 · P.M40876 · lines 32–34
/-- Projective smoothness condition for a homogeneous ternary form `G` of degree `N`. (`v374654`) -/
def IsSmoothPlaneCurve {F : Type} [Field F] (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

-- Project 11 · P.M02387 · lines 8–23

/-- Specification for reducing a superelliptic equation `s ^ N = f(t)` to an admissible `ModelData`. (`w652405`) -/
def SuperellipticModelSpec (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam ∧
        bivariatePolyHeight G + absoluteLogHeight α + absoluteLogHeight β + mvPolyHeight lam ≤
          cS N m * (1 + polyHeight f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

/-- Specification for reducing a smooth projective plane curve of degree `N ≥ 4` to an admissible `ModelData`. (`w479620`) -/
def SmoothPlaneModelSpec (bound : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N →
    ∀ G : MvPolynomial (Fin 3) F, IsSmoothPlaneCurve N G →
      ∃ (G' : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData 1 N G' α β lam ∧
        bivariatePolyHeight G' + absoluteLogHeight α + absoluteLogHeight β + mvPolyHeight lam ≤
          bound N * (1 + mvPolyHeight G) ∧
        ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
          absoluteLogHeight (P j / P i) ≤ bound N * (1 + mvPolyHeight G) ∨
          ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
            absoluteLogHeight (P j / P i) ≤ bound N * (1 + mvPolyHeight G + absoluteLogHeight t)

end ModelSpecs

/-! ### Plane Curve Chart Shear Maps (`P.M61093`) -/

section ChartMaps

-- Project 11 · P.M61093 · lines 8–22
variable {F : Type} [Field F]

/-- Shear substitution `(X₀, X₁, X₂) ↦ (X₀ + u * Y, Y, X₁ + v * Y)` mapping ternary forms into `(BivariatePoly F)[X]`. (`w667821`) -/
def shearHom (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (BivariatePoly F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

/-- Monic normalization of `shearHom u v G` by dividing out its value at `(u, 1, v)`. (`w043798`) -/
def normalizedShear (G : MvPolynomial (Fin 3) F) (u v : F) : (BivariatePoly F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * shearHom u v G

/-- Evaluate a bivariate curve form `H : (BivariatePoly L)[X]` at projective coordinates `(x, y, z)`. (`v080867`) -/
def evalTernary {L : Type} [Field L] (H : (BivariatePoly L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

/-- Base-change a bivariate curve form `H` from `F` to an `F`-algebra `L`. (`lift`) -/
def liftBivariateForm (L : Type) [Field L] [Algebra F L] (H : (BivariatePoly F)[X]) :
    (BivariatePoly L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ChartMaps

/-! ### Weighted Homogeneity of Companion Norms (`P.M52566`) -/

section WeightedCompanionNorms

-- Project 11 · P.M52566 · lines 8–142
variable {K : Type} [Field K]

-- w040460
private theorem isWeightedHomogeneous_one_iff_isHomogeneous {σ : Type} (p : MvPolynomial σ K)
    (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

/-- `u : (BivariatePoly K)[X]` is weighted homogeneous of weight `n` when `X` has weight `a` and `X₀, X₁` have weight `1`. (`w916944`) -/
def IsBivariateWeighted (a : ℕ) (n : ℤ) (u : (BivariatePoly K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace IsBivariateWeighted

variable {a : ℕ}

/-- The zero polynomial is weighted homogeneous of any weight `n`. (`v665726`) -/
theorem zero (n : ℤ) : IsBivariateWeighted a n (0 : (BivariatePoly K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

/-- Product of weighted homogeneous forms adds their weights. (`mul`) -/
theorem mul {n m : ℤ} {u v : (BivariatePoly K)[X]} (hu : IsBivariateWeighted a n u)
    (hv : IsBivariateWeighted a m v) :
    IsBivariateWeighted a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (hv x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

/-- Difference of weighted homogeneous forms of the same weight `n`. (`v121055`) -/
theorem sub {n : ℤ} {u v : (BivariatePoly K)[X]} (hu : IsBivariateWeighted a n u)
    (hv : IsBivariateWeighted a n v) :
    IsBivariateWeighted a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (hv i)

/-- Sum of weighted homogeneous forms of the same weight `n`. (`add`) -/
theorem add {n : ℤ} {u v : (BivariatePoly K)[X]} (hu : IsBivariateWeighted a n u)
    (hv : IsBivariateWeighted a n v) :
    IsBivariateWeighted a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (hv i)

/-- `X ^ j` is weighted homogeneous of weight `a * j`. (`v235622`) -/
theorem X_pow (j : ℕ) : IsBivariateWeighted a (a * (j : ℤ)) (X ^ j : (BivariatePoly K)[X]) :=
  fun i => by
    rw [coeff_X_pow]
    split_ifs with h
    · rw [h, sub_self]
      exact MvPolynomial.isWeightedHomogeneous_one K _
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

-- w446159
private theorem div_mod_aux {N : ℕ} {n : ℤ} {G u : (BivariatePoly K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : IsBivariateWeighted a (a * (N : ℤ)) G)
    (hu : IsBivariateWeighted a n u) :
    ∃ f r : (BivariatePoly K)[X], IsBivariateWeighted a (n - a * (N : ℤ)) f ∧
      IsBivariateWeighted a n r ∧ r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have hNk : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hG0 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hG0 hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (BivariatePoly K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have hcWeight : IsBivariateWeighted a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub hNk]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hu'Weight : IsBivariateWeighted a n (u - c * G) :=
    hu.sub (by simpa using hcWeight.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, hcWeight, zero _, by simpa [bot_lt_iff_ne_bot] using hG0,
      by linear_combination -hu'⟩
  have hdeg : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNk]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left hdeg.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt hu'Weight rfl
  exact ⟨f + c, r, hf.add hcWeight, hr, hrd, by linear_combination he⟩

/-- Remainder modulo a weighted homogeneous monic form `G` preserves `IsBivariateWeighted`. (`v439107`) -/
theorem modByMonic {N : ℕ} {n : ℤ} {G u : (BivariatePoly K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : IsBivariateWeighted a (a * (N : ℤ)) G)
    (hu : IsBivariateWeighted a n u) : IsBivariateWeighted a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := div_mod_aux hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end IsBivariateWeighted

/-- An `IsBivariateForm a N G` is weighted homogeneous of total weight `a * N`. (`w858544.w547788`) -/
theorem isBivariateWeighted_of_isBivariateForm {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) :
    IsBivariateWeighted a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, isWeightedHomogeneous_one_iff_isHomogeneous]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

/-- The resultant norm `resultantNorm G H` of a weighted homogeneous companion `H` is homogeneous of degree `N * w`. (`w594378`) -/
theorem resultantNorm_isHomogeneous {a N w : ℕ} {G H : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i))
    (hHZero : ∀ i, w < a * i → H.coeff i = 0) :
    (resultantNorm G H).IsHomogeneous (N * w) := by
  have hHWeight : IsBivariateWeighted a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, isWeightedHomogeneous_one_iff_isHomogeneous]
      exact hH i
    · rw [hHZero i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← isWeightedHomogeneous_one_iff_isHomogeneous, resultantNorm,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* BivariatePoly K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [leftMulMatrix_adjoinRoot_powerBasis']
  exact IsBivariateWeighted.modByMonic hG.monic hG.deg (isBivariateWeighted_of_isBivariateForm hG)
    (hHWeight.mul (IsBivariateWeighted.X_pow i)) (σ i)

end WeightedCompanionNorms

end MordellPlaneCurvesReading.Arith
