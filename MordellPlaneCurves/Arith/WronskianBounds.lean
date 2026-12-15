import MordellPlaneCurves.Arith.PolynomialHeights
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bivariate Coefficient Vectors, Wronskian/Syzygy Matrix Ranks, and Derivative Rigidity

Reading edition of project 11 `P.M10611` Layer 1–2 Wronskian and matrix-rank modules:
- `P.M51743` (lines 1–237): degree-bounded bivariate polynomial encoding `HasBivariateDegree`,
  grid indexing `gridIndex`, coordinate extraction `bivariateCoeff`, vector packing/unpacking
  (`polyOfBivariateVec`, `packBivariatePair`, `unpackLeftBivariate`, `unpackRightBivariate`).
- `P.M61080` (lines 1–236): Wronskian and syzygy matrices (`wronskianMatrix`, `syzygyMatrix`)
  and the rank–kernel dichotomy (`wronskian_and_syzygy_rank_dichotomy`).
- `P.M96405` (lines 1–230): infinitesimal derivative rigidity (`dvd_sub_const_mul_derivative`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

/-! ### Bivariate Coefficient Vector Encoding (`P.M51743`) -/

section BivariateEncoding

-- Project 11 · P.M51743 · lines 10–235
variable {R : Type} [CommRing R]

/-- `u : R[X][X]` has outer degree `≤ A` and all inner coefficient degrees `≤ T`. (`w290033`) -/
def HasBivariateDegree (A T : ℕ) (u : R[X][X]) : Prop :=
  u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

/-- Bijective grid index `Fin ((A + 1) * (T + 1)) → ℕ × ℕ` into `[0..A] × [0..T]`. (`w484003`) -/
def gridIndex (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

/-- Basis monomial `X₀ ^ e.1 * X₁ ^ e.2` in `R[X][X]`. (`w460232`) -/
def bivariateMonomial (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

/-- Coefficient of `X₀ ^ e.1 * X₁ ^ e.2` in `P : R[X][X]`. (`w112503`) -/
def bivariateCoeff (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

/-- Additivity of `bivariateCoeff`. (`w296055`) -/
theorem bivariateCoeff_add (P Q : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (P + Q) e = bivariateCoeff P e + bivariateCoeff Q e := by
  simp [bivariateCoeff]

/-- Negation invariance of `bivariateCoeff`. (`w471993`) -/
theorem bivariateCoeff_neg (P : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (-P) e = -bivariateCoeff P e := by
  simp [bivariateCoeff]

/-- `bivariateCoeff 0 e = 0`. (`w750618`) -/
theorem bivariateCoeff_zero (e : ℕ × ℕ) : bivariateCoeff (0 : R[X][X]) e = 0 := by
  simp [bivariateCoeff]

/-- `bivariateCoeff` commutes with finite sums. (`w393078`) -/
theorem bivariateCoeff_sum {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (∑ i ∈ s, f i) e = ∑ i ∈ s, bivariateCoeff (f i) e := by
  simp [bivariateCoeff]

/-- Scalar homogeneity of `bivariateCoeff`. (`w372019`) -/
theorem bivariateCoeff_const_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (C (C c) * P) e = c * bivariateCoeff P e := by
  simp [bivariateCoeff, coeff_C_mul]

/-- Kronecker delta formula for `bivariateCoeff` on `bivariateMonomial`. (`w313185`) -/
theorem bivariateCoeff_bivariateMonomial (e f : ℕ × ℕ) :
    bivariateCoeff (bivariateMonomial e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [bivariateCoeff, bivariateMonomial, coeff_monomial, h₁, h₂]

/-- `bivariateCoeff` commutes with `map (mapRingHom φ)`. (`w688847`) -/
theorem bivariateCoeff_map {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (P.map (mapRingHom φ)) e = φ (bivariateCoeff P e) := by
  simp [bivariateCoeff, coeff_map]

/-- `bivariateMonomial` is preserved by `map (mapRingHom φ)`. (`w359069`) -/
theorem map_bivariateMonomial {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (bivariateMonomial e : R[X][X]).map (mapRingHom φ) = bivariateMonomial e := by
  simp [bivariateMonomial]

/-- `gridIndex A T` is injective. (`w411820`) -/
theorem gridIndex_injective (A T : ℕ) : Function.Injective (gridIndex A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [gridIndex, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- Bounds on the coordinates of `gridIndex A T k`. (`w572210`) -/
theorem gridIndex_le {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (gridIndex A T k).1 ≤ A ∧ (gridIndex A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

/-- Surjectivity of `gridIndex A T` onto `[0..A] × [0..T]`. (`w097381`) -/
theorem exists_gridIndex {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, gridIndex A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [gridIndex]⟩

/-- Reconstruct a bivariate polynomial of degree `≤ (A, T)` from a coefficient vector. (`w620882`) -/
def polyOfBivariateVec (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * bivariateMonomial (gridIndex A T k)

/-- Coefficient formula for `polyOfBivariateVec`. (`w322652`) -/
theorem bivariateCoeff_polyOfBivariateVec (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    bivariateCoeff (polyOfBivariateVec A T v) e = ∑ k, if gridIndex A T k = e then v k else 0 := by
  simp only [polyOfBivariateVec, bivariateCoeff_sum, bivariateCoeff_const_mul,
    bivariateCoeff_bivariateMonomial, mul_ite, mul_one, mul_zero]

/-- Reading back the `k`-th coefficient of `polyOfBivariateVec A T v` recovers `v k`. (`w658715`) -/
theorem bivariateCoeff_polyOfBivariateVec_gridIndex (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    bivariateCoeff (polyOfBivariateVec A T v) (gridIndex A T k) = v k := by
  rw [bivariateCoeff_polyOfBivariateVec, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(gridIndex_injective A T).ne hl]
  · simp

/-- Coefficients of `polyOfBivariateVec A T v` vanish outside `[0..A] × [0..T]`. (`w762744`) -/
theorem bivariateCoeff_polyOfBivariateVec_eq_zero {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R)
    {e : ℕ × ℕ} (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) :
    bivariateCoeff (polyOfBivariateVec A T v) e = 0 := by
  rw [bivariateCoeff_polyOfBivariateVec]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ gridIndex_le k

/-- Support characterization of `HasBivariateDegree A T P`. (`w506989`) -/
theorem hasBivariateDegree_iff {A T : ℕ} {P : R[X][X]} :
    HasBivariateDegree A T P ↔ ∀ e : ℕ × ℕ, bivariateCoeff P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [bivariateCoeff, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

/-- `polyOfBivariateVec A T v` always satisfies `HasBivariateDegree A T`. (`w919554`) -/
theorem hasBivariateDegree_polyOfBivariateVec (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    HasBivariateDegree A T (polyOfBivariateVec A T v) :=
  hasBivariateDegree_iff.mpr fun _ he => by_contra fun h => he (bivariateCoeff_polyOfBivariateVec_eq_zero v h)

/-- Round-trip reconstruction of a `HasBivariateDegree A T` polynomial from its grid coefficients. (`w067020`) -/
theorem polyOfBivariateVec_bivariateCoeff {A T : ℕ} {P : R[X][X]} (hP : HasBivariateDegree A T P) :
    polyOfBivariateVec A T (fun k => bivariateCoeff P (gridIndex A T k)) = P := by
  ext i j
  change bivariateCoeff _ (i, j) = bivariateCoeff P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_gridIndex (e := (i, j)) h.1 h.2
    rw [← hk, bivariateCoeff_polyOfBivariateVec_gridIndex]
  · rw [bivariateCoeff_polyOfBivariateVec_eq_zero _ h]
    by_contra hc
    exact h (hasBivariateDegree_iff.mp hP (i, j) (Ne.symm hc))

/-- A `HasBivariateDegree A T` polynomial whose grid coefficients all vanish is zero. (`w482883`) -/
theorem eq_zero_of_hasBivariateDegree {A T : ℕ} {P : R[X][X]} (hP : HasBivariateDegree A T P)
    (h : ∀ k, bivariateCoeff P (gridIndex A T k) = 0) : P = 0 := by
  rw [← polyOfBivariateVec_bivariateCoeff hP]
  simp [h, polyOfBivariateVec]

/-- `0` satisfies `HasBivariateDegree A T`. (`w457151`) -/
theorem hasBivariateDegree_zero {A T : ℕ} : HasBivariateDegree A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

/-- `bivariateMonomial e` satisfies `HasBivariateDegree e.1 e.2`. (`w968655`) -/
theorem hasBivariateDegree_bivariateMonomial (e : ℕ × ℕ) :
    HasBivariateDegree e.1 e.2 (bivariateMonomial e : R[X][X]) := by
  refine hasBivariateDegree_iff.mpr fun f hf => ?_
  rw [bivariateCoeff_bivariateMonomial] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

namespace HasBivariateDegree

/-- Monotonicity of `HasBivariateDegree` in both bounds. (`w290033.mono`) -/
theorem mono {A T A' T' : ℕ} {u : R[X][X]} (h : HasBivariateDegree A T u) (hA : A ≤ A')
    (hT : T ≤ T') : HasBivariateDegree A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

/-- Scalar multiplication preserves `HasBivariateDegree`. (`w290033.v338785`) -/
theorem const_mul {A T : ℕ} {P : R[X][X]} (c : R) (hP : HasBivariateDegree A T P) :
    HasBivariateDegree A T (C (C c) * P) :=
  hasBivariateDegree_iff.mpr fun e he =>
    hasBivariateDegree_iff.mp hP e (right_ne_zero_of_mul (by rwa [bivariateCoeff_const_mul] at he))

/-- `Polynomial.derivative` preserves `HasBivariateDegree`. (`w290033.v367928`) -/
theorem derivative {A T : ℕ} {u : R[X][X]} (h : HasBivariateDegree A T u) :
    HasBivariateDegree A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

/-- `coeffDerivative` preserves `HasBivariateDegree`. (`w290033.w059040`) -/
theorem coeffDerivative {A T : ℕ} {u : R[X][X]} (h : HasBivariateDegree A T u) :
    HasBivariateDegree A T (Arith.coeffDerivative u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_coeff_derivative, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [coeff_coeff_derivative]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

/-- Addition preserves `HasBivariateDegree`. (`w290033.add`) -/
theorem add {A T : ℕ} {u v : R[X][X]} (hu : HasBivariateDegree A T u)
    (hv : HasBivariateDegree A T v) : HasBivariateDegree A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 hv.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (hv.2 i)

/-- Negation preserves `HasBivariateDegree`. (`w290033.v480196`) -/
theorem neg {A T : ℕ} {u : R[X][X]} (hu : HasBivariateDegree A T u) :
    HasBivariateDegree A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

/-- Subtraction preserves `HasBivariateDegree`. (`w290033.v121055`) -/
theorem sub {A T : ℕ} {u v : R[X][X]} (hu : HasBivariateDegree A T u)
    (hv : HasBivariateDegree A T v) : HasBivariateDegree A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Multiplication adds bivariate degree bounds. (`w290033.mul`) -/
theorem mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : HasBivariateDegree A T u)
    (hv : HasBivariateDegree A₂ T₂ v) : HasBivariateDegree (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 hv.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (hv.2 _))

end HasBivariateDegree

/-- Pack a pair `(u, w)` of bivariate polynomials into a concatenated coefficient vector. (`w778485`) -/
def packBivariatePair (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => bivariateCoeff u (gridIndex A T k))
    (fun k => bivariateCoeff w (gridIndex A' T' k))

/-- Extract the left component polynomial from a concatenated coefficient vector. (`w282235`) -/
def unpackLeftBivariate (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  polyOfBivariateVec A T fun k => v (Fin.castAdd _ k)

/-- Extract the right component polynomial from a concatenated coefficient vector. (`w471329`) -/
def unpackRightBivariate (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  polyOfBivariateVec A' T' fun k => v (Fin.natAdd _ k)

section PackUnpack

variable {A T A' T' : ℕ}

/-- Unpacking the left component of a packed pair recovers `u`. (`w700963`) -/
theorem unpackLeftBivariate_pack {u : R[X][X]} (w : R[X][X]) (hu : HasBivariateDegree A T u) :
    unpackLeftBivariate A T A' T' (packBivariatePair A T A' T' u w) = u := by
  simpa only [unpackLeftBivariate, packBivariatePair, Fin.addCases_left] using
    polyOfBivariateVec_bivariateCoeff hu

/-- Unpacking the right component of a packed pair recovers `w`. (`w110817`) -/
theorem unpackRightBivariate_pack (u : R[X][X]) {w : R[X][X]} (hw : HasBivariateDegree A' T' w) :
    unpackRightBivariate A T A' T' (packBivariatePair A T A' T' u w) = w := by
  simpa only [unpackRightBivariate, packBivariatePair, Fin.addCases_right] using
    polyOfBivariateVec_bivariateCoeff hw

/-- Packing the unpacked components of `v` recovers `v`. (`w407035`) -/
theorem pack_unpackBivariate (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    packBivariatePair A T A' T' (unpackLeftBivariate A T A' T' v)
      (unpackRightBivariate A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [packBivariatePair, unpackLeftBivariate, unpackRightBivariate,
      bivariateCoeff_polyOfBivariateVec_gridIndex]

/-- Scalar multiplication commutes with `packBivariatePair`. (`w265368`) -/
theorem smul_packBivariatePair (c : R) (u w : R[X][X]) :
    c • packBivariatePair A T A' T' u w =
      packBivariatePair A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp [packBivariatePair, bivariateCoeff_const_mul]

/-- Packing `(0, 0)` yields the zero vector. (`w201267`) -/
theorem packBivariatePair_zero : packBivariatePair A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp [packBivariatePair, bivariateCoeff_zero]

/-- Injectivity of `packBivariatePair` on degree-bounded pairs. (`w368142`) -/
theorem eq_of_packBivariatePair_eq {u w u' w' : R[X][X]}
    (hu : HasBivariateDegree A T u) (hw : HasBivariateDegree A' T' w)
    (hu' : HasBivariateDegree A T u') (hw' : HasBivariateDegree A' T' w')
    (h : packBivariatePair A T A' T' u w = packBivariatePair A T A' T' u' w') :
    u = u' ∧ w = w' :=
  ⟨by rw [← unpackLeftBivariate_pack w hu, h, unpackLeftBivariate_pack w' hu'],
    by rw [← unpackRightBivariate_pack u hw, h, unpackRightBivariate_pack u' hw']⟩

/-- `unpackLeftBivariate` always satisfies `HasBivariateDegree A T`. (`w328940`) -/
theorem hasBivariateDegree_unpackLeft (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    HasBivariateDegree A T (unpackLeftBivariate A T A' T' v) :=
  hasBivariateDegree_polyOfBivariateVec _ _ _

/-- `unpackRightBivariate` always satisfies `HasBivariateDegree A' T'`. (`w919928`) -/
theorem hasBivariateDegree_unpackRight (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    HasBivariateDegree A' T' (unpackRightBivariate A T A' T' v) :=
  hasBivariateDegree_polyOfBivariateVec _ _ _

end PackUnpack

end BivariateEncoding

/-! ### Bivariate Relation Matrix Ranks (`P.M61080`) -/

section RelationMatrixRanks

-- Project 11 · P.M61080 · lines 10–234
section Matrices

variable {R : Type} [CommRing R]

/-- Number of columns of `wronskianMatrix a N`. (`w051126`) -/
def wronskianMatrixCols (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

/-- Number of columns of `syzygyMatrix a N`. (`w896441`) -/
def syzygyMatrixCols (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

/-- Matrix encoding the linear operator `(u, w) ↦ iteratedWronskian G u - G * w`. (`w799781`) -/
def wronskianMatrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (wronskianMatrixCols a N)) R := fun o c =>
  bivariateCoeff
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun k => iteratedWronskian G (bivariateMonomial (gridIndex (N - 1) (a * N) k)))
      (fun k => -(G * bivariateMonomial (gridIndex (2 * N) (2 * a * N) k))) c)
    (gridIndex (3 * N) (3 * a * N) o)

/-- Matrix encoding the syzygy operator `(x, y) ↦ x * G + y * derivative G`. (`w022470`) -/
def syzygyMatrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (syzygyMatrixCols a N)) R := fun o c =>
  bivariateCoeff
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun k => bivariateMonomial (gridIndex (N - 1) (a * N) k) * G)
      (fun k => bivariateMonomial (gridIndex (N - 1) (a * N) k) * derivative G) c)
    (gridIndex (2 * N) (2 * a * N) o)

/-- Polynomial map commutes with `Fin.addCases`. (`w050364`) -/
theorem map_finAddCases {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ}
    (f₁ : Fin m → R[X][X]) (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

/-- `wronskianMatrix` commutes with coefficient ring homomorphisms. (`w752174`) -/
theorem wronskianMatrix_map {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (wronskianMatrix a N G).map φ = wronskianMatrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, wronskianMatrix]
  rw [← bivariateCoeff_map]
  erw [map_finAddCases]
  simp only [iteratedWronskian_map, map_bivariateMonomial, Polynomial.map_neg, Polynomial.map_mul]

/-- `syzygyMatrix` commutes with coefficient ring homomorphisms. (`w018529`) -/
theorem syzygyMatrix_map {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (syzygyMatrix a N G).map φ = syzygyMatrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, syzygyMatrix]
  rw [← bivariateCoeff_map]
  erw [map_finAddCases]
  simp only [map_bivariateMonomial, Polynomial.map_mul, derivative_map]

/-- Matrix-vector product for `wronskianMatrix`. (`w385982`) -/
theorem wronskianMatrix_mulVec (a N : ℕ) (G : R[X][X]) (v : Fin (wronskianMatrixCols a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (wronskianMatrix a N G).mulVec v o =
      bivariateCoeff (iteratedWronskian G (unpackLeftBivariate (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * unpackRightBivariate (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (gridIndex (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    wronskianMatrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [wronskianMatrix, Fin.addCases_left, Fin.addCases_right, unpackLeftBivariate,
    unpackRightBivariate, polyOfBivariateVec, iteratedWronskian_sum_const_mul, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, bivariateCoeff_add, bivariateCoeff_sum,
    bivariateCoeff_neg, mul_left_comm G, bivariateCoeff_const_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

/-- Matrix-vector product for `syzygyMatrix`. (`w350298`) -/
theorem syzygyMatrix_mulVec (a N : ℕ) (G : R[X][X]) (v : Fin (syzygyMatrixCols a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (syzygyMatrix a N G).mulVec v o =
      bivariateCoeff (unpackLeftBivariate (N - 1) (a * N) (N - 1) (a * N) v * G +
          unpackRightBivariate (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (gridIndex (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    syzygyMatrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [syzygyMatrix, Fin.addCases_left, Fin.addCases_right, unpackLeftBivariate,
    unpackRightBivariate, polyOfBivariateVec, Finset.sum_mul, mul_assoc, bivariateCoeff_add,
    bivariateCoeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [bivariateCoeff_const_mul, mul_comm]

end Matrices

-- w447631
private theorem hasBivariateDegree_derivative {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : HasBivariateDegree A T u) : HasBivariateDegree (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative.2⟩

section Ranks

variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

/-- Degree bound on `iteratedWronskian G u - G * w`. (`w598482`) -/
theorem hasBivariateDegree_iteratedWronskian_sub (hG : HasBivariateDegree N (a * N) G)
    {u w : K[X][X]} (hu : HasBivariateDegree (N - 1) (a * N) u)
    (hw : HasBivariateDegree (2 * N) (2 * a * N) w) :
    HasBivariateDegree (3 * N) (3 * a * N) (iteratedWronskian G u - G * w) := by
  have hg := hG.derivative
  have hu' : HasBivariateDegree (2 * N) (2 * a * N) (mixedWronskian G u) :=
    ((hg.mul hu.coeffDerivative).mono (by omega) (by ring_nf; rfl)).sub
      ((hG.coeffDerivative.mul hu.derivative).mono (by omega) (by ring_nf; rfl))
  have hg' : HasBivariateDegree (2 * N) (2 * a * N) (mixedWronskian G (derivative G)) :=
    ((hg.mul hg.coeffDerivative).mono (by omega) (by ring_nf; rfl)).sub
      ((hG.coeffDerivative.mul hg.derivative).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).sub
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).sub
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

/-- Degree bound on `x * G + y * derivative G`. (`w088554`) -/
theorem hasBivariateDegree_syzygy (hG : HasBivariateDegree N (a * N) G) {x y : K[X][X]}
    (hx : HasBivariateDegree (N - 1) (a * N) x) (hy : HasBivariateDegree (N - 1) (a * N) y) :
    HasBivariateDegree (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.derivative).mono (by omega) (by ring_nf; rfl))

/-- Kernel characterization for `wronskianMatrix`. (`w930253`) -/
theorem wronskianMatrix_mulVec_eq_zero_iff (hG : HasBivariateDegree N (a * N) G)
    (v : Fin (wronskianMatrixCols a N) → K) :
    (wronskianMatrix a N G).mulVec v = 0 ↔
      SatisfiesDifferentialEquation G (unpackLeftBivariate (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (unpackRightBivariate (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_hasBivariateDegree (hasBivariateDegree_iteratedWronskian_sub hG
      (hasBivariateDegree_unpackLeft v) (hasBivariateDegree_unpackRight v)) fun o => ?_
    rw [← wronskianMatrix_mulVec, h, Pi.zero_apply]
  · rw [wronskianMatrix_mulVec, sub_eq_zero.mpr h, bivariateCoeff_zero, Pi.zero_apply]

/-- Kernel characterization for `syzygyMatrix`. (`w820030`) -/
theorem syzygyMatrix_mulVec_eq_zero_iff (hG : HasBivariateDegree N (a * N) G)
    (v : Fin (syzygyMatrixCols a N) → K) :
    (syzygyMatrix a N G).mulVec v = 0 ↔
      unpackLeftBivariate (N - 1) (a * N) (N - 1) (a * N) v * G +
        unpackRightBivariate (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_hasBivariateDegree (hasBivariateDegree_syzygy hG
      (hasBivariateDegree_unpackLeft v) (hasBivariateDegree_unpackRight v)) fun o => ?_
    rw [← syzygyMatrix_mulVec, h, Pi.zero_apply]
  · rw [syzygyMatrix_mulVec, h, bivariateCoeff_zero, Pi.zero_apply]

/-- Rank-nullity identity for a finite matrix `M`. (`w863694`) -/
theorem matrix_rank_add_finrank_ker {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- A submodule containing two linearly independent vectors has finrank at least `2`. (`w919326`) -/
theorem two_le_finrank_of_linearIndependent {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p)
    (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

/-- A submodule containing a nonzero vector has finrank at least `1`. (`w029523`) -/
theorem one_le_finrank_of_ne_zero {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) :
    1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Ranks

/-- Rank dichotomy for the base-changed Wronskian and syzygy matrices of `G`. (`w385071`) -/
theorem wronskian_and_syzygy_rank_dichotomy :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K),
      1 ≤ N → HasBivariateDegree N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], HasBivariateDegree (N - 1) (a * N) u →
        HasBivariateDegree (2 * N) (2 * a * N) w →
        SatisfiesDifferentialEquation (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        wronskianMatrixCols a N ≤ ((wronskianMatrix a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X],
        HasBivariateDegree (N - 1) (a * N) u → HasBivariateDegree (2 * N) (2 * a * N) w →
        SatisfiesDifferentialEquation (G.map (mapRingHom φ)) u w →
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
        ((wronskianMatrix a N G).map φ).rank + 2 ≤ wronskianMatrixCols a N) ∧
      ((∀ x y : K[X][X], HasBivariateDegree (N - 1) (a * N) x →
          HasBivariateDegree (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        syzygyMatrixCols a N ≤ ((syzygyMatrix a N G).map φ).rank) ∧
      (∀ x y : K[X][X], HasBivariateDegree (N - 1) (a * N) x →
        HasBivariateDegree (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((syzygyMatrix a N G).map φ).rank < syzygyMatrixCols a N) := by
  intro a N R _ G K _ φ _ hG
  rw [wronskianMatrix_map, syzygyMatrix_map]
  set H := G.map (mapRingHom φ)
  have hFirstMatrix := matrix_rank_add_finrank_ker (wronskianMatrix a N H)
  have hSecondMatrix := matrix_rank_add_finrank_ker (syzygyMatrix a N H)
  have hMemFirstKerIff : ∀ v, v ∈ LinearMap.ker (wronskianMatrix a N H).mulVecLin ↔
      SatisfiesDifferentialEquation H (unpackLeftBivariate (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (unpackRightBivariate (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, wronskianMatrix_mulVec_eq_zero_iff hG]
  have hMemSecondKerIff : ∀ v, v ∈ LinearMap.ker (syzygyMatrix a N H).mulVecLin ↔
      unpackLeftBivariate (N - 1) (a * N) (N - 1) (a * N) v * H +
        unpackRightBivariate (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, syzygyMatrix_mulVec_eq_zero_iff hG]
  have hg := hasBivariateDegree_derivative hG
  set g : Fin (wronskianMatrixCols a N) → K :=
    packBivariatePair (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have hgKer : g ∈ LinearMap.ker (wronskianMatrix a N H).mulVecLin := by
    refine (hMemFirstKerIff g).mpr ?_
    rw [unpackLeftBivariate_pack _ hg, unpackRightBivariate_pack _ hasBivariateDegree_zero,
      SatisfiesDifferentialEquation, iteratedWronskian_derivative_self, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR hne => ?_, fun h => ?_, fun x y hx hy hxy hne => ?_⟩
  · have hle : LinearMap.ker (wronskianMatrix a N H).mulVecLin ≤ K ∙ g := fun v hv => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (hasBivariateDegree_unpackLeft v) (hasBivariateDegree_unpackRight v)
        ((hMemFirstKerIff v).mp hv)
      have e := pack_unpackBivariate (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← smul_packBivariatePair] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (wronskianMatrixCols a N) → K :=
      packBivariatePair (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have hpKer : p ∈ LinearMap.ker (wronskianMatrix a N H).mulVecLin :=
      (hMemFirstKerIff p).mpr (by rwa [unpackLeftBivariate_pack _ hu, unpackRightBivariate_pack _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (eq_of_packBivariatePair_eq hg hasBivariateDegree_zero hasBivariateDegree_zero
          hasBivariateDegree_zero (h0.trans packBivariatePair_zero.symm)).1
      · have huw := eq_of_packBivariatePair_eq (hg.const_mul c)
          (hasBivariateDegree_zero.const_mul c) hu hw
          ((smul_packBivariatePair c _ _).symm.trans hc)
        rcases hne with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := two_le_finrank_of_linearIndependent _ hpKer hgKer hli
    omega
  · have hbot : LinearMap.ker (syzygyMatrix a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v hv => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (hasBivariateDegree_unpackLeft v) (hasBivariateDegree_unpackRight v)
        ((hMemSecondKerIff v).mp hv)
      have e := pack_unpackBivariate (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, packBivariatePair_zero] at e
      exact e.symm
    rw [hbot, finrank_bot] at hSecondMatrix
    omega
  · set q : Fin (syzygyMatrixCols a N) → K :=
      packBivariatePair (N - 1) (a * N) (N - 1) (a * N) x y
    have hqKer : q ∈ LinearMap.ker (syzygyMatrix a N H).mulVecLin :=
      (hMemSecondKerIff q).mpr (by rwa [unpackLeftBivariate_pack _ hx, unpackRightBivariate_pack _ hy])
    have hqNe : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := eq_of_packBivariatePair_eq hx hy hasBivariateDegree_zero
        hasBivariateDegree_zero (h0.trans packBivariatePair_zero.symm)
      simp at hne
    have := one_le_finrank_of_ne_zero _ hqKer hqNe
    omega

end RelationMatrixRanks

/-! ### Infinitesimal Derivative Rigidity (`P.M96405`) -/

section DerivativeRigidity

-- Project 11 · P.M96405 · lines 10–228
section Weights

variable {K : Type} [Field K] {G : K[X][X]}

/-- Weighted Wronskian divisibility is additive on products. (`w625637`) -/
theorem dvd_mixedWronskian_mul {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * mixedWronskian G x - (a : K[X][X]) * x * mixedWronskian G (derivative G))
    (hy : G ∣ derivative G * mixedWronskian G y - (b : K[X][X]) * y * mixedWronskian G (derivative G)) :
    G ∣ derivative G * mixedWronskian G (x * y) -
      ((a + b : ℕ) : K[X][X]) * (x * y) * mixedWronskian G (derivative G) := by
  have h : derivative G * mixedWronskian G (x * y) -
      ((a + b : ℕ) : K[X][X]) * (x * y) * mixedWronskian G (derivative G) =
      (derivative G * mixedWronskian G x - (a : K[X][X]) * x * mixedWronskian G (derivative G)) * y +
        x * (derivative G * mixedWronskian G y -
          (b : K[X][X]) * y * mixedWronskian G (derivative G)) := by
    rw [infinitesimal_derivation_mul]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

/-- Weighted Wronskian divisibility for powers `x ^ k`. (`w940457`) -/
theorem dvd_mixedWronskian_pow {x : K[X][X]}
    (hx : G ∣ derivative G * mixedWronskian G x -
      ((1 : ℕ) : K[X][X]) * x * mixedWronskian G (derivative G)) (k : ℕ) :
    G ∣ derivative G * mixedWronskian G (x ^ k) -
      (k : K[X][X]) * x ^ k * mixedWronskian G (derivative G) := by
  induction k with
  | zero => simp [infinitesimal_derivation_one]
  | succ k ih => rw [pow_succ]; exact dvd_mixedWronskian_mul ih hx

end Weights

section HomogenizedEval

variable {K : Type} [Field K]

/-- Homogenized evaluation `∑_{i ≤ N} Q.coeff i * u^i * g^(N - i)` of `Q : K[X][X]` at `(u, g)`. (`w744530`) -/
def homogenizedBivariateEval (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

/-- Differentiating coefficients preserves `G`-divisibility of `homogenizedBivariateEval`. (`w994968`) -/
theorem dvd_homogenizedBivariateEval_coeffDerivative {G u : K[X][X]} (hP : Prime G)
    (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * mixedWronskian G u - u * mixedWronskian G (derivative G))
    (N : ℕ) (Q : K[X][X]) (hQ : G ∣ homogenizedBivariateEval N u (derivative G) Q) :
    G ∣ homogenizedBivariateEval N u (derivative G) (coeffDerivative Q) := by
  set g := derivative G
  have hu : G ∣ g * mixedWronskian G u - ((1 : ℕ) : K[X][X]) * u * mixedWronskian G g := by
    simpa using hD
  have hGDvd : G ∣ g * mixedWronskian G g - ((1 : ℕ) : K[X][X]) * g * mixedWronskian G g := by
    simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ g * mixedWronskian G (u ^ i * g ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * g ^ (N - i)) * mixedWronskian G g := by
    intro i hi
    have h := dvd_mixedWronskian_mul (dvd_mixedWronskian_pow hu i) (dvd_mixedWronskian_pow hGDvd (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ mixedWronskian G (homogenizedBivariateEval N u g Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, infinitesimal_derivation_mul, infinitesimal_derivation_self, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : g ^ 2 * homogenizedBivariateEval N u g (coeffDerivative Q) =
      g * mixedWronskian G (homogenizedBivariateEval N u g Q) -
        (N : K[X][X]) * homogenizedBivariateEval N u g Q * mixedWronskian G g -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) *
          (g * mixedWronskian G (u ^ i * g ^ (N - i)) -
            (N : K[X][X]) * (u ^ i * g ^ (N - i)) * mixedWronskian G g) := by
    simp only [homogenizedBivariateEval, infinitesimal_derivation_sum, coeff_coeff_derivative,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [infinitesimal_derivation_mul G (C (Q.coeff i)), infinitesimal_derivation_C]
    ring
  have h2 : G ∣ g ^ 2 * homogenizedBivariateEval N u g (coeffDerivative Q) := by
    rw [key]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _))
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
  exact (hP.dvd_or_dvd h2).resolve_left fun h => hg (hP.dvd_of_dvd_pow h)

/-- Clearing denominators in `(A / B) ^ i * B ^ n = A ^ i * B ^ (n - i)`. (`w203509`) -/
theorem div_pow_mul_pow_eq {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

/-- Image of `homogenizedBivariateEval N u g Q` under a ring homomorphism into a field `L`. (`w997928`) -/
theorem map_homogenizedBivariateEval {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X])
    (hg : φ g ≠ 0) (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (homogenizedBivariateEval N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [homogenizedBivariateEval, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← div_pow_mul_pow_eq (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

/-- If `Q` annihilates `φ u / φ (derivative G)`, then so does `coeffDerivative Q`. (`w108260`) -/
theorem eval_coeffDerivative_eq_zero_of_ratio_root {L : Type} [Field L] (φ : K[X][X] →+* L)
    {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * mixedWronskian G u - u * mixedWronskian G (derivative G))
    (Q : K[X][X]) (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (coeffDerivative Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ homogenizedBivariateEval Q.natDegree u (derivative G) Q := by
    rw [← hφ, map_homogenizedBivariateEval φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (dvd_homogenizedBivariateEval_coeffDerivative hP hg hD _ Q h1)
  rw [map_homogenizedBivariateEval φ u _ _ hg0 _ (nat_degree_coeff_derivative_le Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end HomogenizedEval

section Rigidity

/-- Any algebraic ratio `φ u / φ (derivative G)` satisfying the Wronskian congruence must be a constant multiple. (`w130435`) -/
theorem dvd_sub_const_mul_derivative_of_algebraic {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x)
    (hP : Prime G) (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * mixedWronskian G u - u * mixedWronskian G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, heval⟩ := hex
    exact ⟨_, Q, hQ, rfl, heval⟩
  have hMinDeg : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ heval => Nat.find_min' hS ⟨Q, hQ, rfl, heval⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, heval⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, heval, rfl⟩
  obtain ⟨Q, hQ, hd, heval, hk⟩ := Nat.find_spec hT
  have hQZero : coeffDerivative Q = 0 := by
    by_contra h
    have hv' := eval_coeffDerivative_eq_zero_of_ratio_root φ hφ hP hg hD Q heval
    have hd' : (coeffDerivative Q).natDegree = Nat.find hS :=
      le_antisymm ((nat_degree_coeff_derivative_le Q).trans hd.le) (hMinDeg _ h hv')
    have hlc : (coeffDerivative Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeff_coeff_derivative]
    have hDerivLcNe : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      hDerivLcNe (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := Nat.find_min' hT ⟨_, h, hd', hv', rfl⟩
    rw [hlc] at h4
    omega
  obtain ⟨P, hQP⟩ : ∃ P : K[X], Q = P.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      have h : derivative (Q.coeff i) = 0 := by rw [← coeff_coeff_derivative, hQZero, coeff_zero]
      rw [coeff_map, coeff_map, constantCoeff_apply,
        ← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)]⟩
  subst hQP
  rw [natDegree_map_eq_of_injective C_injective] at hd
  rw [eval₂_map] at heval
  have hpos : 0 < Nat.find hS := by
    refine Nat.pos_of_ne_zero fun h0 => hQ ?_
    rw [h0] at hd
    rw [eq_C_of_natDegree_eq_zero hd, eval₂_C] at heval
    rw [eq_C_of_natDegree_eq_zero hd, hC _ ((hφ _).mp heval), Polynomial.map_zero]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp (hd ▸ hpos)).ne'
  have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at heval
  rcases mul_eq_zero.mp heval with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    rw [map_sub, map_mul, sub_eq_zero, ← div_eq_iff hg0, ← he]
    exact sub_eq_zero.mp h
  · have hP1 : P /ₘ (X - C r) ≠ 0 := fun h1 =>
      hQ (by rw [← hfac, h1, mul_zero, Polynomial.map_zero])
    have h5 := hMinDeg _ ((Polynomial.map_ne_zero_iff C_injective).mpr hP1) (by rwa [eval₂_map])
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have hDivDeg := natDegree_divByMonic P (monic_X_sub_C r)
    rw [natDegree_X_sub_C] at hDivDeg
    omega

/-- Existence of a nonzero polynomial annihilating the ratio `a / b` in an `AdjoinRoot G` field extension. (`w198403`) -/
theorem exists_annihilating_poly_ratio {K : Type} [Field K] {G : K[X][X]} (hG : G.Monic)
    {L : Type} [Field L] (α : AdjoinRoot G →+* L) (a b : K[X][X])
    (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G :=
    fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have hNotLI : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hNotLI
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using congrArg (coeff · (i₀ : ℕ)) h
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have hsum := congrArg α hc
    simp only [map_sum, map_zero, v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul,
      map_pow] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, div_pow_mul_pow_eq hb (Nat.lt_succ_iff.mp i.is_lt), AdjoinRoot.mk_C]

/-- Infinitesimal derivative rigidity for monic irreducible `G` over an algebraically closed field of characteristic `0`. (`w637872`) -/
theorem dvd_sub_const_mul_derivative :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
      G ∣ derivative G * mixedWronskian G u - u * mixedWronskian G (derivative G) →
        ∃ c : K, G ∣ u - C (C c) * derivative G := by
  intro K _ _ _ G u hG hirr hD
  have hP : Prime G := hirr.prime
  have hGDegNe : G.natDegree ≠ 0 := fun h => hirr.not_isUnit <| by
    rw [eq_C_of_natDegree_eq_zero h, ← h, hG.coeff_natDegree, C_1]
    exact isUnit_one
  have hg : ¬ G ∣ derivative G := fun h => by
    have h1 := natDegree_le_of_dvd h fun h0 => hGDegNe (derivative_eq_zero.mp h0)
    have h2 := natDegree_derivative_lt hGDegNe
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _),
      AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact dvd_sub_const_mul_derivative_of_algebraic _ hφ hP hg hC hD
    (exists_annihilating_poly_ratio hG α u _ hg0)

end Rigidity

end DerivativeRigidity

end MordellPlaneCurvesReading.Arith
