import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.PolynomialHeights
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Superelliptic Homogenization, Absolute Irreducibility, and Resultant Coprimality

Reading edition of project 11 `P.M10611` Layer 1–2 resultant and superelliptic modules:
- `P.M69242` (lines 1–134): homogenization of `s ^ N - f(t)` into `superellipticForm`
  satisfying `IsBivariateForm a N` and height bounds (`mvPolyHeight_superellipticBase`,
  `bivariatePolyHeight_superellipticForm_le`).
- `P.M40965` (lines 1–133): absolute irreducibility of `superellipticForm` over `AlgebraicClosure F`
  via Eisenstein's criterion (`irreducible_map_superellipticForm`).
- `P.M72334` (lines 1–217): common factors of the discriminant and directional resultant of a
  superelliptic form have `totalDegree = 0` (`totalDegree_eq_zero_of_dvd_superelliptic_resultants`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

/-! ### Superelliptic Homogenization (`P.M69242`) -/

section SuperellipticHomogenization

-- Project 11 · P.M69242 · lines 8–132
section Forms

variable {F : Type} [Field F]

/-- Swapped bivariate homogenization of `f : F[X]` to degree `n`, evaluated at `(1, t)` as `f(t)`. (`w971576`) -/
def superellipticBase (f : F[X]) (n : ℕ) : BivariatePoly F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

/-- Bivariate curve form `Z ^ N - superellipticBase f n` for the superelliptic equation `s ^ N = f(t)`. (`w484876`) -/
def superellipticForm (f : F[X]) (n N : ℕ) : (BivariatePoly F)[X] :=
  X ^ N - C (superellipticBase f n)

/-- `superellipticBase f n` is homogeneous of degree `n`. (`w661629`) -/
theorem superellipticBase_isHomogeneous (f : F[X]) (n : ℕ) :
    (superellipticBase f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

/-- Evaluating `superellipticBase f n` at `![1, t]` gives `f.eval t` when `f.natDegree ≤ n`. (`w458139`) -/
theorem eval_superellipticBase {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (superellipticBase f n) = f.eval t := by
  rw [superellipticBase, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

/-- Nonvanishing of `superellipticBase f n` when `f ≠ 0` and `f.natDegree ≤ n`. (`w805530`) -/
theorem superellipticBase_ne_zero {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    superellipticBase f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [superellipticBase] using h

/-- `superellipticForm f n N` is monic when `1 ≤ N`. (`w027097`) -/
theorem superellipticForm_monic (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (superellipticForm f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

/-- `natDegree` of `superellipticForm f n N` is `N`. (`w806938`) -/
theorem natDegree_superellipticForm (f : F[X]) (n N : ℕ) :
    (superellipticForm f n N).natDegree = N :=
  natDegree_X_pow_sub_C

/-- `superellipticForm f (a * N) N` satisfies `IsBivariateForm a N` when `1 ≤ N`. (`w100841`) -/
theorem isBivariateForm_superellipticForm (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) :
    IsBivariateForm a N (superellipticForm f (a * N) N) where
  monic := superellipticForm_monic f _ hN
  deg := natDegree_superellipticForm f _ N
  hom i hi := by
    rw [superellipticForm, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (superellipticBase_isHomogeneous f _).neg
    · by_cases hiN : i = N
      · subst hiN
        simp only [ite_true, hpos.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [hiN, hpos.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Evaluating `superellipticForm f n N` at `(![1, t], s)` yields `s ^ N - f.eval t`. (`w987506`) -/
theorem eval₂_superellipticForm {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (superellipticForm f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [superellipticForm, eval₂_sub, eval_superellipticBase hn]

end Forms

section Heights

variable {F : Type} [Field F] [NumberField F]

-- w392037
private theorem absoluteLogHeight_neg' (x : F) : absoluteLogHeight (-x) = absoluteLogHeight x := by
  unfold absoluteLogHeight; rw [Height.logHeight₁_neg]

-- w324144
private theorem absoluteLogHeight_nonneg' (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

/-- `mvPolyHeight (superellipticBase f n) = polyHeight f` when `f.natDegree ≤ n`. (`w546911`) -/
theorem mvPolyHeight_superellipticBase {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    mvPolyHeight (superellipticBase f n) = polyHeight f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold mvPolyHeight polyHeight superellipticBase
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

/-- `bivariatePolyHeight (superellipticForm f n N) ≤ polyHeight f` when `f.natDegree ≤ n` and `1 ≤ N`. (`w032294`) -/
theorem bivariatePolyHeight_superellipticForm_le {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n)
    (hN : 1 ≤ N) :
    bivariatePolyHeight (superellipticForm f n N) ≤ polyHeight f := by
  classical
  have hnn : ∀ P : BivariatePoly F, 0 ≤ mvPolyHeight P :=
    fun P => Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg' _
  have hsub : (superellipticForm f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, superellipticForm, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold bivariatePolyHeight
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have h0N : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair h0N]
  have hc0 : (superellipticForm f n N).coeff 0 = -superellipticBase f n := by
    simp [superellipticForm, coeff_X_pow, h0N]
  have hcN : (superellipticForm f n N).coeff N = 1 := by
    simp [superellipticForm, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero h0N.symm).ne']
  have hneg : mvPolyHeight (-superellipticBase f n) = mvPolyHeight (superellipticBase f n) := by
    unfold mvPolyHeight
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, absoluteLogHeight_neg']
  have hOne : mvPolyHeight (1 : BivariatePoly F) = 0 := by
    unfold mvPolyHeight
    rw [MvPolynomial.support_one]
    simp [absoluteLogHeight, Height.logHeight₁_one]
  rw [hc0, hcN, hneg, hOne, mvPolyHeight_superellipticBase hn, add_zero]

end Heights

end SuperellipticHomogenization

/-! ### Superelliptic Absolute Irreducibility (`P.M40965`) -/

section SuperellipticIrreducibility

-- Project 11 · P.M40965 · lines 7–131

-- w692014
private theorem map_superellipticBase {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X])
    (n : ℕ) :
    MvPolynomial.map φ (superellipticBase f n) = superellipticBase (f.map φ) n := by
  simp [superellipticBase, MvPolynomial.map_rename, Polynomial.homogenize_map]

-- w395722
private theorem map_superellipticForm {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X])
    (n N : ℕ) :
    (superellipticForm f n N).map (MvPolynomial.map φ) = superellipticForm (f.map φ) n N := by
  simp [superellipticForm, map_superellipticBase]

-- w756890
private theorem aeval_one_X_superellipticBase {K : Type} [Field K] {p : K[X]} {m : ℕ}
    (hm : p.natDegree ≤ m) :
    MvPolynomial.aeval ![(1 : K[X]), X] (superellipticBase p m) = p := by
  rw [superellipticBase, MvPolynomial.aeval_rename]
  have hc : (![(1 : K[X]), X] ∘ Equiv.swap (0 : Fin 2) 1) = ![X, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hc, Polynomial.aeval_homogenize_X_one p hm]

-- w739193
private theorem irreducible_X_pow_sub_C_of_eisenstein {K : Type} [Field K] {g l : BivariatePoly K}
    (hl : Prime l) (hg : l ∣ g) (hg2 : ¬ l ^ 2 ∣ g) {N : ℕ} (hN : 1 ≤ N) :
    Irreducible (X ^ N - C g : (BivariatePoly K)[X]) := by
  have hP : (Ideal.span {l}).IsPrime := (Ideal.span_singleton_prime hl.ne_zero).mpr hl
  have hMonic : (X ^ N - C g : (BivariatePoly K)[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have hDeg : (X ^ N - C g : (BivariatePoly K)[X]).degree = N := degree_X_pow_sub_C (by omega) g
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hMonic.isPrimitive
  · rw [hMonic.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro k hk
    rw [hDeg, Nat.cast_lt] at hk
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hk.ne]
    split_ifs
    · rw [zero_sub]
      exact neg_mem (Ideal.mem_span_singleton.mpr hg)
    · simp
  · rw [hDeg]
    exact_mod_cast (show 0 < N by omega)
  · rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (show (0 : ℕ) ≠ N by omega),
      ite_eq_left rfl, zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    exact hg2

-- w115612
private theorem irreducible_superellipticForm_of_root {K : Type} [Field K] {f : K[X]}
    (hf : Squarefree f) {r : K} (hr : f.IsRoot r) {n N : ℕ} (hn : f.natDegree = n)
    (hN : 1 ≤ N) :
    Irreducible (superellipticForm f n N) := by
  obtain ⟨q, hfq⟩ : ∃ q, (X - C r) * q = f := ⟨_, mul_divByMonic_eq_iff_isRoot.mpr hr⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfq
    exact hf.ne_zero hfq.symm
  have hqDeg : q.natDegree + 1 = n := by
    rw [← hn, ← hfq, natDegree_mul (X_sub_C_ne_zero r) hq0, natDegree_X_sub_C, add_comm]
  have hl : superellipticBase (X - C r) 1 = MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 := by
    simp [superellipticBase, homogenize_sub, homogenize_X, homogenize_C]
  have hdvd : superellipticBase (X - C r) 1 ∣ superellipticBase f n := by
    rw [← hfq, ← hqDeg, add_comm]
    simp only [superellipticBase]
    rw [homogenize_mul _ _ (natDegree_X_sub_C r).le le_rfl, map_mul]
    exact dvd_mul_right _ _
  have hnot : ¬ superellipticBase (X - C r) 1 ^ 2 ∣ superellipticBase f n := by
    rintro ⟨h, hh⟩
    have hT := congrArg (MvPolynomial.aeval ![(1 : K[X]), X]) hh
    rw [map_mul, map_pow, aeval_one_X_superellipticBase hn.le,
      aeval_one_X_superellipticBase (natDegree_X_sub_C r).le] at hT
    exact not_isUnit_X_sub_C r (hf _ ⟨MvPolynomial.aeval ![(1 : K[X]), X] h, by rw [hT, sq]⟩)
  have hprime : Prime (superellipticBase (X - C r) 1) := by
    rw [hl]
    apply Irreducible.prime
    apply MvPolynomial.irreducible_of_totalDegree_eq_one
    · apply le_antisymm
      · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (MvPolynomial.totalDegree_X _).le ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      · have hmem : Finsupp.single (1 : Fin 2) 1 ∈
            (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : BivariatePoly K).support := by
          rw [MvPolynomial.mem_support_iff]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
        simpa using MvPolynomial.le_totalDegree hmem
    · intro x hx
      have h1 := hx (Finsupp.single 1 1)
      have hc : (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : BivariatePoly K).coeff
          (Finsupp.single 1 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
      rw [hc] at h1
      exact isUnit_of_dvd_one h1
  exact irreducible_X_pow_sub_C_of_eisenstein hprime hdvd hnot hN

-- w881098
private theorem irreducible_superellipticForm_of_succ {K : Type} [Field K] {f : K[X]}
    (hf : f ≠ 0) {n N : ℕ} (hn : f.natDegree + 1 = n) (hN : 1 ≤ N) :
    Irreducible (superellipticForm f n N) := by
  have hdvd : MvPolynomial.X 0 ∣ superellipticBase f n := by
    have h := homogenize_mul (1 : K[X]) f (m := 1) (n := f.natDegree) (by simp) le_rfl
    rw [one_mul, add_comm, hn, homogenize_one, pow_one] at h
    rw [superellipticBase, h, map_mul]
    simp only [MvPolynomial.rename_X, Equiv.swap_apply_right]
    exact dvd_mul_right _ _
  have hnot : ¬ MvPolynomial.X 0 ^ 2 ∣ superellipticBase f n := by
    rintro ⟨h, hh⟩
    have hc := congrArg
      (fun p : BivariatePoly K =>
        p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree)) hh
    have hle : ¬ Finsupp.single (0 : Fin 2) 2 ≤
        Finsupp.single 0 1 + Finsupp.single 1 f.natDegree := by
      intro hle
      have h0 := hle 0
      simp at h0
    have hs : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree =
        (Finsupp.single (0 : Fin 2) f.natDegree + Finsupp.single 1 1).mapDomain
          (Equiv.swap (0 : Fin 2) 1) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', ite_eq_right hle, hs,
      superellipticBase, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective,
      Polynomial.coeff_homogenize] at hc
    simp [hn, hf] at hc
  exact irreducible_X_pow_sub_C_of_eisenstein MvPolynomial.X_prime hdvd hnot hN

/-- Over `AlgebraicClosure F`, `superellipticForm f n N` is irreducible when `f` is squarefree of degree `n` or `n - 1`. (`w794785`) -/
theorem irreducible_map_superellipticForm {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f) {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n)
    (hn1 : 1 ≤ n) :
    Irreducible ((superellipticForm f n N).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) := by
  rw [map_superellipticForm]
  have hsq : Squarefree (f.map (algebraMap F (AlgebraicClosure F))) :=
    (PerfectField.separable_iff_squarefree.mpr hf).map.squarefree
  have hDeg : (f.map (algebraMap F (AlgebraicClosure F))).natDegree = f.natDegree := natDegree_map _
  rcases hn with hn | hn
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap F (AlgebraicClosure F))) (by
      rw [degree_eq_natDegree hsq.ne_zero, hDeg]
      exact_mod_cast (show f.natDegree ≠ 0 by omega))
    exact irreducible_superellipticForm_of_root hsq hr (hDeg.trans hn) hN
  · exact irreducible_superellipticForm_of_succ hsq.ne_zero (by rw [hDeg]; exact hn) hN

end SuperellipticIrreducibility

/-! ### Superelliptic Derivative Coprimality (`P.M72334`) -/

section SuperellipticDerivativeCoprimality

-- Project 11 · P.M72334 · lines 8–215
section Helpers

variable {F : Type} [Field F]

-- w315522
private theorem coeff_pderivPoly (i : Fin 2) (G : (BivariatePoly F)[X]) (k : ℕ) :
    (pderivPoly i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [pderivPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

-- w466909
private theorem pderivPoly_superellipticForm (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin 2) :
    pderivPoly i (superellipticForm f n N) = C (-MvPolynomial.pderiv i (superellipticBase f n)) := by
  ext k : 1
  rw [coeff_pderivPoly, superellipticForm, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases hkN : k = N <;> simp [hk, hkN, show N ≠ 0 by omega]

-- w768375
private theorem dehomogenize_pderiv_one (P : BivariatePoly F) :
    dehomogenize (MvPolynomial.pderiv 1 P) = derivative (dehomogenize P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [dehomogenize]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [dehomogenize, MvPolynomial.pderiv_X]

-- w285350
private theorem dehomogenize_superellipticBase {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    dehomogenize (superellipticBase f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
    (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [superellipticBase, dehomogenize, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

-- w108198
private theorem superellipticBase_eq_X_pow_mul {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    superellipticBase f n = MvPolynomial.X 0 ^ (n - f.natDegree) * superellipticBase f f.natDegree := by
  refine eq_of_dehomogenize_eq (superellipticBase_isHomogeneous f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (superellipticBase_isHomogeneous f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, dehomogenize_superellipticBase hn, dehomogenize_superellipticBase le_rfl]
    simp [dehomogenize]

-- w513873
private theorem eval_zero_one_superellipticBase_ne_zero {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (superellipticBase f f.natDegree) ≠ 0 := by
  rw [eval_zero_one_eq_coeff_dehomogenize (superellipticBase_isHomogeneous f _),
    dehomogenize_superellipticBase le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

-- w141381
private theorem isUnit_of_totalDegree_eq_zero {p : BivariatePoly F} (hp : p ≠ 0)
    (h : p.totalDegree = 0) : IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

-- w519661
private theorem not_common_prime_factor_superellipticBase [CharZero F] {f : F[X]}
    (hf : Squarefree f) {n : ℕ} (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F}
    (hβ : f.eval β ≠ 0) {π : BivariatePoly F} (hπ : Prime π)
    (hg : π ∣ superellipticBase f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (superellipticBase f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (superellipticBase f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have hf0 : f ≠ 0 := hf.ne_zero
  have hDehom : dehomogenize (superellipticBase f n) = f := dehomogenize_superellipticBase hdn
  have hEuler := congrArg dehomogenize (superellipticBase_isHomogeneous f n).sum_X_mul_pderiv
  have hX0 : dehomogenize (MvPolynomial.X 0 : BivariatePoly F) = 1 := by simp [dehomogenize]
  have hX1 : dehomogenize (MvPolynomial.X 1 : BivariatePoly F) = Polynomial.X := by
    simp [dehomogenize]
  have hCβ : dehomogenize (MvPolynomial.C β : BivariatePoly F) = Polynomial.C β := by
    simp [dehomogenize]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, dehomogenize_pderiv_one, hDehom,
    hX0, hX1, one_mul] at hEuler
  have hDehomPderiv : dehomogenize (MvPolynomial.pderiv 0 (superellipticBase f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (superellipticBase f n)) =
      n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, dehomogenize_pderiv_one, hDehom, hCβ, ← hEuler]
    ring
  have hunit : IsUnit (dehomogenize π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have hCop : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : dehomogenize π ∣ f := hDehom ▸ map_dvd dehomogenize hg
    have h2 : dehomogenize π ∣ n • f + (C β - X) * derivative f :=
      hDehomPderiv ▸ map_dvd dehomogenize hw
    have h3 : dehomogenize π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (hCop.mul_right hsep).isUnit_of_dvd' h1 h3
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (superellipticBase f f.natDegree) ≠ 0 :=
    eval_zero_one_superellipticBase_ne_zero hf0
  have hsplit : superellipticBase f n =
      MvPolynomial.X 0 ^ (n - f.natDegree) * superellipticBase f f.natDegree :=
    superellipticBase_eq_X_pow_mul hdn
  have hX0Dvd : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain hπ0 hq0, MvPolynomial.totalDegree_X] at htd
      have hDegNe : π.totalDegree ≠ 0 := fun h0 => hπ.not_isUnit (isUnit_of_totalDegree_eq_zero hπ0 h0)
      have hqUnit : IsUnit q := isUnit_of_totalDegree_eq_zero hq0 (by omega)
      exact hqUnit.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := total_degree_le_nat_degree_dehomogenize (superellipticBase_isHomogeneous f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (isUnit_of_totalDegree_eq_zero hπ0 (by omega))
  have heval : ∀ P : BivariatePoly F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (hX0Dvd.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (hX0Dvd.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

/-- Any common divisor `h` of the discriminant and directional resultant of `superellipticForm` has `totalDegree = 0`. (`w706150`) -/
theorem totalDegree_eq_zero_of_dvd_superelliptic_resultants {F : Type} [Field F] [CharZero F]
    {f : F[X]} (hf : Squarefree f) {n N : ℕ} (hN : 1 ≤ N)
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : BivariatePoly F}
    (h1 : h ∣ resultantNorm (superellipticForm f n N) (derivative (superellipticForm f n N)))
    (h2 : h ∣ resultantNorm (superellipticForm f n N) (diffForm (superellipticForm f n N) 1 β 0)) :
    h.totalDegree = 0 := by
  have hMonic : (superellipticForm f n N).Monic := superellipticForm_monic f n hN
  have hdim : (AdjoinRoot.powerBasis' hMonic).dim = N := natDegree_superellipticForm f n N
  have hnorm : ∀ u : BivariatePoly F,
      Algebra.norm (BivariatePoly F) (AdjoinRoot.of (superellipticForm f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' hMonic).basis, Fintype.card_fin, hdim]
  have hRootPow : AdjoinRoot.root (superellipticForm f n N) ^ N =
      AdjoinRoot.of (superellipticForm f n N) (superellipticBase f n) := by
    have h0 : AdjoinRoot.mk (superellipticForm f n N) (X ^ N - C (superellipticBase f n)) = 0 :=
      AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (BivariatePoly F) (AdjoinRoot.root (superellipticForm f n N)) ^ N =
      superellipticBase f n ^ N := by
    rw [← map_pow, hRootPow, hnorm]
  have hDeriv : derivative (superellipticForm f n N) = C (N : BivariatePoly F) * X ^ (N - 1) := by
    simp [superellipticForm, derivative_X_pow]
  have hDiscNorm : resultantNorm (superellipticForm f n N) (derivative (superellipticForm f n N)) =
      (N : BivariatePoly F) ^ N *
        Algebra.norm (BivariatePoly F) (AdjoinRoot.root (superellipticForm f n N)) ^ (N - 1) := by
    rw [resultantNorm, hDeriv, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul,
      map_pow, hnorm]
  have hDirDeriv : diffForm (superellipticForm f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0
      (superellipticBase f n) + MvPolynomial.C β * MvPolynomial.pderiv 1 (superellipticBase f n))) := by
    rw [diffForm, pderivPoly_superellipticForm f n hN, pderivPoly_superellipticForm f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
      ← Polynomial.C_add]
    congr 1
    ring
  have hDirNorm : resultantNorm (superellipticForm f n N) (diffForm (superellipticForm f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (superellipticBase f n) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (superellipticBase f n))) ^ N := by
    rw [resultantNorm, hDirDeriv, AdjoinRoot.mk_C, hnorm]
  rw [hDiscNorm] at h1
  rw [hDirNorm] at h2
  have hf0 : f ≠ 0 := hf.ne_zero
  have hg0 : superellipticBase f n ≠ 0 := superellipticBase_ne_zero hf0 (by omega)
  have hr0 : Algebra.norm (BivariatePoly F) (AdjoinRoot.root (superellipticForm f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have hNUnit : IsUnit ((N : BivariatePoly F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hNUnit.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain hh0 hb0, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, hπDvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hh0
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have hπDvdNorm : π ∣ Algebra.norm (BivariatePoly F) (AdjoinRoot.root (superellipticForm f n N)) := by
    rcases hπ.dvd_or_dvd (hπDvd.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h hNUnit) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have hπDvdBase : π ∣ superellipticBase f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow hπDvdNorm (by omega)
  have hπDvdDir := dvd_neg.mp (hπ.dvd_of_dvd_pow (hπDvd.trans h2))
  exact not_common_prime_factor_superellipticBase hf hn hβ hπ hπDvdBase hπDvdDir

end SuperellipticDerivativeCoprimality

end MordellPlaneCurvesReading.Arith
