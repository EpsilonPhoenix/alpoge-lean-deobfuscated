import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.HouseBounds
import MordellPlaneCurves.AlgRelHelpers1

/-!
# Algebraic Relation Helpers (Part 2)

Reading edition of project 11:
- `P.M01971` (lines 12–226): `log_house_coeff_charpolyMul_le`, bounding the log-house of
  coefficients of `charpolyMul M.g A M.monic`
- `P.M09220` (lines 11–264): `natDegree_coeff_charpolyMul_le`, bounding the inner polynomial
  degrees of `charpolyMul g A hg` via weighted degree tracking
- `P.M63063` (lines 11–155): `delta_pow_dvd_coeff_charpolyMul`, showing `M.Δ ^ (n * (N - j))`
  divides the `j`-th coefficient of `charpolyMul M.g A M.monic`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M01971 · lines 12–226
section CharpolyHouseBounds

variable {K : Type} [Field K] [NumberField K]

private lemma house_one_eq_one : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private lemma polyHouseSum_zero : polyHouseSum (0 : (𝓞 K)[X][X]) = 0 := by
  simp [polyHouseSum]

private lemma polyHouseSum_neg (P : (𝓞 K)[X][X]) : polyHouseSum (-P) = polyHouseSum P := by
  simp [polyHouseSum, house]

private lemma polyHouseSum_one_le : polyHouseSum (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using polyHouseSum_pow_le (1 : (𝓞 K)[X][X]) 0

private lemma polyHouseSum_X_pow_le (k : ℕ) : polyHouseSum ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : polyHouseSum (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [polyHouseSum, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [house_one_eq_one]
  refine (polyHouseSum_pow_le X k).trans ?_
  rw [max_eq_left hX, one_pow]

private lemma polyHouseSum_C_coeff_le (P : (𝓞 K)[X][X]) (i : ℕ) :
    polyHouseSum (C (P.coeff i)) ≤ polyHouseSum P := by
  rw [polyHouseSum_C]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support,
        house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using polyHouseSum_nonneg P

private lemma polyHouseSum_sub_le (P Q : (𝓞 K)[X][X]) :
    polyHouseSum (P - Q) ≤ polyHouseSum P + polyHouseSum Q := by
  rw [sub_eq_add_neg, ← polyHouseSum_neg Q]
  exact polyHouseSum_add_le P (-Q)

private lemma polyHouseSum_prod_le {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    polyHouseSum (∏ i ∈ s, F i) ≤ ∏ i ∈ s, polyHouseSum (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyHouseSum_one_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polyHouseSum_nonneg _))

private lemma polyHouseSum_modByMonic_le {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    polyHouseSum (P %ₘ g) ≤ polyHouseSum P * (1 + polyHouseSum g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + polyHouseSum g := le_add_of_nonneg_right (polyHouseSum_nonneg g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (polyHouseSum_nonneg P) (one_le_pow₀ h1)
    have hgP : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have hmod : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have hQle : polyHouseSum Q ≤ polyHouseSum P * (1 + polyHouseSum g) := by
      have hTle : polyHouseSum T ≤ polyHouseSum P * polyHouseSum g := by
        refine (polyHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (polyHouseSum_nonneg g))
        refine (polyHouseSum_mul_le _ _).trans ?_
        calc polyHouseSum (C P.leadingCoeff) * polyHouseSum (X ^ (P.natDegree - g.natDegree))
            ≤ polyHouseSum P * 1 := mul_le_mul (polyHouseSum_C_coeff_le P _) (polyHouseSum_X_pow_le _)
              (polyHouseSum_nonneg _) (polyHouseSum_nonneg _)
          _ = polyHouseSum P := mul_one _
      calc polyHouseSum Q ≤ polyHouseSum P + polyHouseSum T := polyHouseSum_sub_le P T
        _ ≤ polyHouseSum P + polyHouseSum P * polyHouseSum g := by linarith
        _ = polyHouseSum P * (1 + polyHouseSum g) := by ring
    by_cases hQ0 : Q = 0
    · rw [hmod, hQ0, zero_modByMonic, polyHouseSum_zero]
      exact mul_nonneg (polyHouseSum_nonneg P) (pow_nonneg (zero_le_one.trans h1) _)
    have hPlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hT0 : T ≠ 0 := mul_ne_zero (by simpa using hPlead) hg.ne_zero
    have hTdeg : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using hPlead) hg.ne_zero, natDegree_C_mul_X_pow _ _ hPlead]
      omega
    have hTlead : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have hQlt : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree hQ0 (degree_sub_lt_left ?_ hP0 hTlead.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hT0, hTdeg]
    rw [hmod]
    calc polyHouseSum (Q %ₘ g) ≤ polyHouseSum Q * (1 + polyHouseSum g) ^ Q.natDegree := ih _ hQlt Q rfl
      _ ≤ polyHouseSum P * (1 + polyHouseSum g) * (1 + polyHouseSum g) ^ (n - 1) :=
        mul_le_mul hQle (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (polyHouseSum_nonneg P) (zero_le_one.trans h1))
      _ = polyHouseSum P * (1 + polyHouseSum g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega

private lemma one_add_le_exp_one_add {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) :
    1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private lemma charpolyMul_exp_poly_ineq {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m)
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- Log-house bound on all coefficients of `charpolyMul M.g A M.monic`. -/
theorem log_house_coeff_charpolyMul_le {δ m : ℕ} {Λ L : ℝ} (M : IntegralModel K δ Λ)
    (A : (𝓞 K)[X][X]) (hA : polyHeightBound A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((charpolyMul M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := polyHouseSum M.g with hH
  set E := polyHouseSum A * (1 + H) ^ (m + N) with hE
  have hH0 : 0 ≤ H := polyHouseSum_nonneg M.g
  have hH1 : 1 ≤ 1 + H := le_add_of_nonneg_right hH0
  have hE0 : 0 ≤ E := mul_nonneg (polyHouseSum_nonneg A) (pow_nonneg (zero_le_one.trans hH1) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis
      (AdjoinRoot.mk M.g A) with hMat
  have hentry : ∀ i l, polyHouseSum (C (Mat i l)) ≤ E := by
    intro i l
    rw [hMat, leftMulMatrix_adjoinRoot_powerBasis']
    refine (polyHouseSum_C_coeff_le _ _).trans ((polyHouseSum_modByMonic_le M.monic _).trans ?_)
    have hdeg : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ hH1 hdeg) (pow_nonneg (zero_le_one.trans hH1) _)
      (polyHouseSum_nonneg A)
    calc polyHouseSum (A * X ^ (l : ℕ)) ≤ polyHouseSum A * 1 :=
          (polyHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_left (polyHouseSum_X_pow_le _)
              (polyHouseSum_nonneg A))
      _ = polyHouseSum A := mul_one _
  have hchar : ∀ i l, polyHouseSum (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (polyHouseSum_sub_le _ _).trans (add_le_add ?_ (hentry i l))
    by_cases hil : i = l
    · simpa [hil] using polyHouseSum_X_pow_le (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ hil, polyHouseSum_zero]
  have hpoly : polyHouseSum (charpolyMul M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [charpolyMul, ← hMat, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive polyHouseSum polyHouseSum_zero.le polyHouseSum_add_le _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have hprod : polyHouseSum (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (polyHouseSum_prod_le _ _).trans ?_
              calc ∏ i, polyHouseSum (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => polyHouseSum_nonneg _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using hprod
            · simpa [hs, Units.smul_def, polyHouseSum_neg] using hprod
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have hlin_exp : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by
    linarith [Real.add_one_le_exp x]
  have hH_exp : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := polyHouseSum_le_of_polyHeightBound M.sized.1
    push_cast at hs
    have hcub : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (hlin_exp _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hA_exp : polyHouseSum A ≤ Real.exp (2 * m + L) := by
    calc polyHouseSum A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by
          exact_mod_cast polyHouseSum_le_of_polyHeightBound hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact hlin_exp _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have h1H : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact one_add_le_exp_one_add (by positivity) hH_exp
  have h1E : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine one_add_le_exp_one_add (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul hA_exp (pow_le_pow_left₀ (zero_le_one.trans hH1) h1H _)
            (pow_nonneg (zero_le_one.trans hH1) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hfac : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity)
          (by linarith [hlin_exp N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have hfinal : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul hfac (pow_le_pow_left₀ (by positivity) h1E N) (by positivity)
              (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (charpolyMul_exp_poly_ineq (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((house_coeff_le_polyHouseSum _ j k).trans (hpoly.trans hfinal))

end CharpolyHouseBounds

-- Project 11 · P.M09220 · lines 11–264
section CharpolyDegreeBounds

variable {R : Type} [CommRing R]

private def WeightedDeg (d : ℕ) (p : R[X][X]) (e : ℤ) : Prop :=
  ∀ b, p.coeff b ≠ 0 → ((p.coeff b).natDegree : ℤ) + d * b ≤ e

private lemma WeightedDeg.mono {d : ℕ} {p : R[X][X]} {e e' : ℤ} (h : WeightedDeg d p e)
    (he : e ≤ e') : WeightedDeg d p e' :=
  fun b hb => (h b hb).trans he

private lemma weightedDeg_zero (d : ℕ) (e : ℤ) : WeightedDeg d (0 : R[X][X]) e :=
  fun b hb => by simp at hb

private lemma WeightedDeg.add {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : WeightedDeg d p e)
    (hq : WeightedDeg d q e) : WeightedDeg d (p + q) e := by
  intro b hb
  rw [coeff_add] at hb ⊢
  by_cases h1 : p.coeff b = 0
  · rw [h1, zero_add] at hb ⊢
    exact hq b hb
  by_cases h2 : q.coeff b = 0
  · rw [h2, add_zero] at hb ⊢
    exact hp b hb
  have h1' := hp b h1
  have h2' := hq b h2
  rcases le_max_iff.mp (natDegree_add_le (p.coeff b) (q.coeff b)) with h | h
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (p.coeff b).natDegree := by exact_mod_cast h
    linarith
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (q.coeff b).natDegree := by exact_mod_cast h
    linarith

private lemma WeightedDeg.neg {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : WeightedDeg d p e) :
    WeightedDeg d (-p) e := by
  intro b hb
  rw [coeff_neg, neg_ne_zero] at hb
  rw [coeff_neg, natDegree_neg]
  exact hp b hb

private lemma WeightedDeg.sub {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : WeightedDeg d p e)
    (hq : WeightedDeg d q e) : WeightedDeg d (p - q) e := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

private lemma natDegree_sum_le_int {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℤ) (h0 : 0 ≤ n)
    (h : ∀ i ∈ s, ((f i).natDegree : ℤ) ≤ n) : ((∑ i ∈ s, f i).natDegree : ℤ) ≤ n := by
  have := natDegree_sum_le_of_forall_le s f (n := n.toNat) fun i hi => by
    have := h i hi
    omega
  omega

private lemma WeightedDeg.mul {d : ℕ} {p q : R[X][X]} {e f : ℤ} (hp : WeightedDeg d p e)
    (hq : WeightedDeg d q f) : WeightedDeg d (p * q) (e + f) := by
  intro b hb
  rw [coeff_mul] at hb ⊢
  obtain ⟨x, hx, hxz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hxb := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 := hp _ (left_ne_zero_of_mul hxz)
  have hx2 := hq _ (right_ne_zero_of_mul hxz)
  have hdx : (d : ℤ) * b = d * x.1 + d * x.2 := by rw [← hxb]; push_cast; ring
  have hpos : 0 ≤ e + f - d * b := by
    have := (p.coeff x.1).natDegree.cast_nonneg (α := ℤ)
    have := (q.coeff x.2).natDegree.cast_nonneg (α := ℤ)
    linarith
  have key := natDegree_sum_le_int (Finset.HasAntidiagonal.antidiagonal b)
    (fun y : ℕ × ℕ => p.coeff y.1 * q.coeff y.2) (e + f - d * b) hpos fun y hy => by
    have hyb := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    by_cases h : p.coeff y.1 * q.coeff y.2 = 0
    · rw [h, natDegree_zero]
      exact_mod_cast hpos
    · have hy1 := hp _ (left_ne_zero_of_mul h)
      have hy2 := hq _ (right_ne_zero_of_mul h)
      have hdy : (d : ℤ) * b = d * y.1 + d * y.2 := by rw [← hyb]; push_cast; ring
      have hm : ((p.coeff y.1 * q.coeff y.2).natDegree : ℤ) ≤
          (p.coeff y.1).natDegree + (q.coeff y.2).natDegree := by
        exact_mod_cast natDegree_mul_le
      linarith
  linarith

private lemma weightedDeg_C (d : ℕ) (c : R[X]) (e : ℤ) (h : c ≠ 0 → (c.natDegree : ℤ) ≤ e) :
    WeightedDeg d (C c) e := by
  intro b hb
  rw [coeff_C] at hb ⊢
  split_ifs at hb ⊢ with hb0
  · subst hb0
    simpa using h hb
  · exact absurd rfl hb

private lemma weightedDeg_X_pow (d n : ℕ) : WeightedDeg d ((X : R[X][X]) ^ n) (d * n) := by
  intro b hb
  rw [coeff_X_pow] at hb ⊢
  split_ifs at hb ⊢ with hbn
  · subst hbn
    simp
  · exact absurd rfl hb

private lemma weightedDeg_X (d : ℕ) : WeightedDeg d (X : R[X][X]) d := by
  simpa using weightedDeg_X_pow (R := R) d 1

private lemma weightedDeg_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ℤ)
    (h : ∀ i ∈ s, WeightedDeg d (f i) e) : WeightedDeg d (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedDeg_zero d e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma weightedDeg_prod {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ι → ℤ)
    (h : ∀ i ∈ s, WeightedDeg d (f i) (e i)) :
    WeightedDeg d (∏ i ∈ s, f i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using weightedDeg_X_pow (R := R) d 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma WeightedDeg.smul_units {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : WeightedDeg d p e)
    (u : ℤˣ) : WeightedDeg d (u • p) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using hp.neg

private lemma weightedDeg_model_g {g : R[X][X]} {δ : ℕ}
    (hweight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) :
    WeightedDeg δ g (δ * g.natDegree) := by
  intro i hi
  have hi_le : i ≤ g.natDegree := le_natDegree_of_ne_zero hi
  have h := hweight i
  have : ((δ * (g.natDegree - i) : ℕ) : ℤ) = δ * g.natDegree - δ * i := by
    push_cast [Nat.cast_sub hi_le]
    ring
  have h' : ((g.coeff i).natDegree : ℤ) ≤ ((δ * (g.natDegree - i) : ℕ) : ℤ) := by exact_mod_cast h
  linarith

private lemma WeightedDeg.modByMonic_of_natDegree_le {g q : R[X][X]} (hg : g.Monic) {δ : ℕ}
    {E : ℤ} (hgw : WeightedDeg δ g (δ * g.natDegree)) (hq : WeightedDeg δ q E)
    (hqdeg : q.natDegree ≤ g.natDegree) : WeightedDeg δ (q %ₘ g) E := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) hb
  set c := q.coeff g.natDegree
  have hdeg_lt : degree (q - C c * g) < degree g := by
    rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    have hn' : g.natDegree ≤ n := by exact_mod_cast hn
    rw [coeff_sub, coeff_C_mul]
    rcases hn'.eq_or_lt with h | h
    · subst h
      rw [hg.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hqdeg.trans_lt h), coeff_eq_zero_of_natDegree_lt h,
        mul_zero, sub_zero]
  have hr : q %ₘ g = q - C c * g := by
    have h1 : (q - C c * g) %ₘ g = q - C c * g := (modByMonic_eq_self_iff hg).2 hdeg_lt
    have h2 : (q - C c * g) %ₘ g = q %ₘ g := modByMonic_eq_of_dvd_sub hg ⟨-C c, by ring⟩
    rw [← h2, h1]
  rw [hr]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, sub_zero]
    exact hq
  refine hq.sub ?_
  have := hq _ hc
  exact ((weightedDeg_C δ c c.natDegree fun _ => le_rfl).mul hgw).mono (by linarith)

private lemma weightedDeg_X_pow_modByMonic {g : R[X][X]} (hg : g.Monic) {δ : ℕ}
    (hgw : WeightedDeg δ g (δ * g.natDegree)) (b : ℕ) :
    WeightedDeg δ ((X : R[X][X]) ^ b %ₘ g) (δ * b) := by
  induction b with
  | zero =>
    exact WeightedDeg.modByMonic_of_natDegree_le hg hgw (weightedDeg_X_pow δ 0) (by simp)
  | succ b ih =>
    have hdvd : (X : R[X][X]) ^ (b + 1) %ₘ g = (X * (X ^ b %ₘ g)) %ₘ g := by
      refine modByMonic_eq_of_dvd_sub hg ⟨X * (X ^ b /ₘ g), ?_⟩
      linear_combination (-X) * modByMonic_add_div ((X : R[X][X]) ^ b) g
    rw [hdvd]
    have hN : (X * (X ^ b %ₘ g)).natDegree ≤ g.natDegree := by
      by_cases g1 : g = 1
      · simp [g1]
      have hlt := natDegree_modByMonic_lt ((X : R[X][X]) ^ b) hg g1
      have := natDegree_mul_le (p := (X : R[X][X])) (q := X ^ b %ₘ g)
      have := natDegree_X_le (R := R[X])
      omega
    exact WeightedDeg.modByMonic_of_natDegree_le hg hgw
      (((weightedDeg_X δ).mul ih).mono (by push_cast; ring_nf; rfl)) hN

private lemma WeightedDeg.modByMonic {g p : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (hgw : WeightedDeg δ g (δ * g.natDegree)) (hp : WeightedDeg δ p E) :
    WeightedDeg δ (p %ₘ g) E := by
  have hsum : p %ₘ g = ∑ i ∈ p.support, C (p.coeff i) * ((X : R[X][X]) ^ i %ₘ g) := by
    change modByMonicHom g p = _
    conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
    rw [Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul', map_smul, modByMonicHom_apply, ← C_mul']
  rw [hsum]
  refine weightedDeg_sum _ _ _ fun i _ => ?_
  by_cases hc : p.coeff i = 0
  · rw [hc, C_0, zero_mul]
    exact weightedDeg_zero δ E
  have := hp i hc
  exact ((weightedDeg_C δ _ _ fun _ => le_rfl).mul (weightedDeg_X_pow_modByMonic hg hgw i)).mono this

private lemma weightedDeg_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X])
    (s : ℕ) (w : n → ℤ)
    (hM : ∀ l k, M l k ≠ 0 → ((M l k).natDegree : ℤ) + w l ≤ s + w k) :
    WeightedDeg s M.charpoly (s * Fintype.card n) := by
  have hentry : ∀ l k, WeightedDeg s (Matrix.charmatrix M l k) (s + w k - w l) := by
    intro l k
    by_cases hlk : l = k
    · subst hlk
      rw [Matrix.charmatrix_apply_eq]
      refine ((weightedDeg_X s).mono (by simp)).sub (weightedDeg_C s _ _ fun h => ?_)
      have := hM l l h
      linarith
    · rw [Matrix.charmatrix_apply_ne _ _ _ hlk]
      refine (weightedDeg_C s _ _ fun h => ?_).neg
      have := hM l k h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  refine weightedDeg_sum _ _ _ fun σ _ => ?_
  refine ((weightedDeg_prod _ _ _ fun i _ => hentry (σ i) i).mono (le_of_eq ?_)).smul_units _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w]
  simp [Finset.card_univ, mul_comm]

/-- Weighted degree bound on coefficients of `charpolyMul g A hg`. -/
theorem natDegree_coeff_charpolyMul_le (g A : R[X][X]) (hg : g.Monic) (δ m : ℕ)
    (hweight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) (hA : A.natDegree ≤ m)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ m) (j : ℕ) :
    ((charpolyMul g A hg).coeff j).natDegree ≤ (m + δ * m) * (g.natDegree - j) := by
  have hgw := weightedDeg_model_g hweight
  have hAw : WeightedDeg δ A (m + δ * m) := by
    intro i hi
    have h1 : i ≤ m := (le_natDegree_of_ne_zero hi).trans hA
    have h2 := hA' i
    have : (δ : ℤ) * i ≤ δ * m := by exact_mod_cast Nat.mul_le_mul_left δ h1
    have : ((A.coeff i).natDegree : ℤ) ≤ m := by exact_mod_cast h2
    linarith
  have hW := weightedDeg_charpoly
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)) (m + δ * m)
    (fun l => (δ : ℤ) * (l : ℕ)) fun l k h => by
      rw [leftMulMatrix_adjoinRoot_powerBasis'] at h ⊢
      have := WeightedDeg.modByMonic hg hgw (hAw.mul (weightedDeg_X_pow δ k)) l h
      push_cast
      linarith
  rw [Fintype.card_fin] at hW
  replace hW : WeightedDeg (m + δ * m) (charpolyMul g A hg) ((m + δ * m : ℕ) * g.natDegree) := hW
  by_cases hc : (charpolyMul g A hg).coeff j = 0
  · simp [hc]
  have key := hW j hc
  set wt := m + δ * m
  rcases le_total j g.natDegree with hj | hj
  · have : ((wt * (g.natDegree - j) : ℕ) : ℤ) = wt * g.natDegree - wt * j := by
      push_cast [Nat.cast_sub hj]
      ring
    have : (((charpolyMul g A hg).coeff j).natDegree : ℤ) ≤ ((wt * (g.natDegree - j) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le hj, mul_zero]
    have : (wt : ℤ) * g.natDegree ≤ wt * j := by exact_mod_cast Nat.mul_le_mul_left wt hj
    have : (((charpolyMul g A hg).coeff j).natDegree : ℤ) ≤ 0 := by linarith
    exact_mod_cast this

end CharpolyDegreeBounds

-- Project 11 · P.M63063 · lines 11–155
section DeltaDivisibility

variable {K : Type} [Field K] [NumberField K]

private lemma charpoly_smul {L ι : Type*} [Field L] [Infinite L] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι L) {u : L} (_hu : u ≠ 0) :
    (u • M).charpoly = M.charpoly.scaleRoots u := by
  refine eq_of_infinite_eval_eq _ _ ?_
  convert Set.infinite_univ (α := L)
  refine Set.eq_univ_of_forall fun z => ?_
  have hz : z = u * (u⁻¹ * z) := by field_simp
  have key := scaleRoots_eval₂_mul (RingHom.id L) (u⁻¹ * z) u (p := M.charpoly)
  simp only [eval₂_id, RingHom.id_apply] at key
  rw [Set.mem_ofPred_eq, hz, key, Matrix.eval_charpoly, Matrix.eval_charpoly,
    Matrix.charpoly_natDegree_eq_dim, ← Matrix.det_smul, smul_sub]
  congr 2
  ext i j
  simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma eval_charpoly_leftMulMatrix {L S κ : Type*} [Field L] [Ring S] [Algebra L S]
    [Fintype κ] [DecidableEq κ] (b : Basis κ L S) (w : S) (c : L) :
    (Algebra.leftMulMatrix b w).charpoly.eval c = Algebra.norm L (algebraMap L S c - w) := by
  rw [Algebra.norm_eq_matrix_det b, map_sub, AlgHom.commutes, Matrix.eval_charpoly,
    Matrix.algebraMap_eq_diagonal]
  rfl

private lemma charpoly_leftMulMatrix_eq_minpoly_pow {L Ω ι : Type*} [Field L] [Infinite L]
    [Field Ω] [Algebra L Ω] [FiniteDimensional L Ω] [Fintype ι] [DecidableEq ι] (b : Basis ι L Ω)
    (x : Ω) :
    ∃ k : ℕ, (Algebra.leftMulMatrix b x).charpoly = minpoly L x ^ k := by
  have hx : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  let pb := adjoin.powerBasis hx
  refine ⟨Fintype.card (Free.ChooseBasisIndex L⟮x⟯ Ω), eq_of_infinite_eval_eq _ _ ?_⟩
  convert Set.infinite_univ (α := L)
  refine Set.eq_univ_of_forall fun c => ?_
  have hmin : minpoly L x = (Algebra.leftMulMatrix pb.basis pb.gen).charpoly := by
    rw [charpoly_leftMulMatrix, adjoin.powerBasis_gen, minpoly_gen]
  have hsplit : algebraMap L Ω c - x =
      algebraMap L⟮x⟯ Ω (algebraMap L L⟮x⟯ c - AdjoinSimple.gen L x) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [Set.mem_ofPred_eq, eval_pow, hmin, eval_charpoly_leftMulMatrix,
    eval_charpoly_leftMulMatrix, hsplit, ← Algebra.norm_norm (S := L⟮x⟯),
    Algebra.norm_algebraMap_of_basis (Free.chooseBasis L⟮x⟯ Ω), map_pow, adjoin.powerBasis_gen]

private lemma charpoly_leftMulMatrix_coeff_mem_base {R L Ω ι : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field L] [Infinite L] [Algebra R L] [IsFractionRing R L] [Field Ω]
    [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω] [FiniteDimensional L Ω] [Fintype ι]
    [DecidableEq ι] (b : Basis ι L Ω) {x : Ω} (hx : IsIntegral R x) (j : ℕ) :
    ∃ r : R, algebraMap R L r = (Algebra.leftMulMatrix b x).charpoly.coeff j := by
  obtain ⟨k, hk⟩ := charpoly_leftMulMatrix_eq_minpoly_pow b x
  rw [hk, minpoly.isIntegrallyClosed_eq_field_fractions' L hx, ← Polynomial.map_pow, coeff_map]
  exact ⟨_, rfl⟩

open IntermediateField.algebraAdjoinAdjoin in
private lemma charpoly_leftMulMatrix_coeff_eq_aeval {Ω ι : Type*} [Field Ω]
    [Algebra AlgebraicNumbers Ω] {t : Ω} (ht : Transcendental AlgebraicNumbers t)
    [FiniteDimensional AlgebraicNumbers⟮t⟯ Ω] [Fintype ι] [DecidableEq ι]
    (b : Basis ι AlgebraicNumbers⟮t⟯ Ω) {x : Ω}
    (hx : IsIntegral (Algebra.adjoin AlgebraicNumbers {t}) x) (j : ℕ) :
    ∃ q : AlgebraicNumbers[X], aeval t q = ((Algebra.leftMulMatrix b x).charpoly.coeff j : Ω) := by
  have : IsIntegrallyClosed (Algebra.adjoin AlgebraicNumbers {t}) :=
    IsIntegrallyClosed.of_equiv
      (Polynomial.algEquivOfTranscendental (R := AlgebraicNumbers) (S := Ω) t ht).toRingEquiv
  have : Infinite AlgebraicNumbers := Infinite.of_injective _ Nat.cast_injective
  have : Infinite AlgebraicNumbers⟮t⟯ :=
    Infinite.of_injective _ (algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯).injective
  obtain ⟨r, hr⟩ := charpoly_leftMulMatrix_coeff_mem_base b hx j
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval AlgebraicNumbers t r.2
  exact ⟨q, hq.trans (congrArg (fun z : AlgebraicNumbers⟮t⟯ => (z : Ω)) hr)⟩

/-- If `ev A / ev (C M.Δ) ^ n` is integral over `AlgebraicNumbers[C.t]`, then `M.Δ ^ (n * (N - j))`
divides the `j`-th coefficient of `charpolyMul M.g A M.monic` over `K`. -/
theorem delta_pow_dvd_coeff_charpolyMul {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ)
    (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) (y : Ω) (A : (𝓞 K)[X][X]) (n : ℕ) (hgen : M.IsModel i C y)
    (hint : IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t})
      (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
        evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) ^ n))
    (j : ℕ) :
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((charpolyMul M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) := by
  classical
  set N := M.g.natDegree with hN
  set ψ : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hψ
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  let φ : (𝓞 K)[X] →+* AlgebraicNumbers⟮C.t⟯ :=
    (aeval (AdjoinSimple.gen AlgebraicNumbers C.t)).toRingHom.comp (mapRingHom ψ)
  have hφ : ∀ P, algebraMap AlgebraicNumbers⟮C.t⟯ Ω (φ P) = aeval C.t (P.map ψ) := fun P => by
    have h := aeval_algebraMap_apply (R := AlgebraicNumbers) Ω
      (AdjoinSimple.gen AlgebraicNumbers C.t) (P.map ψ)
    rw [AdjoinSimple.algebraMap_gen] at h
    exact h.symm
  set ev := evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y with hev
  have hcomp : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp φ =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    RingHom.ext fun Q => by rw [RingHom.comp_apply, hφ, aeval_def, eval₂_map]; rfl
  have hev_map : ∀ P : (𝓞 K)[X][X], ev P = (P.map φ).eval₂ (algebraMap AlgebraicNumbers⟮C.t⟯ Ω) y :=
    fun P => by rw [eval₂_map, hcomp]; rfl
  have hev_mod : ∀ P, ev (P %ₘ M.g) = ev P := fun P => by
    conv_rhs => rw [← modByMonic_add_div P M.g]
    simp only [hev, evalModel, eval₂_add, eval₂_mul]
    rw [show M.g.eval₂ _ y = 0 from hgen.1, zero_mul, add_zero]
  have hy : IsIntegral AlgebraicNumbers⟮C.t⟯ y := Algebra.IsIntegral.isIntegral y
  have htop : AlgebraicNumbers⟮C.t⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple]
    exact hgen.2.1
  let pb : PowerBasis AlgebraicNumbers⟮C.t⟯ Ω :=
    (adjoin.powerBasis hy).map ((equivOfEq htop).trans topEquiv)
  have hdim : pb.dim = N := by rw [← pb.finrank]; exact hgen.2.2
  let b : Basis (Fin N) AlgebraicNumbers⟮C.t⟯ Ω := pb.basis.reindex (finCongr hdim)
  have hb : ∀ k : Fin N, b k = y ^ (k : ℕ) := fun k => by
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    simp [pb]
  have hrep : ∀ Q : (𝓞 K)[X][X], Q.natDegree < N → ∀ k : Fin N, b.repr (ev Q) k = φ (Q.coeff k) := by
    intro Q hQ k
    have hsum : ev Q = ∑ l : Fin N, φ (Q.coeff l) • b l := by
      rw [hev_map, eval₂_eq_sum_range' _ (natDegree_map_le.trans_lt hQ), Finset.sum_range]
      simp only [hb, coeff_map, Algebra.smul_def]
    rw [hsum, b.repr_sum_self]
  have hmat : Algebra.leftMulMatrix b (ev A) =
      ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A)).map φ :
        Matrix (Fin N) (Fin N) AlgebraicNumbers⟮C.t⟯) := by
    refine Matrix.ext fun k l => ?_
    have hN1 : M.g ≠ 1 := fun h => by
      have := k.2
      simp [hN, h] at this
    erw [Matrix.map_apply]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb]
    have e1 : ev A * y ^ (l : ℕ) = ev (A * X ^ (l : ℕ) %ₘ M.g) := by
      rw [hev_mod]
      simp [hev, evalModel, eval₂_mul, eval₂_X_pow]
    rw [e1, hrep _ (natDegree_modByMonic_lt _ M.monic hN1)]
    exact congrArg φ (leftMulMatrix_adjoinRoot_powerBasis' M.monic A k l).symm
  have hinj := transcendental_iff_injective.mp C.transcendental
  have hψinj : Function.Injective ψ :=
    i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hΔφ : φ M.Δ ≠ 0 := fun h => M.ne_zero <| (Polynomial.map_injective ψ hψinj) <| hinj <| by
    rw [← hφ, h, map_zero, Polynomial.map_zero, map_zero]
  have hc : ev (.C M.Δ) = algebraMap AlgebraicNumbers⟮C.t⟯ Ω (φ M.Δ) := by
    rw [hev_map, Polynomial.map_C, eval₂_C]
  set u : AlgebraicNumbers⟮C.t⟯ := (φ M.Δ ^ n)⁻¹ with hu
  have hs : ev A / ev (.C M.Δ) ^ n = u • ev A := by
    rw [hc, Algebra.smul_def, hu, map_inv₀, map_pow, div_eq_inv_mul]
  have hchar : (Algebra.leftMulMatrix b (ev A)).charpoly = (charpolyMul M.g A M.monic).map φ := by
    rw [hmat]
    exact Matrix.charpoly_map _ _
  obtain ⟨q, hq⟩ := charpoly_leftMulMatrix_coeff_eq_aeval C.transcendental b hint j
  rw [hs, map_smul, charpoly_smul _ (inv_ne_zero (pow_ne_zero _ hΔφ)),
    coeff_scaleRoots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hchar, coeff_map] at hq
  set c := (charpolyMul M.g A M.monic).coeff j with hc_def
  have hL : φ c = φ c * u ^ (N - j) * φ M.Δ ^ (n * (N - j)) := by
    rw [hu, pow_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hΔφ), one_pow, mul_one]
  have key : c.map ψ = q * M.Δ.map ψ ^ (n * (N - j)) := hinj <| by
    rw [← hφ, hL, map_mul (algebraMap AlgebraicNumbers⟮C.t⟯ Ω) (φ c * u ^ (N - j)), map_pow, hφ,
      map_mul (aeval C.t), map_pow, hq]
    rfl
  rw [← map_dvd_map' i, Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hψ, key]
  exact Dvd.intro_left q rfl

end DeltaDivisibility

end MordellPlaneCurvesReading
