import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic

/-!
# Branch locus bound and explicit height-bound assembly

Reading edition of project 11, `P.M96308` (lines 8–189).
Bounds the branch locus `S` of finite ramified places (`S.card ≤ 2 * δ ^ 3`) via the roots of `M.Δ`,
bounds the resulting norm shift parameter `l ≤ 2 * δ ^ 4`, and combines the bounded integral
model, adapted generator, integral quotient equation, and norm denominator estimates into
`ChangeOfModelProp` (`ChangeOfModelReductionProp`).
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial Module

section HeightBounds

-- Project 11 · P.M96308 · lines 8–37
private lemma ht_zero {K : Type} [Field K] [NumberField K] : absoluteLogHeight (0 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_zero]

private lemma ht_neg_one {K : Type} [Field K] [NumberField K] : absoluteLogHeight (-1 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ absoluteLogHeight x := by
  unfold absoluteLogHeight
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_nat_cast_le {K : Type} [Field K] [NumberField K] (n : ℕ) :
    absoluteLogHeight (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold absoluteLogHeight
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma multivariateCoeffHeightSum_natCast_mul_X_pow_le {K : Type} [Field K] [NumberField K]
    (l k : ℕ) :
    mvPolyHeight (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    mvPolyHeight, MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using ht_nat_cast_le (K := K) l

-- Project 11 · P.M96308 · lines 39–131
private lemma degree_growth_le_tenth_power (x : ℝ) (hx : 2 ≤ x) :
    14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma scaled_base_lower_bounds (x d : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ d) :
    x + 2 ≤ x * d + 2 ∧ 4 ≤ x * d + 2 := by
  have : 0 ≤ x * (d - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma add_pow_le_pow_two_hundred (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a)
    (hac : a + 1 ≤ 200) : X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma power_fourteen_add_one_le (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma degree_growth_pow_fourteen_le (x X : ℝ) (hx : 2 ≤ x) (hXAddTwoLe : x + 2 ≤ X) :
    (14 * x ^ 8 + x + 2) ^ 14 ≤ X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (degree_growth_le_tenth_power x hx).trans (pow_le_pow_left₀ (by linarith) hXAddTwoLe 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma power_twelve_add_one_le (x X : ℝ) (hx : 2 ≤ x) (hXAddTwoLe : x + 2 ≤ X) :
    (x + 2) ^ 12 + 1 ≤ X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) hXAddTwoLe 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma combined_polynomial_height_le (x d h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ d)
    (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * d + 2) ^ 14 * (h + 1) + 1) + (x * d + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * d + 2) ^ 200 * (h + 1) := by
  obtain ⟨hXAddTwoLe, hFourLe⟩ := scaled_base_lower_bounds x d hx hd
  generalize x * d + 2 = X at hXAddTwoLe hFourLe hg' ⊢
  have hOneLeH : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 =
        ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (power_twelve_add_one_le x X hx hXAddTwoLe)
      (power_fourteen_add_one_le X h (by linarith) hh) (by positivity) (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (degree_growth_pow_fourteen_le x X hx hXAddTwoLe) hL
      (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) hOneLeH
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := add_pow_le_pow_two_hundred X (by linarith) (a := 168) (b := 5) (by norm_num)
    (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma sixth_power_height_le_two_hundredth_power (x d h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ d)
    (hh : 0 ≤ h) : (x + 2) ^ 6 * (h + 1) ≤ (x * d + 2) ^ 200 * (h + 1) := by
  obtain ⟨hXAddTwoLe, _⟩ := scaled_base_lower_bounds x d hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) hXAddTwoLe 6).trans
    (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma height_with_parameter_le (x d h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ d) (hh : 0 ≤ h)
    (ht0 : 0 ≤ t) (absoluteLogHeight : t ≤ (x * d + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * d + 2) ^ 200 * (h + 1) := by
  obtain ⟨hXAddTwoLe, hFourLe⟩ := scaled_base_lower_bounds x d hx hd
  generalize x * d + 2 = X at hXAddTwoLe hFourLe absoluteLogHeight ⊢
  have hΛ := power_fourteen_add_one_le X h (by linarith) hh
  have hOneLeH : h + 1 ≤ X ^ 15 * (h + 1) :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  have hTwoMul : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have hPowSix : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) hXAddTwoLe 6
  have h1 := mul_le_mul hPowSix hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

end HeightBounds

-- Project 11 · P.M96308 · lines 133–187
/-- Assembles the bounded integral model, adapted generator, integral quotient equation, and
norm-denominator bounds into `ChangeOfModelProp`, bounding the branch locus
cardinality `S.card ≤ 2 * δ ^ 3` and the data height by `(δ * finrank ℚ K + 2) ^ 200 * (H + 1)`. -/
theorem weighted_model_of_auxiliary_results : ChangeOfModelReductionProp := by
  intro hInitialModelExists hU hAdaptedGeneratorExists hCF hShiftedNormDenominators
    hDataOfNormDenominators δ K _ _ i G H hTotalDegreeLe hIrreducibleGenusAtLeastTwo hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, hSimplePolesAtInfinity, hg2, hGenusAux,
      hInitialPointAlternatives⟩ :=
    hInitialModelExists δ K i G H hTotalDegreeLe hIrreducibleGenusAtLeastTwo hH
  obtain ⟨A, hA, hValueProperty⟩ := hAdaptedGeneratorExists K δ _ M i Ω C y hgen
  have hAdaptedQuotient :
      C.GoodDifferentialElement (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
        evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) :=
    hValueProperty
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set mappedDelta : AlgebraicNumbers[X] := M.Δ.map f with hMappedDeltaDef
  have hMappedNe : mappedDelta ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset AlgebraicNumbers := mappedDelta.roots.toFinset with hS
  have hRamifiedMem : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e hOver he
    have h0 := (hU K δ _ M i Ω C y v b e hgen hOver he).1
    simp only [evalModel, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots hMappedNe, IsRoot.def, hMappedDeltaDef, eval_map]
    exact h0
  have hDeltaDeg : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have hCardS : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' mappedDelta).trans
      ((natDegree_map_le (f := f)).trans hDeltaDeg))
  obtain ⟨hTwoLeCoveringDegree, l, hl, hnorm⟩ := hShiftedNormDenominators Ω C g _ S hg2 hGenusAux
    hSimplePolesAtInfinity hAdaptedQuotient hRamifiedMem
  have hDegLeDelta : C.deg ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := hTwoLeCoveringDegree.trans hDegLeDelta
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.deg := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul hCardS hDegLeDelta
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', hWeightedMonicForm, hCoeffHeightSumLe, hQuotientSatisfiesEquation,
      hSpecializationAlternatives⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm hAdaptedQuotient.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at hWeightedMonicForm
  have hOneLeBound : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have hWeightedCurveData := hDataOfNormDenominators K i Ω C _ (28 * δ ^ 9) l G' hOneLeBound
    hTwoLeCoveringDegree hWeightedMonicForm hAdaptedQuotient.2.1 hQuotientSatisfiesEquation hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hFinrankOne : (1 : ℝ) ≤ finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  refine ⟨C.deg, hDegLeDelta, G', 0, -1, _, hWeightedCurveData, ?_, ?_⟩
  · rw [ht_zero, ht_neg_one]
    have hp := multivariateCoeffHeightSum_natCast_mul_X_pow_le (K := K) l (28 * δ ^ 9 - 1)
    have hlBound : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at hCoeffHeightSumLe
    exact combined_polynomial_height_le δ (finrank ℚ K) H _ _ hx2 hFinrankOne hHNonneg
      hCoeffHeightSumLe (hp.trans hlBound)
  · intro P hP j
    rcases hInitialPointAlternatives P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (sixth_power_height_le_two_hundredth_power _ _ _ hx2 hFinrankOne
        hHNonneg))
    · rcases hSpecializationAlternatives t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (height_with_parameter_le _ _ _ _ hx2 hFinrankOne hHNonneg
          (ht_nonneg t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end MordellPlaneCurvesReading
