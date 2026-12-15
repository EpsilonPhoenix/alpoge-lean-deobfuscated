import EffectiveSubspace.Basic
import EffectiveSubspace.Reduction
import EffectiveSubspace.SpineB
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Height.NumberField

/-!
# Branch B2 Helpers

Reading edition of project 11 helper modules in `namespace EffectiveSubspaceReading.BranchB2`
(scoped under `BranchB2` to guarantee zero symbol collisions with sibling branches):
- `P.M03277`: successive minima monotonicity, determinant house bounds, and twisted norm lower bound
- `P.M17469`: exterior-power / Plücker scaling, prefix spans, ratio sums, and size factor bounds
- `P.M36955`: integral determinant house bounds and `rigid_subspace_height_le`
  (`ExceptionalSubspaceHeightBound`)
- `P.M37540`: compound integer matrix families and unipotent invariance
- `P.M46190`: `det_le_factorial_weighted_bound` (`DetMinRowColBound`) and
  `det_le_prod_row_bounds_ultrametric` (`UltrametricDetBound`)
- `P.M48049`: finite-place logarithmic shifts and rescaled frame log-sum bounds
- `P.M67815`: subset counting and monotone product shift inequalities
- `P.M55077` (remainder): `height_and_frame_norm_properties` (`HeightAndMinimaProperties`)
-/

open scoped BigOperators
open NumberField Matrix

noncomputable section

namespace EffectiveSubspaceReading.BranchB2

/-! ## Successive Minima Helpers and Twisted Norm Lower Bound (`P.M03277`) -/

section MinimaHelpers

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M03277 · lines 10–19
theorem successiveMinima_monotone {A : AdelicFrame K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (h : SuccessiveMinimaBasis A a b x lam) : Monotone lam := by
  intro i j hij
  obtain ⟨hli, hx⟩ := h
  rw [(hx j).2.1]
  refine (hx i).2.2 (x j) (hx j).1 fun hmem => ?_
  have hj : j ∉ {l : Fin n | l.val < i.val} := fun hl =>
    absurd hl (not_lt.mpr (Fin.le_iff_val_le_val.mp hij))
  exact hli.notMem_span_image hj hmem

-- Project 11 · P.M03277 · lines 21–26
theorem scaled_coord_le_twisted_norm (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (z : Fin n → K) (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weightedSupNorm A b z := by
  unfold weightedSupNorm
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove w)
  exact le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    (Set.finite_range _).bddAbove i

-- Project 11 · P.M03277 · lines 28–37
omit [NumberField K] in
theorem isIntegral_det_of_entries {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (h : ∀ i j, IsIntegral ℤ (M i j)) : IsIntegral ℤ M.det := by
  let M' : Matrix (Fin m) (Fin m) (𝓞 K) := fun i j => ⟨M i j, h i j⟩
  have hM : M = (algebraMap (𝓞 K) K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

-- Project 11 · P.M03277 · lines 39–49
theorem house_det_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) : house M.det ≤ m.factorial * E ^ m := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := Matrix.det_le (abv := NumberField.place φ) (x := E) (A := M) fun i j => by
    rw [NumberField.place_apply]
    exact (norm_embedding_le_house _ φ).trans (hE i j)
  rw [NumberField.place_apply] at h
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

-- Project 11 · P.M03277 · lines 51–84
theorem inv_house_bound_pow_le_place {δ : K} (hδ : IsIntegral ℤ δ) (hDeltaNonneg : δ ≠ 0)
    {H : ℝ} (hOneLeH : 1 ≤ H) (hH : house δ ≤ H) (w : InfinitePlace K) :
    (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ := by
  classical
  let α : 𝓞 K := ⟨δ, hδ⟩
  have hα : α ≠ 0 := fun h => hDeltaNonneg (congrArg (fun y : 𝓞 K => (y : K)) h)
  have hN : (1 : ℝ) ≤ ∏ w' : InfinitePlace K, w' δ ^ w'.mult := by
    have h1 : (1 : ℝ) ≤ |Algebra.norm ℚ ((α : 𝓞 K) : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
    rw [InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast h1
  have hle : ∀ w' : InfinitePlace K, w' δ ≤ H := fun w' => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (norm_embedding_le_house δ _).trans hH
  have hRest : ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult
        ≤ ∏ w' ∈ Finset.univ.erase w, H ^ w'.mult :=
          Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (apply_nonneg _ _) _)
            fun w' _ => pow_le_pow_left₀ (apply_nonneg _ _) (hle w') _
      _ = H ^ ∑ w' ∈ Finset.univ.erase w, w'.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ Module.finrank ℚ K := by
          refine pow_le_pow_right₀ hOneLeH ?_
          rw [← InfinitePlace.sum_mult_eq]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at hN
  have hHAux : 0 < H ^ Module.finrank ℚ K := pow_pos (by linarith) _
  have hPowBound8 : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ ^ w.mult := by
    rw [inv_le_iff_one_le_mul₀ hHAux]
    calc (1 : ℝ) ≤ _ := hN
      _ ≤ w δ ^ w.mult * H ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left hRest (pow_nonneg (apply_nonneg _ _) _)
  rcases le_or_gt 1 (w δ) with h1 | h1
  · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeH)) h1
  · exact hPowBound8.trans (pow_le_of_le_one (apply_nonneg _ _) h1.le (InfinitePlace.mult_ne_zero))

-- Project 11 · P.M03277 · lines 86–91
omit [NumberField K] in
theorem compound_det_ne_zero (hCB : CompoundMatrixCauchyBinet) (s : ℕ)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) : (compoundMatrix s M).det ≠ 0 := by
  have h := (hCB K n s M M⁻¹).1
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), (hCB K n s M M⁻¹).2.1] at h
  exact det_ne_zero_of_right_inverse h.symm

-- Project 11 · P.M03277 · lines 93–96
omit [NumberField K] in
theorem det_ne_zero_of_independent_rows {M : Matrix (Fin n) (Fin n) K}
    (h : LinearIndependent K fun i => M i) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

-- Project 11 · P.M03277 · lines 98–199
theorem twisted_norm_lower_bound_of_integral (hDet : DetMinRowColBound) {R : ℕ}
    {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : IntegralBoundedForms L h₁) (hh₁ : 0 ≤ h₁)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
    (fF : FinitePlace K → Fin n → Fin R) (hFApplied : ∀ w, LinearIndependent K fun i => L (fI w i))
    (b : InfinitePlace K → Fin n → ℝ) (β : ℝ) (hb : ∀ w i, b w i ≤ β) (z : Fin n → K)
    (hz : ∀ j, IsIntegral ℤ (z j)) (hZero : z ≠ 0) :
    Real.exp (-β) * (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (Module.finrank ℚ K + 1))⁻¹ ≤
      weightedSupNorm (AdelicFrame.ofLinearForms L T fI fF) b z := by
  classical
  set A := AdelicFrame.ofLinearForms L T fI fF
  set m := weightedSupNorm A b z
  set H : ℝ := (n.factorial : ℝ) * Real.exp (n * h₁)
  have hLower : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  have hOneLeH : 1 ≤ H := by
    have : 1 ≤ Real.exp (n * h₁) := Real.one_le_exp (by positivity)
    have hf : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact one_le_mul_of_one_le_of_one_le hf this
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hZero (funext hc)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨z j, hz j⟩)
    (fun h => hj (congrArg (fun y : 𝓞 K => (y : K)) h))
  set w := InfinitePlace.mk σ
  have hwz : 1 ≤ w (z j) := by
    rw [InfinitePlace.apply]
    exact hσ
  set M := A.inf w
  have hRow : LinearIndependent K fun i => M i := hFApplied w
  have hDetAux4 : M.det ≠ 0 := det_ne_zero_of_independent_rows hRow
  have hIntegral2 : ∀ r c, IsIntegral ℤ (M r c) := fun r c => (hL _ _).1
  have hWlEq : ∀ y : K, w y ≤ house y := fun y => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_embedding_le_house y _
  have hEntryHouse : ∀ r c, house (M r c) ≤ Real.exp h₁ := fun r c => (hL _ _).2
  have hDetBound : house M.det ≤ H := by
    calc house M.det ≤ _ := house_det_le_factorial_mul_pow M _ hEntryHouse
      _ = H := by simp only [H, Real.exp_nat_mul]
  have hDeltaStep := inv_house_bound_pow_le_place (isIntegral_det_of_entries M hIntegral2) hDetAux4 hOneLeH hDetBound w
  have hm0 : 0 ≤ m :=
    le_trans (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (scaled_coord_le_twisted_norm A b z w j)
  have hAction4 : ∀ r, w ((M *ᵥ z) r) ≤ Real.exp β * m := fun r => by
    have h1 := scaled_coord_le_twisted_norm A b z w r
    have h2 : w ((M *ᵥ z) r) ≤ Real.exp (b w r) * m := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb w r)) hm0)
  have hUpper2 : M.det * z j = (M.updateCol j (M *ᵥ z)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul]
  set C := max (Real.exp h₁) (Real.exp β * m)
  set quarterMin : Fin n → ℝ := fun c => if c = j then Real.exp β * m else Real.exp h₁
  have hAux11 : ∀ c, 0 ≤ quarterMin c := fun c => by
    simp only [quarterMin]
    split_ifs <;> positivity
  have hUniformBound2 : ∀ c, quarterMin c ≤ C := fun c => by
    simp only [quarterMin]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hD := hDet K w.1 n (M.updateCol j (M *ᵥ z)) (fun _ => 1) (fun _ => C) quarterMin 1 zero_le_one
    (fun _ => zero_le_one) (fun _ => le_trans (hAux11 j) (hUniformBound2 j)) hAux11 (fun r c => by
      rw [one_mul, one_mul, min_eq_right (hUniformBound2 c), updateCol_apply]
      simp only [quarterMin]
      split_ifs with hc
      · exact hAction4 r
      · exact (hWlEq _).trans (hEntryHouse r c))
  have hProdBound : ∏ c, quarterMin c ≤ Real.exp β * m * Real.exp h₁ ^ n := by
    rw [Fintype.prod_eq_mul_prod_compl j quarterMin]
    have : ∏ c ∈ ({j}ᶜ : Finset (Fin n)), quarterMin c ≤ Real.exp h₁ ^ n := by
      calc ∏ c ∈ ({j}ᶜ : Finset (Fin n)), quarterMin c
          = ∏ c ∈ ({j}ᶜ : Finset (Fin n)), Real.exp h₁ := Finset.prod_congr rfl fun c hc => by
            simp only [quarterMin, ite_eq_right (Finset.mem_compl.mp hc ∘ Finset.mem_singleton.mpr)]
        _ = Real.exp h₁ ^ ({j}ᶜ : Finset (Fin n)).card := Finset.prod_const _
        _ ≤ Real.exp h₁ ^ n := by
          refine pow_le_pow_right₀ hLower ?_
          simpa using Finset.card_le_univ ({j}ᶜ : Finset (Fin n))
    simp only [quarterMin, ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have key : (H ^ Module.finrank ℚ K)⁻¹ ≤ H * Real.exp β * m := by
    calc (H ^ Module.finrank ℚ K)⁻¹ ≤ w M.det := hDeltaStep
      _ ≤ w M.det * w (z j) := le_mul_of_one_le_right (apply_nonneg _ _) hwz
      _ = w.1 (M.updateCol j (M *ᵥ z)).det := by rw [← hUpper2, map_mul]; rfl
      _ ≤ (n.factorial : ℝ) * 1 ^ n * (∏ _i : Fin n, (1 : ℝ)) *
            min (∏ _i : Fin n, C) (∏ c, quarterMin c) := hD
      _ ≤ (n.factorial : ℝ) * (Real.exp β * m * Real.exp h₁ ^ n) := by
          simp only [one_pow, mul_one, Finset.prod_const_one]
          exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hProdBound) (by positivity)
      _ = H * Real.exp β * m := by
          simp only [H, Real.exp_nat_mul]
          ring
  have hPositive : 0 < H := by linarith
  calc Real.exp (-β) * (H ^ (Module.finrank ℚ K + 1))⁻¹
      = (H ^ Module.finrank ℚ K)⁻¹ * (Real.exp (-β) * H⁻¹) := by
        rw [pow_succ, mul_inv]
        ring
    _ ≤ (H * Real.exp β * m) * (Real.exp (-β) * H⁻¹) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = m := by
        rw [Real.exp_neg]
        field_simp

end MinimaHelpers

/-! ## Plücker Scaling, Prefix Spans, and Size Factor Bounds (`P.M17469`) -/

section PluckerAndPrefixSpans

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M17469 · lines 10–51
omit [NumberField K] in
theorem wedge_smul_eq_prod_smul {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    pluckerCoords (fun a => c a • u a) = (∏ a, c a) • pluckerCoords u := by
  funext I
  simp only [pluckerCoords, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem wedge_linear_combination_eq_det_smul {s : ℕ} (u : Fin s → Fin n → K)
    (P : Matrix (Fin s) (Fin s) K) :
    pluckerCoords (fun b => ∑ a, P a b • u a) = P.det • pluckerCoords u := by
  funext I
  simp only [pluckerCoords, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (subsetEmb n s I a)) =
      (Matrix.of fun a b => u b (subsetEmb n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem selected_wedge_smul_eq_prod_smul {R k : ℕ} (L : Fin R → Fin n → K)
    (m : Fin R → K) (J : Fin k → Fin R) :
    frameMinorVector (fun r => m r • L r) J = (∏ a, m (J a)) • frameMinorVector L J :=
  wedge_smul_eq_prod_smul (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem wedge_kernel_space_smul_forms {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    orthFrameMinorSubmodule (fun r => m r • L r) om = orthFrameMinorSubmodule L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext omegaPrime
  show (∀ J : Fin k → Fin R, frameMinorVector (fun r => m r • L r) J ⬝ᵥ om = 0 →
      frameMinorVector (fun r => m r • L r) J ⬝ᵥ omegaPrime = 0) ↔
    ∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ om = 0 → frameMinorVector L J ⬝ᵥ omegaPrime = 0
  simp only [selected_wedge_smul_eq_prod_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem wedge_kernel_space_smul_vector {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) :
    orthFrameMinorSubmodule L (c • om) = orthFrameMinorSubmodule L om := by
  ext omegaPrime
  show (∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ (c • om) = 0 →
      frameMinorVector L J ⬝ᵥ omegaPrime = 0) ↔
    ∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ om = 0 → frameMinorVector L J ⬝ᵥ omegaPrime = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

-- Project 11 · P.M17469 · lines 53–76
theorem rigid_of_basis_wedge_span {R s : ℕ} (L : Fin R → Fin n → K)
    {T : Submodule K (Fin n → K)} (hs : Module.finrank K T = s) {u : Fin s → Fin n → K}
    (hu : ∀ a, u a ∈ T) (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : orthFrameMinorSubmodule L (pluckerCoords u) = Submodule.span K {pluckerCoords u}) :
    IsExceptionalSubspace L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have hLinIndep : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ hLinIndep (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by simp [e]
  have hcol : subspaceBasis T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc subspaceBasis T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have hDetAux4 : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, wedge_linear_combination_eq_det_smul, wedge_kernel_space_smul_vector L hDetAux4.ne_zero, hE,
    Submodule.span_singleton_smul_eq hDetAux4]

-- Project 11 · P.M17469 · lines 78–132
omit [NumberField K] in
theorem span_initial_vectors_eq_initial_span (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (prefixVectors x k hk)) = prefixSpan x k := by
  unfold prefixSpan prefixVectors
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrank_initial_span {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (prefixSpan x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← span_initial_vectors_eq_initial_span x hk, finrank_span_eq_card (b := prefixVectors x k hk) h,
    Fintype.card_fin]

omit [NumberField K] in
theorem initial_span_mono (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') :
    prefixSpan x k ≤ prefixSpan x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem initial_span_zero (x : Fin n → Fin n → K) : prefixSpan x 0 = ⊥ := by
  simp [prefixSpan]

theorem initial_span_eq_top {x : Fin n → Fin n → K} (hli : LinearIndependent K x) :
    prefixSpan x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp
  rw [prefixSpan, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem initial_vector_mem_initial_span (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    prefixVectors x k hk a ∈ prefixSpan x k := by
  rw [← span_initial_vectors_eq_initial_span x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem initial_span_rigid_of_wedge_span {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (hkBound5 : 1 ≤ k)
    (hE : orthFrameMinorSubmodule L (pluckerCoords (prefixVectors x k hk.le)) =
      Submodule.span K {pluckerCoords (prefixVectors x k hk.le)}) :
    IsExceptionalSubspace L (prefixSpan x k) := by
  have hfr := finrank_initial_span hli hk.le
  refine rigid_of_basis_wedge_span L hfr (initial_vector_mem_initial_span x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

-- Project 11 · P.M17469 · lines 134–177
theorem sum_log_le_of_successive_ratio_bound {n k₀ : ℕ} (lam : Fin n → ℝ)
    (hLamPos : ∀ j, 0 < lam j) (hlm : Monotone lam) (hk0 : 1 ≤ k₀) (hk0n : k₀ ≤ n)
    (hk0Le1 : ∀ h : k₀ - 1 < n, lam ⟨k₀ - 1, h⟩ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q)
    (hE : ∀ k (hk : k < n), k₀ ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hlog : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (hk0Le1 (by omega))
      simpa using Real.log_nonpos (hLamPos _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < k₀
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (hk0Le1 (by omega))
        have h2 := Real.log_nonpos (hLamPos _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
        linarith
      · push Not at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (hLamPos _).ne' (hLamPos _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have hSizeLe : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => hlog j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [hSizeLe n]
  rw [h2] at h1
  linarith

-- Project 11 · P.M17469 · lines 179–260
theorem explicit_size_factor_bounds (c₃ c₇ cₛ cₚ n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R)
    {M : ℝ} (hM : M = ((c₃ : ℝ) + c₇ + cₚ + 1) * ((cₛ : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (cₛ : ℝ) + 1 + R * (n + cₛ + cₚ) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((c₇ : ℝ) * ((cₛ : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (cₚ + cₛ + 1) + (c₃ : ℝ) * ((cₛ : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRadius : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRStep2 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ hRadius (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ c₇ := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ cₛ := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ cₚ := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hRest : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have hMAux2 : M = ((c₃ : ℝ) + c₇ + cₚ + 1) * ((cₛ : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + c₇ + cₚ + 1 → a * ((cₛ : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((cₛ : ℝ) + 1) ≤ ((c₃ : ℝ) + c₇ + cₚ + 1) * ((cₛ : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have e3 : ((c₃ : ℝ) + c₇ + cₚ + 1) * ((cₛ : ℝ) + 1) ≤ M := by
      rw [hMAux2]
      exact le_mul_of_one_le_right (by positivity) hRest
    linarith
  have hMBound : ((c₃ : ℝ) + cₚ + 1) * ((cₛ : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have hSeventhPower : (c₇ : ℝ) * ((cₛ : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have hMPos : 0 ≤ M := le_trans (by positivity) hMBound
  have hMBound5 : (cₛ : ℝ) + 1 + R * (n + cₛ + cₚ) ≤ M := by
    have e1 : 0 ≤ ((cₛ : ℝ) + 1) * ((cₚ : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((cₛ : ℝ) + 1 + R * (n + cₛ + cₚ)) := by
      ring_nf
      positivity
    have g1 : ((cₚ : ℝ) + 1) * ((cₛ : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + c₇ + cₚ + 1) * ((cₛ : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((cₛ : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (cₚ : ℝ) + 1 ≤ (c₃ : ℝ) + c₇ + cₚ + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have hComp10 := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have hAuxBound : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg hMPos (by linarith)) hAuxBound
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨hMPos, hMBound5, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) hMPos
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hSeventhPower
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have h1 : (n : ℝ) * (cₚ + cₛ + 1) + (c₃ : ℝ) * ((cₛ : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + cₚ + 1) * ((cₛ : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + cₚ + 1) * ((cₛ : ℝ) + 1)) -
          ((n : ℝ) * (cₚ + cₛ + 1) + (c₃ : ℝ) * ((cₛ : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left hMBound (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have h3' : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3' hMPos
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans h4))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end PluckerAndPrefixSpans

/-! ## Exceptional Subspace Height Bound (`P.M36955`) -/

section ExceptionalHeightBound

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M36955 · lines 11–19
theorem house_prod_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    simp [h1]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

-- Project 11 · P.M36955 · lines 21–44
theorem det_integral_house_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {B : ℝ} (hM : ∀ i j, IsIntegral ℤ (M i j) ∧ house (M i j) ≤ B) :
    IsIntegral ℤ M.det ∧ house M.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  constructor
  · change _ ∈ integralClosure ℤ K
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (intCast_mem _ _) ?_
    exact Subalgebra.prod_mem _ fun i _ => (hM _ _).1
  · calc house (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
        ≤ ∑ σ : Equiv.Perm ι, house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hε : house ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rw [house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
              ≤ house ((Equiv.Perm.sign σ : ℤ) : K) * house (∏ i, M (σ i) i) := house_mul_le _ _
            _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_prod_le _ _
            _ ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => (hM _ _).2
            _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

-- Project 11 · P.M36955 · lines 46–61
theorem finite_place_le_one_of_integral {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) :
    v z ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem relHeight_eq_mulHeight {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem affineHeight_smul {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    affineHeight (c • x) = affineHeight x := by
  unfold affineHeight
  rw [relHeight_eq_mulHeight (smul_ne_zero hc hx), relHeight_eq_mulHeight hx,
    Height.mulHeight_smul_eq_mulHeight _ hc]

-- Project 11 · P.M36955 · lines 63–105
theorem affineHeight_le_log_house_bound {N : ℕ} {x : Fin N → K} {B : ℝ} (hB1 : 1 ≤ B)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ house (x i) ≤ B) : affineHeight x ≤ Real.log B := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hinf : ∀ w : InfinitePlace K, infiniteNorm w x ≤ B := fun w =>
    Real.iSup_le (fun i => by
      rw [← w.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (h i).2) hB
  have hArchNonneg : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm w x := fun w =>
    Real.iSup_nonneg fun i => by rw [← w.norm_embedding_eq]; exact norm_nonneg _
  have hStep13 : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun i => finite_place_le_one_of_integral (h i).1 v) zero_le_one
  have hSupNonneg : ∀ v : FinitePlace K, 0 ≤ finiteNorm v x := fun v =>
    Real.iSup_nonneg fun i => by
      rw [← FinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have hfp : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
    · calc ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ ∏ᶠ _v : FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ hs hSupNonneg (by fun_prop) fun v => hStep13 v
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have hFinProdNormNonneg : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x := finprod_nonneg hSupNonneg
  have hip : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤ B ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤ ∏ w : InfinitePlace K, B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hArchNonneg w) _)
            fun w _ => pow_le_pow_left₀ (hArchNonneg w) (hinf w) _
      _ = B ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hle : relativeLogHeight x ≤ B ^ Module.finrank ℚ K := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x
        ≤ B ^ Module.finrank ℚ K * 1 :=
          mul_le_mul hip hfp hFinProdNormNonneg (pow_nonneg hB _)
      _ = B ^ Module.finrank ℚ K := mul_one _
  have hPolyRel : 0 ≤ relativeLogHeight x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (hArchNonneg w) _) hFinProdNormNonneg
  unfold affineHeight
  rw [div_le_iff₀ hd]
  rcases hPolyRel.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg hB1) hd.le
  calc Real.log (relativeLogHeight x) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hpos hle
    _ = Real.log B * Module.finrank ℚ K := by rw [Real.log_pow]; ring

-- Project 11 · P.M36955 · lines 107–148
theorem log_factorial_power_le_square_mul {n k N : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 ^ n) {h₁ : ℝ} (hh : 0 ≤ h₁) :
    Real.log ((N.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ N) ≤
      (4 : ℝ) ^ n * n * (h₁ + n) := by
  have hNBound : (0 : ℝ) < N := by exact_mod_cast hN
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  have hkAux3 : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hNLower : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN2
  have hfN : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have hfK : Real.log (k.factorial : ℝ) ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have hLogNormBound : Real.log N ≤ n := by
    have h2 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hNBound hNLower
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    nlinarith
  have hLogKNonneg : Real.log k ≤ n := (Real.log_le_sub_one_of_pos hkReal).trans (by linarith)
  have hLogKNonneg3 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hk.trans hkn)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hA : Real.log (k.factorial : ℝ) + k * h₁ ≤ n * n + n * h₁ := by
    have : (k : ℝ) * Real.log k ≤ n * n := by nlinarith
    nlinarith
  calc Real.log (N.factorial : ℝ) + N * (Real.log (k.factorial : ℝ) + k * h₁)
      ≤ N * n + N * (n * n + n * h₁) := by
        have := mul_le_mul_of_nonneg_left hLogNormBound hNBound.le
        have := mul_le_mul_of_nonneg_left hA hNBound.le
        linarith
    _ = N * (n * (1 + n + h₁)) := by ring
    _ ≤ 2 ^ n * (n * (1 + n + h₁)) := mul_le_mul_of_nonneg_right hNLower (by positivity)
    _ ≤ 2 ^ n * (n * (2 ^ n * (h₁ + n))) := by
        gcongr
        nlinarith
    _ = (4 : ℝ) ^ n * n * (h₁ + n) := by rw [h4]; ring

-- Project 11 · P.M36955 · lines 150–292
theorem rigid_subspace_height_le : ExceptionalSubspaceHeightBound := by
  intro n R K _ _ L h₁ hL hh T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := pluckerCoords (subspaceBasis T) with hExpDef
  have hUpper13 : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have hkBound5 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos hUpper13
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hHouse2 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have hHouseOne : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  unfold subspaceHeight
  rw [← hExpDef]
  by_cases hω : ω = 0
  · rw [hω]
    refine (affineHeight_le_log_house_bound le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [hHouse2]; exact zero_le_one
    · rw [Real.log_one]; positivity
  set B₁ : ℝ := (k.factorial : ℝ) * Real.exp h₁ ^ k with hB₁
  have hOneLeB : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
    (one_le_pow₀ (Real.one_le_exp hh))
  have hWedge : ∀ (J : Fin k → Fin R) (I : Fin N),
      IsIntegral ℤ (frameMinorVector L J I) ∧ house (frameMinorVector L J I) ≤ B₁ := by
    intro J I
    have h := det_integral_house_le
      (Matrix.of fun a b : Fin k => L (J b) (subsetEmb n k I a)) (B := Real.exp h₁)
      fun a b => hL (J b) (subsetEmb n k I a)
    rw [Fintype.card_fin] at h
    exact h
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => frameMinorVector L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => frameMinorVector L J.1
  have hmem : ∀ z, z ∈ orthFrameMinorSubmodule L ω ↔
      ∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ ω = 0 → frameMinorVector L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have hKer : LinearMap.ker F.mulVecLin = orthFrameMinorSubmodule L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J hIndexJ
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have hFinrankEq2 : Module.finrank K (orthFrameMinorSubmodule L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [hKer, hFinrankEq2, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, hsAux3, hBasisIndep⟩ := exists_linearIndependent K (Set.range F)
  let : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card hBasisIndep
    rw [Subtype.range_coe, hsAux3] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, hjZero⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨hBasisIndep, by rw [Subtype.range_coe, hsAux3]; exact hjZero⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have hDetAux4 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have hAction4 : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [hAction4, Equiv.apply_symm_apply] at h1
    have hNonzero : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, hNonzero] using h1
  have hvAux4 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [hAction4, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have hNz2 : v ≠ 0 := fun h => hDetAux4 (by rw [← hvAux4, h, Pi.zero_apply])
  have hW2 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hvAux3 : v ∈ orthFrameMinorSubmodule L ω := by
    rw [hmem]
    intro J hIndexJ
    apply hW2
    rw [hsAux3]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩, rfl⟩
  rw [hR] at hvAux3
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvAux3
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hNz2 (by rw [← hc, zero_smul])
  rw [← affineHeight_smul hω hc0, hc]
  have hZeroOne : ∀ x : K, (x = 0 ∨ x = 1) → IsIntegral ℤ x ∧ house x ≤ B₁ := by
    rintro x (rfl | rfl)
    · exact ⟨isIntegral_zero, by rw [hHouse2]; linarith⟩
    · exact ⟨isIntegral_one, by rw [hHouseOne]; exact hOneLeB⟩
  have hgAux2 : ∀ o j, IsIntegral ℤ (g o j) ∧ house (g o j) ≤ B₁ := by
    rintro (_ | ⟨r, hr⟩) j
    · apply hZeroOne
      by_cases hj : j = j₀
      · right; simp [g, hj]
      · left; simp [g, hj]
    · obtain ⟨J, rfl⟩ := hsF hr
      exact hWedge J.1 j
  have hVIntegralAndHouse : ∀ j, IsIntegral ℤ (v j) ∧ house (v j) ≤ N.factorial * B₁ ^ N := by
    intro j
    have h := det_integral_house_le (A.updateCol j b) (B := B₁) fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply hZeroOne
        by_cases hi : i = e.symm none
        · right; simp [b, hi]
        · left; simp [b, hi]
      · exact hgAux2 (e i) j'
    rw [Fintype.card_fin] at h
    show IsIntegral ℤ (A.cramer b j) ∧ house (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply]
    exact h
  have hMatVec : 1 ≤ (N.factorial : ℝ) * B₁ ^ N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hOneLeB)
  exact (affineHeight_le_log_house_bound hMatVec hVIntegralAndHouse).trans
    (log_factorial_power_le_square_mul hkBound5 hUpper13 hN1 hN2 hh)

end ExceptionalHeightBound

/-! ## Compound Integer Matrix Families and Unipotent Invariance (`P.M37540`) -/

section CompoundIntegerFamilies

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M37540 · lines 11–50
def shearMatrix2 {R : ℕ} (L : Fin R → Fin n → K) (φ : Fin n → Fin R) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => L (φ i) j

def toIntegerMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin m) (Fin m) (𝓞 K) :=
  fun i j => ⟨M i j, h i j⟩

omit [NumberField K] in
theorem toIntegerMatrix_map {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (h : ∀ i j, IsIntegral ℤ (M i j)) :
    (algebraMap (𝓞 K) K).mapMatrix (toIntegerMatrix M h) = M := by
  ext i j
  rfl

omit [NumberField K] in
theorem compound_isIntegral (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, IsIntegral ℤ (M i j)) (I J : Fin (n.choose s)) :
    IsIntegral ℤ (compoundMatrix s M I J) :=
  isIntegral_det_of_entries _ fun _ _ => h _ _

open Classical in
def compoundIntegerFamily {R : ℕ} (L : Fin R → Fin n → K) (hL : ∀ r j, IsIntegral ℤ (L r j))
    (s : ℕ) : Fin (R ^ n) → Matrix (Fin (n.choose s)) (Fin (n.choose s)) (𝓞 K) :=
  fun f =>
  if (compoundMatrix s (shearMatrix2 L (finFunctionFinEquiv.symm f))).det ≠ 0 then
    toIntegerMatrix (compoundMatrix s (shearMatrix2 L (finFunctionFinEquiv.symm f)))
      (compound_isIntegral s _ fun _ _ => hL _ _)
  else 1

theorem compoundIntegerFamily_det_ne_zero {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (f : Fin (R ^ n)) :
    (compoundIntegerFamily L hL s f).det ≠ 0 := by
  unfold compoundIntegerFamily
  split_ifs with hd
  · intro h0
    apply hd
    have h1 := congrArg (algebraMap (𝓞 K) K) h0
    rw [RingHom.map_det, toIntegerMatrix_map, map_zero] at h1
    exact h1
  · simp

-- Project 11 · P.M37540 · lines 52–92
omit [NumberField K] in
theorem compoundAction_eq_mulVec (hCB : CompoundMatrixCauchyBinet) {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (φ : Fin n → Fin R)
    (hφ : (shearMatrix2 L φ).det ≠ 0) (i : Fin (n.choose s)) (z : Fin (n.choose s) → K) :
    evalIntegralForm (compoundIntegerFamily L hL s) (finFunctionFinEquiv φ) i z =
      (compoundMatrix s (shearMatrix2 L φ) *ᵥ z) i := by
  have hd : (compoundMatrix s (shearMatrix2 L φ)).det ≠ 0 := compound_det_ne_zero hCB s _ hφ
  have hf : (compoundMatrix s (shearMatrix2 L (finFunctionFinEquiv.symm (finFunctionFinEquiv
      φ)))).det ≠ 0 := by
    rw [Equiv.symm_apply_apply]
    exact hd
  have h : evalIntegralForm (compoundIntegerFamily L hL s) (finFunctionFinEquiv φ) i z =
      (compoundMatrix s (shearMatrix2 L (finFunctionFinEquiv.symm (finFunctionFinEquiv φ))) *ᵥ z) i := by
    unfold evalIntegralForm compoundIntegerFamily
    rw [ite_eq_left hf]
    rfl
  rw [h, Equiv.symm_apply_apply]

theorem compoundFamily_size_le {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : IntegralBoundedForms L h₁) (hh₁ : 0 ≤ h₁) (s : ℕ) :
    matrixEntryHouse (compoundIntegerFamily L (fun r j => (hL r j).1) s) ≤
      s.factorial * Real.exp (s * h₁) := by
  have hOneLeH : (1 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by
    have h1 : (1 : ℝ) ≤ s.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero s)
    have h2 : 1 ≤ Real.exp (s * h₁) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have h0 : (0 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by linarith
  have hz : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have ho : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  refine max_le hOneLeH (Real.iSup_le (fun f => Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) h0)
      h0) h0)
  unfold compoundIntegerFamily
  split_ifs with hd
  · show house (compoundMatrix s (shearMatrix2 L (finFunctionFinEquiv.symm f)) i j) ≤ _
    calc house (compoundMatrix s (shearMatrix2 L (finFunctionFinEquiv.symm f)) i j)
        ≤ s.factorial * Real.exp h₁ ^ s := house_det_le_factorial_mul_pow _ _ fun _ _ => (hL _ _).2
      _ = s.factorial * Real.exp (s * h₁) := by rw [Real.exp_nat_mul]
  · rw [Matrix.one_apply]
    split_ifs
    · simpa [ho] using hOneLeH
    · simpa [hz] using h0

-- Project 11 · P.M37540 · lines 94–158
omit [NumberField K] in
theorem wedge_unipotent_invariant {x g : Fin n → Fin n → K}
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i)
    (k : ℕ) (hk : k ≤ n) :
    pluckerCoords (prefixVectors g k hk) = pluckerCoords (prefixVectors x k hk) := by
  classical
  choose t ht hgt using hg
  funext I
  unfold pluckerCoords prefixVectors
  set U : Matrix (Fin k) (Fin k) K :=
    1 + Matrix.of fun i b => t (Fin.castLE hk b) (Fin.castLE hk i)
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [U, ht (Fin.castLE hk i) (Fin.castLE hk i) le_rfl]
    · intro i b hbIntegrable
      have hbVal : Fin.castLE hk b ≤ Fin.castLE hk i := Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.val_castLE]; exact (Fin.lt_def.mp hbIntegrable).le)
      have hNonzero : i ≠ b := fun h => by subst h; exact lt_irrefl _ hbIntegrable
      simp [U, ht _ _ hbVal, hNonzero]
  have hsum : ∀ (b : Fin k) (r : Fin n), ∑ i : Fin n, t (Fin.castLE hk b) i * x i r =
      ∑ i : Fin k, t (Fin.castLE hk b) (Fin.castLE hk i) * x (Fin.castLE hk i) r := by
    intro b r
    have hsub : ∑ i ∈ Finset.univ.image (Fin.castLE hk), t (Fin.castLE hk b) i * x i r =
        ∑ i, t (Fin.castLE hk b) i * x i r := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hik : ¬ i.val < k := fun hlt =>
        hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [ht _ _ (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castLE]; omega)), zero_mul]
    rw [← hsub, Finset.sum_image fun a _ c _ h => Fin.castLE_injective hk h]
  have hProdBound : (Matrix.of fun a b => g (Fin.castLE hk b) (subsetEmb n k I a)) =
      (Matrix.of fun a b => x (Fin.castLE hk b) (subsetEmb n k I a)) * U := by
    ext a b
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      hgt, Pi.add_apply, Finset.sum_apply]
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hProdBound, Matrix.det_mul, hU, mul_one]

omit [NumberField K] in
theorem linearIndependent_unipotent {x g : Fin n → Fin n → K}
    (hx : LinearIndependent K x)
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i) :
    LinearIndependent K g := by
  classical
  choose t ht hgt using hg
  set V : Matrix (Fin n) (Fin n) K := 1 + Matrix.of fun j i => t j i
  have hV : V.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [V, ht i i le_rfl]
    · intro j i hji
      have hlt : j < i := hji
      have hNonzero : j ≠ i := ne_of_lt hlt
      simp [V, ht j i (le_of_lt hlt), hNonzero]
  have hX : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  have hG : Matrix.of g = V * Matrix.of x := by
    ext j c
    rw [Matrix.of_apply, hgt, Matrix.mul_apply]
    simp [V, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_apply]
  have hNondegV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (by rw [hV]; exact isUnit_one)
  have : IsUnit (Matrix.of g) := by rw [hG]; exact hNondegV.mul hX
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr this

end CompoundIntegerFamilies

/-! ## Determinant Bounds (`P.M46190`) -/

section DeterminantBounds

variable {A : Type} [Field A]

-- Project 11 · P.M46190 · lines 10–67
theorem abs_sign_mul (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem ultrametric_sum_le (v : AbsoluteValue A ℝ)
    (hWitness : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) {ι : Type} (S : Finset ι) (f : ι → A)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, v (f i) ≤ c) : v (∑ i ∈ S, f i) ≤ c := by
  classical
  revert hf
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa using hc
  · intro i S hi ih hf
    rw [Finset.sum_insert hi]
    exact (hWitness _ _).trans (max_le (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem det_le_factorial_weighted_bound : DetMinRowColBound := by
  intro A _ v s P α a b E hE hα ha hb hP
  rw [Matrix.det_apply']
  have hPointwise : ∀ σ : Equiv.Perm (Fin s),
      v (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ≤
        E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
    intro σ
    rw [abs_sign_mul, map_prod]
    calc ∏ i, v (P (σ i) i) ≤ ∏ i, E * α (σ i) * min (a (σ i)) (b i) :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP _ _
      _ = E ^ s * (∏ i, α (σ i)) * ∏ i, min (a (σ i)) (b i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
          rw [Equiv.prod_comp σ α]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg hE s) (Finset.prod_nonneg fun i _ => hα i))
          refine le_min ?_ ?_
          · calc ∏ i, min (a (σ i)) (b i) ≤ ∏ i, a (σ i) :=
                  Finset.prod_le_prod₀ (fun i _ => le_min (ha _) (hb _)) fun i _ => min_le_left _ _
              _ = ∏ i, a i := Equiv.prod_comp σ a
          · exact Finset.prod_le_prod₀ (fun i _ => le_min (ha _) (hb _)) fun i _ => min_le_right _ _
  calc v (∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin s), v (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) :=
        v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) :=
        Finset.sum_le_sum fun σ _ => hPointwise σ
    _ = (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem det_le_prod_row_bounds_ultrametric : UltrametricDetBound := by
  intro A _ v hWitness s P β hP
  have hβ : ∀ i, 0 ≤ β i := fun i => (v.nonneg _).trans (hP i i)
  rw [Matrix.det_apply']
  refine ultrametric_sum_le v hWitness _ _ (Finset.prod_nonneg fun i _ => hβ i) fun σ _ => ?_
  rw [abs_sign_mul, map_prod]
  calc ∏ i, v (P (σ i) i) ≤ ∏ i, β (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP _ _
    _ = ∏ i, β i := Equiv.prod_comp σ β

end DeterminantBounds

/-! ## Finite-Place Logarithmic Shifts and Rescaled Frame Sums (`P.M48049`) -/

section LogarithmicShifts

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M48049 · lines 11–50
theorem two_le_place_norm (v : FinitePlace K) : (2 : ℝ) ≤ finitePlaceNorm v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold finitePlaceNorm
  exact_mod_cast h2

theorem finite_place_le_one_of_integral2 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem is_integral_dot_product {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem infinite_place_dot_product_le (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

-- Project 11 · P.M48049 · lines 52–121
def finiteLogShift (v : FinitePlace K) (y : K) : ℕ :=
  ⌊-Real.log (v y) / Real.log (finitePlaceNorm v)⌋₊

theorem shift_mul_log_le_neg_log (v : FinitePlace K) {y : K} (_hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (finiteLogShift v y : ℝ) * Real.log (finitePlaceNorm v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (finitePlaceNorm v) := Real.log_pos (by linarith [two_le_place_norm v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (finitePlaceNorm v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold finiteLogShift
  calc (⌊-Real.log (v y) / Real.log (finitePlaceNorm v)⌋₊ : ℝ) * Real.log (finitePlaceNorm v)
      ≤ -Real.log (v y) / Real.log (finitePlaceNorm v) * Real.log (finitePlaceNorm v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem neg_log_sub_log_le_shift_mul_log (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (finitePlaceNorm v) ≤
      (finiteLogShift v y : ℝ) * Real.log (finitePlaceNorm v) := by
  have hN : 0 < Real.log (finitePlaceNorm v) := Real.log_pos (by linarith [two_le_place_norm v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (finitePlaceNorm v))
  unfold finiteLogShift
  have h2 : (-Real.log (v y) / Real.log (finitePlaceNorm v) - 1) * Real.log (finitePlaceNorm v) ≤
      (⌊-Real.log (v y) / Real.log (finitePlaceNorm v)⌋₊ : ℝ) * Real.log (finitePlaceNorm v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem finite_place_le_neg_shift_power (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ finitePlaceNorm v ^ (-(finiteLogShift v y : ℤ)) := by
  have hNBound : 0 < finitePlaceNorm v := by linarith [two_le_place_norm v]
  have hWitness : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff hWitness (zpow_pos hNBound _), Real.log_zpow]
  have := shift_mul_log_le_neg_log v hy hy1
  push_cast
  linarith

theorem frame_inf_mul_vec_apply {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((AdelicFrame.ofLinearForms L T fI fF).inf w *ᵥ z) i = L (fI w i) ⬝ᵥ z := by
  simp [AdelicFrame.ofLinearForms, Matrix.mulVec, dotProduct]

theorem frame_fin_mul_vec_apply {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((AdelicFrame.ofLinearForms L T fI fF).fin v *ᵥ z) i = L (fF v i) ⬝ᵥ z := by
  simp [AdelicFrame.ofLinearForms, Matrix.mulVec, dotProduct]

theorem mem_local_shift_point_of_integral {R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
    (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hL3 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) :
    x ∈ adelicLattice (AdelicFrame.ofLinearForms L T fI fF)
      (fun v i => finiteLogShift v (L (fF v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v hWitness i => ?_⟩
  rw [frame_fin_mul_vec_apply]
  exact finite_place_le_neg_shift_power v (hT v hWitness i)
    (finite_place_le_one_of_integral2 v (is_integral_dot_product (hL3 _) hxi))

theorem weighted_sup_eq_one_of_log_values {R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
    (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (fI w i) ⬝ᵥ x ≠ 0) :
    weightedSupNorm (AdelicFrame.ofLinearForms L T fI fF)
      (fun (w : InfinitePlace K) i => Real.log (w (L (fI w i) ⬝ᵥ x))) x = 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (fI w i) ⬝ᵥ x))) *
      w (((AdelicFrame.ofLinearForms L T fI fF).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (fI w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [frame_inf_mul_vec_apply, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold weightedSupNorm
  simp only [key, ciSup_const]

-- Project 11 · P.M48049 · lines 123–231
theorem sum_comp_injective_eq_sum_ite {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem selected_neg_log_sum_le {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v hWitness => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hWitness))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => finite_place_le_one_of_integral2 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have hQNonneg : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' hQNonneg.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h6 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at h6
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem neg_frame_log_sum_le {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T fI fF) {x : Fin n → K} (hL3 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF)
        (fun v i => finiteLogShift v (L (fF v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L (fI w i) ⬝ᵥ x))) ≤
      R * (Module.finrank ℚ K) * B := by
  classical
  have hInj4 : ∀ w, Function.Injective (fI w) := fun w =>
    Function.Injective.of_comp (f := L) (g := fI w) (hF.1 w).injective
  have hAlgebraMapInjective : ∀ v ∈ T, Function.Injective (fF v) := fun v hWitness =>
    Function.Injective.of_comp (f := L) (g := fF v) (hF.2 v hWitness).injective
  have ha : ∀ v ∈ T, ∀ i, (finiteLogShift v (L (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v) ≤
      -Real.log (v (L (fF v i) ⬝ᵥ x)) := fun v hWitness i =>
    shift_mul_log_le_neg_log v (hT v hWitness i)
      (finite_place_le_one_of_integral2 v (is_integral_dot_product (hL3 _) hxi))
  have pathRayCut : -adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF)
        (fun v i => finiteLogShift v (L (fF v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L (fI w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (fI w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (fF v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (finiteLogShift v (L (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (fF v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v hWitness => Finset.sum_le_sum fun i _ => ha v hWitness i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (fI w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (fI w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [adelicLogVolume, AdelicFrame.ofLinearForms]
    linarith
  have hSupp : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (fI w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, fI w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sum_comp_injective_eq_sum_ite (fI w) (hInj4 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have placeLabel : ∀ v ∈ T, ∑ i, -Real.log (v (L (fF v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, fF v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v hWitness =>
    sum_comp_injective_eq_sum_ite (fF v) (hAlgebraMapInjective v hWitness) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => hSupp w, Finset.sum_congr rfl placeLabel, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at pathRayCut
  have remaining_condition : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, fI w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, fF v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact selected_neg_log_sum_le h0 (is_integral_dot_product (hL3 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, fI w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => remaining_condition r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

-- Project 11 · P.M48049 · lines 233–373
omit [NumberField K] in
theorem infinite_norm_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem finite_norm_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem lhs_pos_of_nonvanishing {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (fI w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) :
    0 < leftHandSide L T fI fF x := by
  have hNormBound2 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finite_norm_pos v hx
  unfold leftHandSide
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (infinite_norm_pos w hx)) _)
    (Finset.prod_pos fun v hWitness => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v hWitness i)) (hNormBound2 v))

theorem log_lhs_eq_sum_log_ratios {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (fI w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) :
    Real.log (leftHandSide L T fI fF x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (fI w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => infinite_norm_pos w hx
  have hNormBound2 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finite_norm_pos v hx
  have hFactorPos2 : ∀ w i, 0 < (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have hIndicatorF : ∀ v ∈ T, ∀ i, 0 < v (L (fF v i) ⬝ᵥ x) / finiteNorm v x := fun v hWitness i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v hWitness i)) (hNormBound2 v)
  unfold leftHandSide
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => hFactorPos2 w i).ne'
      (Finset.prod_pos fun v hWitness => Finset.prod_pos fun i _ => hIndicatorF v hWitness i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => hFactorPos2 w i).ne'),
    Real.log_prod (fun v hWitness => (Finset.prod_pos fun i _ => hIndicatorF v hWitness i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (hFactorPos2 w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [Real.log_prod (fun i _ => (hIndicatorF v hWitness i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v hWitness i)).ne' (hNormBound2 v).ne']

omit [NumberField K] in
theorem infinite_place_nat_cast (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem is_integral_nat_cast (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem rescaled_frame_log_sum_le {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (fI w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) :
    adelicLogVolume (AdelicFrame.ofLinearForms L' T fI fF)
        (fun v i => finiteLogShift v (L' (fF v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (fI w i) ⬝ᵥ x))) ≤
      Real.log (leftHandSide L T fI fF x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Real.log (placeNormProduct T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => infinite_norm_pos w hx
  have hNormBound2 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finite_norm_pos v hx
  have hNormLe3 : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_le_one_of_integral2 v (hxi j)) zero_le_one
  have hDot : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have hmAux2 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have scale2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (fI w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (fI w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (fI w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (fI w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (fI w i) := by exact_mod_cast hm _
      rw [hDot, map_mul, infinite_place_nat_cast,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (fI w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have curveParamPoint : ∀ v ∈ T, -∑ i, (finiteLogShift v (L' (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v) ≤
      ∑ i, (Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (finitePlaceNorm v) := by
    intro v hWitness
    have h1 : ∀ i, -((finiteLogShift v (L' (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v)) ≤
        (Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (finitePlaceNorm v) := by
      intro i
      have hy : 0 < v (L (fF v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hWitness i)
      have hy' : 0 < v (L' (fF v i) ⬝ᵥ x) := by
        rw [hDot]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (hmAux2 _) (hT v hWitness i))
      have hle : v (L' (fF v i) ⬝ᵥ x) ≤ v (L (fF v i) ⬝ᵥ x) := by
        rw [hDot, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (finite_place_le_one_of_integral2 v (is_integral_nat_cast _))
      have h2 := neg_log_sub_log_le_shift_mul_log v (L' (fF v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (hNormBound2 v).le (hNormLe3 v)
      linarith
    calc -∑ i, (finiteLogShift v (L' (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v)
        = ∑ i, -((finiteLogShift v (L' (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (finitePlaceNorm v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (finitePlaceNorm v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have swapLabel := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => scale2 w
  have firstCost := Finset.sum_le_sum curveParamPoint
  rw [Finset.sum_add_distrib] at swapLabel firstCost
  rw [Finset.sum_neg_distrib] at firstCost
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have e3 : ∑ v ∈ T, (n : ℝ) * Real.log (finitePlaceNorm v) = n * Real.log (placeNormProduct T) := by
    have hRelBound : placeNormProduct T = ∏ v ∈ T, finitePlaceNorm v := rfl
    rw [← Finset.mul_sum, hRelBound,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (two_le_place_norm v)).ne']
  have hEstimate12 := log_lhs_eq_sum_log_ratios L T fI fF hx hI hT
  simp only [adelicLogVolume, AdelicFrame.ofLinearForms]
  rw [e1] at swapLabel
  rw [e3] at firstCost
  linarith

end LogarithmicShifts

/-! ## Subset Counting and Monotone Product Shifts (`P.M67815`) -/

section SubsetCounting

open Finset

-- Project 11 · P.M67815 · lines 7–53
theorem card_subsets_containing {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hInsert : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [hInsert, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have hiAux : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have hBLe5 : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert hiAux, erase_insert hBLe5] using this

theorem sum_enum_eq_sum_subset {n p : ℕ} (φ : Fin n → ℝ) (S : SubsetCard n p) :
    ∑ a : Fin p, φ (subsetEmb n p (subsetCardEquiv n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : subsetEmb n p (subsetCardEquiv n p S) = S.1.orderEmbOfFin S.2 := by
    simp [subsetEmb]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem sum_over_all_subsets {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (subsetEmb n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (subsetCardEquiv n p).sum_comp]
  simp_rw [sum_enum_eq_sum_subset]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, card_subsets_containing hp i, nsmul_eq_mul]
  simp only [mem_univ, ite_true]

-- Project 11 · P.M67815 · lines 55–107
theorem strictMono_add_le {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := strictMono_add_le f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem orderEmb_add_le {n p : ℕ} (J : Finset (Fin n)) (hIndexJ : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin hIndexJ a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin hIndexJ b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin hIndexJ).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := strictMono_add_le _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin hIndexJ ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem prod_shift_le_of_monotone {n k p : ℕ} (hkp : k + p = n) (hkBound5 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (hfNeZero2 : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (hIndexJ : J.card = p) (hInf : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin hIndexJ a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin hIndexJ 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, hiNotMem, hik⟩ := hInf
    have hz : J.orderEmbOfFin hIndexJ 0 = J.min' ⟨i, hiNotMem⟩ :=
      orderEmbOfFin_zero hIndexJ (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i hiNotMem
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin hIndexJ a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => hfNeZero2 _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := orderEmb_add_le J hIndexJ a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin hIndexJ a.succ) := prod_nonneg fun a _ => hfNeZero2 _
  rw [← hk]
  calc f (J.orderEmbOfFin hIndexJ 0) * (∏ a : Fin q, f (J.orderEmbOfFin hIndexJ a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact hfNeZero2 _
        · exact hfNeZero2 _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

-- Project 11 · P.M67815 · lines 109–167
theorem subset_enum_injective (n s : ℕ) (I : Fin (n.choose s)) :
    Function.Injective (subsetEmb n s I) := by
  unfold subsetEmb
  exact (Finset.orderEmbOfFin _ _).injective

theorem two_le_choose {n k : ℕ} (hk : k < n) (hkBound5 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem choose_mul_factorial_le {n p : ℕ} (hp : p ≤ n) :
    n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem constants_poly_le (n d C₃ cExp : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * cExp + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + cExp + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + cExp + 1 := by
    have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg cExp : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have hfNeZero2 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + cExp + 1
  set scaleK : ℝ := (d : ℝ) + 1
  set thetaPowerProducts : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * scaleK * thetaPowerProducts
  have hcb : 1 ≤ cc * scaleK := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ scaleK * thetaPowerProducts := one_le_mul_of_one_le_of_one_le hb hf
  have hQLower : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have hDenPos : cc ≤ Q := by
    have : cc * 1 ≤ cc * (scaleK * thetaPowerProducts) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : thetaPowerProducts ≤ Q := by
    have : 1 * thetaPowerProducts ≤ (cc * scaleK) * thetaPowerProducts := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have hProdLeQ : scaleK * thetaPowerProducts ≤ Q := by
    have : 1 * (scaleK * thetaPowerProducts) ≤ cc * (scaleK * thetaPowerProducts) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : scaleK ≤ Q := by
    have : scaleK * 1 ≤ scaleK * thetaPowerProducts := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have hnNonneg : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left hDenPos hnNonneg
  have a2 : (n : ℝ) * (scaleK * thetaPowerProducts) ≤ n * Q := mul_le_mul_of_nonneg_left hProdLeQ hnNonneg
  have a3 : (n : ℝ) ^ 2 * scaleK ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have hMulLeftLe : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left hQLower (by linarith)
  have hMulRightLe : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have hGrowth10 : (n : ℝ) * scaleK * (n.factorial + n) = n * (scaleK * thetaPowerProducts) - n * scaleK + n ^ 2 * scaleK := by
    simp only [thetaPowerProducts]; ring
  have a7 : (0 : ℝ) ≤ n * scaleK := by positivity
  have hNext2 : cc * (n + 2) ^ 2 * scaleK * thetaPowerProducts = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [hNext2]
  nlinarith

end SubsetCounting

/-! ## Bundled Height and Minima Properties (`P.M55077`) -/

section BundledHeightProperties

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem infinite_norm_smul (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm w (μ • x) = w μ * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem finite_norm_smul (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finiteNorm v (μ • x) = v μ * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem finite_norm_has_finite_mul_support {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hWitness
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply hWitness
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (le_ciSup (Finite.bddAbove_range fun i => v (x i)) i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem relative_height_smul {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight (μ • x) = relativeLogHeight x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (μ • x) = w μ * infiniteNorm w x :=
    fun w => infinite_norm_smul w x μ
  have hF : ∀ v : FinitePlace K, finiteNorm v (μ • x) = v μ * finiteNorm v x := fun v => finite_norm_smul v x μ
  unfold relativeLogHeight
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (finite_norm_has_finite_mul_support hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x) := by
          ring
    _ = _ := by rw [hP, one_mul]

private theorem affine_height_smul (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) :
    affineHeight (μ • x) = affineHeight x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold affineHeight
    rw [relative_height_smul hμ hx]

private theorem one_le_relative_height_of_coord_one (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) :
    1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    simpa [h1] using le_ciSup (Finite.bddAbove_range fun i => w (x i)) i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    simpa [h1] using le_ciSup (Finite.bddAbove_range fun i => v (x i)) i₀
  have hP1 : 1 ≤ ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
    Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun w _ => one_le_pow₀ (hI w)
  have hP2 : 1 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x := by
    by_cases hs : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
    · rw [finprod_eq_prod _ hs]
      exact Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
        (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun v _ => hF v
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  exact one_le_mul_of_one_le_of_one_le hP1 hP2

private theorem affine_height_nonneg {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affineHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have h1 : (x i₀)⁻¹ • x i₀ = 1 := by simp [inv_mul_cancel₀ hi₀]
  rw [← affine_height_smul x (inv_ne_zero hi₀)]
  unfold affineHeight
  exact div_nonneg (Real.log_nonneg (one_le_relative_height_of_coord_one _ i₀ h1)) (Nat.cast_nonneg _)

private theorem affine_height_restrict_le {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) :
    affineHeight (fun i => x (e i)) ≤ affineHeight x := by
  have hx : x ≠ 0 := by
    intro h
    apply hy
    funext i
    simp [h]
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (fun i => x (e i)) ≤ infiniteNorm w x := fun w =>
    Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun j => w (x j)) (e i))
      (Real.iSup_nonneg fun i => apply_nonneg w _)
  have hF : ∀ v : FinitePlace K, finiteNorm v (fun i => x (e i)) ≤ finiteNorm v x := fun v =>
    Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun j => v (x j)) (e i))
      (Real.iSup_nonneg fun i => apply_nonneg v _)
  have hP1 : ∏ w : InfinitePlace K, infiniteNorm w (fun i => x (e i)) ^ w.mult ≤
      ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg w _) _)
      fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg fun i => apply_nonneg w _) (hI w) _
  have hP2 : ∏ᶠ v : FinitePlace K, finiteNorm v (fun i => x (e i)) ≤
      ∏ᶠ v : FinitePlace K, finiteNorm v x :=
    finprod_le_finprod₀ (finite_norm_has_finite_mul_support hy)
      (fun v => Real.iSup_nonneg fun i => apply_nonneg v _)
      (finite_norm_has_finite_mul_support hx) hF
  have hRel : relativeLogHeight (fun i => x (e i)) ≤ relativeLogHeight x := by
    unfold relativeLogHeight
    exact mul_le_mul hP1 hP2
      (finprod_nonneg fun v => Real.iSup_nonneg fun i => apply_nonneg v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg w _) _)
  unfold affineHeight
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (relativeLogHeight_pos hy) hRel) (Nat.cast_nonneg _)

private theorem affine_height_le_of_integral_house {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    affineHeight x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun j => by
      rw [← InfinitePlace.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (hh j)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_le_one_of_integral2 v (hint j)) zero_le_one
  have hP1 : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
      Real.exp h ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (Real.iSup_nonneg fun j => apply_nonneg w _) _)
            fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg fun j => apply_nonneg w _) (hI w) _
      _ = Real.exp h ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hP2 : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
    · rw [finprod_eq_prod _ hs]
      exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg fun j => apply_nonneg v _) fun v _ => hF v
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have hRel : relativeLogHeight x ≤ Real.exp h ^ Module.finrank ℚ K := by
    unfold relativeLogHeight
    exact (mul_le_mul hP1 hP2
      (finprod_nonneg fun v => Real.iSup_nonneg fun j => apply_nonneg v _)
      (pow_nonneg (Real.exp_pos h).le _)).trans (by simp)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  unfold affineHeight
  rw [div_le_iff₀ hd]
  calc Real.log (relativeLogHeight x) ≤ Real.log (Real.exp h ^ Module.finrank ℚ K) :=
        Real.log_le_log (relativeLogHeight_pos hx) hRel
    _ = h * Module.finrank ℚ K := by rw [Real.log_pow, Real.log_exp]; ring

private theorem log_abs_discr_nonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem one_le_places_product (T : Finset (FinitePlace K)) : 1 ≤ placeNormProduct T := by
  unfold placeNormProduct
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem form_height_nonneg2 (l : Fin n → K) : 0 ≤ formHeight l := by
  unfold formHeight
  refine affine_height_nonneg fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem weighted_sup_pos_of_frames {R : ℕ} {L : Fin R → Fin n → K}
    {T : Finset (FinitePlace K)} {fI : InfinitePlace K → Fin n → Fin R}
    {fF : FinitePlace K → Fin n → Fin R} (hF : Frames L T fI fF)
    (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < weightedSupNorm (AdelicFrame.ofLinearForms L T fI fF) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (fI w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (fI w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (fI w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold weightedSupNorm
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((AdelicFrame.ofLinearForms L T fI fF).inf w *ᵥ z) i)) i

-- Project 11 · P.M55077 · lines 109–153
theorem height_and_frame_norm_properties : HeightAndMinimaProperties := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact affine_height_smul x hμ
  · intro K _ _ n R L T fI fF x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (fI w i) ⬝ᵥ (μ • x)) / infiniteNorm w (μ • x) =
          w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x := by
      intro w i
      rw [infinite_norm_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (fF v i) ⬝ᵥ (μ • x)) / finiteNorm v (μ • x) =
          v (L (fF v i) ⬝ᵥ x) / finiteNorm v x := by
      intro v i
      rw [finite_norm_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold leftHandSide
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨relativeLogHeight_pos hx, affine_height_nonneg hx⟩
  · intro K _ _ m n x e hy
    exact affine_height_restrict_le x e hy
  · intro K _ _ n x h hx hint hh
    exact affine_height_le_of_integral_house hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := affine_height_restrict_le (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_discr_nonneg
    have h2 : 0 ≤ Real.log (placeNormProduct T) := Real.log_nonneg (one_le_places_product T)
    have h3 : 0 ≤ listHeight L := Real.iSup_nonneg fun r => form_height_nonneg2 (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold subspaceOverhead
    linarith
  · intro K _ _ n R L T fI fF hF a b x lam hS
    obtain ⟨hli, hBoundSpec⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(hBoundSpec k).2.1]
      exact weighted_sup_pos_of_frames hF b (hli.ne_zero k)
    · rw [(hBoundSpec k').2.1]
      refine (hBoundSpec k).2.2 (x k') (hBoundSpec k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end BundledHeightProperties

end EffectiveSubspaceReading.BranchB2
