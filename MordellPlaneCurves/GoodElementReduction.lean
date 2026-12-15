import MordellPlaneCurves.Basic
import MordellPlaneCurves.GoodElementHelpers

/-!
# Reduction to a Good Differential Element

Reading edition of project 11, `P.M17647` (lines 12–177).
Combines `FunctionFieldOverPlacesProp`, `DerivativeExpansionProp`, `DiffOpIntegralityProp`,
`ModelRamificationProp`, and `DiffOpPolyApproxProp` to construct an explicit polynomial `A`
with bounded height and degree such that `ev A / ev (C Δ) ^ (2 * δ ^ 5 + 1)` is a
`CurveModel.GoodDifferentialElement` (`GoodElementReductionProp`).
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M17647 · lines 12–28
private lemma CurveModel.over_unique_e {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) {v : Place Ω} {b b' : AlgebraicNumbers} {e e' : ℕ}
    (h : C.Over v b e) (h' : C.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hb : b = b' := by
    by_contra hne
    have h1 : v.1 (algebraMap AlgebraicNumbers Ω (b' - b)) = 1 :=
      v.2.2 _ (sub_ne_zero.mpr (Ne.symm hne))
    have h2 : algebraMap AlgebraicNumbers Ω (b' - b) =
        (C.t - algebraMap AlgebraicNumbers Ω b) - (C.t - algebraMap AlgebraicNumbers Ω b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (C.t - algebraMap AlgebraicNumbers Ω b)
      (C.t - algebraMap AlgebraicNumbers Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst hb
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

-- Project 11 · P.M17647 · lines 30–176
/-- Construction of a bounded `GoodDifferentialElement` from the five local/analytic properties. -/
theorem good_element_reduction : GoodElementReductionProp := by
  classical
  unfold GoodElementReductionProp GoodElementExistenceProp
  intro hPlaces hDer hDiffOp hRam hApprox K _ _ δ Λ M i Ω _ _ C y hg
  obtain ⟨hdeg1, hdegδ⟩ := M.deg_bounds i C y hg
  have hδ : 1 ≤ δ := hdeg1.trans hdegδ
  obtain ⟨hfin, hcard⟩ := M.ramifiedPlaces_finite_ncard i C y hPlaces hRam hg
  have hplaces_choice : ∀ v : Place Ω, ∃ e : ℕ,
      ∃ W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers),
        v ∈ C.ramifiedPlaces → (∃ b, C.Over v b e) ∧ W ≠ ⊤ ∧
          ∀ c ∉ W, v.1 (C.d (M.diffOpLinear i C y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases hv : v ∈ C.ramifiedPlaces
    · obtain ⟨b, e, hov, he⟩ := hv
      obtain ⟨W, hW, hval⟩ :=
        M.exists_avoiding_submodule i C y hPlaces hDer hDiffOp hRam hg hov he
      exact ⟨e, W, fun _ => ⟨⟨b, hov⟩, hW, hval⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h hv⟩
  choose eF WF hF using hplaces_choice
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have hq2 := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
        Nat.div_eq_of_lt hq2] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, hj_not_mem⟩ := exists_nat_power_not_mem_submodules (F := AlgebraicNumbers) _ hε
    hfin.toFinset WF (fun v hv => (hF v (hfin.mem_toFinset.mp hv)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.diffOpLinear i C y (fun p => (j : AlgebraicNumbers) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have hw_eq : w = C.diffOp (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.R))
      δ (2 * δ ^ 4)
      (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (monomialGridPoly K δ j) /
        evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ)) := by
    simp only [hw, IntegralModel.diffOpLinear, evalModel_monomialGridPoly, Algebra.smul_def,
      map_pow, map_natCast]
  obtain ⟨A', hA'_bound, hA'_eq⟩ :=
    hApprox K δ Λ _ M i Ω C y (monomialGridPoly K δ j) hg (polyHeightBound_monomialGridPoly δ j)
  dsimp only at hA'_eq
  have hw_final := hw_eq.trans hA'_eq
  have hw_int : IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w := by
    rw [hw_eq]
    exact M.isIntegral_diffOp_div_delta i C y hPlaces hDiffOp hApprox hg
      (polyHeightBound_monomialGridPoly δ j)
  have hy_int := M.isIntegral_y i C y hg
  have := C.finite
  obtain ⟨hbad_fin, hbad_card⟩ :=
    primitive_linear_comb_finite_ncard (k := AlgebraicNumbers) C.t y w hg.2.1
  have hdeg_sq : finrank AlgebraicNumbers⟮C.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left hdegδ 2
  have hsubsing : ∀ v ∈ C.ramifiedPlaces,
      {c : AlgebraicNumbers | v.1 (C.d w + c • C.d y) < exp (eF v - 1 : ℤ)}.Subsingleton :=
    fun v hv => val_add_smul_lt_subsingleton v _ _ _
      ((hF v hv).2.2 _ (hj_not_mem v (hfin.mem_toFinset.mpr hv)))
  let badAtPlace : Place Ω → Finset AlgebraicNumbers := fun v =>
    if h : {c : AlgebraicNumbers | v.1 (C.d w + c • C.d y) < exp (eF v - 1 : ℤ)}.Finite then
      h.toFinset
    else ∅
  have hbad_le_one : ∀ v ∈ hfin.toFinset, (badAtPlace v).card ≤ 1 := by
    intro v hv
    have hs := hsubsing v (hfin.mem_toFinset.mp hv)
    simp only [badAtPlace, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set badSet := hbad_fin.toFinset ∪ hfin.toFinset.biUnion badAtPlace with hbadSet_def
  have hbadSet_card : badSet.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ hbad_fin]
      exact hbad_card.trans hdeg_sq
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbad_le_one).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : badSet.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : AlgebraicNumbers)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, hc0_mem, hc0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, hc_range, rfl⟩ := Finset.mem_image.mp hc0_mem
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_range)
  have hprim : AlgebraicNumbers⟮C.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0_not (Finset.mem_union_left _ (hbad_fin.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have hderiv_not_lt : ∀ v ∈ C.ramifiedPlaces,
      ¬ v.1 (C.d w + (c : AlgebraicNumbers) • C.d y) < exp (eF v - 1 : ℤ) := by
    intro v hv h
    refine hc0_not (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr hv, ?_⟩))
    simp only [badAtPlace, (hsubsing v hv).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, hbound⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((hbound 0).2 0)
  have hA''_bound := polyHeightBound_add_nat_mul_X_mul_delta_pow c hδ hA'_bound M.sized.2.2.1
  have hΔne : evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (Polynomial.C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (Polynomial.C M.Δ) =
        aeval C.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [evalModel, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
      (transcendental_iff.mp C.transcendental _ h0))
  have hev_add : evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      (A' + Polynomial.C (Polynomial.C (c : 𝓞 K)) * X * Polynomial.C M.Δ ^ (2 * δ ^ 5 + 1)) =
      evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A' +
        (c : Ω) * y * evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (Polynomial.C M.Δ) ^
          (2 * δ ^ 5 + 1) := by
    simp only [evalModel, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
      map_natCast, eval₂_natCast]
  refine ⟨A' + Polynomial.C (Polynomial.C (c : 𝓞 K)) * X * Polynomial.C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold polyHeightBound at hA''_bound ⊢
    exact ⟨hA''_bound.1, fun k => ⟨(hA''_bound.2 k).1, fun l =>
      ((hA''_bound.2 k).2 l).trans (goodElement_height_bound_le hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [hev_add, add_div, mul_div_assoc, div_self (pow_ne_zero _ hΔne), mul_one, ← hw_final]
  have hsint : IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) (w + (c : Ω) * y) :=
    hw_int.add ((isIntegral_natCast c).mul hy_int)
  refine ⟨hsint, hprim, ?_⟩
  intro v b e hv he
  have hv_ram : v ∈ C.ramifiedPlaces := ⟨b, e, hv, he⟩
  obtain ⟨⟨b', hv'⟩, -, -⟩ := hF v hv_ram
  have heq : eF v = e := C.over_unique_e hv' hv
  have hds : C.d (w + (c : Ω) * y) = C.d w + (c : AlgebraicNumbers) • C.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap AlgebraicNumbers Ω) c, ← Algebra.smul_def,
      Derivation.map_smul]
  have hnotlt := hderiv_not_lt v hv_ram
  rw [heq, not_lt, ← hds] at hnotlt
  refine le_antisymm ?_ hnotlt
  refine C.val_deriv_le hDer hv (C.val_le_one_of_isIntegral ?_ hsint)
  have ht : C.t = (C.t - algebraMap AlgebraicNumbers Ω b) + algebraMap AlgebraicNumbers Ω b := by
    ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [hv.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end MordellPlaneCurvesReading
