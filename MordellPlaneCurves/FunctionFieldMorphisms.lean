import MordellPlaneCurves.FunctionFieldDivisors

/-!
# Function field morphisms, local generators, norms, and traces

Standalone translation of project 11 function-field morphism and local algebra modules:
- `P.M23183` (lines 1–164): finite local generators and valuation bounds for derivations
- `P.M71027` (lines 1–231): place fibers, ramification indices, and divisor pullback/pushforward
- `P.M24245` (lines 1–300): norm orders, residue product formulas, and divisor pushforward
- `P.M83132` (lines 1–208): trace residue formula and differential pullback
-/

noncomputable section

namespace MordellPlaneCurvesReading.FunctionField

open Module IntermediateField Polynomial
open scoped WithZero NNReal

-- Project 11 · P.M23183 · lines 12–164
section LocalGenerators

set_option linter.unusedSectionVars false
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F] {t : F}

theorem exists_separable_ratfunc_tower (h : Transcendental k t) (hs : Algebra.IsSeparable k⟮t⟯ F) :
    ∃ (_ : Algebra k[X] F) (_ : Algebra (RatFunc k) F)
      (_ : IsScalarTower k k[X] F) (_ : IsScalarTower k[X] (RatFunc k) F),
      FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F ∧
        ∀ q, algebraMap k[X] F q = aeval t q := by
  let e := RatFunc.algEquivOfTranscendental t h
  let _ : Algebra (RatFunc k) k⟮t⟯ := e.toRingEquiv.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮t⟯ F).comp e.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra k[X] F := (aeval t : k[X] →ₐ[k] F).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) k⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (RatFunc k) k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) e.surjective
  have := finite_dimensional_over_parameter h
  have : Algebra.IsSeparable (RatFunc k) k⟮t⟯ := ⟨fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact isSeparable_algebraMap y⟩
  refine ⟨inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq fun a => (aeval_C t a).symm,
    IsScalarTower.of_algebraMap_eq fun q => ?_, Module.Finite.trans k⟮t⟯ F,
    Algebra.IsSeparable.trans _ k⟮t⟯ F, fun _ => rfl⟩
  change aeval t q = algebraMap k⟮t⟯ F (e (algebraMap _ _ q))
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algebraMap_apply]
  rfl

theorem valuation_uniformizer_lt_one (P : Place k F) : P.1 P.u < 1 := by
  rw [P.uniformizer_spec.1, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem val_div_uniformizer_le_one (P : Place k F) {f : F} (h : P.1 f < 1) : P.1 (f / P.u) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (P.uniformizer_spec.1 ▸ WithZero.exp_pos), P.uniformizer_spec.1,
    ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using h

theorem exists_finite_local_generators (h : Transcendental k t) (hs : Algebra.IsSeparable k⟮t⟯ F) :
    ∃ s : Finset F, ∀ P : Place k F, P.1 t ≤ 1 → (∀ g ∈ s, P.1 g ≤ 1) ∧
      ∀ f, P.1 f ≤ 1 → ∃ c c' : F → k[X], P.1 (∑ g ∈ s, aeval t (c' g) * g) = 1 ∧
        f * ∑ g ∈ s, aeval t (c' g) * g = ∑ g ∈ s, aeval t (c g) * g := by
  classical
  obtain ⟨_, _, _, _, _, _, e⟩ := exists_separable_ratfunc_tower h hs
  let B := integralClosure k[X] F
  have : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain k[X] (RatFunc k) F B
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite k[X] (RatFunc k) F B).fg_top
  refine ⟨s.image (↑), fun P hP => ?_⟩
  have hLeOne : ∀ b : B, P.1 b ≤ 1 := fun b => by
    let φ : k[X] →+* P.1.integer :=
      (algebraMap k[X] F).codRestrict _ fun q => e q ▸ valuation_aeval_le_one P hP q
    exact (Valuation.integer.integers P.1).mem_of_integral
      (IsIntegral.map_of_comp_eq φ (RingHom.id F) rfl b.2)
  have hRep : ∀ b : B, ∃ c : F → k[X], (b : F) = ∑ g ∈ s.image (↑), aeval t (c g) * g := fun b => by
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (hs.ge (Submodule.mem_top (x := b)))
    refine ⟨fun g => if d : g ∈ B then c ⟨g, d⟩ else 0, ?_⟩
    rw [Finset.sum_image Subtype.val_injective.injOn, ← hc, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun g _ => by
      dsimp only
      rw [dite_eq_left g.2, ← e, ← Algebra.smul_def]
      rfl
  refine ⟨fun g hg => ?_, fun f hf => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hg
    exact hLeOne b
  let I : Ideal B :=
    { carrier := {b | P.1 b < 1}
      zero_mem' := by simp
      add_mem' := P.1.map_add_lt
      smul_mem' := fun c b hb => (map_mul P.1 (c : F) b).trans_lt
        ((mul_le_of_le_one_left' (hLeOne c)).trans_lt hb) }
  have hEqOne : ∀ b : B, b ∉ I → P.1 b = 1 := fun b hb => (hLeOne b).antisymm (not_lt.1 hb)
  have hPrime : I.IsPrime :=
    ⟨fun d => by simpa [I] using (Ideal.eq_top_iff_one I).1 d, fun {a b} hab =>
      or_iff_not_imp_left.2 fun ha => by
        have : P.1 ((a : F) * b) < 1 := hab
        rwa [map_mul, hEqOne a ha, one_mul] at this⟩
  have hNeBot : I ≠ ⊥ := fun d => by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := B) P.u
    have hbNe := nonZeroDivisors.ne_zero hb
    have a0 : a ≠ 0 := fun z => uniformizer_ne_zero P (by simp [← hab, z])
    refine (valuation_uniformizer_lt_one P).ne ?_
    rw [← hab, map_div₀]
    exact div_eq_one_iff_eq (by simpa using hbNe) |>.2
      ((hEqOne a (by simpa [d] using a0)).trans (hEqOne b (by simpa [d] using hbNe)).symm)
  obtain ⟨b, b', h1, h2⟩ : ∃ b b' : B, P.1 b' = 1 ∧ f * b' = b := by
    obtain ⟨n, d, z | z⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
      (⟨I, hPrime, hNeBot⟩ : IsDedekindDomain.HeightOneSpectrum B) f
    · exact ⟨n, d, hEqOne _ d.2, z⟩
    · refine ⟨d, n, (hLeOne n).antisymm ?_, z⟩
      have := (congrArg P.1 z).trans (hEqOne _ d.2)
      rw [map_mul] at this
      exact this.ge.trans (mul_le_of_le_one_left' hf)
  obtain ⟨c, hc⟩ := hRep b
  obtain ⟨c', hc'⟩ := hRep b'
  exact ⟨c, c', hc' ▸ h1, hc' ▸ hc ▸ h2⟩

theorem val_deriv_le_of_generator_bounds (D : Derivation k F F) (P : Place k F) (hP : P.1 t ≤ 1)
    {s : Finset F} (h1 : ∀ g ∈ s, P.1 g ≤ 1) {γ : ℤᵐ⁰} (h2 : P.1 (D t) ≤ γ)
    (h3 : ∀ g ∈ s, P.1 (D g) ≤ γ) {f : F} (hf : P.1 f ≤ 1)
    (h4 : ∃ c c' : F → k[X], P.1 (∑ g ∈ s, aeval t (c' g) * g) = 1 ∧
      f * ∑ g ∈ s, aeval t (c' g) * g = ∑ g ∈ s, aeval t (c g) * g) : P.1 (D f) ≤ γ := by
  have key : ∀ c : F → k[X], P.1 (D (∑ g ∈ s, aeval t (c g) * g)) ≤ γ := fun c => by
    rw [map_sum]
    refine P.1.map_sum_le fun g hg => ?_
    rw [D.leibniz, D.comp_aeval_eq]
    simp only [smul_eq_mul]
    refine P.1.map_add_le ?_ ?_ <;> simp only [map_mul]
    · exact (mul_le_of_le_one_left' (valuation_aeval_le_one P hP _)).trans (h3 g hg)
    · exact (mul_le_of_le_one_left' (h1 g hg)).trans
        ((mul_le_of_le_one_left' (valuation_aeval_le_one P hP _)).trans h2)
  obtain ⟨c, c', a, b⟩ := h4
  have e := congrArg D b
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, ← eq_sub_iff_add_eq'] at e
  have e' := congrArg P.1 e
  rw [map_mul, a, one_mul] at e'
  rw [e']
  exact P.1.map_sub_le (key c) ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' hf).trans (key c')))

theorem derivation_eq_zero_of_parameter_zero (hs : Algebra.IsSeparable k⟮t⟯ F)
    (D : Derivation k F F) (hD : D t = 0) : D = 0 := by
  have key : ∀ x ∈ k⟮t⟯, D x = 0 := fun x hx => by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rwa [hx]
    | algebraMap a => exact D.map_algebraMap a
    | add x y _ _ a b => rw [map_add, a, b, add_zero]
    | inv x _ a => rw [D.leibniz_inv, a, smul_zero]
    | mul x y _ _ a b => rw [D.leibniz, a, b, smul_zero, smul_zero, add_zero]
  let E : Derivation k⟮t⟯ F F := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := fun c x => (D.leibniz c x).trans (by rw [key c c.2, smul_zero, add_zero]; rfl) }
    D.leibniz
  ext f
  have e := E.comp_aeval_eq f (minpoly k⟮t⟯ f)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at e
  exact e.resolve_left
    ((Algebra.IsSeparable.isSeparable k⟮t⟯ f).aeval_derivative_ne_zero (minpoly.aeval _ _))

theorem transcendental_of_order_one (P : Place k F) {u : F} (hu : P.ord u = 1) :
    Transcendental k u :=
  transcendental_iff_not_constant.2 (by
    rintro ⟨a, rfl⟩
    simp [P.ord_algebraMap] at hu)

theorem exists_residue_add_uniformizer_mul (P : Place k F) {f : F} (hf : P.1 f ≤ 1) :
    ∃ (a : k) (g : F), P.1 g ≤ 1 ∧ f = algebraMap k F a + P.u * g :=
  ⟨P.ev f, _, val_div_uniformizer_le_one P (P.valuation_sub_ev_lt_one hf),
    by rw [mul_div_cancel₀ _ (uniformizer_ne_zero P), add_sub_cancel]⟩

end LocalGenerators

-- Project 11 · P.M71027 · lines 10–231
section PlaceFibers

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [HasParameter k F] [Field k'] [IsAlgClosed k'] [Field E] [Algebra k' E] [HasParameter k' E]
  [Field k''] [IsAlgClosed k''] [Field G] [Algebra k'' G] [HasParameter k'' G]

omit [HasParameter k F] [HasParameter k' E] in
theorem map_transcendental (m : FunctionFieldMorphism k F k' E) {t : F} (h : Transcendental k t) :
    Transcendental k' (m.φ t) :=
  transcendental_iff_not_constant.2 fun ⟨a, ha⟩ =>
    transcendental_iff_not_constant.1 h
      ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [HasParameter k F] in
theorem transcendental_ne_zero {t : F} (h : Transcendental k t) : t ≠ 0 :=
  fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [HasParameter k F] [IsAlgClosed k'] [HasParameter k' E] in
theorem adjoin_map_toSubfield_eq_map (m : FunctionFieldMorphism k F k' E) (t : F) :
    k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp,
    show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from funext m.comm,
    m.σ.surjective.range_comp]

omit [IsAlgClosed k] [HasParameter k F] [IsAlgClosed k'] [HasParameter k' E] in
theorem finrank_map_subfield_eq_mul_degree (m : FunctionFieldMorphism k F k' E) (A : Subfield F) :
    finrank (A.map m.φ) E = finrank A F * m.degree := by
  rw [FunctionFieldMorphism.degree, m.φ.fieldRange_eq_map,
    ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem over_induced_place (m : FunctionFieldMorphism k F k' E) (Q : Place k' E) :
    m.Over Q (m.placeMap Q) := by
  obtain ⟨t, ht, -⟩ := HasParameter.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := k) (Q.1.valuationSubring.comap m.φ)
    (fun z => by
      have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
      have a := Q.valuation_sub_ev_lt_one (w t)
      have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
      rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
        fun e => transcendental_iff_not_constant.1 (map_transcendental m ht)
          ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
      exact a.not_ge b)
    fun a => (Q.ord_nonneg_iff_val_le_one _).1 (by rw [m.comm, Q.ord_algebraMap])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem exists_transcendental_unique_zero (P : Place k F) :
    ∃ t : F, Transcendental k t ∧ ∀ R : Place k F, 0 < R.ord t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := HasParameter.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := exists_div_of_single_pole_functions P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ riemannRochSpace (n • point P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : Place k F, 0 < R.ord s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (mem_riemann_roch_iff_neg_le_order (transcendental_ne_zero s2)).1 s1 R
    rw [← zpow_neg_one, R.ord_zpow] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := exists_place_valuation_sub_constant_lt_one i 0
  rw [map_zero, sub_zero, ← R'.ord_pos_iff_val_lt_one (transcendental_ne_zero i)] at h
  rwa [e, ← k R' h]

theorem FunctionFieldMorphism.finite_range_extension (m : FunctionFieldMorphism k F k' E) :
    FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := HasParameter.ex (k := k) (F := F)
  have := finite_dimensional_over_parameter (map_transcendental m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [adjoin_map_toSubfield_eq_map, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem FunctionFieldMorphism.degree_pos (m : FunctionFieldMorphism k F k' E) : 0 < m.degree :=
  have := m.finite_range_extension; finrank_pos

omit [IsAlgClosed k] [HasParameter k F] [IsAlgClosed k'] [HasParameter k' E] [IsAlgClosed k''] [HasParameter k'' G] in
theorem FunctionFieldMorphism.degree_comp (n : FunctionFieldMorphism k' E k'' G)
    (m : FunctionFieldMorphism k F k' E) : (n.comp m).degree = n.degree * m.degree := by
  rw [mul_comm, FunctionFieldMorphism.degree,
    ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_map_subfield_eq_mul_degree n _

omit [IsAlgClosed k] [HasParameter k F] [IsAlgClosed k'] [HasParameter k' E] in
theorem FunctionFieldMorphism.degree_eq_one_iff_surjective (m : FunctionFieldMorphism k F k' E) :
    m.degree = 1 ↔ Function.Surjective m.φ := by
  rw [FunctionFieldMorphism.degree, ← Subfield.relfinrank_top_right,
    Subfield.relfinrank_eq_one_iff, top_le_iff, RingHom.fieldRange_eq_top_iff]

theorem FunctionFieldMorphism.over_iff_image_eq (m : FunctionFieldMorphism k F k' E)
    (Q : Place k' E) (P : Place k F) : m.Over Q P ↔ m.placeMap Q = P :=
  ⟨fun h => Place.eq_of_valuation_subring_le fun f hf =>
      (h f).1 ((over_induced_place m Q f).2 hf),
    fun h => h ▸ over_induced_place m Q⟩

theorem FunctionFieldMorphism.image_eq_of_preserves_regularity (m : FunctionFieldMorphism k F k' E)
    {Q : Place k' E} {P : Place k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) :
    m.placeMap Q = P :=
  (Place.eq_of_valuation_subring_le fun f hf => (over_induced_place m Q f).1 (h f hf)).symm

theorem FunctionFieldMorphism.ramification_index_pos (m : FunctionFieldMorphism k F k' E)
    (Q : Place k' E) : 0 < m.e Q := by
  have h := (m.placeMap Q).uniformizer_spec
  by_contra! c
  have := (Place.ord_nonneg_iff_val_le_one _ _).2
    ((over_induced_place m Q ((m.placeMap Q).u ^ (-1 : ℤ))).1
      ((Q.ord_nonneg_iff_val_le_one _).1 (by
        rw [map_zpow₀, Q.ord_zpow]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [Place.ord_zpow, h.2.1] at this
  omega

theorem FunctionFieldMorphism.ord_map (m : FunctionFieldMorphism k F k' E) (Q : Place k' E)
    (f : F) : Q.ord (m.φ f) = m.e Q * (m.placeMap Q).ord f := by
  rcases eq_or_ne f 0 with rfl | hfNeZero
  · simp [Place.ord]
  obtain ⟨-, u1, u0⟩ := (m.placeMap Q).uniformizer_spec
  have z := zpow_ne_zero (-(m.placeMap Q).ord f) u0
  have k : ∀ n : ℤ,
      0 ≤ Q.ord (m.φ ((f * (m.placeMap Q).u ^ (-(m.placeMap Q).ord f)) ^ n)) := fun n =>
    (Q.ord_nonneg_iff_val_le_one _).2 ((over_induced_place m Q _).2
      ((Place.ord_nonneg_iff_val_le_one _ _).1 (by
        rw [Place.ord_zpow, Place.ord_mul _ hfNeZero z, Place.ord_zpow, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.ord_zpow, map_mul,
    Q.ord_mul ((_root_.map_ne_zero _).2 hfNeZero) ((_root_.map_ne_zero _).2 z), map_zpow₀, Q.ord_zpow] at a b
  rw [FunctionFieldMorphism.e]
  linarith

theorem valuation_map_lt_one_iff (m : FunctionFieldMorphism k F k' E) (Q : Place k' E) (f : F) :
    Q.1 (m.φ f) < 1 ↔ (m.placeMap Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | hfNeZero
  · simp
  rw [← Q.ord_pos_iff_val_lt_one ((_root_.map_ne_zero _).2 hfNeZero),
    ← Place.ord_pos_iff_val_lt_one _ hfNeZero, m.ord_map,
    mul_pos_iff_of_pos_left (m.ramification_index_pos Q)]

theorem FunctionFieldMorphism.ev_map (m : FunctionFieldMorphism k F k' E) (Q : Place k' E)
    (f : F) : Q.ev (m.φ f) = m.σ ((m.placeMap Q).ev f) := by
  rcases le_or_gt ((m.placeMap Q).1 f) 1 with h | h
  · refine Q.ev_eq_of_residue ?_
    rw [← m.comm, ← map_sub, valuation_map_lt_one_iff]
    exact Place.valuation_sub_ev_lt_one _ h
  · rw [Place.ev_eq_zero_of_one_lt _ h, map_zero,
      Q.ev_eq_zero_of_one_lt (not_le.1 fun c => h.not_ge ((over_induced_place m Q f).1 c))]

theorem FunctionFieldMorphism.comp_image_and_ramification_index
    (n : FunctionFieldMorphism k' E k'' G) (m : FunctionFieldMorphism k F k' E)
    (Q : Place k'' G) :
    (n.comp m).placeMap Q = m.placeMap (n.placeMap Q) ∧
      (n.comp m).e Q = n.e Q * m.e (n.placeMap Q) := by
  have h : (n.comp m).placeMap Q = m.placeMap (n.placeMap Q) :=
    ((n.comp m).over_iff_image_eq _ _).1 fun f =>
      (over_induced_place n Q _).trans (over_induced_place m _ f)
  exact ⟨h, by rw [FunctionFieldMorphism.e, h]; exact n.ord_map Q _⟩

theorem FunctionFieldMorphism.one_image (P : Place k F) :
    (1 : FunctionFieldMorphism k F k F).placeMap P = P :=
  FunctionFieldMorphism.image_eq_of_preserves_regularity _ fun _ h => h

theorem FunctionFieldMorphism.induced_place_surjective (m : FunctionFieldMorphism k F k' E) :
    Function.Surjective m.placeMap := fun P => by
  obtain ⟨t, ht, h⟩ := exists_transcendental_unique_zero P
  obtain ⟨Q, hQ⟩ := exists_place_valuation_sub_constant_lt_one (map_transcendental m ht) 0
  rw [map_zero, sub_zero, valuation_map_lt_one_iff] at hQ
  exact ⟨Q, (h _).1 ((Place.ord_pos_iff_val_lt_one _ (transcendental_ne_zero ht)).2 hQ)⟩

theorem FunctionFieldMorphism.finite_preimage (m : FunctionFieldMorphism k F k' E)
    (P : Place k F) : {Q | m.placeMap Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := exists_transcendental_unique_zero P
  exact (finite_valuation_ne_one (transcendental_ne_zero (map_transcendental m ht))).subset
    fun Q hQ => ((valuation_map_lt_one_iff m Q t).2
      ((Place.ord_pos_iff_val_lt_one _ (transcendental_ne_zero ht)).1 ((h _).2 hQ))).ne

theorem finsum_fiber_eq_finset_sum {A : Type} [AddCommMonoid A]
    (m : FunctionFieldMorphism k F k' E) (P : Place k F) (f : Place k' E → A) :
    ∑ᶠ (Q) (_ : m.placeMap Q = P), f Q = ∑ Q ∈ (m.finite_preimage P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.finite_preimage P)

theorem pull_place_eq_sum_fiber (m : FunctionFieldMorphism k F k' E) (P : Place k F) :
    m.pull (point P) = ∑ Q ∈ (m.finite_preimage P).toFinset, m.e Q • point Q := by
  rw [FunctionFieldMorphism.pull, Finsupp.linearCombination_single, one_smul,
    finsum_fiber_eq_finset_sum]

open Classical in
theorem pull_place_apply (m : FunctionFieldMorphism k F k' E) (P : Place k F) (Q : Place k' E) :
    m.pull (point P) Q = if m.placeMap Q = P then m.e Q else 0 := by
  simp [pull_place_eq_sum_fiber, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem FunctionFieldMorphism.finsum_ramification_eq_degree
    (m : FunctionFieldMorphism k F k' E) (P : Place k F) :
    ∑ᶠ (Q) (_ : m.placeMap Q = P), m.e Q = m.degree := by
  classical
  obtain ⟨t, ht, h⟩ := exists_transcendental_unique_zero P
  have p := (h P).2 rfl
  have a : (principalDivisor k t)⁺ = P.ord t • point P := Finsupp.ext fun R => by
    change (principalDivisor k t R)⁺ = _
    rw [principal_divisor_apply, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (principalDivisor k' (m.φ t))⁺ = P.ord t • m.pull (point P) := Finsupp.ext fun Q => by
    change (principalDivisor k' (m.φ t) Q)⁺ = _
    rw [principal_divisor_apply, m.ord_map, Finsupp.smul_apply, pull_place_apply]
    have := m.ramification_index_pos Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := degree_zero_divisor_eq_finrank ht
  have d := degree_zero_divisor_eq_finrank (map_transcendental m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl,
    adjoin_map_toSubfield_eq_map, finrank_map_subfield_eq_mul_degree, Nat.cast_mul,
    show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, pull_place_eq_sum_fiber] at d
  rw [finsum_fiber_eq_finset_sum]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem FunctionFieldMorphism.IsUnramified.card {m : FunctionFieldMorphism k F k' E}
    (h : m.IsUnramified) (P : Place k F) : {Q | m.placeMap Q = P}.ncard = m.degree := by
  have := m.finsum_ramification_eq_degree P
  rw [finsum_fiber_eq_finset_sum, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.finite_preimage P)]
  simpa using this

theorem FunctionFieldMorphism.pull_apply (m : FunctionFieldMorphism k F k' E) (D : Divisor k F)
    (Q : Place k' E) : m.pull D Q = m.e Q * D (m.placeMap Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
      pull_place_apply]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem FunctionFieldMorphism.map_mem_riemann_roch_pull_iff
    (m : FunctionFieldMorphism k F k' E) (D : Divisor k F) (f : F) :
    m.φ f ∈ riemannRochSpace (m.pull D) ↔ f ∈ riemannRochSpace D := by
  rcases eq_or_ne f 0 with rfl | hfNeZero
  · simp
  simp only [mem_riemann_roch_iff_neg_le_order hfNeZero,
    mem_riemann_roch_iff_neg_le_order ((map_ne_zero m.φ).2 hfNeZero), m.pull_apply, m.ord_map,
    ← mul_neg, mul_le_mul_iff_right₀ (m.ramification_index_pos _)]
  exact ⟨fun h => m.induced_place_surjective.forall.2 h, fun h Q => h _⟩

theorem FunctionFieldMorphism.push_pull_eq_degree_smul
    (m : FunctionFieldMorphism k F k' E) (D : Divisor k F) : m.push (m.pull D) = m.degree • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm,
      pull_place_eq_sum_fiber, map_sum, ← natCast_zsmul, ← m.finsum_ramification_eq_degree P,
      finsum_fiber_eq_finset_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [FunctionFieldMorphism.push]

omit [IsAlgClosed k'] [HasParameter k' E] in
theorem FunctionFieldMorphism.degree_push (m : FunctionFieldMorphism k F k' E)
    (D : Divisor k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;>
    simp_all [FunctionFieldMorphism.push, Finsupp.mapDomain_add]

theorem FunctionFieldMorphism.degree_pull (m : FunctionFieldMorphism k F k' E) (D : Divisor k F) :
    (m.pull D).degree = m.degree * D.degree := by
  rw [← m.degree_push, m.push_pull_eq_degree_smul, map_nsmul, nsmul_eq_mul]

end PlaceFibers

-- Project 11 · P.M24245 · lines 10–300
section NormOrders

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [HasParameter k F] [Field k'] [IsAlgClosed k'] [Field E] [Algebra k' E] [HasParameter k' E]
  [Field k''] [IsAlgClosed k''] [Field G] [Algebra k'' G] [HasParameter k'' G]

omit [HasParameter k F] in
theorem val_coeff_mul_pow_le_of_eval_le (P : Place k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) :
    P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
    coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : FunctionFieldMorphism k F k' E) {P : Place k F}

omit [IsAlgClosed k] [HasParameter k F] [IsAlgClosed k'] [HasParameter k' E] in
theorem finrank_induced_algebra_eq_degree : letI := m.φ.toAlgebra; finrank F E = m.degree := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem finite_dimensional_induced_algebra :
    letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (finrank_induced_algebra_eq_degree m ▸ m.degree_pos)

omit [IsAlgClosed k] [HasParameter k F] [IsAlgClosed k'] [HasParameter k' E] in
theorem norm_mul (f g : E) : m.norm (f * g) = m.norm f * m.norm g := map_mul _ f g

theorem norm_ne_zero {f : E} (h : f ≠ 0) : m.norm f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  exact Algebra.norm_ne_zero_iff.2 h

theorem val_lt_one_of_map_lt_one {Q : Place k' E} {a : F} (h : Q.1 (m.φ a) < 1) :
    (m.placeMap Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← Place.ord_pos_iff_val_lt_one _ ((_root_.map_ne_zero _).2 a0), m.ord_map] at h
  exact (Place.ord_pos_iff_val_lt_one _ a0).1 ((mul_pos_iff_of_pos_left
    (m.ramification_index_pos Q)).1 h)

theorem norm_integral_and_lt_one_of_fiber {f : E} (hf : ∀ Q, m.placeMap Q = P → Q.1 f ≤ 1) :
    P.1 (m.norm f) ≤ 1 ∧ ∀ Q, m.placeMap Q = P → Q.1 f < 1 → P.1 (m.norm f) < 1 := by
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a :=
      ⟨⟨algebraMap k F (m.σ.symm a), (P.ord_nonneg_iff_val_le_one _).1 (P.ord_algebraMap _).ge⟩,
        (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (isIntegral_of_valuation_bounds A
    (fun Q h => hf Q (m.image_eq_of_preserves_regularity fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.ord_nonneg_iff_val_le_one _).1
        (zero_le_one.trans P.uniformizer_spec.2.1.ge)⟩, rfl⟩,
      transcendental_iff_not_constant.2 fun ⟨a, ha⟩ => by
        obtain ⟨Q, rfl⟩ := m.induced_place_surjective P
        exact (m.ramification_index_pos Q).ne
          ((Q.ord_algebraMap a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.norm f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [FunctionFieldMorphism.norm, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ val_lt_one_of_map_lt_one m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.over_iff_image_eq Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem val_norm_eq_one_of_fiber {f : E} (hf : ∀ Q, m.placeMap Q = P → Q.1 f = 1) :
    P.1 (m.norm f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.induced_place_surjective P
  have hfNeZero : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.norm f) * P.1 (m.norm f⁻¹) = 1 := by
    rw [← map_mul, ← norm_mul, mul_inv_cancel₀ hfNeZero, FunctionFieldMorphism.norm, map_one,
      map_one]
  exact (norm_integral_and_lt_one_of_fiber m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (norm_integral_and_lt_one_of_fiber m fun Q h => by simp [hf Q h]).1))

theorem sum_ramification_eq_degree (P : Place k F) :
    ∑ Q ∈ (m.finite_preimage P).toFinset, m.e Q = m.degree :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.finite_preimage P)).symm.trans
    (m.finsum_ramification_eq_degree P)

theorem order_norm_eq_sum_fiber (P : Place k F) (f : E) :
    P.ord (m.norm f) = ∑ Q ∈ (m.finite_preimage P).toFinset, Q.ord f := by
  classical
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  rcases eq_or_ne f 0 with rfl | hfNeZero
  · simp [FunctionFieldMorphism.norm, Place.ord]
  set S := (m.finite_preimage P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.placeMap Q = P := (m.finite_preimage P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : Place k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.ord (m.norm (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.ord (m.norm (t Q)) ∧
      ∀ Q' ∈ S, Q'.ord (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [FunctionFieldMorphism.norm, Place.ord]
    | insert Q T h ih =>
      obtain ⟨i0, hi1, hi2⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [norm_mul, P.ord_mul (norm_ne_zero m n) (norm_ne_zero m i0), hi1, ← P.ord_zpow]
        exact congrArg (P.ord · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.ord_mul n i0, hi2 Q' h', Q'.ord_zpow, Place.ord, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.ord (m.norm f) = ∑ Q ∈ S, Q.ord f * P.ord (m.norm (t Q)) :=
    fun f hfNeZero => by
      obtain ⟨i0, hi1, hi2⟩ := pr (·.ord f) S subset_rfl
      have := val_norm_eq_one_of_fiber m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.ord f) fun Q h => by
        rw [map_div₀, Q.val_eq_exp_neg_ord hfNeZero, Q.val_eq_exp_neg_ord i0,
          hi2 Q (hS.2 h), Finset.sum_ite_eq', ite_eq_left (hS.2 h), div_self WithZero.exp_ne_zero]
      rw [← div_mul_cancel₀ f i0, norm_mul,
        P.ord_mul (norm_ne_zero m (div_ne_zero hfNeZero i0)) (norm_ne_zero m i0), hi1, Place.ord,
        this, div_mul_cancel₀ f i0]
      simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.uniformizer_spec.2.2)
  rw [show m.norm (m.φ P.u) = _ from Algebra.norm_algebraMap P.u,
    finrank_induced_algebra_eq_degree, ← zpow_natCast, P.ord_zpow, P.uniformizer_spec.2.1, mul_one,
    ← sum_ramification_eq_degree m P, Finset.sum_congr rfl fun Q h =>
      show Q.ord (m.φ P.u) * _ = m.e Q * P.ord (m.norm (t Q)) by
        rw [FunctionFieldMorphism.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.ord (m.norm (t Q)) := fun Q h =>
    (P.ord_pos_iff_val_lt_one (norm_ne_zero m (t0 Q h))).2 ((norm_integral_and_lt_one_of_fiber m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, ite_eq_left rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.ramification_index_pos Q).le (one Q h)).1 k
  rw [key f hfNeZero]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.ramification_index_pos Q).ne' ((this Q h).symm.trans (mul_one _).symm),
      mul_one]

theorem exists_monic_norm_residue_polynomial {f : E}
    (hf : ∀ Q, m.placeMap Q = P → Q.1 f ≤ 1) :
    ∃ χ : k[X], χ.Monic ∧ χ.natDegree = m.degree ∧
      (∀ c, χ.eval c = P.ev (m.norm (m.φ (algebraMap k F c) - f))) ∧
      ∀ c (n : ℕ), (∀ c', P.1 (m.norm (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
        WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.norm (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have hConstLe : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c =>
    (P.ord_nonneg_iff_val_le_one _).1 (P.ord_algebraMap _).ge
  obtain ⟨q, hLifts, hNatDeg, hMonic⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using val_coeff_mul_pow_le_of_eval_le P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (norm_integral_and_lt_one_of_fiber m fun Q h =>
          Q.1.map_sub_le ((Q.ord_nonneg_iff_val_le_one _).1 (Q.ord_algebraMap _).ge)
            (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.exists_residue_ring_hom
  have r : ∀ c, ρ ⟨_, hConstLe c⟩ = c := fun c => (hρ _).trans (P.ev_eq_of_residue (by simp))
  refine ⟨q.map ρ, hMonic.map ρ,
    by rw [hMonic.natDegree_map, hNatDeg, LinearMap.charpoly_natDegree, finrank_induced_algebra_eq_degree],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← hLifts]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, hConstLe c⟩).symm
  · have := val_coeff_mul_pow_le_of_eval_le P (p.comp (X + C (algebraMap k F c))) P.u
      (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, hConstLe c⟩)).map P.1.valuationSubring.subtype := by
      simp [map_comp, hLifts]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, hConstLe c⟩)).map ρ := by
      simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.uniformizer_spec.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.ev_eq_of_residue (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem ev_norm_prod_of_ramification_bound {f : E} (hf : ∀ Q, m.placeMap Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.placeMap Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.norm f)) = ∏ Q ∈ (m.finite_preimage P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, hValLt, hCoeffBound⟩ :=
    exists_monic_norm_residue_polynomial m (P := P) (f := -f) (by simpa using hf)
  set S := (m.finite_preimage P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.placeMap Q = P := (m.finite_preimage P).mem_toFinset
  have hCastToNatE : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q =>
    Int.toNat_of_nonneg (m.ramification_index_pos Q).le
  let c := fun Q : Place k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => hCoeffBound a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | hGammaNeZero
    · let _ := m.φ.toAlgebra
      have := finite_dimensional_induced_algebra m
      simp [z, FunctionFieldMorphism.norm]
    have hConstLe : ∀ (Q : Place k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.ord_nonneg_iff_val_le_one _).1 (Q.ord_algebraMap _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm,
        Q.val_eq_exp_neg_ord ((_root_.map_ne_zero m.φ).2 P.uniformizer_spec.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (hConstLe Q _)
    rw [P.val_eq_exp_neg_ord (norm_ne_zero m hGammaNeZero), WithZero.exp_le_exp, neg_le_neg_iff,
      order_norm_eq_sum_fiber, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [hCastToNatE, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp,
        ← Q.val_eq_exp_neg_ord hGammaNeZero, hg, map_add, ← e, m.comm (c Q), map_neg,
        RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.ord_nonneg_iff_val_le_one, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (hConstLe Q _))
        (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.ramification_index_pos Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((sum_ramification_eq_degree m P).symm.trans
        (Finset.sum_congr rfl fun Q _ => (hCastToNatE Q).symm)).le))
  rw [hValLt, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, hCastToNatE]

theorem ev_norm_eq_one_of_congr_one {f : E} (hf : ∀ Q, m.placeMap Q = P → Q.1 (f - 1) < 1) :
    P.ev (m.norm f) = 1 := by
  obtain ⟨χ, c1, -, hValLt, -⟩ := exists_monic_norm_residue_polynomial m (P := P) (f := 1 - f)
    fun Q h => (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := hValLt 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := val_norm_eq_one_of_fiber m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.ev_eq_zero_iff_lt_one u.le).1 ((hValLt a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem FunctionFieldMorphism.push_principal_divisor_eq_div_norm
    (m : FunctionFieldMorphism k F k' E) (f : E) :
    m.push (principalDivisor k' f) = principalDivisor k (m.norm f) := by
  classical
  ext P
  rw [principal_divisor_apply, order_norm_eq_sum_fiber, FunctionFieldMorphism.push,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← principal_divisor_apply]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem FunctionFieldMorphism.norm_regular_and_ev_eq_prod
    (m : FunctionFieldMorphism k F k' E) (P : Place k F) {f : E}
    (hf : ∀ Q, m.placeMap Q = P → Q.1 f ≤ 1) :
    P.1 (m.norm f) ≤ 1 ∧
      m.σ (P.ev (m.norm f)) = ∏ᶠ (Q) (_ : m.placeMap Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(norm_integral_and_lt_one_of_fiber m hf).1,
    Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.finite_preimage P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.finite_preimage P).toFinset ↔ m.placeMap Q = P :=
    (m.finite_preimage P).mem_toFinset
  by_cases z : ∃ Q, m.placeMap Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.ev_eq_zero_iff_lt_one (norm_integral_and_lt_one_of_fiber m hf).1).2
        ((norm_integral_and_lt_one_of_fiber m hf).2 Q a ((Q.ev_eq_zero_iff_lt_one (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.ramification_index_pos Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.finite_preimage P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.placeMap Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.ramification_index_pos Q
  have g2 : ∀ Q, m.placeMap Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.induced_place_surjective P
  have hGammaNeZero : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have hRatioSubOneLtOne : ∀ Q, m.placeMap Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one hGammaNeZero, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.valuation_sub_ev_lt_one (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f hGammaNeZero, norm_mul,
    P.ev_mul (norm_integral_and_lt_one_of_fiber m fun Q h => by simpa [g2 Q h] using hf Q h).1
      (val_norm_eq_one_of_fiber m g2).le,
    ev_norm_eq_one_of_congr_one m hRatioSubOneLtOne, one_mul,
    ev_norm_prod_of_ramification_bound m (fun Q h => (g2 Q h).le)
      fun Q h => by rw [Q.ev_eq_of_residue (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f hGammaNeZero]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.ev_eq_of_residue (g1 Q (hS.1 h))]

end NormOrders

-- Project 11 · P.M83132 · lines 10–208
section TraceResidues

variable {k F k' E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]
  [Field k'] [IsAlgClosed k'] [Field E] [Algebra k' E] [HasParameter k' E]

theorem exists_linear_extension_vanishing {K A V : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] (g : A →ₗ[K] V) (l : A →ₗ[K] K) (S : Submodule K V)
    (h : ∀ a, g a ∈ S → l a = 0) : ∃ ω : V →ₗ[K] K, (∀ a, ω (g a) = l a) ∧ ∀ s ∈ S, ω s = 0 := by
  obtain ⟨φ, hφ⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (S.mkQ ∘ₗ g)).ge
    ((Submodule.mem_dualAnnihilator l).2 fun a ha => h a ((Submodule.Quotient.mk_eq_zero S).1 ha))
  exact ⟨φ ∘ₗ S.mkQ, fun a => LinearMap.congr_fun hφ a, fun s hs => by
    simp [(Submodule.Quotient.mk_eq_zero S).2 hs]⟩

theorem nextCoeff_map_of_monic {A B : Type} [CommRing A] [CommRing B] [Nontrivial B] (f : A →+* B)
    {q : A[X]} (h : q.Monic) : (q.map f).nextCoeff = f q.nextCoeff := by
  rw [nextCoeff, nextCoeff, h.natDegree_map]
  split_ifs <;> simp

theorem exists_trace_with_residue_formula (m : FunctionFieldMorphism k F k' E) :
    ∃ T : E →+ F, (∀ a x, T (m.φ a * x) = a * T x) ∧
      ∀ (p : Place k F) (y : E), (∀ Q, m.placeMap Q = p → Q.1 y ≤ 1) →
        p.1 (T y) ≤ 1 ∧ m.σ (p.ev (T y)) =
          ∑ Q ∈ (m.finite_preimage p).toFinset, (m.e Q : k') * Q.ev y := by
  classical
  let _ := m.φ.toAlgebra
  have := m.finite_range_extension
  have : Module.Finite F E := Module.Finite.of_equiv_equiv (A₁ := m.φ.fieldRange) (B₁ := E)
    m.φ.rangeRestrictFieldEquiv.symm (RingEquiv.refl E) (RingHom.ext fun x =>
      congrArg Subtype.val (m.φ.rangeRestrictFieldEquiv.apply_symm_apply x))
  refine ⟨(Algebra.trace F E).toAddMonoidHom, fun a x => (Algebra.trace F E).map_smul a x,
    fun p y hy => ?_⟩
  let χ := LinearMap.charpoly (Algebra.lmul F E y)
  have ev : ∀ c : k, p.1 (χ.eval (algebraMap k F c)) ≤ 1 ∧ m.σ (p.ev (χ.eval (algebraMap k F c))) =
      ∏ Q ∈ (m.finite_preimage p).toFinset, (m.σ c - Q.ev y) ^ (m.e Q).toNat := fun c => by
    have e : χ.eval (algebraMap k F c) = m.norm (algebraMap k' E (m.σ c) - y) := by
      rw [LinearMap.eval_charpoly, ← m.comm, FunctionFieldMorphism.norm, Algebra.norm_apply,
        map_sub (Algebra.lmul F E)]
      exact congrArg (fun f => LinearMap.det (f - Algebra.lmul F E y))
        ((Algebra.lmul F E).commutes _).symm
    have c1 : ∀ (Q : Place k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.ord_nonneg_iff_val_le_one _).1 (Q.ord_algebraMap a).ge
    obtain ⟨h₁, h₂⟩ := m.norm_regular_and_ev_eq_prod p (f := algebraMap k' E (m.σ c) - y)
      fun Q hQ => Q.1.map_sub_le (c1 Q _) (hy Q hQ)
    rw [e, h₂]
    erw [finprod_mem_eq_finite_toFinset_prod _ (m.finite_preimage p)]
    refine ⟨h₁, Finset.prod_congr rfl fun Q hQ => ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (m.ramification_index_pos Q).le,
      Q.ev_eq_of_residue (a := m.σ c - Q.ev y) (by
        rw [map_sub (algebraMap k' E), sub_sub_sub_cancel_left, Q.1.map_sub_swap]
        exact Q.valuation_sub_ev_lt_one (hy Q ((m.finite_preimage p).mem_toFinset.1 hQ)))]
  have cs : ∀ c : k, C (algebraMap k F c) ∈ lifts p.1.valuationSubring.subtype := fun c =>
    C_mem_lifts p.1.valuationSubring.subtype
      ⟨_, (p.ord_nonneg_iff_val_le_one _).1 (p.ord_algebraMap c).ge⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (χ.natDegree + 1)
  have li : χ ∈ lifts p.1.valuationSubring.subtype := by
    rw [Lagrange.eq_interpolate (s := s) (v := algebraMap k F) (f := χ)
        (algebraMap k F).injective.injOn (degree_le_natDegree.trans_lt (by
          rw [hs]; exact_mod_cast Nat.lt_succ_self _)), Lagrange.interpolate_apply]
    refine sum_mem fun i _ => mul_mem (C_mem_lifts p.1.valuationSubring.subtype ⟨_, (ev i).1⟩)
      (prod_mem fun j _ => ?_)
    rw [Lagrange.basisDivisor, ← map_sub, ← map_inv₀, sub_eq_add_neg X, ← map_neg, ← map_neg]
    exact mul_mem (cs _) (add_mem (X_mem_lifts _) (cs _))
  obtain ⟨q, q₁, -, q₂⟩ := lifts_and_natDegree_eq_and_monic li (LinearMap.charpoly_monic _)
  obtain ⟨φ, hφ⟩ := p.exists_residue_ring_hom
  have e₁ : Algebra.trace F E y = -(q.nextCoeff : F) := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace F (Module.Free.chooseBasis F E),
      Matrix.trace_eq_neg_charpoly_nextCoeff, ← LinearMap.charpoly_def]
    exact congrArg _ ((congrArg _ q₁.symm).trans (nextCoeff_map_of_monic _ q₂))
  have e₂ : q.map ((m.σ : k →+* k').comp φ) =
      ∏ Q ∈ (m.finite_preimage p).toFinset, (X - C (Q.ev y)) ^ (m.e Q).toNat :=
    Polynomial.funext fun c => by
      obtain ⟨c, rfl⟩ := m.σ.surjective c
      let c' : p.1.valuationSubring :=
        ⟨algebraMap k F c, (p.ord_nonneg_iff_val_le_one _).1 (p.ord_algebraMap c).ge⟩
      have z : ((m.σ : k →+* k').comp φ) c' = m.σ c :=
        congrArg m.σ ((hφ _).trans (p.ev_eq_of_residue (by simp [c'])))
      have z' : ((q.eval c' : p.1.valuationSubring) : F) = χ.eval (algebraMap k F c) := by
        rw [← q₁]
        exact (eval_map_apply p.1.valuationSubring.subtype c').symm
      rw [← z, eval_map_apply, z, RingHom.comp_apply, hφ, z', RingHom.coe_coe, (ev c).2]
      simp [eval_prod]
  have e₃ := congrArg nextCoeff e₂
  rw [nextCoeff_map_of_monic _ q₂, Monic.nextCoeff_prod _ _ fun Q _ => (monic_X_sub_C _).pow _] at e₃
  change p.1 (Algebra.trace F E y) ≤ 1 ∧ m.σ (p.ev (Algebra.trace F E y)) = _
  refine ⟨by rw [e₁, Valuation.map_neg]; exact q.nextCoeff.2, ?_⟩
  rw [e₁, ← NegMemClass.coe_neg, ← hφ, map_neg, map_neg]
  refine (congrArg _ e₃).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [(monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, smul_neg, neg_neg, nsmul_eq_mul,
    ← Int.cast_natCast, Int.toNat_of_nonneg (m.ramification_index_pos Q).le]

theorem exists_differential_pull_add_ramification [CharZero k']
    (m : FunctionFieldMorphism k F k' E) {functional : (Place k F → F) →ₗ[k] k}
    {W₀ : Divisor k F} (h : IsDifferentialWithDivisor functional W₀) {W : Divisor k' E}
    (hW : ∀ Q, W Q = m.e Q * W₀ (m.placeMap Q) + (m.e Q - 1)) :
    ∃ ω, IsDifferentialWithDivisor ω W := by
  classical
  obtain ⟨T, T₁, T₂⟩ := exists_trace_with_residue_formula m
  have v₁ : ∀ (Q : Place k' E) (x : E),
      Q.1 (m.φ ((m.placeMap Q).u ^ (W₀ (m.placeMap Q) + 1)) * x) =
        WithZero.exp (-(W Q + 1)) * Q.1 x := fun Q x => by
    rw [map_mul, Q.val_eq_exp_neg_ord ((_root_.map_ne_zero _).2
        (zpow_ne_zero _ (m.placeMap Q).uniformizer_spec.2.2)),
      m.ord_map, Place.ord_zpow, (m.placeMap Q).uniformizer_spec.2.1, hW]
    congr 3
    ring
  have v₂ : ∀ (p : Place k F) (x : E), p.1 (T (m.φ (p.u ^ (W₀ p + 1)) * x)) =
      WithZero.exp (-(W₀ p + 1)) * p.1 (T x) := fun p x => by
    rw [T₁, map_mul, p.val_eq_exp_neg_ord (zpow_ne_zero _ p.uniformizer_spec.2.2),
      Place.ord_zpow, p.uniformizer_spec.2.1, mul_one]
  have lt : ∀ (a : ℤ) (x : ℤᵐ⁰), WithZero.exp (-(a + 1)) * x < 1 ↔ x ≤ WithZero.exp a :=
    fun a x => by
      rw [WithZero.exp_neg, inv_mul_lt_iff₀ WithZero.exp_pos, mul_one, WithZero.exp_add,
        WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero]
  let g : (Place k F → E) →ₗ[k'] (Place k' E → E) := LinearMap.funLeft k' E m.placeMap
  let l : (Place k F → E) →ₗ[k'] k' :=
    { toFun := fun β => m.σ (functional fun p => T (β p))
      map_add' := fun a b => by
        rw [← map_add, ← map_add]
        exact congrArg _ (congrArg _ (_root_.funext fun p => T.map_add _ _))
      map_smul' := fun c a => by
        obtain ⟨c, rfl⟩ := m.σ.surjective c
        rw [RingHom.id_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← map_smul]
        refine congrArg _ (congrArg _ (_root_.funext fun p => ?_))
        rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, ← m.comm, T₁] }
  obtain ⟨ω, ω₁, ω₂⟩ := exists_linear_extension_vanishing g l (boundedAdeleSpace W) fun β hβ => by
    refine (_root_.map_eq_zero m.σ).2 ((h.kill W₀).2 le_rfl _ fun p => ?_)
    have s : ∀ Q, m.placeMap Q = p → Q.1 (m.φ (p.u ^ (W₀ p + 1)) * β p) < 1 := by
      rintro Q rfl
      rw [v₁, lt]
      exact hβ Q
    obtain ⟨a, b⟩ := T₂ p _ fun Q hQ => (s Q hQ).le
    rw [Finset.sum_eq_zero fun Q hQ => by
      have := s Q ((m.finite_preimage p).mem_toFinset.1 hQ)
      rw [(Q.ev_eq_zero_iff_lt_one this.le).2 this, mul_zero], _root_.map_eq_zero,
      p.ev_eq_zero_iff_lt_one a, v₂, lt] at b
    exact b
  refine ⟨ω, fun f => (ω₁ fun _ => f).trans ((congrArg m.σ (h.const (T f))).trans (map_zero _)),
    fun D => ⟨fun hD => ?_, fun hD α hα => ω₂ α fun Q =>
      (hα Q).trans (WithZero.exp_le_exp.2 (hD Q))⟩⟩
  intro P
  by_contra! c
  obtain ⟨x, hx⟩ := approx (m.finite_preimage (m.placeMap P)).toFinset 0
    fun Q => if Q = P then W P + 1 else W Q
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hx
  have x₁ : P.1 x = WithZero.exp (W P + 1) := (hx P rfl).trans (by rw [ite_eq_left rfl])
  have x₂ : ∀ Q ≠ P, m.placeMap Q = m.placeMap P → Q.1 x = WithZero.exp (W Q) := fun Q a b =>
    (hx Q b).trans (by rw [ite_eq_right a])
  have s₁ : P.1 (m.φ ((m.placeMap P).u ^ (W₀ (m.placeMap P) + 1)) * x) = 1 := by
    rw [v₁, x₁, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have s₂ : ∀ Q ≠ P, m.placeMap Q = m.placeMap P →
      Q.1 (m.φ ((m.placeMap P).u ^ (W₀ (m.placeMap P) + 1)) * x) < 1 := fun Q a b => by
    rw [← b, v₁, lt, x₂ Q a b]
  obtain ⟨a, b⟩ := T₂ (m.placeMap P) (m.φ ((m.placeMap P).u ^ (W₀ (m.placeMap P) + 1)) * x)
    fun Q hQ => by
      by_cases e : Q = P
      · rw [e]
        exact s₁.le
      · exact (s₂ Q e hQ).le
  rw [Finset.sum_eq_single P (fun Q hQ e => by
    have := s₂ Q e ((m.finite_preimage _).mem_toFinset.1 hQ)
    rw [(Q.ev_eq_zero_iff_lt_one this.le).2 this, mul_zero]) (by simp)] at b
  have t₁ : WithZero.exp (W₀ (m.placeMap P)) < (m.placeMap P).1 (T x) := by
    rw [← not_le, ← lt, ← v₂, ← Place.ev_eq_zero_iff_lt_one _ a]
    intro z
    rw [z, map_zero] at b
    exact mul_ne_zero (Int.cast_ne_zero.2 (m.ramification_index_pos P).ne')
      (mt (P.ev_eq_zero_iff_lt_one s₁.le).1 s₁.not_lt) b.symm
  have t₀ : T x ≠ 0 := fun z => by simp [z] at t₁
  have := (h.kill (W₀ + point (m.placeMap P))).1 (fun α hα => ?_) (m.placeMap P)
  · simp at this
  have c₁ : (m.placeMap P).1 (α (m.placeMap P) / T x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_le.trans_lt t₁)]
    refine (hα _).trans ?_
    rw [(m.placeMap P).val_eq_exp_neg_ord t₀, WithZero.exp_lt_exp] at t₁
    rw [(m.placeMap P).val_eq_exp_neg_ord t₀, WithZero.exp_le_exp]
    simpa using t₁
  have c₂ : ∀ Q, m.placeMap Q = m.placeMap P → Q.1 (m.φ (α (m.placeMap P) / T x) * x) ≤ Q.1 x :=
    fun Q hQ => by
      rw [map_mul]
      exact mul_le_of_le_one_left' (((m.over_iff_image_eq Q _).2 hQ _).2 c₁)
  generalize hz : m.φ (α (m.placeMap P) / T x) * x = z at c₂
  have e₁ : ω (g (Pi.single (m.placeMap P) z)) = 0 := by
    rw [← sub_add_cancel (g _) (Pi.single P z), map_add, ω₂, hD, zero_add]
    · intro Q
      by_cases e : Q = P
      · subst e
        rw [Pi.single_eq_same]
        exact (c₂ Q rfl).trans (x₁.trans_le (WithZero.exp_le_exp.2 c))
      · simp [e]
    · intro Q
      change Q.1 ((Pi.single (m.placeMap P) z : Place k F → E) (m.placeMap Q) -
        (Pi.single P z : Place k' E → E) Q) ≤ _
      by_cases e : Q = P
      · simp [e]
      by_cases e' : m.placeMap Q = m.placeMap P
      · rw [e', Pi.single_eq_same, Pi.single_eq_of_ne e, sub_zero]
        exact (c₂ Q e').trans (x₂ Q e e').le
      · simp [e, e']
  rw [ω₁] at e₁
  have e₂ : (fun p => T ((Pi.single (m.placeMap P) z : Place k F → E) p)) =
      Pi.single (m.placeMap P) (α (m.placeMap P)) := _root_.funext fun p => by
    by_cases e : p = m.placeMap P
    · rw [e, Pi.single_eq_same, Pi.single_eq_same, ← hz, T₁, div_mul_cancel₀ _ t₀]
    · simp [e]
  rw [← sub_add_cancel α (Pi.single (m.placeMap P) (α (m.placeMap P))), map_add, ← e₂,
    (_root_.map_eq_zero m.σ).1 e₁, add_zero, e₂]
  refine (h.kill W₀).2 le_rfl _ fun p => ?_
  by_cases e : p = m.placeMap P
  · simp [e]
  · simpa [e, Ne.symm e] using hα p

end TraceResidues

end MordellPlaneCurvesReading.FunctionField
