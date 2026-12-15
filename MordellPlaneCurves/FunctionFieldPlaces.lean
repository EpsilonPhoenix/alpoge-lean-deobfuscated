import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Valuation.LocalSubring
import MordellPlaneCurves.Basic

/-!
# Places and integrality over finite charts of a function field

Reading edition of project 11, `P.M64199` (lines 9–82), together with the supporting
place-separation, weak-approximation, valuation-ring correspondence, and degree-bound
infrastructure from `P.M01156`, `P.M03906`, and `P.M35733`.

Proves `FunctionFieldOverPlacesProp` (`function_field_over_places`): every finite place
`v` with `v(t) ≤ 1` lies over some `b : AlgebraicNumbers` with ramification index `e ≤ C.deg`,
each fiber `{v | ∃ e, C.Over v b e}` has `encard ≤ C.deg`, and elements integral at all finite
places are integral over `AlgebraicNumbers[t]`.
-/

noncomputable section

namespace MordellPlaneCurvesReading

open Module IntermediateField Polynomial WithZero

section Places

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

local notation "k" => AlgebraicNumbers

-- Project 11 · P.M01156 · lines 14–38
private lemma val_algebraMap_le_one (v : Place Ω) (a : k) :
    v.1 (algebraMap k Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (v.2.2 a ha).le

private lemma eq_of_sub_algebraMap_lt_one (v : Place Ω) {f : Ω} {a b : k}
    (ha : v.1 (f - algebraMap k Ω a) < 1) (hb : v.1 (f - algebraMap k Ω b) < 1) : a = b := by
  by_contra hab
  have h := v.1.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left, ← map_sub, v.2.2 _ (sub_ne_zero.2 hab)] at h
  exact h.false

private lemma val_aeval_le_one (v : Place Ω) {f : Ω} (hf : v.1 f ≤ 1) (q : k[X]) :
    v.1 (aeval f q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine v.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (val_algebraMap_le_one v _) (pow_le_one' hf _)

private lemma transcendental_of_ne_algebraMap {u : Ω}
    (h : ∀ a : k, algebraMap k Ω a ≠ u) : Transcendental k u := fun hu =>
  (minpoly.mem_range_of_degree_eq_one k u
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hu.isIntegral))).elim h

private lemma transcendental_of_val_ne_one (v : Place Ω) {u : Ω}
    (hu0 : u ≠ 0) (hu1 : v.1 u ≠ 1) : Transcendental k u :=
  transcendental_of_ne_algebraMap fun a ha =>
    hu1 (ha ▸ v.2.2 a fun ha0 => hu0 (by rw [← ha, ha0, map_zero]))

-- Project 11 · P.M01156 · lines 40–53
private lemma polynomial_fractionRing_of_transcendental {t : Ω} (ht : Transcendental k t) :
    ∃ (_ : Algebra k[X] k⟮t⟯) (_ : Algebra k[X] Ω)
      (_ : IsScalarTower k[X] k⟮t⟯ Ω) (_ : IsFractionRing k[X] k⟮t⟯),
      ∀ q, algebraMap k[X] Ω q = aeval t q := by
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra
  let _ : Algebra k[X] Ω := (aeval t).toRingHom.toAlgebra
  have he : ∀ q, algebraMap k⟮t⟯ Ω (algebraMap k[X] k⟮t⟯ q) = aeval t q := fun q =>
    (aeval_algebraMap_apply Ω (AdjoinSimple.gen k t) q).symm
  have : FaithfulSMul k[X] k⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab =>
    transcendental_iff_injective.1 ht (by rw [← he, ← he, hab])
  refine ⟨_, _, IsScalarTower.of_algebraMap_eq fun q => (he q).symm,
    IsFractionRing.of_field _ _ fun z => ?_, fun _ => rfl⟩
  obtain ⟨a, b, hz⟩ := (mem_adjoin_simple_iff k z.1).1 z.2
  exact ⟨a, b, (algebraMap k⟮t⟯ Ω).injective (by rw [map_div₀, he, he]; exact hz)⟩

-- Project 11 · P.M01156 · lines 94–171
private def uniformizer (v : Place Ω) : Ω :=
  (v.2.1 (WithZero.exp (-1))).choose

private lemma uniformizer_val (v : Place Ω) : v.1 (uniformizer v) = WithZero.exp (-1) :=
  (v.2.1 _).choose_spec

private lemma uniformizer_ne_zero (v : Place Ω) : uniformizer v ≠ 0 := fun h => by
  simpa [h] using (uniformizer_val v).symm

private lemma uniformizer_val_lt_one (v : Place Ω) : v.1 (uniformizer v) < 1 := by
  rw [uniformizer_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private lemma finiteDimensional_of_transcendental (C : CurveModel Ω) {u : Ω}
    (hu : Transcendental k u) : FiniteDimensional k⟮u⟯ Ω := by
  have := C.finite
  let e := RatFunc.algEquivOfTranscendental C.t C.transcendental
  let _ : Algebra (RatFunc k) Ω := ((algebraMap k⟮C.t⟯ Ω).comp e.toRingHom).toAlgebra
  have : FunctionField k Ω := Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl Ω)
    (RingHom.ext fun x => congrArg (algebraMap k⟮C.t⟯ Ω) (e.apply_symm_apply x))
  have : IsScalarTower k (RatFunc k) Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg (algebraMap k⟮C.t⟯ Ω) (e.commutes a)).symm
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hu

private lemma exists_sub_algebraMap_lt_one (C : CurveModel Ω) (v : Place Ω) {f : Ω}
    (hf : v.1 f ≤ 1) : ∃ a : k, v.1 (f - algebraMap k Ω a) < 1 := by
  have hu_tr : Transcendental k (uniformizer v) :=
    transcendental_of_val_ne_one v (uniformizer_ne_zero v) (uniformizer_val_lt_one v).ne
  obtain ⟨_, _, _, _, he⟩ := polynomial_fractionRing_of_transcendental hu_tr
  have := finiteDimensional_of_transcendental C hu_tr
  obtain ⟨Q, hQ0, hQ⟩ := (IsFractionRing.isAlgebraic_iff k[X] k⟮uniformizer v⟯ Ω).2
    (Algebra.IsAlgebraic.isAlgebraic f)
  have hu1 : v.1 (uniformizer v) < 1 := uniformizer_val_lt_one v
  obtain ⟨n, Q, h1, rfl⟩ := WfDvdMonoid.max_power_factor' hQ0 (x := Polynomial.C X)
    fun c => not_isUnit_X (isUnit_C.1 c)
  rw [map_mul, map_pow, aeval_C, he, aeval_X, mul_eq_zero, or_iff_right
    (pow_ne_zero _ (uniformizer_ne_zero v))] at hQ
  let g := Q.map (evalRingHom 0)
  have hg0 : g ≠ 0 := fun c => h1 ((C_dvd_iff_dvd_coeff _ _).2 fun i => X_dvd_iff.2 (by
    simpa [g, coeff_zero_eq_eval_zero] using congrArg (coeff · i) c))
  have h2 : v.1 (aeval f g) < 1 := by
    rw [← v.1.map_neg, ← zero_sub, ← hQ, aeval_eq_sum_range,
      aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), ← Finset.sum_sub_distrib]
    refine v.1.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_mul, he, coeff_map, coe_evalRingHom,
      ← coeff_zero_eq_eval_zero, ← aeval_C (uniformizer v), ← map_sub,
      ← eq_sub_of_add_eq (X_mul_divX_add _), map_mul, map_mul, map_mul, aeval_X, map_pow,
      mul_assoc]
    exact (mul_le_of_le_one_right'
      (mul_le_one' (val_aeval_le_one v hu1.le _) (pow_le_one' hf _))).trans_lt hu1
  by_contra! c
  rw [(IsAlgClosed.splits g).eq_prod_roots, map_mul, map_mul, aeval_C,
    v.2.2 _ (leadingCoeff_ne_zero.2 hg0), one_mul, map_multiset_prod, map_multiset_prod] at h2
  refine h2.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  simp only [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  simpa using c a

-- Project 11 · P.M03906 · lines 81–91
private noncomputable def residueEval (v : Place Ω) (f : Ω) : k :=
  open Classical in
  if h : ∃ a : k, v.1 (f - algebraMap k Ω a) < 1 then h.choose else 0

private lemma residueEval_eq_of_lt_one (v : Place Ω) {f : Ω} {a : k}
    (ha : v.1 (f - algebraMap k Ω a) < 1) : residueEval v f = a := by
  classical
  rw [residueEval]
  split_ifs with h
  · exact eq_of_sub_algebraMap_lt_one v h.choose_spec ha
  · exact absurd ⟨a, ha⟩ h

-- Project 11 · P.M01156 · lines 105–131
private lemma place_eq_of_val_le_one_imp {v₁ v₂ : Place Ω}
    (h : ∀ f, v₁.1 f ≤ 1 → v₂.1 f ≤ 1) : v₁ = v₂ := by
  have hu0 : uniformizer v₁ ≠ 0 := uniformizer_ne_zero v₁
  have hval : ∀ f ≠ 0, v₂.1 f = WithZero.exp (-log (v₁.1 f) * log (v₂.1 (uniformizer v₁))) :=
    fun f hf => by
      have h1 : v₁.1 (f * uniformizer v₁ ^ log (v₁.1 f)) = 1 := by
        rw [map_mul, map_zpow₀, uniformizer_val v₁, ← WithZero.exp_zsmul, smul_eq_mul,
          mul_neg_one, WithZero.exp_neg, WithZero.exp_log ((_root_.map_ne_zero _).2 hf),
          mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hf)]
      have h2 := h _ (by rw [map_inv₀, h1, inv_one])
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
        (mul_ne_zero hf (zpow_ne_zero _ hu0))))] at h2
      have h3 := (h _ h1.le).antisymm h2
      rw [map_mul, map_zpow₀] at h3
      rw [← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log ((_root_.map_ne_zero _).2 hu0), zpow_neg]
      exact eq_inv_of_mul_eq_one_left h3
  have h1 := hval (uniformizer v₂) (uniformizer_ne_zero v₂)
  rw [uniformizer_val v₂, WithZero.exp_inj] at h1
  have h2 : log (v₂.1 (uniformizer v₁)) ≤ 0 := by
    rw [log_le_iff_le_exp ((_root_.map_ne_zero _).2 hu0)]
    exact h _ (by rw [uniformizer_val v₁, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h3 : log (v₂.1 (uniformizer v₁)) = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h1.symm with e | e <;> omega
  refine Subtype.ext (Valuation.ext fun f => ?_)
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [hval f hf, h3, neg_mul_neg, mul_one, WithZero.exp_log ((_root_.map_ne_zero _).2 hf)]

-- Project 11 · P.M35733 · lines 39–133
private lemma divisor_nonneg_induction {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) :
    p D := by
  classical
  have hDdeg : 0 ≤ D.degree := Finset.sum_nonneg fun x _ => hD x
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hDdeg
  clear hDdeg
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x
        (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have hk : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e; simp; omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ hk (ih (D := D - Finsupp.single x 1) hk
      (by rw [map_sub, hN, Finsupp.degree_single]; omega))

private lemma exists_val_eq_one_lt_one (S : Finset (Place Ω))
    {v₁ v₂ : Place Ω} (hv : v₁ ≠ v₂) :
    ∃ b : Ω, v₁.1 b = 1 ∧ v₂.1 b < 1 ∧ ∀ w ∈ S, w.1 b ≤ 1 := by
  classical
  obtain ⟨a, ha1, ha2⟩ : ∃ a, v₁.1 a ≤ 1 ∧ 1 < v₂.1 a := by
    by_contra! e
    exact hv (place_eq_of_val_le_one_imp e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert v₁ S).image fun w => residueEval w a)
  have hgt : ∀ w : Place Ω, 1 < w.1 a → 1 < w.1 (a - algebraMap k Ω c) := fun w hw => by
    rwa [w.1.map_sub_eq_of_lt_left ((val_algebraMap_le_one w c).trans_lt hw)]
  have heq : ∀ w ∈ insert v₁ S, w.1 a ≤ 1 → w.1 (a - algebraMap k Ω c) = 1 := fun w hw hwa =>
    le_antisymm (w.1.map_sub_le hwa (val_algebraMap_le_one w c)) (not_lt.1 fun hlt =>
      hc (Finset.mem_image.2 ⟨w, hw, residueEval_eq_of_lt_one w hlt⟩))
  refine ⟨(a - algebraMap k Ω c)⁻¹, by rw [map_inv₀, heq v₁ (by simp) ha1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hgt v₂ ha2), fun w hw => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (w.1 a) 1 with hwa | hwa
  · exact (heq w (by simp [hw]) hwa).ge
  · exact (hgt w hwa).le

private lemma lt_one_iff_le_exp_neg_one {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

private lemma weak_approx (S : Finset (Place Ω)) (v : Place Ω)
    (n : Place Ω → ℤ) : ∃ z : Ω, v.1 z = exp (n v) ∧ ∀ w ∈ S, w.1 z ≤ exp (n w) := by
  classical
  have hu0 : uniformizer v ^ (-n v) ≠ 0 :=
    zpow_ne_zero _ (uniformizer_ne_zero v)
  have hk : ∀ w : Place Ω, ∃ b : Ω, v.1 b = 1 ∧
      w.1 (uniformizer v ^ (-n v) * b) ≤ exp (n w) ∧ ∀ r ∈ S, r.1 b ≤ 1 := by
    intro w
    by_cases hvw : v = w
    · refine ⟨1, map_one _, ?_, fun _ _ => (map_one _).le⟩
      rw [← hvw, mul_one, map_zpow₀, uniformizer_val v, ← exp_zsmul]
      simp
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_val_eq_one_lt_one S hvw
    refine ⟨b ^ (log (w.1 (uniformizer v ^ (-n v))) - n w).toNat, by rw [map_pow, hb1, one_pow],
      ?_, fun r hr => by rw [map_pow]; exact pow_le_one' (hb3 r hr) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero w.1).2 hu0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (lt_one_iff_le_exp_neg_one.1 hb2) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b hb1 hb2 hb3 using hk
  refine ⟨uniformizer v ^ (-n v) * ∏ w ∈ S, b w, ?_, fun w hw => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun w _ => hb1 w, map_zpow₀, uniformizer_val v,
      ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hw, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one fun r _ => hb3 r w hw)).trans (hb2 w)

-- Project 11 · P.M35733 · lines 134–212
private lemma exists_linear_indep_approx (S : Finset (Place Ω))
    {E : Place Ω →₀ ℤ} (hE : 0 ≤ E) (hES : E.support ⊆ S) :
    ∃ (N : ℕ) (z : Fin N → Ω), E.degree = N ∧ (∀ i, ∀ w ∈ S, w.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → k, (∀ w ∈ S, w.1 (∑ i, c i • z i) ≤ exp (-E w)) → c = 0 := by
  refine divisor_nonneg_induction (p := fun E : Place Ω →₀ ℤ => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → Ω), E.degree = N ∧ (∀ i, ∀ w ∈ S, w.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → k, (∀ w ∈ S, w.1 (∑ i, c i • z i) ≤ exp (-E w)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩)
    (fun E v hE ih hS => ?_) hE hES
  have hle : ∀ w, E w ≤ (E + Finsupp.single v (1 : ℤ)) w := fun w => by
    simpa using (Finsupp.single_nonneg (a := (1 : ℤ)) (i := v)).2 zero_le_one w
  have hvS : v ∈ S := hS (Finsupp.mem_support_iff.2 (by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    have hv_nonneg : (0 : ℤ) ≤ E v := hE v
    omega))
  obtain ⟨N, z, hdeg, hz1, hz2⟩ := ih fun w hw => hS (Finsupp.mem_support_iff.2
    (((hE w).lt_of_ne' (Finsupp.mem_support_iff.1 hw)).trans_le (hle w)).ne')
  obtain ⟨u, hu1, hu2⟩ := weak_approx S v fun w => -E w
  refine ⟨N + 1, Fin.cons u z, by simp [hdeg], fun i w hw => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((hu2 w hw).trans ?_) (fun i => hz1 i w hw) i
    rw [← exp_zero, exp_le_exp]
    simpa using hE w
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have htail := hz2 (fun i => c i.succ) fun w hw => by
    rw [← add_sub_cancel_left (c 0 • u) (∑ i : Fin N, c i.succ • z i)]
    refine w.1.map_sub_le ((hc w hw).trans (exp_le_exp.2 (neg_le_neg (hle w)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (val_algebraMap_le_one w _)).trans (hu2 w hw)
  have htail' : ∀ i : Fin N, c i.succ = 0 := congrFun htail
  funext i
  refine Fin.cases (by_contra fun hc0 => ?_) htail' i
  have hv_bound := hc v hvS
  simp only [htail', zero_smul, Finset.sum_const_zero, add_zero] at hv_bound
  rw [Algebra.smul_def, map_mul, v.2.2 _ hc0, one_mul, hu1, exp_le_exp] at hv_bound
  simp at hv_bound

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma degree_le_finrank_of_val_le (C : CurveModel Ω) {x : Ω} (hx : Transcendental k x)
    {E : Place Ω →₀ ℤ} (hE : 0 ≤ E) (hEx : ∀ v ∈ E.support, v.1 x ≤ exp (-E v)) :
    E.degree ≤ finrank k⟮x⟯ Ω := by
  obtain ⟨N, z, hdeg, hz1, hz2⟩ := exists_linear_indep_approx E.support hE le_rfl
  have hx0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have hstep : ∀ (n : ℕ) (q : Fin N → k[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun _ q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (hz2 (fun i => (q i).coeff 0) fun w hw => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (w.1.map_sum_le fun i _ => ?_)).trans (hEx w hw)
      rw [map_mul]
      refine mul_le_one' (val_aeval_le_one w ((hEx w hw).trans ?_) _) (hz1 i w hw)
      rw [← exp_zero, exp_le_exp]
      simpa using hE w)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left hx0⟩
  have hvanish : ∀ (n : ℕ) (q : Fin N → k[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (hstep 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := hstep _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := finiteDimensional_of_transcendental C hx
  have li : LinearIndependent (Algebra.adjoin k {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval k x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, hvanish n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [hdeg, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}) k⟮x⟯).1
    li).fintype_card_le_finrank

-- Project 11 · P.M01156 · lines 54–93 & P.M03906 · lines 210–222
private lemma exists_place_of_valuationSubring (C : CurveModel Ω) (O : ValuationSubring Ω)
    (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k Ω a ∈ O) (ht : C.t ∈ O) :
    ∃ v : Place Ω, ∀ f, f ∈ O ↔ v.1 f ≤ 1 := by
  obtain ⟨_, _, _, _, he⟩ := polynomial_fractionRing_of_transcendental C.transcendental
  have := C.finite
  let A := integralClosure k[X] Ω
  have : IsDedekindDomain A := integralClosure.isDedekindDomain k[X] k⟮C.t⟯ Ω
  have : IsFractionRing A Ω := integralClosure.isFractionRing_of_finite_extension k⟮C.t⟯ Ω
  have hm : ∀ q, algebraMap k[X] Ω q ∈ O := fun q => by
    rw [he, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)
  let _ : Algebra k[X] O := ((algebraMap k[X] Ω).codRestrict O hm).toAlgebra
  have : IsScalarTower k[X] O Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm' : ∀ x : A, (x : Ω) ∈ O := fun x => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (x.2.tower_top (A := O))
    exact hy ▸ y.2
  let I := (IsLocalRing.maximalIdeal O).comap ((algebraMap A Ω).codRestrict O hm')
  have hinv : ∀ s ∉ I, (algebraMap A Ω s)⁻¹ ∈ O := fun s hs => by
    rw [← O.valuation_le_one_iff, map_inv₀,
      show O.valuation (algebraMap A Ω s) = 1 from (O.valuation_eq_one_iff ⟨_, hm' s⟩).1
        (IsLocalRing.notMem_maximalIdeal.1 hs), inv_one]
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨I, Ideal.comap_isPrime _ _, fun hbot => hO
    (eq_top_iff.2 fun x _ => by
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [div_eq_mul_inv]
      exact mul_mem (hm' a) (hinv s (by rw [hbot]; exact nonZeroDivisors.ne_zero hs)))⟩
  have hval_sub : (v.valuation Ω).valuationSubring = O :=
    v.valuationSubringAtPrime_eq_valuationSubring.symm.trans
      (ValuationSubring.eq_of_le_of_ne_top _ (by
        rintro x ⟨a, s, hs, rfl⟩
        exact mul_mem (hm' a) (by simpa using hinv s hs)) hO)
  refine ⟨⟨v.valuation Ω, v.valuation_surjective Ω, fun a ha => ?_⟩, fun f => by
    show f ∈ O ↔ f ∈ (v.valuation Ω).valuationSubring
    rw [hval_sub]⟩
  have ha_le : v.valuation Ω (algebraMap k Ω a) ≤ 1 := by
    rw [← aeval_C C.t, ← he]
    exact v.valuation_le_one (algebraMap k[X] A _)
  refine ha_le.antisymm ?_
  have ha_inv : v.valuation Ω (algebraMap k Ω a⁻¹) ≤ 1 := by
    rw [← aeval_C C.t a⁻¹, ← he]
    exact v.valuation_le_one (algebraMap k[X] A _)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
    ((_root_.map_ne_zero _).2 ha)))] at ha_inv

-- Project 11 · P.M64199 · lines 13–25 & 45–81
private lemma adjoin_sub_eq (C : CurveModel Ω) (b : k) :
    k⟮C.t - algebraMap k Ω b⟯ = k⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self k C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self k (C.t - algebraMap k Ω b))
      (IntermediateField.algebraMap_mem k⟮C.t - algebraMap k Ω b⟯ b)

private lemma sub_transcendental (C : CurveModel Ω) (b : k) :
    Transcendental k (C.t - algebraMap k Ω b) :=
  fun h => C.transcendental (by simpa using h.add (isAlgebraic_algebraMap b))

theorem function_field_over_places : FunctionFieldOverPlacesProp := by
  intro Ω _ _ C
  refine ⟨fun v hv => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · obtain ⟨b, hb⟩ := exists_sub_algebraMap_lt_one C v hv
    have htr : Transcendental k (C.t - algebraMap k Ω b) := sub_transcendental C b
    have hne : C.t - algebraMap k Ω b ≠ 0 := fun h0 => htr (h0 ▸ isAlgebraic_zero)
    have hlog_neg : log (v.1 (C.t - algebraMap k Ω b)) < 0 := by
      have hv0 : v.1 (C.t - algebraMap k Ω b) ≠ 0 := (_root_.map_ne_zero v.1).2 hne
      have hb' : exp (log (v.1 (C.t - algebraMap k Ω b))) < exp (0 : ℤ) := by
        simpa [exp_log hv0] using hb
      exact exp_lt_exp.1 hb'
    refine ⟨b, (-log (v.1 (C.t - algebraMap k Ω b))).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log ((_root_.map_ne_zero v.1).2 hne)]
  · have htr := sub_transcendental C b
    have hdeg := degree_le_finrank_of_val_le C htr (E := Finsupp.single v (e : ℤ))
      (Finsupp.single_nonneg.2 (Int.natCast_nonneg e)) fun w hw => by
        obtain rfl : w = v := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
        simp [h.2]
    rw [Finsupp.degree_single, adjoin_sub_eq] at hdeg
    exact_mod_cast hdeg
  · have htr := sub_transcendental C b
    have hfin_sub : ∀ S : Finset (Place Ω),
        (S : Set (Place Ω)) ⊆ {v | ∃ e, C.Over v b e} → S.card ≤ C.deg := fun S hS => by
      have hdeg := degree_le_finrank_of_val_le C htr (E := ∑ v ∈ S, Finsupp.single v (1 : ℤ))
        (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one) fun v hv => by
          have hvS : v ∈ S := by
            contrapose! hv
            rw [Finsupp.notMem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply]
            exact Finset.sum_eq_zero fun w hw =>
              Finsupp.single_eq_of_ne (fun heq => hv (heq ▸ hw))
          obtain ⟨e, he1, he2⟩ := hS hvS
          have hE : (∑ w ∈ S, Finsupp.single w (1 : ℤ)) v = 1 := by
            rw [Finsupp.coe_finsetSum, Finset.sum_apply,
              Finset.sum_eq_single v (fun w _ hne => Finsupp.single_eq_of_ne hne.symm)
                (fun h => absurd hvS h),
              Finsupp.single_eq_same]
          rw [hE, he2, exp_le_exp]
          omega
      have hcard : (∑ v ∈ S, Finsupp.single v (1 : ℤ)).degree = S.card := by
        simp [map_sum, Finsupp.degree_single]
      rw [hcard, adjoin_sub_eq] at hdeg
      exact_mod_cast hdeg
    have hfin : {v : Place Ω | ∃ e, C.Over v b e}.Finite := by
      by_contra hinf
      obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (C.deg + 1)
      have := hfin_sub S hS
      omega
    rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast hfin_sub hfin.toFinset (fun v hv => hfin.mem_toFinset.1 hv)
  · have hw_int : w ∈ (integralClosure (Subring.closure
        (Algebra.adjoin k {C.t} : Set Ω)) Ω).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      rcases eq_or_ne O ⊤ with rfl | hne
      · trivial
      obtain ⟨v, hv⟩ := exists_place_of_valuationSubring C O hne
        (fun a => hO ((Algebra.adjoin k {C.t}).algebraMap_mem a))
        (hO (Algebra.self_mem_adjoin_singleton k C.t))
      exact (hv w).2 (hw v ((hv C.t).1 (hO (Algebra.self_mem_adjoin_singleton k C.t))))
    rw [show Subring.closure (Algebra.adjoin k {C.t} : Set Ω) =
      (Algebra.adjoin k {C.t}).toSubring from
        Subring.closure_eq (Algebra.adjoin k {C.t}).toSubring] at hw_int
    exact hw_int

end Places

end MordellPlaneCurvesReading
