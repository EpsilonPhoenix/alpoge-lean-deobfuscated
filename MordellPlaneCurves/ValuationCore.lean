import MordellPlaneCurves.FunctionFieldDivisors
import MordellPlaneCurves.FunctionFieldMorphisms

/-!
# Adeles, canonical divisors, separating parameters, and differential divisors

Standalone translation of project 11 valuation, adele-duality, and derivation modules:
- `P.M69993` (lines 1–265): adele duality, Riemann–Roch theorem, and canonical divisors
- `P.M40530` (lines 1–189): derivation divisors and canonicity in characteristic zero
- `P.M22873` (lines 1–98): degree-one morphisms, rigidity, and function-field towers
- `P.M59675` (lines 1–38): separating parameters, normalized derivations, and differential divisors
- `P.M08153` (lines 1–116): chain rule, Frobenius characterization, and uniformizers
- `P.M45223` (lines 1–102): change of variables for differential divisors and local derivative orders
-/

noncomputable section

namespace MordellPlaneCurvesReading.FunctionField

open Module IntermediateField
open scoped WithZero NNReal

-- Project 11 · P.M69993 · lines 10–265
section AdeleDuality

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable (k F) in
/-- Full adele ring of `F / k`, consisting of vectors bounded by some divisor. -/
def adeleSpace : Submodule F (Place k F → F) where
  carrier := {α | ∃ D, α ∈ boundedAdeleSpace D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - principalDivisor k f, fun P => by
        simpa [P.val_eq_exp_neg_ord h, principal_divisor_apply, sub_eq_neg_add] using
          mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [HasParameter k F] in
theorem smul_mem_bounded_adeles_add {D E : Divisor k F} {f : F} {α}
    (hf : f ∈ riemannRochSpace D) (h : α ∈ boundedAdeleSpace E) :
    f • α ∈ boundedAdeleSpace (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [HasParameter k F] in
theorem bounded_adeles_mono {D E : Divisor k F} (h : D ≤ E) :
    boundedAdeleSpace D ≤ boundedAdeleSpace E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem constant_mem_adeles (f : F) : (fun _ => f) ∈ adeleSpace k F := by
  simpa [Pi.smul_def] using (adeleSpace k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

/-- Sum `A(D) + F` inside `adeleSpace k F`. -/
def boundedAdelesPlusConstants (D : Divisor k F) : Submodule k (adeleSpace k F) :=
  (boundedAdeleSpace D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((adeleSpace k F).subtype.restrictScalars k)

theorem mem_bounded_adeles_plus_constants_iff {D : Divisor k F} {α : adeleSpace k F} :
    α ∈ boundedAdelesPlusConstants D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ boundedAdeleSpace D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem add_place_span_and_dimension (D : Divisor k F) (P : Place k F) :
    ∃ e, boundedAdelesPlusConstants (D + point P) = boundedAdelesPlusConstants D ⊔ k ∙ e ∧
      riemannRochDim (D + point P) =
        riemannRochDim D + (if e ∈ boundedAdelesPlusConstants D then 1 else 0) := by
  classical
  have hValPow : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ boundedAdeleSpace (D + point P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, hValPow]
      simp
    · simp [c]
  have sp : ∀ α ∈ boundedAdeleSpace (D + point P),
      ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : Place k F → F) ∈
        boundedAdeleSpace D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.uniformizer_spec.2.2
        have := Q.valuation_sub_ev_lt_one (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, hValPow, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, hValPow, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add,
          mul_comm (_ ^ _), ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + point P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (bounded_adeles_mono le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_bounded_adeles_plus_constants_iff.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup
      (mem_bounded_adeles_plus_constants_iff.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := dim_bounds_sub_place (D + point P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 c
    refine b.2.antisymm
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (divisor_space_mono le) fun e => ?_))
    have : (fun _ => f) ∈ boundedAdeleSpace D :=
      e.ge (by simpa using sub_mem he (bounded_adeles_mono le hf) :
        (fun _ => f) ∈ boundedAdeleSpace (D + point P))
    have := (by simpa using add_mem hf this :
      Pi.single P (P.u ^ (-(D P + 1))) ∈ boundedAdeleSpace D) P
    rw [Pi.single_eq_same, hValPow, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ boundedAdeleSpace D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1
        (mem_bounded_adeles_plus_constants_iff.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem bounded_plus_constants_eq_top_of_rr {D : Divisor k F}
    (h : (riemannRochDim D : ℤ) + genus k F = D.degree + 1) :
    boundedAdelesPlusConstants D = ⊤ := by
  have a : ∀ (l : Multiset (Place k F)), 0 ≤ (l.map point).sum ∧
      boundedAdelesPlusConstants (D + (l.map point).sum) = boundedAdelesPlusConstants D :=
    fun l => by
      induction l using Multiset.induction_on with
      | empty => simp
      | cons P l ih =>
        have p0 : (0 : Divisor k F) ≤ point P := by simp
        rw [Multiset.map_cons, Multiset.sum_cons, add_comm (point P), ← add_assoc]
        refine ⟨add_nonneg ih.1 p0, ?_⟩
        obtain ⟨e, e₁, e₂⟩ := add_place_span_and_dimension (D + (l.map point).sum) P
        have b := riemann_roch_eq_of_le (le_add_of_nonneg_right ih.1) h
        have c := riemann_roch_eq_of_le
          ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
        rw [map_add _ _ (point P), Finsupp.degree_single, e₂] at c
        split_ifs at c with m
        · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
        · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ :=
    effective_eq_sum_single n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine mem_bounded_adeles_plus_constants_iff.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (point ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using bounded_adeles_mono le_sup_right hE

theorem finite_annihilator_and_dimension (D : Divisor k F) :
    FiniteDimensional k (boundedAdelesPlusConstants D).dualAnnihilator ∧
      (riemannRochDim D : ℤ) + genus k F =
        D.degree + 1 + finrank k (boundedAdelesPlusConstants D).dualAnnihilator := by
  suffices h : FiniteDimensional k (adeleSpace k F ⧸ boundedAdelesPlusConstants D) ∧
      (riemannRochDim D : ℤ) + genus k F =
        D.degree + 1 + finrank k (adeleSpace k F ⧸ boundedAdelesPlusConstants D) by
    have := h.1
    have e := (boundedAdelesPlusConstants D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [bounded_plus_constants_eq_top_of_rr this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + point P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := add_place_span_and_dimension D P
    have q := Submodule.quotientQuotientEquivQuotientSup (boundedAdelesPlusConstants D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (boundedAdelesPlusConstants D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (boundedAdelesPlusConstants D).mkQ e),
      q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m,
        Submodule.span_zero_singleton, finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

/-- Action of `F` on `k`-linear functionals on the adele space. -/
def dualScalarAction (ω : Dual k (adeleSpace k F)) : F →ₗ[k] Dual k (adeleSpace k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem dualScalarMap_apply (ω : Dual k (adeleSpace k F)) (f : F) (α) :
    dualScalarAction ω f α = ω (f • α) := rfl

theorem mem_adele_annihilator_iff {ω : Dual k (adeleSpace k F)} {D : Divisor k F} :
    ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator ↔
      (∀ f, ω ⟨_, constant_mem_adeles f⟩ = 0) ∧
        ∀ α : adeleSpace k F, α.1 ∈ boundedAdeleSpace D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (mem_bounded_adeles_plus_constants_iff.2 ⟨f, by simp⟩),
    fun α a => h _ (mem_bounded_adeles_plus_constants_iff.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩,
    fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 a
  simpa [h.1] using h.2 (α - ⟨_, constant_mem_adeles f⟩) hf

theorem dualScalarMap_mem_annihilator_sub {ω : Dual k (adeleSpace k F)} {D B : Divisor k F}
    (h : ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator) {f : F}
    (hf : f ∈ riemannRochSpace B) :
    dualScalarAction ω f ∈ (boundedAdelesPlusConstants (D - B)).dualAnnihilator :=
  mem_adele_annihilator_iff.2
    ⟨fun g => (mem_adele_annihilator_iff.1 h).1 (f * g), fun α a =>
      (mem_adele_annihilator_iff.1 h).2 _ (by simpa using smul_mem_bounded_adeles_add hf a)⟩

theorem dualScalarMap_injective_of_ne_zero {ω : Dual k (adeleSpace k F)} (h : ω ≠ 0) :
    Function.Injective (dualScalarAction ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [dualScalarMap_apply, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem exists_scalar_of_mem_annihilator {ω ω' : Dual k (adeleSpace k F)} {D : Divisor k F}
    (h : ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator)
    (h' : ω' ∈ (boundedAdelesPlusConstants D).dualAnnihilator) (h₀ : ω ≠ 0) :
    ∃ f, dualScalarAction ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * genus k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((dualScalarAction ω ∘ₗ (riemannRochSpace B).subtype).coprod
      (dualScalarAction ω' ∘ₗ (riemannRochSpace B).subtype)).codRestrict
    (boundedAdelesPlusConstants (D - B)).dualAnnihilator
    fun x => add_mem (dualScalarMap_mem_annihilator_sub h x.1.2)
      (dualScalarMap_mem_annihilator_sub h' x.2.2)
  obtain ⟨_, a⟩ := finite_annihilator_and_dimension (D - B)
  have b := degree_add_one_le_dimension_add_genus B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [riemannRochDim, riemann_roch_eq_bot_of_degree_neg (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt
      (V := ↥(riemannRochSpace B) × ↥(riemannRochSpace B))
      (V₂ := ↥(boundedAdelesPlusConstants (D - B)).dualAnnihilator)
      (f := L) (by
        rw [finrank_prod]
        simp [B, riemannRochDim] at a b ⊢
        omega))
  replace x₁ : dualScalarAction ω x.1 + dualScalarAction ω' x.2 = 0 := congrArg Subtype.val x₁
  have hNeZero : x.2.1 ≠ 0 := fun z =>
    x₂ (Prod.ext (Subtype.ext (dualScalarMap_injective_of_ne_zero h₀ (by simpa [z] using x₁)))
      (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, dualScalarMap_apply, smul_inv_smul₀ hNeZero, smul_smul,
    LinearMap.zero_apply] at this
  rw [dualScalarMap_apply,
    show (-(↑x.1 / ↑x.2) : F) • α = -((↑x.1 * (↑x.2)⁻¹ : F) • α) from
      Subtype.ext (by simp [neg_smul, div_eq_mul_inv]),
    map_neg, neg_eq_of_add_eq_zero_right this]

theorem exists_differential_with_divisor :
    ∃ (ω : (Place k F → F) →ₗ[k] k) (W : Divisor k F), IsDifferentialWithDivisor ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨_, a⟩ := finite_annihilator_and_dimension (Finsupp.single P (-2) : Divisor k F)
  rw [riemannRochDim, riemann_roch_eq_bot_of_degree_neg (by simp), finrank_bot,
    Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ :=
    (Submodule.ne_bot_iff (boundedAdelesPlusConstants (Finsupp.single P (-2))).dualAnnihilator).1
      fun e => by
        rw [e, finrank_bot] at a
        omega
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, hGreatest⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : Divisor k F, ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator ∧
      D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [bounded_plus_constants_eq_top_of_rr (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (adeleSpace k F).restrictScalars k) ω
  have e' : ∀ α : adeleSpace k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, constant_mem_adeles f⟩).trans
    ((mem_adele_annihilator_iff.1 hW).1 f), fun D => ⟨fun h => ?_,
      fun h α a => (e' ⟨α, _, a⟩).trans
        ((mem_adele_annihilator_iff.1 hW).2 _ (bounded_adeles_mono h a))⟩⟩
  refine le_sup_left.trans (divisor_eq_of_le_of_degree_ge le_sup_right (hGreatest _ ⟨_,
      mem_adele_annihilator_iff.2 ⟨(mem_adele_annihilator_iff.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ boundedAdeleSpace D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (mem_adele_annihilator_iff.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem IsDifferentialWithDivisor.is_canonical_divisor {ω : (Place k F → F) →ₗ[k] k}
    {W : Divisor k F} (h : IsDifferentialWithDivisor ω W) : IsCanonicalDivisor W := fun D => by
  let ω' : Dual k (adeleSpace k F) := ω ∘ₗ (adeleSpace k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (boundedAdelesPlusConstants E).dualAnnihilator ↔ E ≤ W := fun E =>
    mem_adele_annihilator_iff.trans
      ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩
        (h.kill E)))
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + point P)).1 (z ▸ zero_mem _) P
  rw [(finite_annihilator_and_dimension D).2, riemannRochDim,
    (Submodule.equivMapOfInjective _ (dualScalarMap_injective_of_ne_zero n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := exists_scalar_of_mem_annihilator ((m _).2 inf_le_right)
      (Submodule.dualAnnihilator_anti (Submodule.comap_mono
        (sup_le_sup_right (bounded_adeles_mono (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | hfNeZero
    · exact zero_mem _
    have := dualScalarMap_mem_annihilator_sub a ((mem_riemann_roch_iff_effective
      (D := principalDivisor k f) (inv_ne_zero hfNeZero)).2 (by
        rw [← principal_divisor_mul (inv_ne_zero hfNeZero) hfNeZero, inv_mul_cancel₀ hfNeZero,
          principal_divisor_eq_zero_iff.2 ⟨1, map_one _⟩]))
    rw [show dualScalarAction (dualScalarAction ω' f) f⁻¹ = ω' from
        LinearMap.ext fun α => by simp [dualScalarMap_apply, hfNeZero], m] at this
    rw [mem_riemann_roch_iff_effective hfNeZero, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using dualScalarMap_mem_annihilator_sub ((m W).2 le_rfl) hf

theorem IsCanonicalDivisor.degree_and_dim {W : Divisor k F} (h : IsCanonicalDivisor W) :
    W.degree = 2 * (genus k F : ℤ) - 2 ∧ riemannRochDim W = genus k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, riemann_roch_dim_zero, map_zero] at a
  rw [sub_self, riemann_roch_dim_zero] at b
  omega

end AdeleDuality

-- Project 11 · P.M40530 · lines 10–189
section CanonicalDerivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]
set_option linter.unusedSectionVars false

theorem exists_derivation_apply_eq_one {t : F} (ht : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ F] : ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := exists_separable_ratfunc_tower ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem valuation_derivation_le_uniformizer (d : Derivation k F F) (P : Place k F) {f : F}
    (hf : P.1 f ≤ 1) : P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := exists_finite_local_generators
    (transcendental_of_order_one P P.uniformizer_spec.2.1)
    (separable_of_order_eq_one P P.uniformizer_spec.2.1)
  obtain ⟨s1, s2⟩ := hs P (valuation_uniformizer_lt_one P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => val_deriv_le_of_generator_bounds d P (valuation_uniformizer_lt_one P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩))
      hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := exists_residue_add_uniformizer_mul P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.uniformizer_spec.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right
          ((mul_le_of_le_one_left' (valuation_uniformizer_lt_one P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem ne_zero_and_val_eq_of_order_one (P : Place k F) {u : F} (hu : P.ord u = 1) :
    u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [Place.ord] at hu
  exact ⟨this, by rw [P.val_eq_exp_neg_ord this, hu, P.uniformizer_spec.1]⟩

theorem val_deriv_unit_mul_uniformizer_pow {d : Derivation k F F} (hd : d ≠ 0) (P : Place k F)
    [CharZero k] {w : F} (hw : P.1 w = 1) {n : ℕ} :
    P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e =>
    hd (derivation_eq_zero_of_parameter_zero (separable_of_order_eq_one P P.uniformizer_spec.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n * (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (valuation_derivation_le_uniformizer d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (valuation_uniformizer_lt_one P))

theorem deriv_uniformizer_ne_zero_and_val_eq {d : Derivation k F F} (hd : d ≠ 0) (P : Place k F)
    {u : F} (hu : P.ord u = 1) : d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e =>
    hd (derivation_eq_zero_of_parameter_zero (separable_of_order_eq_one P P.uniformizer_spec.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (ne_zero_and_val_eq_of_order_one P hu).2,
      div_self ((P.1.ne_zero_iff).2 (uniformizer_ne_zero P))]
  refine ⟨fun e => hd (derivation_eq_zero_of_parameter_zero (separable_of_order_eq_one P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (uniformizer_ne_zero P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (valuation_derivation_le_uniformizer d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (valuation_uniformizer_lt_one P))

theorem derivation_ne_zero_of_transcendental [CharZero k] {d : Derivation k F F} (hd : d ≠ 0)
    {f : F} (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := finite_dimensional_over_parameter hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (derivation_eq_zero_of_parameter_zero inferInstance d e)

theorem exists_derivation_divisor {d : Derivation k F F} (hd : d ≠ 0) :
    ∃ W, IsDerivationDivisor d W := by
  obtain ⟨t, t₁, t₂⟩ := exists_separating_function (k := k) (F := F)
  obtain ⟨s, hs⟩ := exists_finite_local_generators t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (derivation_eq_zero_of_parameter_zero t₂ d e)
  have fin : ∀ f : F, {P : Place k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | hfNeZero
    · simp
    exact (finite_valuation_ne_one hfNeZero).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.ord (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union
      (finite_valuation_ne_one t0)).subset fun P hP => ?_), fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.ord (d P.u) = 0 by
    rw [Place.ord, (val_deriv_le_of_generator_bounds d P c.1.1 s1 c.2.le c.1.2
      (valuation_uniformizer_lt_one P).le (s2 _ (valuation_uniformizer_lt_one P).le)).antisymm
      (c.2.ge.trans (valuation_derivation_le_uniformizer d P c.1.1)), WithZero.log_one, neg_neg])

theorem canonical_of_add_principal {W D : Divisor k F} (h : IsCanonicalDivisor (W + D))
    (hD : D ∈ principalDivisors k F) : IsCanonicalDivisor W := fun E => by
  rw [h E, add_sub_right_comm, dim_add_principal hD]

theorem IsDerivationDivisor.is_canonical_divisor [CharZero k] {d : Derivation k F F}
    (hd : d ≠ 0) {W : Divisor k F} (h : IsDerivationDivisor d W) : IsCanonicalDivisor W := by
  classical
  obtain ⟨t, ht, -⟩ := exists_separating_function (k := k) (F := F)
  have t0 := derivation_ne_zero_of_transcendental hd ht
  have : HasParameter k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have hPhiX : φ RatFunc.X = t := by simp [φ]
  obtain ⟨_, W₀, h₀⟩ := exists_differential_with_divisor (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := exists_equiv_places_of_generator (RatFunc.adjoin_X (K := k))
  have hAdjoinDegree := genus_eq_zero_of_adjoin_eq_top (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • point (e none)).degree = 0 := by
    simp [h₀.is_canonical_divisor.degree_and_dim.1, hAdjoinDegree]
  obtain ⟨f, hfNeZero, hf⟩ := mem_principal_divisors_iff.1 (principal_of_degree_zero_dim_pos dg (by
    have := degree_add_one_le_dimension_add_genus (W₀ + 2 • point (e none))
    rw [dg, hAdjoinDegree] at this
    omega))
  have key : ∀ (Q : Place k F) (π : RatFunc k),
      ((FunctionFieldMorphism.baseChange φ).placeMap Q).ord π = 1 →
      Q.ord (d (φ π)) = (FunctionFieldMorphism.baseChange φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.ord (φ π) = (FunctionFieldMorphism.baseChange φ).e Q :=
      ((FunctionFieldMorphism.baseChange φ).ord_map Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((FunctionFieldMorphism.baseChange φ).ramification_index_pos Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (ne_zero_and_val_eq_of_order_one _ hπ).1
    have u0 := pow_ne_zero (n + 1) (uniformizer_ne_zero Q)
    have := val_deriv_unit_mul_uniformizer_pow hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.val_eq_exp_neg_ord p0, o, hn, map_pow, Q.uniformizer_spec.1,
        ← WithZero.exp_nsmul, div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [Place.ord, this, ← Place.ord,
      Q.ord_mul (pow_ne_zero _ (uniformizer_ne_zero Q))
        (deriv_uniformizer_ne_zero_and_val_eq hd Q Q.uniformizer_spec.2.1).1,
      ← zpow_natCast, Q.ord_zpow, Q.uniformizer_spec.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := exists_differential_pull_add_ramification (FunctionFieldMorphism.baseChange φ) h₀
    (W := W + (principalDivisor k (d t) + principalDivisor k (φ f))) fun Q => by
      have a := congrArg (· ((FunctionFieldMorphism.baseChange φ).placeMap Q)) hf
      have b : Q.ord (φ f) = _ := (FunctionFieldMorphism.baseChange φ).ord_map Q f
      simp only [principal_divisor_apply, Finsupp.add_apply] at a ⊢
      rw [b, a]
      obtain ⟨o, ho⟩ := e.surjective ((FunctionFieldMorphism.baseChange φ).placeMap Q)
      cases o with
      | none =>
        have hTNeZero : t ≠ 0 := fun z => t0 (by simp [z])
        have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, Place.ord_zpow, e₁]; rfl)
        have c' : Q.ord t = -(FunctionFieldMorphism.baseChange φ).e Q :=
          hPhiX ▸ ((FunctionFieldMorphism.baseChange φ).ord_map Q RatFunc.X).trans
            (by rw [← ho, e₁, mul_neg_one])
        rw [map_inv₀, hPhiX, d.leibniz_inv, smul_eq_mul, neg_mul, Place.ord, Valuation.map_neg,
          ← Place.ord, Q.ord_mul (pow_ne_zero _ (inv_ne_zero hTNeZero)) t0, inv_pow,
          ← zpow_natCast, ← zpow_neg, Q.ord_zpow, c'] at c
        simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
        push_cast at c ⊢
        simp only [nsmul_eq_mul]
        push_cast
        linarith
      | some x =>
        have c := key Q (RatFunc.X - algebraMap k _ x) (by
          rw [← ho, ← principal_divisor_apply, e₂]
          simp)
        rw [map_sub, hPhiX, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
        simp only [← ho, Finsupp.smul_apply]
        rw [Finsupp.single_eq_of_ne (by simp)]
        simp only [smul_zero, add_zero]
        linarith
  exact canonical_of_add_principal hω.is_canonical_divisor
    (add_mem (mem_principal_divisors_iff.2 ⟨_, t0, rfl⟩)
      (mem_principal_divisors_iff.2 ⟨_, (_root_.map_ne_zero φ).2 hfNeZero, rfl⟩))

end CanonicalDerivations

-- Project 11 · P.M22873 · lines 10–98
section DegreeOneMorphisms

variable {k F k' E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]
  [Field k'] [IsAlgClosed k'] [Field E] [Algebra k' E] [HasParameter k' E]

omit [IsAlgClosed k] [HasParameter k F] in
theorem finite_dimensional_adjoin_map_iff (L : Type) [Field L] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem FunctionFieldMorphism.isomorphism_properties {m : FunctionFieldMorphism k F k' E}
    (h : m.degree = 1) :
    m.IsUnramified ∧ Function.Bijective m.placeMap ∧ genus k F = genus k' E ∧
      (∀ Q, m.pull (point (m.placeMap Q)) = point Q) ∧
      ∀ D, riemannRochDim (m.pull D) = riemannRochDim D := by
  classical
  have hUnram : m.IsUnramified := fun Q => by
    have s := m.finsum_ramification_eq_degree (m.placeMap Q)
    have f := m.finite_preimage (m.placeMap Q)
    rw [h, show (∑ᶠ (Q') (_ : m.placeMap Q' = m.placeMap Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q'
      from finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset)
      (fun i _ => (m.ramification_index_pos i).le) (show Q ∈ f.toFinset by simp)
    have := m.ramification_index_pos Q
    omega
  have inj : Function.Injective m.placeMap := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((hUnram.card (m.placeMap Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have hSurj := m.degree_eq_one_iff_surjective.1 h
  have hh : ∀ D, riemannRochDim (m.pull D) = riemannRochDim D := fun D => by
    let j : riemannRochSpace D →+ riemannRochSpace (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.map_mem_riemann_roch_pull_iff D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have hBij : Function.Bijective j :=
      ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
        fun g => (hSurj g).elim fun f hf =>
          ⟨⟨f, (m.map_mem_riemann_roch_pull_iff D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j hBij)
      m.σ.bijective fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨hUnram, ⟨inj, m.induced_place_surjective⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := genus_spec (k := k') (F := E)
    refine (HasGenus.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.degree_pull, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.pull_apply, hUnram Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem FunctionFieldMorphism.ext_of_infinite_place_agreement
    {m n : FunctionFieldMorphism k F k' E} (hσ : m.σ = n.σ)
    (h : {Q | m.placeMap Q = n.placeMap Q}.Infinite) : m = n := by
  refine FunctionFieldMorphism.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((finite_valuation_ne_one (k := k') ((map_ne_zero m.φ).2 hf)).union
    (finite_valuation_ne_one (k := k') ((map_ne_zero n.φ).2 hf))).union
    (finite_valuation_ne_one (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.valuation_sub_ev_lt_one q.1.1.le
  have b := Q.valuation_sub_ev_lt_one q.1.2.le
  rw [m.ev_map, hσ, show m.placeMap Q = n.placeMap Q from hQ, ← n.ev_map] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem HasParameter.sub (L : IntermediateField k F) (hL : L ≠ ⊥) : HasParameter k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t :=
    transcendental_iff_not_constant.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (finite_dimensional_adjoin_map_iff (k := k) F (⟨t, t1⟩ : L)).2
    (finite_dimensional_over_parameter tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap
      (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem HasParameter.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : HasParameter k L := by
  obtain ⟨t, t1, t2⟩ := HasParameter.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (finite_dimensional_adjoin_map_iff L t).1 (Module.Finite.trans F L)⟩

end DegreeOneMorphisms

-- Project 11 · P.M59675 · lines 12–38
section DifferentialDivisorDefs

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
variable (k) in
/-- Separating parameter `x` of `F / k`: transcendental with `F / k(x)` separable. -/
def isSeparatingParameter (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [HasParameter k F] in
variable (k) in
open Classical in
/-- Normalized derivation `d/dx` on `F / k`. -/
def dualDerivation (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
/-- Order `ord_P(dx / dπ_P)` of the differential `dx` at place `P`. -/
def differentialOrder (x : F) (P : Place k F) : ℤ := P.ord (dualDerivation k P.u x)

variable (k) in
open Classical in
/-- Divisor `div(dx)` of the differential `dx`. -/
def differentialDivisor (x : F) : Divisor k F :=
  if h : (Function.support fun P : Place k F => differentialOrder k x P).Finite then
    Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
/-- Pluricanonical space `L(n · div(dx))`. -/
def pluricanonicalSpace (x : F) (n : ℕ) : Submodule k F :=
  riemannRochSpace ((n : ℤ) • differentialDivisor k x)

end DifferentialDivisorDefs

-- Project 11 · P.M08153 · lines 12–116
section SeparatingElements

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

theorem deriv_self_of_separating {x : F} (hx : isSeparatingParameter k x) :
    dualDerivation k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := exists_derivation_apply_eq_one hx.1
  unfold dualDerivation
  split_ifs
  exact h.choose_spec

theorem derivation_eq_smul_normalized {x : F} (hx : isSeparatingParameter k x)
    (d : Derivation k F F) : d = d x • dualDerivation k x :=
  sub_eq_zero.1 (derivation_eq_zero_of_parameter_zero hx.2 _ (by simp [deriv_self_of_separating hx]))

theorem normalized_deriv_chain_rule {x t : F} (_hx : isSeparatingParameter k x)
    (ht : isSeparatingParameter k t) (f : F) :
    dualDerivation k x f = dualDerivation k x t * dualDerivation k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (derivation_eq_smul_normalized ht (dualDerivation k x))

omit [IsAlgClosed k] [HasParameter k F] in
private theorem pow_mem_frobenius_range {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem separable_of_not_pth_power {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := finite_dimensional_over_parameter ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := exists_separating_function (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := pow_mem_frobenius_range
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have hAdjoinSEqTop : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    hAdjoinSEqTop ▸ adjoin.finiteDimensional (int s)
  have hXPowSubIrreducible : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have hMinpolyTDegree : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic hXPowSubIrreducible (root t)
        (monic_X_pow_sub_C _ hp.out.ne_zero), natDegree_X_pow_sub_C]
  have hMinpolySDegreeLe : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have hAdjoinTEqTop : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← hAdjoinSEqTop, adjoin.finrank (int s), adjoin.finrank (int t), hMinpolyTDegree])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM htMem y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 htMem
      (hAdjoinTEqTop.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem separating_iff_deriv_ne_zero {x t : F} (hx : isSeparatingParameter k x) :
    isSeparatingParameter k t ↔ dualDerivation k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := normalized_deriv_chain_rule hx ht x
    rw [deriv_self_of_separating hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t :=
    transcendental_iff_not_constant.2 fun ⟨a, e⟩ => h (e ▸ (dualDerivation k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := finite_dimensional_over_parameter tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine separable_of_not_pth_power tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem uniformizer_is_separating (P : Place k F) : isSeparatingParameter k P.u :=
  ⟨transcendental_of_order_one P P.uniformizer_spec.2.1,
    separable_of_order_eq_one P P.uniformizer_spec.2.1⟩

theorem exists_separating_element : ∃ x : F, isSeparatingParameter k x :=
  exists_separating_function

end SeparatingElements

-- Project 11 · P.M45223 · lines 12–102
section DifferentialLocalOrders

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem valuation_uniformizer_zpow (P : Place k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem uniformizer_deriv_mul_reciprocal {x : F} (hx : isSeparatingParameter k x)
    (P : Place k F) : dualDerivation k P.u x * dualDerivation k x P.u = 1 := by
  rw [← normalized_deriv_chain_rule (uniformizer_is_separating P) hx,
    deriv_self_of_separating (uniformizer_is_separating P)]

private theorem differential_order_eq_neg_deriv_order {x : F} (hx : isSeparatingParameter k x)
    (P : Place k F) : differentialOrder k x P = -P.ord (dualDerivation k x P.u) := by
  have h := uniformizer_deriv_mul_reciprocal hx P
  have h1 : dualDerivation k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : dualDerivation k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.ord_mul h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.ord_algebraMap] at this
  rw [differentialOrder]
  omega

theorem differential_divisor_apply {x : F} (hx : isSeparatingParameter k x) (P : Place k F) :
    differentialDivisor k x P = differentialOrder k x P := by
  have hd : dualDerivation k x ≠ 0 := fun e => by
    simpa [e] using deriv_self_of_separating hx
  obtain ⟨W, hW⟩ := exists_derivation_divisor hd
  have hfin : (Function.support fun P : Place k F => differentialOrder k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, differential_order_eq_neg_deriv_order hx Q] using hQ
  simp only [differentialDivisor, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem differential_divisor_change_variable {x t : F} (hx : isSeparatingParameter k x)
    (ht : isSeparatingParameter k t) :
    differentialDivisor k t =
      differentialDivisor k x + principalDivisor k (dualDerivation k x t) := by
  ext P
  have h1 : dualDerivation k P.u x ≠ 0 :=
    left_ne_zero_of_mul_eq_one (uniformizer_deriv_mul_reciprocal hx P)
  have h2 : dualDerivation k x t ≠ 0 := (separating_iff_deriv_ne_zero hx).1 ht
  rw [Finsupp.add_apply, differential_divisor_apply hx, differential_divisor_apply ht,
    principal_divisor_apply, differentialOrder, differentialOrder,
    normalized_deriv_chain_rule (uniformizer_is_separating P) hx, P.ord_mul h1 h2]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem exists_unit_mul_uniformizer_zpow (P : Place k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.ord f := by
  refine ⟨f * P.u ^ (-P.ord f), ?_, ?_⟩
  · rw [map_mul, valuation_uniformizer_zpow, P.val_eq_exp_neg_ord hf, neg_neg, ← WithZero.exp_add,
      neg_add_cancel, WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.uniformizer_spec.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem uniformizer_deriv_preserves_integral (P : Place k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (dualDerivation k P.u f) ≤ 1 := by
  have := valuation_derivation_le_uniformizer (dualDerivation k P.u) P hf
  rwa [deriv_self_of_separating (uniformizer_is_separating P), map_one] at this

private theorem deriv_mul_uniformizer_zpow (P : Place k F) (w : F) (n : ℤ) :
    dualDerivation k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * dualDerivation k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow,
    deriv_self_of_separating (uniformizer_is_separating P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem valuation_uniformizer_deriv_le (P : Place k F) {f : F} (hf : f ≠ 0) :
    P.1 (dualDerivation k P.u f) ≤ WithZero.exp (1 - P.ord f) := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_mul_uniformizer_zpow P hf
  conv_lhs => rw [hfw]
  rw [deriv_mul_uniformizer_zpow]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, valuation_uniformizer_zpow, neg_sub]
    exact mul_le_of_le_one_left' (valuation_constant_le_one P _)
  · rw [map_mul, valuation_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (uniformizer_deriv_preserves_integral P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem deriv_order_eq_order_sub_one (P : Place k F) {f : F} (hf : f ≠ 0)
    (hn : (P.ord f : k) ≠ 0) :
    dualDerivation k P.u f ≠ 0 ∧ P.ord (dualDerivation k P.u f) = P.ord f - 1 := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_mul_uniformizer_zpow P hf
  have h1 : P.1 (algebraMap k F (P.ord f : k) * w * P.u ^ (P.ord f - 1)) =
      WithZero.exp (1 - P.ord f) := by
    rw [map_mul, map_mul, hw, mul_one, valuation_uniformizer_zpow, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.ord f * dualDerivation k P.u w) < WithZero.exp (1 - P.ord f) := by
    rw [map_mul, valuation_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (uniformizer_deriv_preserves_integral P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have hValExp : P.1 (dualDerivation k P.u f) = WithZero.exp (1 - P.ord f) := by
    conv_lhs => rw [hfw]
    rw [deriv_mul_uniformizer_zpow, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : dualDerivation k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at hValExp
    exact WithZero.exp_ne_zero hValExp.symm
  refine ⟨h0, ?_⟩
  rw [Place.ord, hValExp, WithZero.log_exp]
  omega

end DifferentialLocalOrders

end MordellPlaneCurvesReading.FunctionField
