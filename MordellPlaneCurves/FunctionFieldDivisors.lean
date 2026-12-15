import Mathlib

/-!
# Function field places, divisors, Riemann–Roch spaces, and genus

Standalone translation of project 11 function-field foundation modules:
- `P.M84431` (lines 1–123): places, divisors, Riemann–Roch spaces, genus, canonical divisors,
  and function-field morphisms
- `P.M01156` (lines 1–337): residue representatives, separating parameters, and weak approximation
- `P.M03906` (lines 1–225): valuation/order calculus, residue ring homomorphisms, and integrality
- `P.M35733` (lines 1–443): pole divisor degrees, principal divisor degree zero, and finiteness
- `P.M54283` (lines 1–181): principal divisors, Riemann–Roch dimension bounds, and rational places
- `P.M09545` (lines 1–244): genus existence, Riemann–Roch inequality, and genus zero
-/

noncomputable section

namespace MordellPlaneCurvesReading.FunctionField

open Module IntermediateField
open scoped WithZero NNReal

-- Project 11 · P.M84431 · lines 10–123
section CoreDefinitions

variable (k F : Type) [Field k] [Field F] [Algebra k F]

/-- Function field `F / k` admits a transcendental parameter over which `F` is finite-dimensional. -/
class HasParameter : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

/-- Surjective `ℤ`-valued valuations on `F` trivial on `k`. -/
def Place :=
  {v : Valuation F ℤᵐ⁰ //
    Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

/-- Divisors on `F / k` as finitely supported `ℤ`-valued functions on places. -/
abbrev Divisor := Place k F →₀ ℤ

variable {k F}

/-- Order of vanishing of `f` at the place `P`. -/
def Place.ord (P : Place k F) (f : F) : ℤ := -WithZero.log (P.1 f)

/-- Prime divisor supported at `P`. -/
abbrev point (P : Place k F) : Divisor k F := Finsupp.single P 1

open Classical in
/-- Residue evaluation of `f` at `P` in `k`. -/
def Place.ev (P : Place k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

/-- Chosen uniformizer at `P` of valuation `exp (-1)`. -/
def Place.u (P : Place k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
/-- Principal divisor `div(f)` of `f : F`. -/
def principalDivisor (f : F) : Divisor k F :=
  if h : (Function.support fun P : Place k F => P.ord f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
/-- Subgroup of principal divisors in `Divisor k F`. -/
def principalDivisors : Submodule ℤ (Divisor k F) :=
  .span ℤ (Set.range (principalDivisor k : F → Divisor k F))

/-- `k`-subspace of adeles bounded by `D`. -/
def boundedAdeleSpace (D : Divisor k F) : Submodule k (Place k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

/-- Riemann–Roch space `L(D)` inside `F`. -/
def riemannRochSpace (D : Divisor k F) : Submodule k F :=
  (boundedAdeleSpace D).comap (LinearMap.pi fun _ => LinearMap.id)

/-- Dimension `ℓ(D)` of the Riemann–Roch space `L(D)`. -/
def riemannRochDim (D : Divisor k F) : ℕ := finrank k (riemannRochSpace D)

variable (k F) in
/-- Predicate that `F / k` has Riemann–Roch genus `g`. -/
def HasGenus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Divisor k F, N ≤ D.degree → (riemannRochDim D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
/-- Genus of the function field `F / k`. -/
def genus : ℕ := if h : ∃ g, HasGenus k F g then h.choose else 0

/-- Linear functional on adeles vanishing on constants and killing precisely adeles bounded by `W`. -/
structure IsDifferentialWithDivisor (ω : (Place k F → F) →ₗ[k] k) (W : Divisor k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : Divisor k F, (∀ α ∈ boundedAdeleSpace D, ω α = 0) ↔ D ≤ W

/-- Riemann–Roch duality criterion characterizing a canonical divisor `W`. -/
def IsCanonicalDivisor (W : Divisor k F) : Prop :=
  ∀ D : Divisor k F,
    (riemannRochDim D : ℤ) + genus k F = D.degree + 1 + riemannRochDim (W - D)

/-- Divisor `W` associated with a derivation `d`. -/
def IsDerivationDivisor (d : Derivation k F F) (W : Divisor k F) : Prop :=
  ∀ P : Place k F, W P = -P.ord (d P.u)

end CoreDefinitions

/-- Morphism of function fields `(F / k) → (E / k')`. -/
@[ext] structure FunctionFieldMorphism (k F k' E : Type) [Field k] [Field F] [Algebra k F]
    [Field k'] [Field E] [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section MorphismDefs

variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F]
  [Field k'] [Field E] [Algebra k' E] [Field k''] [Field G] [Algebra k'' G]

/-- Composition of function field morphisms. -/
def FunctionFieldMorphism.comp (n : FunctionFieldMorphism k' E k'' G)
    (m : FunctionFieldMorphism k F k' E) : FunctionFieldMorphism k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (FunctionFieldMorphism k F k F) where
  mul := FunctionFieldMorphism.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Function field morphism induced by a `k`-algebra homomorphism `F →ₐ[k] E`. -/
def FunctionFieldMorphism.baseChange {E : Type} [Field E] [Algebra k E]
    (φ : F →ₐ[k] E) : FunctionFieldMorphism k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

/-- Extension degree `[E : φ(F)]` of a morphism. -/
def FunctionFieldMorphism.degree (m : FunctionFieldMorphism k F k' E) : ℕ :=
  finrank m.φ.fieldRange E

/-- Place `Q` of `E` lies over place `P` of `F` under `m`. -/
def FunctionFieldMorphism.Over (m : FunctionFieldMorphism k F k' E)
    (Q : Place k' E) (P : Place k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

/-- Place of `F` lying below `Q`. -/
def FunctionFieldMorphism.placeMap [Nonempty (Place k F)]
    (m : FunctionFieldMorphism k F k' E) (Q : Place k' E) : Place k F :=
  Classical.epsilon (m.Over Q)

/-- Ramification index `e(Q / P)` of `m` at `Q`. -/
def FunctionFieldMorphism.e [Nonempty (Place k F)]
    (m : FunctionFieldMorphism k F k' E) (Q : Place k' E) : ℤ :=
  Q.ord (m.φ (m.placeMap Q).u)

/-- Predicate that a morphism is unramified at every place `Q`. -/
def FunctionFieldMorphism.IsUnramified [Nonempty (Place k F)]
    (m : FunctionFieldMorphism k F k' E) : Prop :=
  ∀ Q, m.e Q = 1

/-- Pushforward of divisors along `m`. -/
def FunctionFieldMorphism.push [Nonempty (Place k F)]
    (m : FunctionFieldMorphism k F k' E) : Divisor k' E →ₗ[ℤ] Divisor k F :=
  Finsupp.lmapDomain ℤ ℤ m.placeMap

/-- Pullback of divisors along `m`. -/
def FunctionFieldMorphism.pull [Nonempty (Place k F)]
    (m : FunctionFieldMorphism k F k' E) : Divisor k F →ₗ[ℤ] Divisor k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.placeMap Q = P), m.e Q • point Q

/-- Field norm `N_{E / φ(F)}(f)` viewed in `F`. -/
def FunctionFieldMorphism.norm (m : FunctionFieldMorphism k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end MorphismDefs

-- Project 11 · P.M01156 · lines 10–337
section WeakApproximation

variable {k F : Type} [Field k] [Field F] [Algebra k F] {t : F}
open Polynomial

theorem valuation_constant_le_one (P : Place k F) (a : k) : P.1 (algebraMap k F a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (P.2.2 a h).le

theorem residue_representative_unique (P : Place k F) {f : F} {a b : k}
    (ha : P.1 (f - algebraMap k F a) < 1) (hb : P.1 (f - algebraMap k F b) < 1) : a = b := by
  by_contra c
  have := P.1.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left, ← map_sub, P.2.2 _ (sub_ne_zero.2 c)] at this
  exact this.false

theorem val_le_one_of_sub_constant_lt_one (P : Place k F) {f : F} {a : k}
    (ha : P.1 (f - algebraMap k F a) < 1) : P.1 f ≤ 1 := by
  simpa using P.1.map_add_le ha.le (valuation_constant_le_one P a)

theorem transcendental_of_not_constant [IsAlgClosed k] {u : F}
    (h : ∀ a, algebraMap k F a ≠ u) : Transcendental k u := fun c =>
  (minpoly.mem_range_of_degree_eq_one k u (IsAlgClosed.degree_eq_one_of_irreducible k
    (minpoly.irreducible c.isIntegral))).elim h

theorem valuation_aeval_le_one (P : Place k F) {f : F} (hf : P.1 f ≤ 1) (q : k[X]) :
    P.1 (aeval f q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_constant_le_one P _) (pow_le_one' hf _)

theorem exists_polynomial_fraction_tower (h : Transcendental k t) :
    ∃ (_ : Algebra k[X] k⟮t⟯) (_ : Algebra k[X] F)
      (_ : IsScalarTower k[X] k⟮t⟯ F) (_ : IsFractionRing k[X] k⟮t⟯),
      ∀ q, algebraMap k[X] F q = aeval t q := by
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra
  let _ : Algebra k[X] F := (aeval t).toRingHom.toAlgebra
  have e : ∀ q, algebraMap k⟮t⟯ F (algebraMap k[X] k⟮t⟯ q) = aeval t q := fun q =>
    (aeval_algebraMap_apply F (AdjoinSimple.gen k t) q).symm
  have : FaithfulSMul k[X] k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hEq =>
      transcendental_iff_injective.1 h (by rw [← e, ← e, hEq])
  refine ⟨_, _, IsScalarTower.of_algebraMap_eq fun q => (e q).symm,
    IsFractionRing.of_field _ _ fun z => ?_, fun _ => rfl⟩
  obtain ⟨a, b, hEq⟩ := (mem_adjoin_simple_iff k z.1).1 z.2
  exact ⟨a, b, (algebraMap k⟮t⟯ F).injective (by rw [map_div₀, e, e]; exact hEq)⟩

theorem exists_place_of_valuation_subring_of_transcendental (h : Transcendental k t)
    [FiniteDimensional k⟮t⟯ F] [Algebra.IsSeparable k⟮t⟯ F]
    (O : ValuationSubring F) (top : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) (ht : t ∈ O) :
    ∃ P : Place k F, P.1.valuationSubring = O := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower h
  let A := integralClosure k[X] F
  have : IsDedekindDomain A := integralClosure.isDedekindDomain k[X] k⟮t⟯ F
  have : IsFractionRing A F := integralClosure.isFractionRing_of_finite_extension k⟮t⟯ F
  have m : ∀ q, algebraMap k[X] F q ∈ O := fun q => by
    rw [e, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)
  let _ : Algebra k[X] O := ((algebraMap k[X] F).codRestrict O m).toAlgebra
  have : IsScalarTower k[X] O F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have m' : ∀ x : A, x.1 ∈ O := fun x => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (x.2.tower_top (A := O))
    exact hy ▸ y.2
  let I := (IsLocalRing.maximalIdeal O).comap ((algebraMap A F).codRestrict O m')
  have inv : ∀ s ∉ I, (algebraMap A F s)⁻¹ ∈ O := fun s hs => by
    rw [← O.valuation_le_one_iff, map_inv₀,
      show O.valuation (algebraMap A F s) = 1 from (O.valuation_eq_one_iff ⟨_, m' s⟩).1
        (IsLocalRing.notMem_maximalIdeal.1 hs), inv_one]
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨I, Ideal.comap_isPrime _ _, fun c => top
    (eq_top_iff.2 fun x _ => by
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [div_eq_mul_inv]
      exact mul_mem (m' a) (inv s (by rw [c]; exact nonZeroDivisors.ne_zero hs)))⟩
  refine ⟨⟨v.valuation F, v.valuation_surjective F, fun a ha => ?_⟩,
    v.valuationSubringAtPrime_eq_valuationSubring.symm.trans
      (ValuationSubring.eq_of_le_of_ne_top _ ?_ top)⟩
  · have hLe : ∀ a : k, v.valuation F (algebraMap k F a) ≤ 1 := fun a => by
      rw [← aeval_C t, ← e]
      exact v.valuation_le_one (algebraMap k[X] A _)
    refine (hLe a).antisymm ?_
    have := hLe a⁻¹
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      ((_root_.map_ne_zero _).2 ha)))] at this
  · rintro x ⟨a, s, hs, rfl⟩
    exact mul_mem (m' a) (by simpa using inv s hs)

theorem valuation_uniformizer (P : Place k F) : P.1 P.u = WithZero.exp (-1) :=
  (P.2.1 _).choose_spec

theorem uniformizer_ne_zero (P : Place k F) : P.u ≠ 0 :=
  fun e => by simpa [e] using (valuation_uniformizer P).symm

theorem transcendental_of_val_ne_one [IsAlgClosed k] (P : Place k F) (h₀ : t ≠ 0)
    (h₁ : P.1 t ≠ 1) : Transcendental k t :=
  transcendental_of_not_constant fun a e =>
    h₁ (e ▸ P.2.2 a fun c => h₀ (by rw [← e, c, map_zero]))

theorem uniformizer_transcendental [IsAlgClosed k] (P : Place k F) : Transcendental k P.u :=
  transcendental_of_val_ne_one P (uniformizer_ne_zero P) (by
    rw [valuation_uniformizer, ← WithZero.exp_zero, Ne, WithZero.exp_inj]
    omega)

theorem place_eq_of_valuation_subring_le {P Q : Place k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := by
  have u0 : P.u ≠ 0 := uniformizer_ne_zero P
  have hQ : ∀ f ≠ 0, Q.1 f = WithZero.exp (-WithZero.log (P.1 f) * WithZero.log (Q.1 P.u)) :=
    fun f hf => by
      have h1 : P.1 (f * P.u ^ WithZero.log (P.1 f)) = 1 := by
        rw [map_mul, map_zpow₀, valuation_uniformizer P, ← WithZero.exp_zsmul, smul_eq_mul,
          mul_neg_one, WithZero.exp_neg, WithZero.exp_log ((_root_.map_ne_zero _).2 hf),
          mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hf)]
      have h2 := h _ (by rw [map_inv₀, h1, inv_one])
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
        (mul_ne_zero hf (zpow_ne_zero _ u0))))] at h2
      have h3 := (h _ h1.le).antisymm h2
      rw [map_mul, map_zpow₀] at h3
      rw [← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log ((_root_.map_ne_zero _).2 u0),
        zpow_neg]
      exact eq_inv_of_mul_eq_one_left h3
  have h1 := hQ Q.u (uniformizer_ne_zero Q)
  rw [valuation_uniformizer Q, WithZero.exp_inj] at h1
  have h2 : WithZero.log (Q.1 P.u) ≤ 0 := by
    rw [WithZero.log_le_iff_le_exp ((_root_.map_ne_zero _).2 u0)]
    exact h _ (by rw [valuation_uniformizer P, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h3 : WithZero.log (Q.1 P.u) = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h1.symm with e | e <;> omega
  refine Subtype.ext (Valuation.ext fun f => ?_)
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [hQ f hf, h3, neg_mul_neg, mul_one, WithZero.exp_log ((_root_.map_ne_zero _).2 hf)]

theorem finite_dimensional_of_transcendental [h : HasParameter k F] {u : F}
    (hu : Transcendental k u) : FiniteDimensional k⟮u⟯ F := by
  obtain ⟨t, ht, _⟩ := h.ex
  let e := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮t⟯ F).comp e.toRingHom).toAlgebra
  have : FunctionField k F := Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F)
    (RingHom.ext fun x => congrArg (algebraMap k⟮t⟯ F) (e.apply_symm_apply x))
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg (algebraMap k⟮t⟯ F) (e.commutes a)).symm
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hu

theorem exists_residue_representative [IsAlgClosed k] [HasParameter k F] (P : Place k F)
    {f : F} (hf : P.1 f ≤ 1) : ∃ a : k, P.1 (f - algebraMap k F a) < 1 := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower (uniformizer_transcendental P)
  have := finite_dimensional_of_transcendental (uniformizer_transcendental P)
  obtain ⟨Q, hQNeZero, hQ⟩ := (IsFractionRing.isAlgebraic_iff k[X] k⟮P.u⟯ F).2
    (Algebra.IsAlgebraic.isAlgebraic f)
  have u1 : P.1 P.u < 1 := by
    rw [valuation_uniformizer P, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  obtain ⟨n, Q, h1, rfl⟩ := WfDvdMonoid.max_power_factor' hQNeZero (x := C X)
    fun c => not_isUnit_X (isUnit_C.1 c)
  rw [map_mul, map_pow, aeval_C, e, aeval_X, mul_eq_zero, or_iff_right
    (pow_ne_zero _ (uniformizer_ne_zero P))] at hQ
  let g := Q.map (evalRingHom 0)
  have hGNeZero : g ≠ 0 := fun c => h1 ((C_dvd_iff_dvd_coeff _ _).2 fun i => X_dvd_iff.2 (by
    simpa [g, coeff_zero_eq_eval_zero] using congrArg (coeff · i) c))
  have h2 : P.1 (aeval f g) < 1 := by
    rw [← P.1.map_neg, ← zero_sub, ← hQ, aeval_eq_sum_range,
      aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), ← Finset.sum_sub_distrib]
    refine P.1.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_mul, e, coeff_map, coe_evalRingHom,
      ← coeff_zero_eq_eval_zero, ← aeval_C P.u, ← map_sub,
      ← eq_sub_of_add_eq (X_mul_divX_add _), map_mul, map_mul, map_mul, aeval_X, map_pow,
      mul_assoc]
    exact (mul_le_of_le_one_right'
      (mul_le_one' (valuation_aeval_le_one P u1.le _) (pow_le_one' hf _))).trans_lt u1
  by_contra! c
  rw [(IsAlgClosed.splits g).eq_prod_roots, map_mul, map_mul, aeval_C,
    P.2.2 _ (leadingCoeff_ne_zero.2 hGNeZero), one_mul, map_multiset_prod,
    map_multiset_prod] at h2
  refine h2.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  simp only [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  simpa using c a

theorem exists_separating_parameter [IsAlgClosed k] [h : HasParameter k F] :
    ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := by
  obtain ⟨t, ht, _⟩ := h.ex
  have : Algebra.EssFiniteType k k⟮t⟯ :=
    essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k k⟮t⟯ F
  obtain ⟨s, h1, h2⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have h3 : IsTranscendenceBasis k fun _ : Unit => t :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2 (by
      rw [← isAlgebraic_adjoin_iff_top, Set.range_const]
      infer_instance)
  have h4 := h1.cardinalMk_eq h3
  rw [Cardinal.mk_coe_finset, Cardinal.mk_punit, Nat.cast_eq_one, Finset.card_eq_one] at h4
  obtain ⟨u, rfl⟩ := h4
  exact ⟨u, h1.1.transcendental ⟨u, by simp⟩, by rwa [Finset.coe_singleton] at h2⟩

theorem separable_of_no_proper_power [IsAlgClosed k] [HasParameter k F]
    (ht : Transcendental k t) (h : ∀ p : ℕ, p ≠ 1 → ∀ x, x ^ p ≠ t) :
    Algebra.IsSeparable k⟮t⟯ F := by
  have := finite_dimensional_of_transcendental ht
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, hs, _⟩ := exists_separating_parameter (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ x, x ^ p ∈ E := fun x => ⟨x, rfl⟩
  have root : ∀ x : F, aeval x (X ^ p - C (⟨_, mem x⟩ : E)) = 0 := fun x => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ x : F, IsIntegral E x := fun x => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root x⟩
  have h1 : E⟮s⟯ = ⊤ := eq_top_iff.2 fun x _ => by
    have a : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have b : x ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at b
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField a)).2 ?_ b
    rintro _ ⟨y, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) := h1 ▸ adjoin.finiteDimensional (int s)
  have hIrr : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h p hp.out.ne_one y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have d1 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic hIrr (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have d2 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have h2 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← h1, adjoin.finrank (int s), adjoin.finrank (int t), d1])
  have h3 : ∀ M : Subfield F, (∀ x, x ^ p ∈ M) → t ∈ M → ∀ x, x ∈ M := fun M a b x =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, y, e⟩ => e ▸ a y)).2 b
      (h2.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have h4 : ∀ n, (∀ x : F, x ^ p ^ n ∈ K) → ∀ x, x ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun a => ih (h3 (K.toSubfield.comap (iterateFrobenius F p n)) (fun x => ?_) ?_)
      · change (x ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact a x
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun x _ =>
    h4 (IsPurelyInseparable.exponent K F) (fun y => ?_) x)
  obtain ⟨z, hz⟩ := IsPurelyInseparable.exponent_def' K p y
  exact hz ▸ z.2

theorem eventually_val_mul_pow_lt (Q : Place k F) {y : F} (h : Q.1 y < 1) (z : F) (m : ℤ) :
    ∀ᶠ N : ℕ in Filter.atTop, Q.1 (z * y ^ N) < WithZero.exp m := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h1 : Q.1 y ≤ WithZero.exp (-1) := by
    rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using h
  filter_upwards [Filter.eventually_gt_atTop (WithZero.log (Q.1 z) - m).toNat] with N hN
  rw [map_mul, map_pow, ← WithZero.exp_log ((_root_.map_ne_zero Q.1).2 hz)]
  refine (mul_le_mul_right (pow_le_pow_left' h1 _) _).trans_lt ?_
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
  simp only [smul_neg, nsmul_eq_mul, mul_one]
  omega

theorem val_div_one_add_of_one_lt (Q : Place k F) {y : F} (h : 1 < Q.1 y) :
    Q.1 (y / (1 + y)) = 1 := by
  rw [map_div₀, Q.1.map_add_eq_of_lt_right (by rwa [map_one]), div_self (zero_lt_one.trans h).ne']

theorem val_div_one_add_of_lt_one (Q : Place k F) {y : F} (h : Q.1 y < 1) :
    Q.1 (y / (1 + y)) = Q.1 y := by
  rw [map_div₀, Q.1.map_one_add_of_lt h, div_one]

theorem exists_element_separating_places {P Q : Place k F} (h : P ≠ Q) :
    ∃ z, 1 < P.1 z ∧ Q.1 z < 1 := by
  have c : ∀ {P Q : Place k F}, P ≠ Q → ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := fun h => by
    by_contra! e
    exact h (place_eq_of_valuation_subring_le e)
  obtain ⟨a, a1, a2⟩ := c h
  obtain ⟨b, b1, b2⟩ := c h.symm
  have a0 : a ≠ 0 := fun e => by simp [e] at a2
  refine ⟨b / a, ?_, ?_⟩ <;> rw [map_div₀]
  · exact (one_lt_div₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 a0))).2 (a1.trans_lt b2)
  · exact (div_lt_one₀ (zero_lt_one.trans a2)).2 (b1.trans_lt a2)

theorem exists_element_separating_finset (P : Place k F) (S : Finset (Place k F)) (h : P ∉ S) :
    ∃ y, 1 < P.1 y ∧ ∀ Q ∈ S, Q.1 y < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨P.u⁻¹, ?_, by simp⟩
    rw [map_inv₀, valuation_uniformizer, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]
    omega
  | insert R S _ ih =>
    rw [Finset.mem_insert, not_or] at h
    obtain ⟨y, hy1, y2⟩ := ih h.2
    obtain ⟨z, hz1, hz2⟩ := exists_element_separating_places h.1
    obtain ⟨N, h1, h2⟩ := (((Filter.eventually_all_finset S).2 fun Q hQ =>
      eventually_val_mul_pow_lt Q (y2 Q hQ) z 0).and (Filter.eventually_ne_atTop 0)).exists
    have p1 : 1 < P.1 (y ^ N) := by rw [map_pow]; exact one_lt_pow₀ hy1 h2
    rcases le_or_gt (R.1 y) 1 with c | c
    · refine ⟨z * y ^ N, by rw [map_mul]; exact one_lt_mul_of_lt_of_le' hz1 p1.le,
        (Finset.forall_mem_insert ..).2 ⟨?_, h1⟩⟩
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' c _)).trans_lt hz2
    · refine ⟨z * (y ^ N / (1 + y ^ N)), by rwa [map_mul, val_div_one_add_of_one_lt P p1, mul_one],
        (Finset.forall_mem_insert ..).2 ⟨?_, fun Q hQ => ?_⟩⟩
      · rwa [map_mul, val_div_one_add_of_one_lt R (by rw [map_pow]; exact one_lt_pow₀ c h2),
          mul_one]
      · rw [map_mul, val_div_one_add_of_lt_one Q (by rw [map_pow]; exact pow_lt_one' (y2 Q hQ) h2),
          ← map_mul]
        exact h1 Q hQ

theorem weak_approximation_exact_valuations (S : Finset (Place k F)) (a : Place k F → F)
    (n : Place k F → ℤ) : ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := by
  classical
  have key : ∀ (P : Place k F) (b : F), ∃ e, P.1 (e - b) < WithZero.exp (n P) ∧
      ∀ Q ∈ S.erase P, Q.1 e < WithZero.exp (n Q) := fun P b => by
    obtain ⟨y, hy1, y2⟩ :=
      exists_element_separating_finset P (S.erase P) (Finset.notMem_erase P S)
    obtain ⟨N, ⟨h1, h2⟩, h3⟩ := ((((Filter.eventually_all_finset _).2 fun Q hQ =>
      eventually_val_mul_pow_lt Q (y2 Q hQ) b (n Q)).and (Filter.eventually_ne_atTop 0)).and
      (eventually_val_mul_pow_lt P (y := y⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy1)
        b (n P))).exists
    have p1 : 1 < P.1 (y ^ N) := by rw [map_pow]; exact one_lt_pow₀ hy1 h2
    have p2 := P.1.map_add_eq_of_lt_right (x := 1) (y := y ^ N) (by rwa [map_one])
    have hNe : 1 + y ^ N ≠ 0 := fun e => by
      rw [e, map_zero] at p2
      exact (zero_lt_one.trans p1).ne p2
    refine ⟨b * (y ^ N / (1 + y ^ N)), ?_, fun Q hQ => ?_⟩
    · rw [show b * (y ^ N / (1 + y ^ N)) - b = -(b * (1 + y ^ N)⁻¹) by field_simp; ring,
        Valuation.map_neg, map_mul, map_inv₀, p2, ← map_inv₀, ← map_mul, ← inv_pow]
      exact h3
    · rw [map_mul, val_div_one_add_of_lt_one Q (by rw [map_pow]; exact pow_lt_one' (y2 Q hQ) h2),
        ← map_mul]
      exact h1 Q hQ
  choose e e1 e2 using fun P => key P (a P + P.u ^ (-n P))
  refine ⟨∑ P ∈ S, e P, fun P hP => ?_⟩
  have h1 : P.1 (P.u ^ (-n P)) = WithZero.exp (n P) := by
    rw [map_zpow₀, valuation_uniformizer, ← WithZero.exp_zsmul]
    simp
  rw [← Finset.add_sum_erase _ _ hP, show e P + ∑ Q ∈ S.erase P, e Q - a P = P.u ^ (-n P) +
    (e P - (a P + P.u ^ (-n P)) + ∑ Q ∈ S.erase P, e Q) by ring, P.1.map_add_eq_of_lt_left, h1]
  rw [h1]
  exact P.1.map_add_lt (e1 P) (P.1.map_sum_lt WithZero.exp_ne_zero fun Q hQ =>
    e2 Q P (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hQ).symm, hP⟩))

end WeakApproximation

-- Project 11 · P.M03906 · lines 10–225
section PlacesAndResidues

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
theorem mem_riemann_roch_iff_valuation_le {D : Divisor k F} {f : F} :
    f ∈ riemannRochSpace D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [HasParameter k F] in
theorem mem_riemann_roch_iff_neg_le_order {D : Divisor k F} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochSpace D ↔ ∀ P, -D P ≤ P.ord f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [Place.ord, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [HasParameter k F] in
theorem divisor_space_mono {D E : Divisor k F} (h : D ≤ E) :
    riemannRochSpace D ≤ riemannRochSpace E :=
  fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [HasParameter k F] in
theorem mul_mem_riemannRochSpace {D E : Divisor k F} {f g : F}
    (hf : f ∈ riemannRochSpace D) (hg : g ∈ riemannRochSpace E) :
    f * g ∈ riemannRochSpace (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.val_eq_exp_neg_ord (P : Place k F) {f : F} (hf : f ≠ 0) :
    P.1 f = WithZero.exp (-P.ord f) := by
  rw [Place.ord, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ord_mul (P : Place k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f * g) = P.ord f + P.ord g := by
  rw [Place.ord, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ord_zpow (P : Place k F) (f : F) (n : ℤ) : P.ord (f ^ n) = n * P.ord f := by
  rw [Place.ord, map_zpow₀, WithZero.log_zpow, Place.ord, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ord_algebraMap (P : Place k F) (a : k) : P.ord (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [Place.ord]
  · simp [Place.ord, P.2.2 a h]

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ord_nonneg_iff_val_le_one (P : Place k F) (f : F) : 0 ≤ P.ord f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [Place.ord]
  · rw [P.val_eq_exp_neg_ord h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ord_pos_iff_val_lt_one (P : Place k F) {f : F} (hf : f ≠ 0) :
    0 < P.ord f ↔ P.1 f < 1 := by
  rw [P.val_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.uniformizer_spec (P : Place k F) :
    P.1 P.u = WithZero.exp (-1) ∧ P.ord P.u = 1 ∧ P.u ≠ 0 :=
  ⟨valuation_uniformizer P, by rw [Place.ord, valuation_uniformizer, WithZero.log_exp, neg_neg],
    uniformizer_ne_zero P⟩

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.eq_of_valuation_subring_le {P Q : Place k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q :=
  place_eq_of_valuation_subring_le h

omit [HasParameter k F] in
theorem transcendental_iff_not_constant {f : F} :
    Transcendental k f ↔ f ∉ Set.range (algebraMap k F) :=
  ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a),
    fun h => transcendental_of_not_constant fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem finite_dimensional_over_parameter {t : F} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ F :=
  finite_dimensional_of_transcendental ht

theorem exists_separating_function : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F :=
  exists_separating_parameter

theorem separable_of_order_eq_one (P : Place k F) {t : F} (ht : P.ord t = 1) :
    Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, Place.ord] at ht
  refine separable_of_no_proper_power
    (transcendental_of_val_ne_one P t0 ((P.ord_pos_iff_val_lt_one t0).1 (by omega)).ne)
    fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, Place.ord_zpow] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem Place.valuation_sub_ev_lt_one (P : Place k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [Place.ev, dite_eq_left (exists_residue_representative P hf)]
  exact (exists_residue_representative P hf).choose_spec

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ev_eq_of_residue (P : Place k F) {f : F} {a : k}
    (ha : P.1 (f - algebraMap k F a) < 1) : P.ev f = a := by
  rw [Place.ev, dite_eq_left ⟨a, ha⟩]
  exact residue_representative_unique P
    (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [HasParameter k F] in
theorem Place.ev_eq_zero_of_one_lt (P : Place k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 :=
  dite_eq_right fun ⟨_, h⟩ => hf.not_ge (val_le_one_of_sub_constant_lt_one P h)

theorem Place.ev_eq_zero_iff_lt_one (P : Place k F) {f : F} (hf : P.1 f ≤ 1) :
    P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.valuation_sub_ev_lt_one hf,
    fun e => P.ev_eq_of_residue (by simpa using e)⟩

theorem Place.ev_add (P : Place k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.ev_eq_of_residue (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (Place.valuation_sub_ev_lt_one P hf) (Place.valuation_sub_ev_lt_one P hg))

theorem Place.ev_mul (P : Place k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.ev_eq_of_residue (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (Place.valuation_sub_ev_lt_one P hf)
  · exact (mul_le_of_le_one_left' (valuation_constant_le_one P _)).trans_lt
      (Place.valuation_sub_ev_lt_one P hg))

theorem Place.exists_residue_ring_hom (P : Place k F) :
    ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.ev_eq_of_residue (by simp)
     map_zero' := P.ev_eq_of_residue (by simp)
     map_mul' f g := P.ev_mul f.2 g.2
     map_add' f g := P.ev_add f.2 g.2 }, fun _ => rfl⟩

theorem Place.valuation_le_one_and_ev_aeval (P : Place k F) {σ : Type} (f : σ → F)
    (hf : ∀ i, P.1 (f i) ≤ 1) (G : MvPolynomial σ k) :
    P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨valuation_constant_le_one P a, P.ev_eq_of_residue (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [Place.ev_add P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [Place.ev_mul P hp.1 (hf i), hp.2]⟩

theorem exists_place_of_valuation_subring (O : ValuationSubring F) (hO : O ≠ ⊤)
    (hk : ∀ a : k, algebraMap k F a ∈ O) : ∃ P : Place k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := exists_separating_function (k := k) (F := F)
  have := finite_dimensional_over_parameter ht
  suffices ∃ P : Place k F, P.1.valuationSubring = O from
    this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact exists_place_of_valuation_subring_of_transcendental ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := finite_dimensional_over_parameter ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact exists_place_of_valuation_subring_of_transcendental ht' O hO hk h

theorem exists_place_over_nonzero_ideal (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥)
    (h1 : I ≠ ⊤) : ∃ P : Place k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := k) O
    (fun e => h4 x hx (fun c => x0 (Subtype.ext c)) (e ▸ trivial))
    fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem exists_place_valuation_sub_constant_lt_one {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : Place k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := exists_place_over_nonzero_ideal (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance infinitePlaces : Infinite (Place k F) := by
  obtain ⟨t, ht, -⟩ := HasParameter.ex (k := k) (F := F)
  choose P hP using exists_place_valuation_sub_constant_lt_one ht
  exact Infinite.of_injective P fun a b e => residue_representative_unique (P b) (e ▸ hP a) (hP b)

theorem lead (D : Divisor k F) (P : Place k F) : ∃ l : riemannRochSpace D →ₗ[k] k,
    (∀ f : riemannRochSpace D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : riemannRochSpace D, l f = 0 ↔ (f : F) ∈ riemannRochSpace (D - point P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, valuation_uniformizer P, ← WithZero.exp_zsmul, smul_eq_mul,
      mul_neg_one, WithZero.exp_neg, div_eq_mul_inv]
  have hNormLe : ∀ f : riemannRochSpace D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact mem_riemann_roch_iff_valuation_le.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, Place.ev_add P (hNormLe f) (hNormLe g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc,
        Place.ev_mul P (valuation_constant_le_one P a) (hNormLe f),
        P.ev_eq_of_residue (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (Place.ev_eq_zero_iff_lt_one P (hNormLe f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, mem_riemann_roch_iff_valuation_le]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | hNe
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne hNe] using mem_riemann_roch_iff_valuation_le.1 f.2 v

omit [IsAlgClosed k] [HasParameter k F] in
theorem approx (S : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) :=
  weak_approximation_exact_valuations S a n

theorem isIntegral_of_valuation_bounds (A : Subalgebra k F) {f : F}
    (h : ∀ P : Place k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1)
    (_hA : ∃ t ∈ A, Transcendental k t) : IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ :=
      exists_place_of_valuation_subring (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end PlacesAndResidues

-- Project 11 · P.M35733 · lines 10–443
namespace DivisorTheory

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [HasParameter K F] {t : F}
set_option linter.unusedSectionVars false

structure IsTranscendentalParameter (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]
    (t : F) : Prop where
  tr : Transcendental K t

def hasDivisor (f : F) (D : Divisor K F) : Prop :=
  ∀ v : Place K F, v.1 f = WithZero.exp (-D v)

def IsPoleDivisor (t : F) (H : Divisor K F) : Prop :=
  ∀ v : Place K F, WithZero.exp (H v) = max 1 (v.1 t)

theorem IsTranscendentalParameter.fin (h : IsTranscendentalParameter K t) :
    FiniteDimensional K⟮t⟯ F :=
  finite_dimensional_over_parameter h.tr

theorem IsTranscendentalParameter.of_transcendental (_ : IsTranscendentalParameter K t)
    {u : F} (hu : Transcendental K u) : IsTranscendentalParameter K u := ⟨hu⟩

theorem IsTranscendentalParameter.inv (h : IsTranscendentalParameter K t) :
    IsTranscendentalParameter K t⁻¹ := ⟨fun c => h.tr (IsAlgebraic.inv_iff.1 c)⟩

theorem IsTranscendentalParameter.exists_place_valuation_sub_constant_lt_one
    (h : IsTranscendentalParameter K t) (a : K) :
    ∃ P : Place K F, P.1 (t - algebraMap K F a) < 1 :=
  FunctionField.exists_place_valuation_sub_constant_lt_one h.tr a

theorem IsTranscendentalParameter.lead (_ : IsTranscendentalParameter K t) (D : Divisor K F)
    (P : Place K F) : ∃ l : riemannRochSpace D →ₗ[K] K,
    (∀ f : riemannRochSpace D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : riemannRochSpace D, l f = 0 ↔ (f : F) ∈ riemannRochSpace (D - point P) :=
  FunctionField.lead D P

theorem IsTranscendentalParameter.valuation_sub_ev_lt_one (_ : IsTranscendentalParameter K t)
    (P : Place K F) {f : F} (hf : P.1 f ≤ 1) : P.1 (f - algebraMap K F (P.ev f)) < 1 :=
  P.valuation_sub_ev_lt_one hf

open WithZero Polynomial

theorem degree_nonneg {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun x _ => h x

theorem nonneg_finsupp_induction {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) : p D := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (degree_nonneg hD)
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have k : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e
        simp
        omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ k (ih k (by rw [map_sub, hN, Finsupp.degree_single]; omega))

theorem valuation_algebra_map_le_one (P : Place K F) (a : K) : P.1 (algebraMap K F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem constant_or_transcendental (K : Type) {F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (f : F) : (∃ a, f = algebraMap K F a) ∨ Transcendental K f := by
  refine (em (IsAlgebraic K f)).imp (fun h => ?_) id
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  exact ⟨a, ha.symm⟩

theorem valuation_aeval_le_one (P : Place K F) {x : F} (h : P.1 x ≤ 1) (q : K[X]) :
    P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_algebra_map_le_one P _) (pow_le_one' h _)

theorem exists_separating_function_regular_on (S : Finset (Place K F)) {P Q : Place K F}
    (hQ : P ≠ Q) : ∃ b, P.1 b = 1 ∧ Q.1 b < 1 ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
  classical
  obtain ⟨a, a1, a2⟩ : ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := by
    by_contra! e
    exact hQ (Place.eq_of_valuation_subring_le e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert P S).image fun R => R.ev a)
  have hSubGtOne : ∀ R : Place K F, 1 < R.1 a → 1 < R.1 (a - algebraMap K F c) := fun R e => by
    rwa [R.1.map_sub_eq_of_lt_left ((valuation_algebra_map_le_one R c).trans_lt e)]
  have hSubEqOne : ∀ R ∈ insert P S, R.1 a ≤ 1 → R.1 (a - algebraMap K F c) = 1 :=
    fun R hR e =>
      le_antisymm (R.1.map_sub_le e (valuation_algebra_map_le_one R c)) (not_lt.1 fun e' =>
        hc (Finset.mem_image.2 ⟨R, hR, R.ev_eq_of_residue e'⟩))
  refine ⟨(a - algebraMap K F c)⁻¹, by rw [map_inv₀, hSubEqOne P (by simp) a1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hSubGtOne Q a2), fun R hR => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (R.1 a) 1 with e | e
  · exact (hSubEqOne R (by simp [hR]) e).ge
  · exact (hSubGtOne R e).le

theorem lt_one_iff_le_exp_neg_one {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

theorem approx (S : Finset (Place K F)) (P : Place K F) (n : Place K F → ℤ) :
    ∃ z, P.1 z = exp (n P) ∧ ∀ Q ∈ S, Q.1 z ≤ exp (n Q) := by
  classical
  have u0 : P.u ^ (-n P) ≠ 0 :=
    zpow_ne_zero _ fun e => by simpa [e] using P.uniformizer_spec.1.symm
  have k : ∀ Q : Place K F,
      ∃ b, P.1 b = 1 ∧ Q.1 (P.u ^ (-n P) * b) ≤ exp (n Q) ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
    intro Q
    by_cases e : P = Q
    · refine ⟨1, map_one _, ?_, fun R _ => (map_one _).le⟩
      rw [← e, mul_one, map_zpow₀, P.uniformizer_spec.1, ← exp_zsmul]
      simp
    obtain ⟨b, hbOne, hLT, hAux⟩ := exists_separating_function_regular_on S e
    refine ⟨b ^ (log (Q.1 (P.u ^ (-n P))) - n Q).toNat, by rw [map_pow, hbOne, one_pow], ?_,
      fun R hR => by rw [map_pow]; exact pow_le_one' (hAux R hR) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero Q.1).2 u0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (lt_one_iff_le_exp_neg_one.1 hLT) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b hbOne hLT hAux using k
  refine ⟨P.u ^ (-n P) * ∏ Q ∈ S, b Q, ?_, fun Q hQ => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun Q _ => hbOne Q, map_zpow₀,
      P.uniformizer_spec.1, ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hQ, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one fun R _ => hAux R Q hQ)).trans (hLT Q)

theorem linear_indep_of_effective_poles (S : Finset (Place K F)) {E : Divisor K F} (hE : 0 ≤ E) :
    E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0 := by
  refine nonneg_finsupp_induction (p := fun E : Divisor K F => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun c _ => Subsingleton.elim _ _⟩)
    (fun E P hE ih hS => ?_) hE
  have le : ∀ Q, E Q ≤ (E + point P) Q := fun Q => by
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q
  have hENonneg : ∀ Q, 0 ≤ E Q := hE
  have hP : P ∈ S := hS (Finsupp.mem_support_iff.2 (by have := hENonneg P; simp; omega))
  obtain ⟨N, z, e, hConstReduction, hProductReduction⟩ := ih fun Q hQ => hS (Finsupp.mem_support_iff.2
    (((hENonneg Q).lt_of_ne' (Finsupp.mem_support_iff.1 hQ)).trans_le (le Q)).ne')
  obtain ⟨w, hwApprox, hwSpec⟩ := approx S P fun Q => -E Q
  refine ⟨N + 1, Fin.cons w z, by simp [e], fun i Q hQ => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((hwSpec Q hQ).trans ?_) (fun i => hConstReduction i Q hQ) i
    rw [← exp_zero, exp_le_exp]
    simpa using hENonneg Q
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have k := hProductReduction (fun i => c i.succ) fun Q hQ => by
    rw [← add_sub_cancel_left (c 0 • w) (∑ i : Fin N, c i.succ • z i)]
    refine Q.1.map_sub_le ((hc Q hQ).trans (exp_le_exp.2 (neg_le_neg (le Q)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one Q _)).trans (hwSpec Q hQ)
  have k' : ∀ i : Fin N, c i.succ = 0 := congrFun k
  funext i
  refine Fin.cases (by_contra fun c0 => ?_) k' i
  have := hc P hP
  simp only [k', zero_smul, Finset.sum_const_zero, add_zero] at this
  rw [Algebra.smul_def, map_mul, P.2.2 _ c0, one_mul, hwApprox, exp_le_exp] at this
  simp at this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem degree_le_finrank_of_zeros {x : F} (h : IsTranscendentalParameter K x)
    {E : Divisor K F} (hE : 0 ≤ E) (hx : ∀ P ∈ E.support, P.1 x ≤ exp (-E P)) :
    E.degree ≤ finrank K⟮x⟯ F := by
  obtain ⟨N, z, e, hConstReduction, hProductReduction⟩ :=
    linear_indep_of_effective_poles E.support hE le_rfl
  have x0 : x ≠ 0 := fun e => h.tr (e ▸ isAlgebraic_zero)
  have k : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun n q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (hProductReduction (fun i => (q i).coeff 0) fun Q hQ => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (Q.1.map_sum_le fun i _ => ?_)).trans (hx Q hQ)
      rw [map_mul]
      refine mul_le_one' (valuation_aeval_le_one Q ((hx Q hQ).trans ?_) _)
        (hConstReduction i Q hQ)
      rw [← exp_zero, exp_le_exp]
      simpa using hE Q)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left x0⟩
  have k' : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero =>
      exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (k 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := k _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := h.fin
  have li : LinearIndependent (Algebra.adjoin K {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, k' n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [e, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯).1
    li).fintype_card_le_finrank

theorem finite_valuation_lt_one {x : F} (h : IsTranscendentalParameter K x) :
    {P : Place K F | P.1 x < 1}.Finite := by
  classical
  by_contra i
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq i (finrank K⟮x⟯ F + 1)
  have e : ∀ P, (∑ Q ∈ S, point Q) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have := degree_le_finrank_of_zeros h (E := ∑ Q ∈ S, point Q)
    (fun P => by rw [e]; split_ifs <;> simp) fun P hP => by
    rw [Finsupp.mem_support_iff, e] at hP
    rw [e]
    split_ifs at hP ⊢ with k
    · exact lt_one_iff_le_exp_neg_one.1 (hS k)
    · exact (hP rfl).elim
  simp [c] at this

theorem pole_divisor_of_has_divisor {f : F} {D : Divisor K F} (h : hasDivisor f D) :
    IsPoleDivisor f ((-D) ⊔ 0) := fun v => by
  rw [h v, ← exp_zero, Finsupp.sup_apply, max_comm]
  exact (Monotone.map_max fun _ _ => exp_le_exp.2)

theorem has_divisor_inv {f : F} {D : Divisor K F} (h : hasDivisor f D) :
    hasDivisor f⁻¹ (-D) := fun v => by
  rw [map_inv₀, h v]
  simp

theorem ne_zero_of_has_divisor (h : IsTranscendentalParameter K t) {f : F} {D : Divisor K F}
    (hD : hasDivisor f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, -⟩ := h.exists_place_valuation_sub_constant_lt_one 0
  simpa using (hD P).symm

theorem finrank_adjoin_eq_of_mutual_mem {x y : F} (h₁ : x ∈ K⟮y⟯) (h₂ : y ∈ K⟮x⟯) :
    finrank K⟮x⟯ F = finrank K⟮y⟯ F :=
  congrArg (fun K : IntermediateField K F => finrank K F)
    (le_antisymm (adjoin_simple_le_iff.2 h₁) (adjoin_simple_le_iff.2 h₂))

theorem riemann_roch_neg_place_eq_bot (h : IsTranscendentalParameter K t) (P : Place K F) :
    riemannRochSpace (-point P) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [mem_riemann_roch_iff_valuation_le] at hf
  rcases constant_or_transcendental K f with ⟨a, rfl⟩ | k
  · by_contra e
    have := hf P
    rw [P.2.2 a fun k => e (by simp [k]), ← exp_zero, exp_le_exp] at this
    simp at this
  · obtain ⟨Q, hQ⟩ := (h.of_transcendental k).inv.exists_place_valuation_sub_constant_lt_one 0
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2
      ((map_ne_zero Q.1).2 fun e : f = 0 => k (e ▸ isAlgebraic_zero)))] at hQ
    refine (hQ.not_ge ((hf Q).trans ?_)).elim
    rw [← exp_zero, exp_le_exp]
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q

theorem exists_power_series_correction (h : IsTranscendentalParameter K t) (D : Divisor K F)
    (P : Place K F) [FiniteDimensional K (riemannRochSpace (D - point P))] :
    FiniteDimensional K (riemannRochSpace D) ∧
      riemannRochDim D ≤ riemannRochDim (D - point P) + 1 := by
  obtain ⟨l, -, hl⟩ := h.lead D P
  let e : LinearMap.ker l →ₗ[K] riemannRochSpace (D - point P) :=
    ((riemannRochSpace D).subtype ∘ₗ (LinearMap.ker l).subtype).codRestrict _ fun f => (hl _).1 f.2
  have hInj : Function.Injective e := fun f g k =>
    Subtype.ext (Subtype.ext (congrArg (fun x : riemannRochSpace (D - point P) => (x : F)) k))
  have := Module.Finite.of_injective e hInj
  have := Module.Finite.equiv l.quotKerEquivRange.symm
  have : FiniteDimensional K (riemannRochSpace D) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker l)
  refine ⟨this, ?_⟩
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_le_finrank_of_injective hInj
  have h3 := (LinearMap.range l).finrank_le
  rw [finrank_self] at h3
  unfold riemannRochDim
  omega

theorem finite_dimensional_and_dimension_le_of_sub (h : IsTranscendentalParameter K t)
    {E : Divisor K F} (hE : 0 ≤ E) :
    ∀ D : Divisor K F, FiniteDimensional K (riemannRochSpace (D - E)) →
      FiniteDimensional K (riemannRochSpace D) ∧
        (riemannRochDim D : ℤ) ≤ riemannRochDim (D - E) + E.degree := by
  refine nonneg_finsupp_induction (p := fun E : Divisor K F =>
    ∀ D : Divisor K F, FiniteDimensional K (riemannRochSpace (D - E)) →
      FiniteDimensional K (riemannRochSpace D) ∧
        (riemannRochDim D : ℤ) ≤ riemannRochDim (D - E) + E.degree)
    (fun D k => ⟨by rwa [sub_zero] at k, by simp⟩) (fun E P _ ih D k => ?_) hE
  rw [← sub_sub] at k ⊢
  obtain ⟨a, b⟩ := exists_power_series_correction h (D - E) P
  obtain ⟨c, d⟩ := ih D a
  refine ⟨c, ?_⟩
  rw [map_add, Finsupp.degree_single]
  simp only [point] at b
  omega

theorem linear_independent_of_cover (h : Transcendental K t) {n : ℕ} {b : Fin n → F}
    (hb : LinearIndependent K⟮t⟯ b) (r : ℕ) :
    LinearIndependent K fun q : Fin r × Fin n => t ^ q.1.1 * b q.2 := by
  have l1 : LinearIndependent K fun k : ℕ => AdjoinSimple.gen K t ^ k :=
    .of_comp K⟮t⟯.val.toLinearMap (by
      have := (basisMonomials K).linearIndependent.map' (aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      rw [show ⇑(aeval t).toLinearMap ∘ ⇑(basisMonomials K) = fun k => t ^ k from
        funext fun k => by simp [aeval_monomial]] at this
      exact this)
  exact linearIndependent_smul (l1.comp _ (Fin.val_injective (n := r))) hb

theorem card_le_bound {ι : Type} [Fintype ι] {s : ι → F} (h : LinearIndependent K s)
    {D : Divisor K F} [FiniteDimensional K (riemannRochSpace D)]
    (m : ∀ i, s i ∈ riemannRochSpace D) : Fintype.card ι ≤ riemannRochDim D :=
  (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : riemannRochSpace D))
    (riemannRochSpace D).subtype h).fintype_card_le_finrank

theorem IsTranscendentalParameter.exists_divisor (h : IsTranscendentalParameter K t) {f : F}
    (hf : f ≠ 0) : ∃ D : Divisor K F, hasDivisor f D := by
  have k : (Function.support fun v : Place K F => -log (v.1 f)).Finite := by
    rcases constant_or_transcendental K f with ⟨a, rfl⟩ | k
    · refine Set.finite_empty.subset fun v hV => hV ?_
      simp [v.2.2 a fun e => hf (by simp [e])]
    · refine ((finite_valuation_lt_one (h.of_transcendental k)).union
        (finite_valuation_lt_one (h.of_transcendental k).inv)).subset fun v hV => ?_
      have : v.1 f ≠ 1 := fun e => hV (by simp [e])
      refine this.lt_or_gt.imp id fun e => ?_
      show v.1 f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ e
  refine ⟨Finsupp.ofSupportFinite _ k, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, neg_neg, exp_log ((map_ne_zero v.1).2 hf)]

theorem IsPoleDivisor.nonneg {H : Divisor K F} (hH : IsPoleDivisor t H) : 0 ≤ H := fun v =>
  exp_le_exp.1 ((le_max_left _ _).trans (hH v).ge)

theorem IsTranscendentalParameter.finite_dimensional (h : IsTranscendentalParameter K t)
    (D : Divisor K F) : FiniteDimensional K (riemannRochSpace D) := by
  obtain ⟨P, -⟩ := h.exists_place_valuation_sub_constant_lt_one 0
  refine (finite_dimensional_and_dimension_le_of_sub h (E := (D + point P) ⊔ 0) le_sup_right D ?_).1
  have : riemannRochSpace (D - (D + point P) ⊔ 0) ≤ ⊥ :=
    riemann_roch_neg_place_eq_bot h P ▸ divisor_space_mono (by
      rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
      exact le_sup_left)
  rw [le_bot_iff.1 this]
  infer_instance

theorem IsTranscendentalParameter.dim_le_sub_effective_add_degree
    (h : IsTranscendentalParameter K t) (D : Divisor K F) {E : Divisor K F} (hE : 0 ≤ E) :
    (riemannRochDim D : ℤ) ≤ riemannRochDim (D - E) + E.degree :=
  (finite_dimensional_and_dimension_le_of_sub h hE D (h.finite_dimensional _)).2

theorem IsTranscendentalParameter.dim_bounds_sub_place (h : IsTranscendentalParameter K t)
    (D : Divisor K F) (P : Place K F) :
    riemannRochDim (D - point P) ≤ riemannRochDim D ∧
      riemannRochDim D ≤ riemannRochDim (D - point P) + 1 := by
  have := h.finite_dimensional D
  have := h.finite_dimensional (D - point P)
  exact ⟨Submodule.finrank_mono
      (divisor_space_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))),
    (exists_power_series_correction h D P).2⟩

theorem IsTranscendentalParameter.degree_pole_divisor_eq_finrank
    (h : IsTranscendentalParameter K t) {H : Divisor K F} (hH : IsPoleDivisor t H) :
    H.degree = finrank K⟮t⟯ F := by
  classical
  have := h.fin
  refine le_antisymm ?_ ?_
  · rw [← finrank_adjoin_eq_of_mutual_mem (inv_mem (mem_adjoin_simple_self K t))
      (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))]
    refine degree_le_finrank_of_zeros h.inv hH.nonneg fun P hP => ?_
    rcases max_choice 1 (P.1 t) with e | e
    · exact (Finsupp.mem_support_iff.1 hP (exp_eq_one.1 ((hH P).trans e))).elim
    · rw [map_inv₀, exp_neg, hH P, e]
  let b := finBasis K⟮t⟯ F
  choose D hD using fun i => h.exists_divisor (b.ne_zero i)
  obtain ⟨C, C0, hC⟩ : ∃ C : Divisor K F, 0 ≤ C ∧ ∀ i, b i ∈ riemannRochSpace C :=
    ⟨∑ i, -D i ⊔ 0, Finset.sum_nonneg fun _ _ => le_sup_right, fun i => divisor_space_mono
      (le_sup_left.trans (Finset.single_le_sum (f := fun i => -D i ⊔ 0)
        (fun _ _ => le_sup_right) (Finset.mem_univ i)))
      (mem_riemann_roch_iff_valuation_le.2 fun v => (hD i v).le)⟩
  obtain ⟨P, -⟩ := h.exists_place_valuation_sub_constant_lt_one 0
  have key : ∀ r : ℕ, ((r + 1) * finrank K⟮t⟯ F : ℤ) ≤ r * H.degree + C.degree + 1 := fun r => by
    have := h.finite_dimensional (r • H + C)
    have hDim := card_le_bound (linear_independent_of_cover h.tr b.linearIndependent (r + 1))
      (D := r • H + C) fun q =>
      mul_mem_riemannRochSpace (mem_riemann_roch_iff_valuation_le.2 fun v => by
        rw [map_pow, Finsupp.smul_apply, exp_nsmul, hH v]
        exact (pow_le_pow_left' (le_max_right _ _) _).trans
          (pow_le_pow_right' (le_max_left _ _) (Nat.lt_succ_iff.1 q.1.2))) (hC _)
    have hRR := h.dim_le_sub_effective_add_degree (r • H + C) (E := r • H + C + point P)
      (add_nonneg (add_nonneg (nsmul_nonneg hH.nonneg r) C0)
        (Finsupp.single_nonneg.2 zero_le_one))
    rw [sub_add_cancel_left, riemannRochDim.eq_1 (-_), riemann_roch_neg_place_eq_bot h P] at hRR
    simp only [Fintype.card_prod, Fintype.card_fin] at hDim
    simp only [finrank_bot, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul] at hRR
    zify at hDim
    omega
  by_contra! e
  have hSubGtOne := key (C.degree + 1).toNat
  have hSubEqOne := degree_nonneg C0
  have hDeg := degree_nonneg hH.nonneg
  rw [Int.toNat_of_nonneg (by omega)] at hSubGtOne
  have hMulLe := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 e) (by omega : 0 ≤ C.degree + 1 + 1)
  linarith

theorem IsTranscendentalParameter.degree_eq_zero_of_has_divisor
    (h : IsTranscendentalParameter K t) {f : F} {D : Divisor K F} (hD : hasDivisor f D) :
    D.degree = 0 := by
  rcases constant_or_transcendental K f with ⟨a, rfl⟩ | k
  · rw [show D = 0 from Finsupp.ext fun v => by
      simpa [v.2.2 a fun e => ne_zero_of_has_divisor h hD (by simp [e])] using (hD v).symm,
      map_zero]
  have h1 := (h.of_transcendental k).degree_pole_divisor_eq_finrank (pole_divisor_of_has_divisor hD)
  have h2 := (h.of_transcendental k).inv.degree_pole_divisor_eq_finrank
    (pole_divisor_of_has_divisor (has_divisor_inv hD))
  rw [finrank_adjoin_eq_of_mutual_mem (inv_mem (mem_adjoin_simple_self K f))
    (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)), ← h1] at h2
  rw [show D = - -D ⊔ 0 - -D ⊔ 0 from Finsupp.ext fun v => by simp, map_sub, h2, sub_self]

theorem IsTranscendentalParameter.riemann_roch_eq_bot_of_degree_neg
    (h : IsTranscendentalParameter K t) {D : Divisor K F} (hD : D.degree < 0) :
    riemannRochSpace D = ⊥ := by
  refine eq_bot_iff.2 fun f hf => by_contra fun e => ?_
  obtain ⟨E, hE⟩ := h.exists_divisor (f := f) e
  have := degree_nonneg (D := D + E) fun v => by
    have := mem_riemann_roch_iff_valuation_le.1 hf v
    rw [hE v, exp_le_exp] at this
    simp
    omega
  rw [map_add, h.degree_eq_zero_of_has_divisor hE] at this
  omega

theorem IsTranscendentalParameter.riemann_roch_dim_le_degree_add_one
    (h : IsTranscendentalParameter K t) {D : Divisor K F} (hD : -1 ≤ D.degree) :
    (riemannRochDim D : ℤ) ≤ D.degree + 1 := by
  obtain ⟨P, -⟩ := h.exists_place_valuation_sub_constant_lt_one 0
  have := h.dim_le_sub_effective_add_degree D (E := Finsupp.single P (D.degree + 1))
    (Finsupp.single_nonneg.2 (by omega))
  rw [riemannRochDim.eq_1 (D - _), h.riemann_roch_eq_bot_of_degree_neg (by simp)] at this
  simpa using this

theorem riemann_roch_sub_divisor_eq_map_mul {f : F} (hf : f ≠ 0) {D : Divisor K F}
    (hD : hasDivisor f D) (E : Divisor K F) :
    riemannRochSpace (E - D) = (riemannRochSpace E).map (LinearMap.mulLeft K f) := by
  ext g
  refine ⟨fun h => ⟨f⁻¹ * g, ?_, mul_inv_cancel_left₀ hf g⟩, ?_⟩
  · simpa using mul_mem_riemannRochSpace
      (mem_riemann_roch_iff_valuation_le.2 fun v => (has_divisor_inv hD v).le :
        f⁻¹ ∈ riemannRochSpace (- -D)) h
  · rintro ⟨g, h, rfl⟩
    rw [sub_eq_neg_add]
    exact mul_mem_riemannRochSpace (mem_riemann_roch_iff_valuation_le.2 fun v => (hD v).le) h

theorem effective_eq_sum_single {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := by
  obtain ⟨M, y, rfl⟩ : ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1 :=
    nonneg_finsupp_induction (p := fun D : X →₀ ℤ =>
      ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1)
      ⟨0, Fin.elim0, rfl⟩ (fun E P _ ⟨M, y, e⟩ =>
        ⟨M + 1, Fin.cons P y, by simp [Fin.sum_univ_succ, e, add_comm]⟩) hD
  obtain rfl : M = N := by simpa using hN
  exact ⟨y, rfl⟩

theorem sub_constant (h : IsTranscendentalParameter K t) (a : K) :
    IsTranscendentalParameter K (t - algebraMap K F a) :=
  h.of_transcendental fun e => h.tr (by simpa using e.add (isAlgebraic_algebraMap a))

theorem IsTranscendentalParameter.finite_evaluation_fibers (h : IsTranscendentalParameter K t)
    {S : Set K} (hS : S.Finite) : {P : Place K F | P.ev t ∈ S}.Finite := by
  refine ((finite_valuation_lt_one h.inv).union
    (hS.biUnion fun a _ => finite_valuation_lt_one (sub_constant h a))).subset fun P hP => ?_
  rcases lt_or_ge 1 (P.1 t) with e | e
  · refine Or.inl (?_ : P.1 t⁻¹ < 1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ e
  · exact Or.inr (Set.mem_biUnion hP (h.valuation_sub_ev_lt_one P e))

end DivisorTheory

-- Project 11 · P.M54283 · lines 10–181
section PrincipalDivisors

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]
open DivisorTheory WithZero

omit [IsAlgClosed k] in
theorem exists_transcendental_parameter : ∃ t : F, IsTranscendentalParameter k t :=
  (HasParameter.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem principal_divisor_apply (f : F) (P : Place k F) :
    principalDivisor k f P = P.ord f := by
  have : (Function.support fun P : Place k F => P.ord f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [Place.ord]
    obtain ⟨t, h⟩ := exists_transcendental_parameter (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.exists_divisor hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [Place.ord, hD P, e])
  rw [principalDivisor, dite_eq_left this]
  rfl

theorem principal_divisor_spec {f : F} (hf : f ≠ 0) : hasDivisor f (principalDivisor k f) :=
  fun P => by rw [principal_divisor_apply, P.val_eq_exp_neg_ord hf]

theorem principal_divisor_zero : principalDivisor k (0 : F) = 0 :=
  Finsupp.ext fun P => by simp [principal_divisor_apply, Place.ord]

theorem pole_divisor_spec {f : F} (hf : f ≠ 0) : IsPoleDivisor f (principalDivisor k f)⁻ :=
  pole_divisor_of_has_divisor (principal_divisor_spec hf)

theorem eq_of_le_of_degree_ge {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := by
  obtain ⟨y, e⟩ := DivisorTheory.effective_eq_sum_single (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (degree_nonneg (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem principal_divisor_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    principalDivisor k (f * g) = principalDivisor k f + principalDivisor k g :=
  Finsupp.ext fun P => by simp only [Finsupp.add_apply, principal_divisor_apply, P.ord_mul hf hg]

theorem principal_divisor_zpow (f : F) (n : ℤ) :
    principalDivisor k (f ^ n) = n • principalDivisor k f :=
  Finsupp.ext fun P => by simp only [Finsupp.smul_apply, principal_divisor_apply, P.ord_zpow, smul_eq_mul]

theorem principal_divisor_eq_zero_iff {f : F} :
    principalDivisor k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [principal_divisor_apply, P.ord_algebraMap]⟩
  obtain ⟨P, hP⟩ := exists_place_valuation_sub_constant_lt_one (transcendental_iff_not_constant.2 c) 0
  rw [map_zero, sub_zero, principal_divisor_spec (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem degree_zero_divisor_eq_finrank {t : F} (ht : Transcendental k t) :
    (principalDivisor k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (IsTranscendentalParameter.mk ht).inv
  rw [finrank_adjoin_eq_of_mutual_mem (y := t⁻¹)
      (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
      (inv_mem (mem_adjoin_simple_self k t)),
    ← h.degree_pole_divisor_eq_finrank (pole_divisor_of_has_divisor (has_divisor_inv
      (principal_divisor_spec fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem degree_pole_divisor_eq_finrank {t : F} (ht : Transcendental k t) :
    (principalDivisor k t)⁻.degree = finrank k⟮t⟯ F :=
  (IsTranscendentalParameter.mk ht).degree_pole_divisor_eq_finrank
    (pole_divisor_spec fun e => ht (e ▸ isAlgebraic_zero))

theorem degree_principal_divisor (f : F) : (principalDivisor k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [principal_divisor_zero, map_zero]
  · exact exists_transcendental_parameter.elim fun _ h =>
      h.degree_eq_zero_of_has_divisor (principal_divisor_spec hf)

theorem mem_principal_divisors_iff {D : Divisor k F} :
    D ∈ principalDivisors k F ↔ ∃ f : F, f ≠ 0 ∧ principalDivisor k f = D := by
  have one : principalDivisor k (1 : F) = 0 := principal_divisor_eq_zero_iff.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans principal_divisor_zero.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, hfNeZero, rfl⟩ := h
    obtain ⟨g, hgNeZero, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero hfNeZero hgNeZero, principal_divisor_mul hfNeZero hgNeZero⟩
  | smul n D _ h =>
    obtain ⟨f, hfNeZero, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ hfNeZero, principal_divisor_zpow f n⟩

theorem mem_riemann_roch_iff_effective {D : Divisor k F} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochSpace D ↔ 0 ≤ principalDivisor k f + D := by
  rw [mem_riemann_roch_iff_neg_le_order hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, principal_divisor_apply, Finsupp.zero_apply, neg_le_iff_add_nonneg',
      add_comm]

instance finiteDimensionalRiemannRoch (D : Divisor k F) :
    FiniteDimensional k (riemannRochSpace D) :=
  exists_transcendental_parameter.elim fun _ h => h.finite_dimensional D

theorem riemann_roch_eq_bot_of_degree_neg {D : Divisor k F} (hD : D.degree < 0) :
    riemannRochSpace D = ⊥ :=
  exists_transcendental_parameter.elim fun _ h => h.riemann_roch_eq_bot_of_degree_neg hD

theorem riemann_roch_dim_zero : riemannRochDim (0 : Divisor k F) = 1 := by
  obtain ⟨t, h⟩ := exists_transcendental_parameter (k := k) (F := F)
  have a := h.riemann_roch_dim_le_degree_add_one (D := 0) (by simp)
  have b := card_le_bound (D := (0 : Divisor k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ =>
      mem_riemann_roch_iff_valuation_le.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem riemann_roch_dim_le_degree_add_one {D : Divisor k F} (hD : -1 ≤ D.degree) :
    (riemannRochDim D : ℤ) ≤ D.degree + 1 :=
  exists_transcendental_parameter.elim fun _ h => h.riemann_roch_dim_le_degree_add_one hD

theorem dim_bounds_sub_place (D : Divisor k F) (P : Place k F) :
    riemannRochDim (D - point P) ≤ riemannRochDim D ∧
      riemannRochDim D ≤ riemannRochDim (D - point P) + 1 :=
  exists_transcendental_parameter.elim fun _ h => h.dim_bounds_sub_place D P

theorem dim_le_sub_effective_add_degree (D : Divisor k F) {E : Divisor k F} (hE : 0 ≤ E) :
    (riemannRochDim D : ℤ) ≤ riemannRochDim (D - E) + E.degree :=
  exists_transcendental_parameter.elim fun _ h => h.dim_le_sub_effective_add_degree D hE

theorem dim_add_principal {D : Divisor k F} (hD : D ∈ principalDivisors k F) (E : Divisor k F) :
    riemannRochDim (E + D) = riemannRochDim E := by
  obtain ⟨f, hfNeZero, rfl⟩ := mem_principal_divisors_iff.1 hD
  rw [← sub_neg_eq_add, riemannRochDim,
    riemann_roch_sub_divisor_eq_map_mul (inv_ne_zero hfNeZero)
      (has_divisor_inv (principal_divisor_spec hfNeZero))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero hfNeZero)) _).finrank_eq.symm

theorem principal_of_degree_zero_dim_pos {D : Divisor k F} (hD : D.degree = 0)
    (h : 0 < riemannRochDim D) : D ∈ principalDivisors k F := by
  obtain ⟨f, hf, hfNeZero⟩ := (Submodule.ne_bot_iff (riemannRochSpace D)).1 fun e => by
    rw [riemannRochDim, e, finrank_bot] at h; exact h.false
  have := eq_of_le_of_degree_ge ((mem_riemann_roch_iff_effective hfNeZero).1 hf)
    (by rw [map_add, degree_principal_divisor, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem effective_eq_sum_single {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 :=
  DivisorTheory.effective_eq_sum_single hD hN

theorem divisor_eq_of_le_of_degree_ge {X : Type} {D E : X →₀ ℤ} (h : D ≤ E)
    (hd : E.degree ≤ D.degree) : D = E :=
  eq_of_le_of_degree_ge h hd

theorem finite_evaluation_fibers {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : Place k F | P.ev t ∈ S}.Finite :=
  (IsTranscendentalParameter.mk ht).finite_evaluation_fibers hS

theorem finite_valuation_ne_one {f : F} (hf : f ≠ 0) : {P : Place k F | P.1 f ≠ 1}.Finite :=
  (principalDivisor k f).hasFiniteSupport.subset fun P hP e =>
    hP (by rw [principal_divisor_spec hf P, e]; rfl)

theorem exists_equiv_places_of_generator {t : F} (ht : k⟮t⟯ = ⊤) :
    ∃ e : Option k ≃ Place k F, (e none).ord t = -1 ∧
      ∀ a, principalDivisor k (t - algebraMap k F a) = point (e (some a)) - point (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := HasParameter.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [finrank_adjoin_eq_of_mutual_mem (y := t)
        (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a))
        (by simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : Divisor k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = point P :=
    fun D h1 h2 => (effective_eq_sum_single h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (sub_constant ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a =>
    sg _ (posPart_nonneg _) ((degree_zero_divisor_eq_finrank (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a =>
    sg _ (negPart_nonneg _) ((degree_pole_divisor_eq_finrank (ta a)).trans (congrArg _ (one a)))
  have hEqZIff : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.ord_pos_iff_val_lt_one (n0 a), ← principal_divisor_apply]
    change max (principalDivisor k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have hEqWIff : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((valuation_algebra_map_le_one P a).trans_lt e)],
      fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (valuation_algebra_map_le_one P a))⟩,
      ← not_le, ← P.ord_nonneg_iff_val_le_one, ← principal_divisor_apply, not_le]
    change max (-principalDivisor k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((hEqZIff a _).1 rfl).le (valuation_algebra_map_le_one _ a)
  have hSubPointEq : ∀ a, principalDivisor k (t - algebraMap k F a) = point (z a) - point (w 0) :=
    fun a => by rw [(hEqWIff a _).2 ((hEqWIff 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, hSubPointEq⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((hEqWIff 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((hEqWIff 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).ev_eq_of_residue ((hEqZIff a _).1 e.symm)).symm.trans
        ((z b).ev_eq_of_residue ((hEqZIff b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((hEqZIff _ P).2 (P.valuation_sub_ev_lt_one c)).symm⟩,
      ⟨none, ((hEqWIff 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (hSubPointEq 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((hEqWIff 0 _).1 e)
    change (w 0).ord t = -1
    simpa [principal_divisor_apply, ne] using this

end PrincipalDivisors

-- Project 11 · P.M09545 · lines 10–244
section GenusTheory

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

theorem degree_sub_dim_mono {D E : Divisor k F} (hD : D ≤ E) :
    D.degree - riemannRochDim D ≤ E.degree - riemannRochDim E := by
  have := dim_le_sub_effective_add_degree E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [HasParameter k F] in
theorem principal_divisor_mem_span (f : F) : principalDivisor k f ∈ principalDivisors k F :=
  Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [HasParameter k F] in
theorem exists_ne_zero_of_dim_pos {D : Divisor k F} (hD : 0 < riemannRochDim D) :
    ∃ f ∈ riemannRochSpace D, f ≠ 0 :=
  (riemannRochSpace D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [riemannRochDim, e, finrank_bot] at hD
    exact hD.false

theorem exists_effective_shift_of_dim_pos {D : Divisor k F} (hD : 0 < riemannRochDim D) :
    ∃ A : Divisor k F, A.degree = 0 ∧ 0 ≤ D + A ∧
      ∀ E, riemannRochDim (E + A) = riemannRochDim E := by
  obtain ⟨f, f1, hfNeZero⟩ := exists_ne_zero_of_dim_pos hD
  exact ⟨principalDivisor k f, degree_principal_divisor f,
    add_comm D _ ▸ (mem_riemann_roch_iff_effective hfNeZero).1 f1,
    dim_add_principal (principal_divisor_mem_span f)⟩

theorem exists_effective_divisor_mem (f : F) :
    ∃ E : Divisor k F, 0 ≤ E ∧ f ∈ riemannRochSpace E := by
  rcases eq_or_ne f 0 with rfl | hfNeZero
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-principalDivisor k f ⊔ 0, le_sup_right,
    divisor_space_mono le_sup_left ((mem_riemann_roch_iff_effective hfNeZero).2 (by simp))⟩

omit [IsAlgClosed k] [HasParameter k F] in
theorem pow_mem_divisor_space_nsmul {H : Divisor k F} {t : F} (hH : t ∈ riemannRochSpace H)
    (i : ℕ) : t ^ i ∈ riemannRochSpace (i • H) := by
  induction i with
  | zero => exact mem_riemann_roch_iff_valuation_le.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_riemannRochSpace ih hH

omit [IsAlgClosed k] [HasParameter k F] in
theorem linear_independent_powers_of_trans {t : F} (h : Transcendental k t) :
    LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem degree_sub_dim_pole_multiples_bdd {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ,
      (n • (principalDivisor k t)⁻).degree - riemannRochDim (n • (principalDivisor k t)⁻) ≤ M := by
  have := finite_dimensional_over_parameter h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ riemannRochSpace (principalDivisor k t)⁻ := (mem_riemann_roch_iff_effective t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (principalDivisor k t))]
    exact posPart_nonneg _)
  have hd := degree_pole_divisor_eq_finrank h
  have H0 := negPart_nonneg (principalDivisor k t)
  generalize (principalDivisor k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E hENonneg hESpec using fun j => exists_effective_divisor_mem (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => hENonneg j
  refine ⟨(∑ j, E j).degree, fun n => (degree_sub_dim_mono (le_add_of_nonneg_right s0)).trans ?_⟩
  have hGenPowersIndependent : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((linear_independent_powers_of_trans h).comp _ Fin.val_injective)
  have hSmulIndependent := linearIndependent_smul hGenPowersIndependent e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ riemannRochSpace (n • H + ∑ j, E j) := fun q =>
    mul_mem_riemannRochSpace
      (divisor_space_mono (nsmul_le_nsmul_left H0 q.1.2.le) (pow_mem_divisor_space_nsmul hH _))
      (divisor_space_mono (Finset.single_le_sum (fun j _ => hENonneg j) (Finset.mem_univ _))
        (hESpec q.2))
  have hSubtypeIndependent := (LinearIndependent.of_comp
    (v := fun q => (⟨_, m q⟩ : riemannRochSpace _)) (riemannRochSpace _).subtype
    hSmulIndependent).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hSubtypeIndependent
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, riemannRochDim]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (riemannRochSpace (n • H + ∑ j, E j)) := by
    exact_mod_cast hSubtypeIndependent
  omega

theorem degree_sub_dim_bounded_above :
    ∃ M : ℤ, ∀ D : Divisor k F, D.degree - riemannRochDim D ≤ M := by
  obtain ⟨t, h, _⟩ := HasParameter.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := degree_sub_dim_pole_multiples_bdd h
  have hd := degree_pole_divisor_eq_finrank h
  generalize (principalDivisor k t)⁻ = H at hM hd
  refine ⟨M, fun D => (degree_sub_dim_mono (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := dim_le_sub_effective_add_degree (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := exists_effective_shift_of_dim_pos (D := n • H - D ⊔ 0) (by omega)
  have h4 := degree_sub_dim_mono (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem exists_genus : ∃ g, HasGenus k F g := by
  obtain ⟨M, hM⟩ := degree_sub_dim_bounded_above (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : Divisor k F, D.degree - riemannRochDim D = z)
    ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩ ⟨_, 0, rfl⟩
  replace h := fun D : Divisor k F => h _ ⟨D, rfl⟩
  have hAtZero := h 0
  have hZeroCase := riemann_roch_dim_le_degree_add_one (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at hAtZero hZeroCase
  refine ⟨(D₀.degree - riemannRochDim D₀ + 1).toNat,
    D₀.degree + (D₀.degree - riemannRochDim D₀ + 1), fun D hD => ?_⟩
  have hAtSub := h (D - D₀)
  rw [map_sub] at hAtSub
  obtain ⟨A, a1, a2, a3⟩ := exists_effective_shift_of_dim_pos (D := D - D₀) (by omega)
  have hDivisorComparison := degree_sub_dim_mono (D := D₀) (E := D + A)
    (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have hAtD := h D
  rw [a3, map_add, a1] at hDivisorComparison
  omega

omit [IsAlgClosed k] [HasParameter k F] in
theorem valuation_le_exp_pred_of_lt {P : Place k F} {f : F} {n : ℤ}
    (h : P.1 f < WithZero.exp n) : P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [HasParameter k F] in
theorem valuation_eq_of_mem_not_mem_sub_point {D : Divisor k F} {P : Place k F} {f : F}
    (h : f ∈ riemannRochSpace D) (h' : f ∉ riemannRochSpace (D - point P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (mem_riemann_roch_iff_valuation_le.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact valuation_le_exp_pred_of_lt (lt_of_le_of_ne (mem_riemann_roch_iff_valuation_le.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact mem_riemann_roch_iff_valuation_le.1 h v

omit [IsAlgClosed k] [HasParameter k F] in
theorem not_mem_sub_point_of_valuation_eq {D : Divisor k F} {P : Place k F} {f : F}
    (h : P.1 f = WithZero.exp (D P)) : f ∉ riemannRochSpace (D - point P) := fun c => by
  have := mem_riemann_roch_iff_valuation_le.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [HasParameter k F] in
theorem exists_simultaneous_valuation_eq {A : Divisor k F} {W : Submodule k F}
    (hW : W ≤ riemannRochSpace A) (S : Finset (Place k F))
    (h : ∀ P ∈ S, ¬ W ≤ riemannRochSpace (A - point P)) :
    ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (riemannRochSpace (A - point P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => valuation_eq_of_mem_not_mem_sub_point (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [HasParameter k F] in
theorem ord_eq_neg_of_valuation_eq_exp {P : Place k F} {f : F} {n : ℤ}
    (h : P.1 f = WithZero.exp n) : P.ord f = -n := by
  rw [Place.ord, h, WithZero.log_exp]

theorem genus_spec : HasGenus k F (genus k F) := by
  rw [genus, dite_eq_left exists_genus]
  exact exists_genus.choose_spec

theorem HasGenus.eq {g : ℕ} (h : HasGenus k F g) : g = genus k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := genus_spec (k := k) (F := F)
  obtain ⟨P⟩ := (infinitePlaces (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem degree_add_one_le_dimension_add_genus (D : Divisor k F) :
    D.degree + 1 ≤ (riemannRochDim D : ℤ) + genus k F := by
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  obtain ⟨P⟩ := (infinitePlaces (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := degree_sub_dim_mono (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem riemann_roch_eq_of_le {D E : Divisor k F} (h : D ≤ E)
    (hD : (riemannRochDim D : ℤ) + genus k F = D.degree + 1) :
    (riemannRochDim E : ℤ) + genus k F = E.degree + 1 := by
  have := degree_sub_dim_mono h
  have := degree_add_one_le_dimension_add_genus E
  omega

theorem exists_covering_functions {A : Divisor k F} (L : Submodule k F)
    (hL : L ≤ riemannRochSpace A) (hb : ∀ P : Place k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : Place k F,
      P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (infinitePlaces (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := exists_simultaneous_valuation_eq hL (A + principalDivisor k s).support
    fun P _ c => (hb P).elim fun j hj => not_mem_sub_point_of_valuation_eq hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + principalDivisor k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, principal_divisor_apply] at c
    exact .inl (by rw [P.val_eq_exp_neg_ord s0, show -P.ord s = A P by omega])

theorem eventually_rr_eq_and_basepoint_free : ∃ N : ℕ,
    (∀ D : Divisor k F, (N : ℤ) ≤ D.degree →
      (riemannRochDim D : ℤ) + genus k F = D.degree + 1) ∧
    ∀ A : Divisor k F, (N : ℤ) ≤ A.degree →
      ∀ P : Place k F, ∃ s ∈ riemannRochSpace A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - point P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1
    fun c : riemannRochSpace A ≤ riemannRochSpace (A - point P) => by
      have a : riemannRochDim _ ≤ riemannRochDim _ := Submodule.finrank_mono c
      omega
  exact ⟨s, s1, valuation_eq_of_mem_not_mem_sub_point s1 s2⟩

theorem exists_div_of_single_pole_functions (o : Place k F) (f : F) :
    ∃ (n : ℕ) (a b : F), a ∈ riemannRochSpace (n • point o) ∧
      b ∈ riemannRochSpace (n • point o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, hENonneg, hE⟩ := exists_effective_divisor_mem (k := k) f
  let n := (E.degree + genus k F).toNat
  have r := degree_add_one_le_dimension_add_genus (n • point o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, hbNeZero⟩ := exists_ne_zero_of_dim_pos (D := n • point o - E) (by omega)
  refine ⟨n, f * b, b, ?_, divisor_space_mono (sub_le_self _ hENonneg) hb, hbNeZero,
    (mul_div_cancel_right₀ f hbNeZero).symm⟩
  simpa using mul_mem_riemannRochSpace hE hb

theorem genus_eq_zero_of_adjoin_eq_top {t : F} (ht : k⟮t⟯ = ⊤) : genus k F = 0 := by
  obtain ⟨e, e1, e2⟩ := exists_equiv_places_of_generator ht
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  have tr : Transcendental k t := transcendental_iff_not_constant.2 (by
    rintro ⟨a, rfl⟩
    rw [Place.ord_algebraMap] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ riemannRochSpace (point (e none)) := (mem_riemann_roch_iff_effective t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ riemannRochSpace (N.toNat • point (e none)) :=
    fun i =>
      divisor_space_mono
        (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
        (pow_mem_divisor_space_nsmul hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : riemannRochSpace _))
    (riemannRochSpace _).subtype
    ((linear_independent_powers_of_trans tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • point (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • point (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [riemannRochDim] at this
  omega

end GenusTheory

end MordellPlaneCurvesReading.FunctionField
