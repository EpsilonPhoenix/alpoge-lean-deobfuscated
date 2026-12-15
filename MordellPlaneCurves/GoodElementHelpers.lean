import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic

/-!
# Auxiliary Lemmas for Good Differential Element Reduction

Reading edition of project 11:
- `P.M66903` (private house-sum helpers for `P.M28913`)
- `P.M09587` (lines 12–198) & local residue existence from `P.M01156` (lines 40–170):
  ramified places, valuation-integrality of algebraic elements, local derivative bounds,
  and model degree/ramification estimates
- `P.M57891` (lines 8–117): integrality of `C.diffOp` applied to `A / Δ`
- `P.M67399` (lines 11–179): `diffOpLinear` and avoiding submodules at ramified places
- `P.M28913` (lines 11–238): explicit polynomial `monomialGridPoly` and height bounds
- `P.M03997` (lines 9–53): finiteness and count of non-primitive linear combinations
- `P.M76412` (lines 11–81): avoiding finitely many proper submodules with `(j ^ ε_p)`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module WithZero

section PrivateHouseHelpers

-- Project 11 · P.M66903 · lines 10–198 (kept strictly private to avoid collisions)
variable {K : Type} [Field K] [NumberField K]

private def modelHouseSum (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section PolyWeightSum

variable {R : Type*} [Semiring R] (f : R → ℝ)

private def polyWeightSum (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private lemma polyWeightSum_eq_sum_subset (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    polyWeightSum f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private lemma polyWeightSum_nonneg (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ polyWeightSum f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private lemma apply_coeff_le_polyWeightSum (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X])
    (j : ℕ) : f (p.coeff j) ≤ polyWeightSum f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact polyWeightSum_nonneg hnn p

private lemma polyWeightSum_zero : polyWeightSum f (0 : R[X]) = 0 := by
  simp [polyWeightSum]

private lemma polyWeightSum_monomial (h0 : f 0 = 0) (n : ℕ) (c : R) :
    polyWeightSum f (monomial n c) = f c := by
  rw [polyWeightSum_eq_sum_subset h0 (support_monomial_subset n c), Finset.sum_singleton,
    coeff_monomial_same]

private lemma polyWeightSum_add_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (p q : R[X]) : polyWeightSum f (p + q) ≤ polyWeightSum f p + polyWeightSum f q := by
  rw [polyWeightSum_eq_sum_subset h0 (support_add (p := p) (q := q)),
    polyWeightSum_eq_sum_subset h0 (Finset.subset_union_left (s₂ := q.support)),
    polyWeightSum_eq_sum_subset h0 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact hadd _ _

private lemma polyWeightSum_sum_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    {ι : Type*} (s : Finset ι) (g : ι → R[X]) :
    polyWeightSum f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, polyWeightSum f (g i) :=
  Finset.le_sum_of_subadditive (polyWeightSum f) polyWeightSum_zero.le
    (polyWeightSum_add_le h0 hadd) s g

private lemma polyWeightSum_mul_le (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    polyWeightSum f (p * q) ≤ polyWeightSum f p * polyWeightSum f q := by
  calc polyWeightSum f (p * q)
      = polyWeightSum f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, polyWeightSum f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        polyWeightSum_sum_le h0 hadd _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, polyWeightSum f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => polyWeightSum_sum_le h0 hadd _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [polyWeightSum_monomial h0]; exact hmul _ _
    _ = polyWeightSum f p * polyWeightSum f q := by
        rw [polyWeightSum, polyWeightSum, Finset.sum_mul_sum]

end PolyWeightSum

private def ringIntHouse (a : 𝓞 K) : ℝ := house (a : K)

private lemma ringIntHouse_zero : ringIntHouse (0 : 𝓞 K) = 0 := by
  simp [ringIntHouse, house]

private lemma ringIntHouse_nonneg (a : 𝓞 K) : 0 ≤ ringIntHouse a := house_nonneg _

private lemma ringIntHouse_add_le (a b : 𝓞 K) :
    ringIntHouse (a + b) ≤ ringIntHouse a + ringIntHouse b := by
  simpa [ringIntHouse] using house_add_le (a : K) b

private lemma ringIntHouse_mul_le (a b : 𝓞 K) :
    ringIntHouse (a * b) ≤ ringIntHouse a * ringIntHouse b := by
  simpa [ringIntHouse] using house_mul_le (a : K) b

private def polyIntHouse (p : (𝓞 K)[X]) : ℝ := polyWeightSum ringIntHouse p

private lemma polyIntHouse_zero : polyIntHouse (0 : (𝓞 K)[X]) = 0 := polyWeightSum_zero

private lemma polyIntHouse_nonneg (p : (𝓞 K)[X]) : 0 ≤ polyIntHouse p :=
  polyWeightSum_nonneg ringIntHouse_nonneg p

private lemma polyIntHouse_add_le (p q : (𝓞 K)[X]) :
    polyIntHouse (p + q) ≤ polyIntHouse p + polyIntHouse q :=
  polyWeightSum_add_le ringIntHouse_zero ringIntHouse_add_le p q

private lemma polyIntHouse_mul_le (p q : (𝓞 K)[X]) :
    polyIntHouse (p * q) ≤ polyIntHouse p * polyIntHouse q :=
  polyWeightSum_mul_le ringIntHouse_zero ringIntHouse_add_le ringIntHouse_mul_le p q

private lemma modelHouseSum_eq (P : (𝓞 K)[X][X]) :
    modelHouseSum P = polyWeightSum polyIntHouse P := rfl

private lemma modelHouseSum_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ modelHouseSum P :=
  polyWeightSum_nonneg polyIntHouse_nonneg P

private lemma house_coeff_le_modelHouseSum (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ modelHouseSum P :=
  (apply_coeff_le_polyWeightSum ringIntHouse_zero ringIntHouse_nonneg (P.coeff i) j).trans
    ((apply_coeff_le_polyWeightSum polyIntHouse_zero polyIntHouse_nonneg P i).trans_eq
      (modelHouseSum_eq P).symm)

private lemma modelHouseSum_C (p : (𝓞 K)[X]) :
    modelHouseSum (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [modelHouseSum_eq, ← monomial_zero_left, polyWeightSum_monomial polyIntHouse_zero]
  rfl

private lemma modelHouseSum_mul_le (P Q : (𝓞 K)[X][X]) :
    modelHouseSum (P * Q) ≤ modelHouseSum P * modelHouseSum Q :=
  polyWeightSum_mul_le polyIntHouse_zero polyIntHouse_add_le polyIntHouse_mul_le P Q

private lemma modelHouseSum_pow_le (P : (𝓞 K)[X][X]) (n : ℕ) :
    modelHouseSum (P ^ n) ≤ max 1 (modelHouseSum P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, modelHouseSum_eq, ← C_1, ← monomial_zero_left,
      polyWeightSum_monomial polyIntHouse_zero, polyIntHouse, ← C_1, ← monomial_zero_left,
      polyWeightSum_monomial ringIntHouse_zero, ringIntHouse]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (modelHouseSum_mul_le _ _).trans <| mul_le_mul ih (le_max_right _ _)
      (modelHouseSum_nonneg P) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

end PrivateHouseHelpers

section LocalResidue

-- Replaces the single dependency on `P.M03906` / `P.M01156.w143300` in `P.M09587` line 86.
private lemma place_val_algebraMap_le_one {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (v : Place Ω) (a : AlgebraicNumbers) : v.1 (algebraMap AlgebraicNumbers Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma place_val_aeval_le_one {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (v : Place Ω) {f : Ω} (hf : v.1 f ≤ 1) (q : AlgebraicNumbers[X]) :
    v.1 (aeval f q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine v.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (place_val_algebraMap_le_one v _) (pow_le_one' hf _)

private lemma poly_algebra_of_transcendental {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {u : Ω} (hu : Transcendental k u) :
    ∃ (_ : Algebra k[X] k⟮u⟯) (_ : Algebra k[X] Ω)
      (_ : IsScalarTower k[X] k⟮u⟯ Ω) (_ : IsFractionRing k[X] k⟮u⟯),
      ∀ q : k[X], algebraMap k[X] Ω q = aeval u q := by
  let _ : Algebra k[X] k⟮u⟯ := (aeval (AdjoinSimple.gen k u)).toRingHom.toAlgebra
  let _ : Algebra k[X] Ω := (aeval u).toRingHom.toAlgebra
  have e : ∀ q : k[X], algebraMap k⟮u⟯ Ω (algebraMap k[X] k⟮u⟯ q) = aeval u q := fun q =>
    (aeval_algebraMap_apply Ω (AdjoinSimple.gen k u) q).symm
  have : FaithfulSMul k[X] k⟮u⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab =>
    transcendental_iff_injective.1 hu (by rw [← e, ← e, hab])
  refine ⟨_, _, IsScalarTower.of_algebraMap_eq fun q => (e q).symm,
    IsFractionRing.of_field _ _ fun z => ?_, fun _ => rfl⟩
  obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff k z.1).1 z.2
  exact ⟨a, b, (algebraMap k⟮u⟯ Ω).injective (by rw [map_div₀, e, e]; exact hab)⟩

private lemma place_exists_residue {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ}
    (hv : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) :
    ∃ a : AlgebraicNumbers, v.1 (f - algebraMap AlgebraicNumbers Ω a) < 1 := by
  set u := C.t - algebraMap AlgebraicNumbers Ω b with hu_def
  have hu_trans : Transcendental AlgebraicNumbers u := fun hc =>
    C.transcendental (by
      have hct : C.t = u + algebraMap AlgebraicNumbers Ω b := by simp [hu_def]
      rw [hct]
      exact hc.add (isAlgebraic_algebraMap b))
  have hu_eq : AlgebraicNumbers⟮u⟯ = AlgebraicNumbers⟮C.t⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _)
      (IntermediateField.algebraMap_mem _ b)))
    (adjoin_simple_le_iff.2 (by
      have hct : C.t = u + algebraMap AlgebraicNumbers Ω b := by simp [hu_def]
      rw [hct]
      exact add_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ b)))
  have hfin : FiniteDimensional AlgebraicNumbers⟮u⟯ Ω := by
    let eqv := IntermediateField.equivOfEq hu_eq
    have := C.finite
    exact Module.Finite.of_equiv_equiv eqv.symm.toRingEquiv (RingEquiv.refl Ω)
      (RingHom.ext fun x => rfl)
  obtain ⟨_, _, _, _, hmap⟩ := poly_algebra_of_transcendental hu_trans
  obtain ⟨Q, hQ0, hQeval⟩ :=
    (IsFractionRing.isAlgebraic_iff (AlgebraicNumbers[X]) AlgebraicNumbers⟮u⟯ Ω).2
      (Algebra.IsAlgebraic.isAlgebraic f)
  have hu1 : v.1 u < 1 := by
    rw [hu_def, hv.2, ← exp_zero, exp_lt_exp]
    have := hv.1
    omega
  have hu_ne : u ≠ 0 := fun h0 => by
    have : v.1 u = 0 := by simp [h0]
    rw [hu_def, hv.2] at this
    exact exp_ne_zero this
  obtain ⟨n, Q', hQ'ndvd, rfl⟩ := WfDvdMonoid.max_power_factor' hQ0
    (x := Polynomial.C Polynomial.X) fun hunit =>
      not_isUnit_X (isUnit_C.1 hunit)
  rw [map_mul, map_pow, aeval_C, hmap, aeval_X, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu_ne)] at hQeval
  let g := Q'.map (evalRingHom 0)
  have hg0 : g ≠ 0 := fun hc => hQ'ndvd ((C_dvd_iff_dvd_coeff _ _).2 fun i =>
    X_dvd_iff.2 (by
      simpa [g, coeff_zero_eq_eval_zero] using congrArg (coeff · i) hc))
  have hfg : v.1 (aeval f g) < 1 := by
    rw [← v.1.map_neg, ← zero_sub, ← hQeval, aeval_eq_sum_range,
      aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), ← Finset.sum_sub_distrib]
    refine v.1.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_mul, hmap, coeff_map, coe_evalRingHom,
      ← coeff_zero_eq_eval_zero, ← aeval_C u, ← map_sub,
      ← eq_sub_of_add_eq (X_mul_divX_add _), map_mul, map_mul, map_mul, aeval_X, map_pow, mul_assoc]
    exact (mul_le_of_le_one_right'
      (mul_le_one' (place_val_aeval_le_one v hu1.le _) (pow_le_one' hf _))).trans_lt hu1
  by_contra! hcontra
  rw [(IsAlgClosed.splits g).eq_prod_roots, map_mul, map_mul, aeval_C,
    v.2.2 _ (leadingCoeff_ne_zero.2 hg0), one_mul, map_multiset_prod, map_multiset_prod] at hfg
  refine hfg.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  simp only [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  simpa using hcontra a

end LocalResidue

section Constants

-- Project 11 · P.M09587 · lines 10–32
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma val_algebraMap_le_one (v : Place Ω) (a : AlgebraicNumbers) :
    v.1 (algebraMap AlgebraicNumbers Ω a) ≤ 1 :=
  place_val_algebraMap_le_one v a

private lemma val_natCast_eq_one (v : Place Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap AlgebraicNumbers Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma val_intCast_eq_one (v : Place Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap AlgebraicNumbers Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma val_eq_exp_of_mul_deriv {v : Place Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, val_natCast_eq_one v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

-- Project 11 · P.M09587 · lines 34–46
private lemma foldl_add {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma foldl_smul {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace CurveModel

-- Project 11 · P.M09587 · lines 48–118
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CurveModel Ω)

/-- The set of ramified places (`2 ≤ e`) of `C` over finite points `b`. -/
def ramifiedPlaces : Set (Place Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

/-- Additivity of `C.diffOp`. -/
theorem diffOp_add (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.diffOp ρ N M (w + w') = C.diffOp ρ N M w + C.diffOp ρ N M w' := by
  refine foldl_add _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

/-- `AlgebraicNumbers`-linearity of `C.diffOp`. -/
theorem diffOp_smul (ρ : Ω) (N M : ℕ) (a : AlgebraicNumbers) (w : Ω) :
    C.diffOp ρ N M (a • w) = a • C.diffOp ρ N M w := by
  refine foldl_smul _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

/-- An element integral over `AlgebraicNumbers[C.t]` has valuation `≤ 1` at places where `v.1 C.t ≤ 1`. -/
theorem val_le_one_of_isIntegral {v : Place Ω} (hv : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin AlgebraicNumbers {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact hv
    | algebraMap r => exact val_algebraMap_le_one v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin AlgebraicNumbers {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

/-- Derivative valuation bound at a place `C.Over v b e` for `v.1 f ≤ 1`. -/
theorem val_deriv_le (hDer : DerivativeExpansionProp) {v : Place Ω} {b : AlgebraicNumbers}
    {e : ℕ} (hv : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  obtain ⟨a, ha⟩ := place_exists_residue C hv hf
  have hd : C.d (f - algebraMap AlgebraicNumbers Ω a) = C.d f := by
    rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap AlgebraicNumbers Ω a) 0 with h0 | h0
  · rw [← hd, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap AlgebraicNumbers Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap AlgebraicNumbers Ω a)),
      by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have hjmul : v.1 ((j : Ω) * (f - algebraMap AlgebraicNumbers Ω a)) =
      v.1 (f - algebraMap AlgebraicNumbers Ω a) := by
    rw [map_mul, val_intCast_eq_one v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap AlgebraicNumbers Ω b) *
      C.d (f - algebraMap AlgebraicNumbers Ω a)) = exp (-j) := by
    rw [← hj, ← hjmul]
    apply Valuation.map_eq_of_sub_lt
    rw [hjmul]
    exact hDer Ω C v b e j _ hv hj
  rw [hd] at h2
  rw [val_eq_exp_of_mul_deriv hv.1.ne' hv.2 h2, exp_le_exp]
  omega

/-- Exact valuation of `C.d f` at `C.Over v b e` when `v.1 f = exp (-1)`. -/
theorem val_deriv_eq_of_val_eq_exp_neg_one (hDer : DerivativeExpansionProp) {v : Place Ω}
    {b : AlgebraicNumbers} {e : ℕ} (hv : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have hmul : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap AlgebraicNumbers Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← hmul]
    apply Valuation.map_eq_of_sub_lt
    rw [hmul]
    exact hDer Ω C v b e 1 f hv hf
  exact val_eq_exp_of_mul_deriv hv.1.ne' hv.2 h2

end CurveModel

-- Project 11 · P.M09587 · lines 120–135
/-- At most one scalar `c` satisfies `v.1 (x + c • z) < exp k` when `v.1 x = exp k`. -/
theorem val_add_smul_lt_subsingleton {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (v : Place Ω) (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) :
    {c : AlgebraicNumbers | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra hne
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 hne), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (val_algebraMap_le_one v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section ModelBasic

-- Project 11 · P.M09587 · lines 137–196
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ)
  (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
  (C : CurveModel Ω) (y : Ω)

/-- The coordinate `y` of a realized `IntegralModel` is integral over `AlgebraicNumbers[C.t]`. -/
theorem IntegralModel.isIntegral_y (hg : M.IsModel i C y) :
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin AlgebraicNumbers {C.t} :=
    (algebraMap AlgebraicNumbers (Algebra.adjoin AlgebraicNumbers {C.t})).comp
      (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin AlgebraicNumbers {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin AlgebraicNumbers {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

/-- Degree bounds `1 ≤ C.deg ≤ δ` for a realized `IntegralModel`. -/
theorem IntegralModel.deg_bounds (hg : M.IsModel i C y) : 1 ≤ C.deg ∧ C.deg ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [evalModel] at h0

/-- Finiteness and cardinality bound `≤ 2 * δ ^ 4` for `C.ramifiedPlaces`. -/
theorem IntegralModel.ramifiedPlaces_finite_ncard (hPlaces : FunctionFieldOverPlacesProp)
    (hRam : ModelRamificationProp) (hg : M.IsModel i C y) :
    C.ramifiedPlaces.Finite ∧ C.ramifiedPlaces.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with hS_def
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.ramifiedPlaces ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, hv, he⟩
    have hb := (hRam K δ Λ M i Ω C y v b e hg hv he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, hv⟩
    rw [hS_def, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [evalModel] using hb
  have hfiber : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((hPlaces Ω C).2.2.1 b).trans (by exact_mod_cast (M.deg_bounds i C y hg).2)
  have henc : C.ramifiedPlaces.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.ramifiedPlaces.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard :=
          Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => hfiber b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe henc
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at henc
  exact_mod_cast henc

end ModelBasic

section DiffOpIntegrality

-- Project 11 · P.M57891 · lines 8–117
private lemma val_eval₂_le_one {Ω R : Type} [Field Ω] [CommSemiring R] (v : Valuation Ω ℤᵐ⁰)
    (f : R →+* Ω) (hf : ∀ a, v (f a) ≤ 1) {x : Ω} (hx : v x ≤ 1) (p : R[X]) :
    v (p.eval₂ f x) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine v.map_sum_le fun n _ => ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_one' (hf _) (pow_le_one' hx n)

private lemma val_evalModel_le_one {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers Ω] (v : Place Ω) (i : K →+* AlgebraicNumbers) {t y : Ω}
    (ht : v.1 t ≤ 1) (hy : v.1 y ≤ 1) (P : (𝓞 K)[X][X]) :
    v.1 (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) t y P) ≤ 1 :=
  val_eval₂_le_one v.1 _ (fun p => val_eval₂_le_one v.1 _
    (fun a => by simpa using val_algebraMap_le_one v (i a)) ht p) hy P

private lemma evalModel_C_eq_aeval {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers Ω] (i : K →+* AlgebraicNumbers) (t y : Ω) (P : (𝓞 K)[X]) :
    evalModel ((algebraMap AlgebraicNumbers Ω).comp i) t y (.C P) =
      aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [evalModel, aeval_def, eval₂_map, RingHom.comp_assoc]

private lemma val_t_le_one_of_over {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hv : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : v.1 (C.t - algebraMap AlgebraicNumbers Ω b) ≤ 1 := by
    rw [hv.2, ← exp_zero, exp_le_exp]
    omega
  simpa using v.1.map_add_le h (val_algebraMap_le_one v b)

private lemma val_aeval_eq_one_of_eval_ne_zero {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (C : CurveModel Ω) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hv : C.Over v b e)
    {Q : AlgebraicNumbers[X]} (hQ : Q.eval b ≠ 0) : v.1 (aeval C.t Q) = 1 := by
  have hsplit := modByMonic_add_div Q (X - Polynomial.C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hsplit
  rw [← hsplit, map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
  have h1 : v.1 (algebraMap AlgebraicNumbers Ω (Q.eval b)) = 1 := v.2.2 _ hQ
  rw [v.1.map_add_eq_of_lt_left, h1]
  rw [h1, v.1.map_mul, hv.2]
  have hq : v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤ 1 := by
    rw [aeval_def]
    exact val_eval₂_le_one v.1 _ (val_algebraMap_le_one v) (val_t_le_one_of_over C hv) _
  calc exp (-(e : ℤ)) * v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤
        exp (-(e : ℤ)) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; have := hv.1; omega

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ)
  (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
  (C : CurveModel Ω) (y : Ω)

/-- `C.diffOp` applied to `ev A / ev (C Δ)` is integral over `AlgebraicNumbers[C.t]`. -/
theorem IntegralModel.isIntegral_diffOp_div_delta (hPlaces : FunctionFieldOverPlacesProp)
    (hDiffOp : DiffOpIntegralityProp) (hApprox : DiffOpPolyApproxProp)
    (hg : M.IsModel i C y) {A : (𝓞 K)[X][X]} {L : ℝ} (hA : polyHeightBound A (2 * δ ^ 3) L) :
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t})
      (C.diffOp (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
        (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
          evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ))) := by
  refine (hPlaces Ω C).2.2.2 _ fun v hvt => ?_
  obtain ⟨b, e, hv⟩ := (hPlaces Ω C).1 v hvt
  have he : e ≤ δ := ((hPlaces Ω C).2.1 v b e hv).trans (M.deg_bounds i C y hg).2
  have hy : v.1 y ≤ 1 := C.val_le_one_of_isIntegral hvt (M.isIntegral_y i C y hg)
  set j : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hj
  have hΔne : M.Δ.map j ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := j) (by
      rw [hj, RingHom.coe_comp]
      exact i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))).2 M.ne_zero
  set m := (M.Δ.map j).rootMultiplicity b with hm
  have hΔval : v.1 (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ)) =
      exp (-((e * m : ℕ) : ℤ)) := by
    rw [evalModel_C_eq_aeval, ← hj]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq (M.Δ.map j) b]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, v.1.map_mul, v.1.map_pow, hv.2,
      val_aeval_eq_one_of_eval_ne_zero C hv (eval_divByMonic_pow_rootMultiplicity_ne_zero b hΔne),
      mul_one, ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, hm]
    push_cast
    ring
  by_cases hb : (M.Δ.map j).eval b = 0
  · have hm' : m ≤ 2 * δ ^ 3 := by
      classical
      rw [hm, ← count_roots]
      refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
      simpa using (M.sized.2.2.1.2 0).1
    have hem : e * m ≤ 2 * δ ^ 4 :=
      calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul he hm'
        _ = 2 * δ ^ 4 := by ring
    rw [evalModel_C_eq_aeval i C.t y M.R, ← hj]
    have hR0 : (M.R.map j).eval b = 0 := by
      obtain ⟨n, hn⟩ := M.zeros
      have h := Polynomial.map_dvd i hn
      rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hj] at h
      have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero h hb
      rw [eval_pow] at h0
      exact (pow_eq_zero_iff'.1 h0).1
    refine (hDiffOp Ω C v b e δ (2 * δ ^ 4) (M.R.map j) _ hv he hR0 ?_).1 ?_
    · have hs : (M.R.map j).Separable := by
        have := M.separable.map (f := i)
        rwa [Polynomial.map_map, ← hj] at this
      exact hs.eval₂_derivative_ne_zero (RingHom.id AlgebraicNumbers) hR0
    · rw [map_div₀, hΔval, div_eq_mul_inv, ← exp_neg, neg_neg]
      exact (mul_le_of_le_one_left' (val_evalModel_le_one v i hvt hy A)).trans
        (exp_le_exp.2 (by exact_mod_cast hem))
  · obtain ⟨A', -, hA'⟩ := hApprox K δ Λ L M i Ω C y A hg hA
    dsimp only at hA'
    have hm0 : m = 0 := rootMultiplicity_eq_zero hb
    rw [hA', map_div₀, map_pow, hΔval, hm0]
    simpa using val_evalModel_le_one v i hvt hy A'

end DiffOpIntegrality

section AvoidingSubmodule

-- Project 11 · P.M67399 · lines 8–179
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : IntegralModel K δ Λ)
  (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
  (C : CurveModel Ω) (y : Ω)

/-- Linear map `c ↦ C.diffOp (ev R) δ (2*δ^4) (∑ c_p t^{p_1} y^{p_2} / ev Δ)`. -/
def IntegralModel.diffOpLinear (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) : Ω :=
  C.diffOp (evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ))

private lemma val_smul_le (v : Place Ω) (a : AlgebraicNumbers) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private lemma val_aeval_le_one (v : Place Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : AlgebraicNumbers[X]) :
    v.1 (aeval x P) ≤ 1 :=
  place_val_aeval_le_one v hx P

private lemma val_aeval_eq_exp_neg_mul {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ}
    (hv : C.Over v b e) {P : AlgebraicNumbers[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap AlgebraicNumbers Ω (Q.eval b) +
      (C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t S) <
      v.1 (algebraMap AlgebraicNumbers Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, hv.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (val_aeval_le_one v (val_t_le_one_of_over C hv) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := hv.1
          omega
  have hQval : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hv.2, hQval, mul_one,
      ← exp_nsmul]
    congr 1
    push_cast
    ring

private lemma root_R_of_root_delta {b : AlgebraicNumbers}
    (hb : evalModel i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [evalModel, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp at this
  · exact (pow_eq_zero_iff hn_pos.ne').mp this

private lemma deriv_R_ne_zero_of_root_delta {b : AlgebraicNumbers}
    (hb : evalModel i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (root_R_of_root_delta M i hb)

private lemma diffOpLinear_add (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :
    M.diffOpLinear i C y (c + c') = M.diffOpLinear i C y c + M.diffOpLinear i C y c' := by
  simp only [IntegralModel.diffOpLinear, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.diffOp_add _ _ _ _ _

private lemma diffOpLinear_smul (a : AlgebraicNumbers)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :
    M.diffOpLinear i C y (a • c) = a • M.diffOpLinear i C y c := by
  simp only [IntegralModel.diffOpLinear, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    smul_div_assoc]
  exact C.diffOp_smul _ _ _ _ _

private lemma val_diffOpLinear_le_one (hPlaces : FunctionFieldOverPlacesProp)
    (hDiffOp : DiffOpIntegralityProp) (hRam : ModelRamificationProp) (hg : M.IsModel i C y)
    {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hv : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) : v.1 (M.diffOpLinear i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hRam K δ Λ M i Ω C y v b e hg hv he
  have ht := val_t_le_one_of_over C hv
  have hy := C.val_le_one_of_isIntegral ht (M.isIntegral_y i C y hg)
  have heδ : e ≤ δ := ((hPlaces Ω C).2.1 v b e hv).trans (M.deg_bounds i C y hg).2
  unfold IntegralModel.diffOpLinear
  rw [evalModel_C_eq_aeval i C.t y M.R, evalModel_C_eq_aeval i C.t y M.Δ]
  refine (hDiffOp Ω C v b e δ (2 * δ ^ 4) _ _ hv heδ (root_R_of_root_delta M i hb)
    (deriv_R_ne_zero_of_root_delta M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hΔne : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, hΔval⟩ := val_aeval_eq_exp_neg_mul C hv hΔne
  have hΔdeg : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul heδ (hm.trans (natDegree_map_le.trans hΔdeg))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (val_smul_le v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, hΔval, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

/-- At any ramified place `v` over `b` with `2 ≤ e`, the coefficient vectors `c` for which
`v.1 (C.d (M.diffOpLinear i C y c)) < exp (e - 1)` form a proper submodule. -/
theorem IntegralModel.exists_avoiding_submodule (hPlaces : FunctionFieldOverPlacesProp)
    (hDer : DerivativeExpansionProp) (hDiffOp : DiffOpIntegralityProp)
    (hRam : ModelRamificationProp) (hg : M.IsModel i C y) {v : Place Ω}
    {b : AlgebraicNumbers} {e : ℕ} (hv : C.Over v b e) (he : 2 ≤ e) :
    ∃ W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers),
      W ≠ ⊤ ∧ ∀ c ∉ W, v.1 (C.d (M.diffOpLinear i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hRam K δ Λ M i Ω C y v b e hg hv he
  have heδ : e ≤ δ := ((hPlaces Ω C).2.1 v b e hv).trans (M.deg_bounds i C y hg).2
  let W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :=
    { carrier := {c | v.1 (C.d (M.diffOpLinear i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.diffOpLinear i C y (c + c'))) < _
        rw [diffOpLinear_add, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := diffOpLinear_smul M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.diffOpLinear i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.diffOpLinear i C y (a • c))) < _
        rw [diffOpLinear_smul, Derivation.map_smul]
        exact (val_smul_le v a _).trans_lt hc }
  have hk₀ : v.1 (M.diffOpLinear i C y c₀) = exp (-1 : ℤ) := by
    unfold IntegralModel.diffOpLinear
    rw [evalModel_C_eq_aeval i C.t y M.R]
    refine ((hDiffOp Ω C v b e δ (2 * δ ^ 4) _ _ hv heδ (root_R_of_root_delta M i hb)
      (deriv_R_ne_zero_of_root_delta M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have hc₀_not : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.diffOpLinear i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.val_deriv_eq_of_val_eq_exp_neg_one hDer hv hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => hc₀_not (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.val_deriv_le hDer hv
      (val_diffOpLinear_le_one M i C y hPlaces hDiffOp hRam hg hv he c))
    (not_lt.mp fun h => hc h)

end AvoidingSubmodule

section MonomialGridPoly

-- Project 11 · P.M28913 · lines 8–238
variable {K : Type} [Field K] [NumberField K]

variable (K) in
/-- Polynomial whose `(i, l)`-th coefficient is `(j : 𝓞 K) ^ (i + δ * l)` for `i < δ`, `l < 2 * δ ^ 3 + 1`. -/
def monomialGridPoly (δ j : ℕ) : (𝓞 K)[X][X] :=
  ∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ, monomial (p.2 : ℕ)
    (monomial (p.1 : ℕ) ((j : 𝓞 K) ^ ((p.2 : ℕ) + δ * p.1)))

private lemma monomialGridPoly_coeff (δ j i l : ℕ) :
    ((monomialGridPoly K δ j).coeff i).coeff l =
      if i < δ ∧ l < 2 * δ ^ 3 + 1 then (j : 𝓞 K) ^ (i + δ * l) else 0 := by
  simp only [monomialGridPoly, finsetSum_coeff, coeff_monomial]
  simp only [apply_ite (fun q : (𝓞 K)[X] => q.coeff l), coeff_monomial, coeff_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨⟨l, h.2⟩, ⟨i, h.1⟩⟩ : Fin (2 * δ ^ 3 + 1) × Fin δ)]
    · simp
    · rintro ⟨a, b⟩ _ hab
      split_ifs with h1 h2
      · exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hab
      · rfl
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨h1 ▸ p.2.2, h2 ▸ p.1.2⟩ h
    · rfl
    · rfl

omit [NumberField K] in
/-- Evaluation of `monomialGridPoly K δ j` at `(t, y)`. -/
theorem evalModel_monomialGridPoly {L : Type} [Field L] (φ : K →+* L) (t y : L) (δ j : ℕ) :
    evalModel φ t y (monomialGridPoly K δ j) =
      ∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
        (j : L) ^ ((p.2 : ℕ) + δ * p.1) * (t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp only [evalModel, monomialGridPoly, eval₂_finsetSum, eval₂_monomial, coe_eval₂RingHom]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_assoc]

private lemma house_zero_int : house (((0 : 𝓞 K) : K)) = 0 := by
  simp [house]

/-- Height bound on `monomialGridPoly K δ j`. -/
theorem polyHeightBound_monomialGridPoly (δ j : ℕ) :
    polyHeightBound (monomialGridPoly K δ j) (2 * δ ^ 3)
      (δ * (2 * δ ^ 3 + 1) * Real.log ((j : ℝ) + 1)) := by
  have hδdeg : δ ≤ 2 * δ ^ 3 := (Nat.le_self_pow (by norm_num : 3 ≠ 0) δ).trans (by omega)
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ⟨?_, fun l => ?_⟩⟩
  · ext l
    rw [monomialGridPoly_coeff]
    split_ifs with h
    · omega
    · simp
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rw [monomialGridPoly_coeff]
    split_ifs with h
    · omega
    · rfl
  · have hlog : 0 ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    rw [monomialGridPoly_coeff]
    split_ifs with h
    · have hk : i + δ * l ≤ δ * (2 * δ ^ 3 + 1) := by nlinarith [h.1, h.2]
      have hj : house ((j : K)) = j := by
        have := house_intCast (K := K) (j : ℤ)
        rwa [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at this
      push_cast
      rw [house_pow, hj]
      have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      calc Real.log (max 1 ((j : ℝ) ^ (i + δ * l)))
          ≤ Real.log (((j : ℝ) + 1) ^ (δ * (2 * δ ^ 3 + 1))) := by
            refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) ?_)
            exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ h1 hk)
        _ = δ * (2 * δ ^ 3 + 1) * Real.log ((j : ℝ) + 1) := by
            rw [Real.log_pow]; push_cast; ring
    · rw [house_zero_int, max_eq_left zero_le_one, Real.log_one]
      positivity

private lemma log_max_one_add_le (a b : ℝ) :
    Real.log (max 1 (a + b)) ≤ Real.log 2 + Real.log (max 1 a) + Real.log (max 1 b) := by
  have h1 : (1 : ℝ) ≤ max 1 a := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 b := le_max_left _ _
  rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  nlinarith [le_max_right 1 a, le_max_right 1 b]

/-- Height bound after adding `c * X * Δ ^ (2 * δ ^ 5 + 1)`. -/
theorem polyHeightBound_add_nat_mul_X_mul_delta_pow {A : (𝓞 K)[X][X]} {Δ : (𝓞 K)[X]} {δ : ℕ}
    {L Λ : ℝ} (c : ℕ) (hδ : 1 ≤ δ)
    (hA : polyHeightBound A (14 * δ ^ 8) L) (hΔ : polyHeightBound (C Δ) (2 * δ ^ 3) Λ) :
    polyHeightBound (A + C (C (c : 𝓞 K)) * X * C Δ ^ (2 * δ ^ 5 + 1)) (14 * δ ^ 8)
      (L + (2 * δ ^ 5 + 1) * (Λ + Real.log (2 * δ ^ 3 + 1)) + Real.log ((c : ℝ) + 1) +
        Real.log 2) := by
  set n := 2 * δ ^ 5 + 1 with hn
  have hT : C (C (c : 𝓞 K)) * X * C Δ ^ n = C (C (c : 𝓞 K) * Δ ^ n) * X := by
    rw [C_mul, C_pow]; ring
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hΔ.2 0).2 0)
  have hΔdeg : Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have hδ8 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
  have hdeg : (C (c : 𝓞 K) * Δ ^ n).natDegree ≤ 14 * δ ^ 8 := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have h3 : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    calc n * Δ.natDegree ≤ (2 * δ ^ 5 + 1) * (2 * δ ^ 3) := Nat.mul_le_mul le_rfl hΔdeg
      _ = 4 * δ ^ 8 + 2 * δ ^ 3 := by ring
      _ ≤ 14 * δ ^ 8 := by omega
  have hcoeff : ∀ i, (A + C (C (c : 𝓞 K)) * X * C Δ ^ n).coeff i =
      A.coeff i + if i = 1 then C (c : 𝓞 K) * Δ ^ n else 0 := fun i => by
    rw [hT, coeff_add, coeff_C_mul_X]
  have hsum : modelHouseSum (C Δ) ≤ (2 * δ ^ 3 + 1) * Real.exp Λ := by
    rw [modelHouseSum_C]
    calc ∑ l ∈ Δ.support, house ((Δ.coeff l : 𝓞 K) : K)
        ≤ ∑ l ∈ Finset.range (2 * δ ^ 3 + 1), house ((Δ.coeff l : 𝓞 K) : K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (supp_subset_range (Nat.lt_succ_of_le hΔdeg))
            fun _ _ _ => house_nonneg _
      _ ≤ ∑ l ∈ Finset.range (2 * δ ^ 3 + 1), Real.exp Λ := Finset.sum_le_sum fun l _ => by
          have hl := (hΔ.2 0).2 l
          rw [coeff_C_zero, Real.log_le_iff_le_exp
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
          exact (le_max_right _ _).trans hl
      _ = (2 * δ ^ 3 + 1) * Real.exp Λ := by simp
  have hM1 : (1 : ℝ) ≤ (2 * δ ^ 3 + 1) * Real.exp Λ :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
      (Real.one_le_exp hΛ)
  have hpow_coeff : ∀ l, house (((Δ ^ n).coeff l : 𝓞 K) : K) ≤
      ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n := fun l => by
    have h := house_coeff_le_modelHouseSum (C (Δ ^ n)) 0 l
    rw [coeff_C_zero] at h
    refine h.trans ?_
    rw [C_pow]
    exact (modelHouseSum_pow_le _ _).trans
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hM1 hsum) _)
  have hc_coeff : ∀ l, Real.log (max 1 (house (((C (c : 𝓞 K) * Δ ^ n).coeff l : 𝓞 K) : K))) ≤
      Real.log ((c : ℝ) + 1) + n * (Λ + Real.log (2 * δ ^ 3 + 1)) := fun l => by
    rw [coeff_C_mul]
    have hc : house (((c : 𝓞 K) * (Δ ^ n).coeff l : 𝓞 K) : K) ≤
        c * ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n := by
      push_cast
      rw [house_nat_mul]
      exact mul_le_mul_of_nonneg_left (hpow_coeff l) (Nat.cast_nonneg _)
    have hpow1 : (1 : ℝ) ≤ ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n := one_le_pow₀ hM1
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    calc Real.log (max 1 (house (((c : 𝓞 K) * (Δ ^ n).coeff l : 𝓞 K) : K)))
        ≤ Real.log (((c : ℝ) + 1) * ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n) :=
          Real.log_le_log (by positivity) (max_le (by nlinarith) (hc.trans (by nlinarith)))
      _ = Real.log ((c : ℝ) + 1) + n * (Λ + Real.log (2 * δ ^ 3 + 1)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
            Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          ring
  refine ⟨natDegree_add_le_of_degree_le (hA.1.trans le_rfl) ?_, fun i => ⟨?_, fun l => ?_⟩⟩
  · rw [hT]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact natDegree_X_le.trans (by omega)
  · rw [hcoeff]
    refine natDegree_add_le_of_degree_le (hA.2 i).1 ?_
    split_ifs
    · exact hdeg
    · simp
  · rw [hcoeff, coeff_add]
    have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
    have ha := (hA.2 i).2 l
    push_cast
    refine (Real.log_le_log (by positivity) (max_le_max le_rfl (house_add_le _ _))).trans
      ((log_max_one_add_le _ _).trans ?_)
    split_ifs
    · have hb := hc_coeff l
      rw [hn] at hb
      push_cast at hb ⊢
      linarith
    · rw [coeff_zero, house_zero_int, max_eq_left zero_le_one, Real.log_one]
      have : 0 ≤ (2 * (δ : ℝ) ^ 5 + 1) * (Λ + Real.log (2 * δ ^ 3 + 1)) :=
        mul_nonneg (by positivity) (add_nonneg hΛ
          (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
      have : 0 ≤ Real.log ((c : ℝ) + 1) := Real.log_nonneg
        (by linarith [(c.cast_nonneg : (0 : ℝ) ≤ c)])
      linarith

/-- Numeric height consolidation for `GoodElementExistenceProp`. -/
theorem goodElement_height_bound_le {δ j c : ℕ} {Λ : ℝ} (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ)
    (hj : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1))) (hc : c ≤ δ ^ 2 + 2 * δ ^ 4) :
    δ * (2 * δ ^ 3 + 1) * Real.log ((j : ℝ) + 1) + (δ + 2) ^ 10 * (Λ + 1) +
      (2 * δ ^ 5 + 1) * (Λ + Real.log (2 * δ ^ 3 + 1)) + Real.log ((c : ℝ) + 1) + Real.log 2 ≤
      (δ + 2) ^ 12 * (Λ + 1) := by
  have hd : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  set d : ℝ := (δ : ℝ) with hd_def
  have hj' : (j : ℝ) ≤ 2 * d ^ 4 * (d * (2 * d ^ 3 + 1)) := by rw [hd_def]; exact_mod_cast hj
  have hc' : (c : ℝ) ≤ d ^ 2 + 2 * d ^ 4 := by rw [hd_def]; exact_mod_cast hc
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have p2 : 1 ≤ d ^ 2 := one_le_pow₀ hd
  have p23 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have p34 : d ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd (by norm_num)
  have p45 : d ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd (by norm_num)
  have p58 : d ^ 5 ≤ d ^ 8 := pow_le_pow_right₀ hd (by norm_num)
  have hlogj : Real.log ((j : ℝ) + 1) ≤ 8 * d := by
    have h7 : (j : ℝ) + 1 ≤ 7 * d ^ 8 := by nlinarith
    calc Real.log ((j : ℝ) + 1) ≤ Real.log (7 * d ^ 8) := Real.log_le_log (by positivity) h7
      _ = Real.log 7 + 8 * Real.log d := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ (7 - 1) + 8 * (d - 1) := by
          gcongr
          · exact Real.log_le_sub_one_of_pos (by norm_num)
          · exact Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 8 * d := by linarith
  have hlogδ : Real.log (2 * d ^ 3 + 1) ≤ 2 * d ^ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 2 * d ^ 3 + 1) (by positivity); linarith
  have hlogc : Real.log ((c : ℝ) + 1) ≤ d ^ 2 + 2 * d ^ 4 := by
    have := Real.log_le_sub_one_of_pos (x := (c : ℝ) + 1) (by positivity); linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hlogj0 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
  set μ := Λ + 1 with hμ
  have hμ1 : 1 ≤ μ := by linarith
  have t1 : d * (2 * d ^ 3 + 1) * Real.log ((j : ℝ) + 1) ≤ 24 * d ^ 8 * μ := by
    calc d * (2 * d ^ 3 + 1) * Real.log ((j : ℝ) + 1) ≤ d * (2 * d ^ 3 + 1) * (8 * d) := by gcongr
      _ = 16 * d ^ 5 + 8 * d ^ 2 := by ring
      _ ≤ 24 * d ^ 8 := by nlinarith
      _ ≤ 24 * d ^ 8 * μ := by nlinarith
  have t2 : (2 * d ^ 5 + 1) * (Λ + Real.log (2 * d ^ 3 + 1)) ≤ 9 * d ^ 8 * μ := by
    have h : Λ + Real.log (2 * d ^ 3 + 1) ≤ 3 * d ^ 3 * μ := by nlinarith
    calc (2 * d ^ 5 + 1) * (Λ + Real.log (2 * d ^ 3 + 1)) ≤ (3 * d ^ 5) * (3 * d ^ 3 * μ) := by
          gcongr
          · have := Real.log_nonneg (x := 2 * d ^ 3 + 1) (by nlinarith); linarith
          · nlinarith
      _ = 9 * d ^ 8 * μ := by ring
  have t3 : Real.log ((c : ℝ) + 1) + Real.log 2 ≤ 4 * d ^ 8 * μ := by nlinarith
  have hpowdiff : 37 * d ^ 8 ≤ (d + 2) ^ 12 - (d + 2) ^ 10 := by
    set e := d + 2 with he
    have he3 : 3 ≤ e := by linarith
    have hde : d ^ 8 ≤ e ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have he0 : 0 ≤ e ^ 8 := by positivity
    have he42 : 72 ≤ e ^ 4 - e ^ 2 := by nlinarith
    have : (d + 2) ^ 12 - (d + 2) ^ 10 = e ^ 8 * (e ^ 4 - e ^ 2) := by rw [he]; ring
    rw [this]
    nlinarith
  have hμ0 : 0 ≤ μ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hpowdiff hμ0]

end MonomialGridPoly

section PrimitiveComb

-- Project 11 · P.M03997 · lines 9–53
/-- Finitely many scalars `c : k` fail to make `k⟮t, w + c * y⟯ = ⊤`, at most `[Ω : k(t)] ^ 2`. -/
theorem primitive_linear_comb_finite_ncard {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [Algebra k Ω] (t y w : Ω) [FiniteDimensional k⟮t⟯ Ω] (hy : k⟮t, y⟯ = ⊤) :
    {c : k | k⟮t, w + algebraMap k Ω c * y⟯ ≠ ⊤}.Finite ∧
      {c : k | k⟮t, w + algebraMap k Ω c * y⟯ ≠ ⊤}.ncard ≤ finrank k⟮t⟯ Ω ^ 2 := by
  classical
  set E := k⟮t⟯
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsSeparable E Ω := Algebra.IsSeparable.of_integral E Ω
  set A := AlgebraicClosure E
  have hA : ∀ x : Ω, ((minpoly E x).map (algebraMap E A)).Splits := fun _ => IsAlgClosed.splits _
  have hprim : ∀ z : Ω, k⟮t, z⟯ = ⊤ ↔ Function.Injective fun φ : Ω →ₐ[E] A => φ z := fun z => by
    rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff,
      Field.primitive_element_iff_algHom_eq_of_eval' E A hA]
  set S := {c : k | k⟮t, w + algebraMap k Ω c * y⟯ ≠ ⊤}
  have key : ∀ c ∈ S, ∃ p : (Ω →ₐ[E] A) × (Ω →ₐ[E] A),
      p.1 (w + algebraMap k Ω c * y) = p.2 (w + algebraMap k Ω c * y) ∧ p.1 ≠ p.2 := by
    intro c hc
    obtain ⟨φ, ψ, h, hne⟩ := Function.not_injective_iff.mp fun h => hc ((hprim _).mpr h)
    exact ⟨(φ, ψ), h, hne⟩
  have : Nonempty (Ω →ₐ[E] A) := ⟨IsAlgClosed.lift⟩
  choose! f hf using key
  have hd : ∀ (φ : Ω →ₐ[E] A) (c : k),
      φ (w + algebraMap k Ω c * y) = φ w + algebraMap E A (algebraMap k E c) * φ y := by
    intro φ c
    rw [map_add, map_mul, IsScalarTower.algebraMap_apply k E Ω, AlgHom.commutes]
  have hinj : S.InjOn f := by
    intro c hc c' hc' hfc
    obtain ⟨h1, hne⟩ := hf c hc
    obtain ⟨h2, -⟩ := hf c' hc'
    rw [← hfc] at h2
    rw [hd, hd] at h1 h2
    have hy' : (f c).1 y - (f c).2 y ≠ 0 :=
      sub_ne_zero.mpr fun h => hne ((hprim y).mp hy h)
    have hmul : (algebraMap E A (algebraMap k E c) - algebraMap E A (algebraMap k E c')) *
        ((f c).1 y - (f c).2 y) = 0 := by linear_combination h1 - h2
    have := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy')
    exact (algebraMap k E).injective ((algebraMap E A).injective this)
  have hfin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image]
  calc (f '' S).ncard ≤ Nat.card ((Ω →ₐ[E] A) × (Ω →ₐ[E] A)) := Set.ncard_le_card _
    _ = finrank E Ω ^ 2 := by rw [Nat.card_prod, AlgHom.natCard_of_splits E Ω A hA, sq]

end PrimitiveComb

section SubmoduleAvoidance

-- Project 11 · P.M76412 · lines 10–81
private def evalBasisPoly {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (ε : ι → ℕ)
    (φ : (ι → F) →ₗ[F] F) : F[X] :=
  ∑ p, C (φ fun j => if p = j then 1 else 0) * X ^ ε p

private lemma eval_evalBasisPoly {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (ε : ι → ℕ)
    (φ : (ι → F) →ₗ[F] F) (x : F) : (evalBasisPoly ε φ).eval x = φ fun p => x ^ ε p := by
  rw [evalBasisPoly, eval_finsetSum, LinearMap.pi_apply_eq_sum_univ φ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]

private lemma natDegree_evalBasisPoly_le {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (ε : ι → ℕ) (φ : (ι → F) →ₗ[F] F) : (evalBasisPoly ε φ).natDegree ≤ Finset.univ.sup ε :=
  natDegree_sum_le_of_forall_le _ _ fun p _ =>
    natDegree_C_mul_X_pow_le _ _ |>.trans (Finset.le_sup (Finset.mem_univ p))

private lemma evalBasisPoly_ne_zero {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℕ} (hε : Function.Injective ε) {φ : (ι → F) →ₗ[F] F} (hφ : φ ≠ 0) :
    evalBasisPoly ε φ ≠ 0 := by
  have hcoeff : ∀ q, (evalBasisPoly ε φ).coeff (ε q) = φ fun j => if q = j then 1 else 0 := by
    intro q
    simp [evalBasisPoly, hε.eq_iff]
  obtain ⟨q, hq⟩ : ∃ q, (φ fun j => if q = j then 1 else 0) ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext fun x => by simp [LinearMap.pi_apply_eq_sum_univ φ x, h])
  intro h0
  exact hq (by rw [← hcoeff q, h0, coeff_zero])

private lemma card_nat_roots_le_natDegree {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {P : F[X]} (hP : P ≠ 0) (T : Finset ℕ) :
    (T.filter fun j : ℕ => P.eval (j : F) = 0).card ≤ P.natDegree := by
  classical
  rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := F))]
  refine card_le_degree_of_subset_roots fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
  exact (mem_roots hP).2 (Finset.mem_filter.1 hj).2

/-- Find `j ≤ s.card * sup ε` such that `(fun p => (j : F) ^ ε p) ∉ W l` for all `l ∈ s`. -/
theorem exists_nat_power_not_mem_submodules {F ι κ : Type*} [Field F] [CharZero F] [Fintype ι]
    (ε : ι → ℕ) (hε : Function.Injective ε) (s : Finset κ) (W : κ → Submodule F (ι → F))
    (hW : ∀ l ∈ s, W l ≠ ⊤) :
    ∃ j : ℕ, j ≤ s.card * Finset.univ.sup ε ∧ ∀ l ∈ s, (fun p => (j : F) ^ ε p) ∉ W l := by
  classical
  have hex : ∀ l, ∃ φ : (ι → F) →ₗ[F] F, l ∈ s → φ ≠ 0 ∧ W l ≤ LinearMap.ker φ := by
    intro l
    by_cases hl : l ∈ s
    · obtain ⟨φ, h0, hle⟩ := (W l).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 (hW l hl))
      exact ⟨φ, fun _ => ⟨h0, hle⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose φ hφ using hex
  by_contra! h
  set N := s.card * Finset.univ.sup ε
  have hsub : Finset.range (N + 1) ⊆ s.biUnion fun l =>
      (Finset.range (N + 1)).filter fun j : ℕ => (evalBasisPoly ε (φ l)).eval (j : F) = 0 := by
    intro j hj
    obtain ⟨l, hl, hmem⟩ := h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    refine Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨hj, ?_⟩⟩
    rw [eval_evalBasisPoly]
    exact LinearMap.mem_ker.1 ((hφ l hl).2 hmem)
  have hsum : ∑ l ∈ s, ((Finset.range (N + 1)).filter fun j : ℕ =>
      (evalBasisPoly ε (φ l)).eval (j : F) = 0).card ≤ ∑ _l ∈ s, Finset.univ.sup ε :=
    Finset.sum_le_sum fun l hl =>
      (card_nat_roots_le_natDegree (evalBasisPoly_ne_zero hε (hφ l hl).1) _).trans
        (natDegree_evalBasisPoly_le ε _)
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le |>.trans hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_range] at hcard
  omega

end SubmoduleAvoidance

end MordellPlaneCurvesReading
