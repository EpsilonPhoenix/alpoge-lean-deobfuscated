import EffectiveSubspace.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.Certificates.Derivative
import RationalAbc.Membership.Evaluation
import RationalAbc.Membership.Weights
import RationalAbc.Weights.DegreeBound

/-!
# Witt Auxiliary Polynomial and Power Series Reductions

Reading edition of project 11:
- `P.M44981` (lines 10–206): constructs the auxiliary Witt coordinate polynomial `P₀` from a
  counting margin via rank-nullity, proving `auxiliary_of_counting_margin : AuxiliaryReduction`
- `P.M51462` (lines 12–284): propagates Witt degree bounds through `wittBinomialTaylor` and
  power-series evaluation, proving `power_series_of_witt_truncation : PowerSeriesReduction`
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.Membership RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Auxiliary Polynomial from Counting Margin (`P.M44981`) -/

section Grading

variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

-- Project 11 · P.M44981 · lines 13–31
private theorem isWeightedHomogeneous_aeval {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def weightedHomogeneousFiltration (w : σ → ℤ) : Filtration (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_weightedHomogeneousFiltration {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (weightedHomogeneousFiltration K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl

end Grading

section Frames

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M44981 · lines 37–60
private def wittLevelWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} : WittCoordIdx dep → ℤ :=
  fun v => (p : ℤ) ^ v.1.2

private theorem wittMatrixFamily_eq_applyFrame (m N : ℕ) (B : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittMatrixFamily p K m N B = applyFrame B (wittVariables p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittMatrixFamily, applyFrame, Matrix.mulVec, dotProduct, Matrix.map_apply, mapCoefficients,
    algebraMap_eq]

omit [Fact p.Prime] in
private theorem wittVariables_degreeBound (m N : ℕ) (l : Fin N) :
    DegreeBound (weightedHomogeneousFiltration K (wittLevelWeight p (dep := fun _ : Fin N => m + 1))) 1 m
        (wittVariables p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj),
    mem_weightedHomogeneousFiltration, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem wittMatrixFamily_isWeightedHomogeneous (m N : ℕ)
    (B : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : WittCoordIdx fun _ : Fin N => m + 1) :
    ((wittMatrixFamily p K m N B v.1.1).coeff v.1.2).IsWeightedHomogeneous
      (wittLevelWeight p) (wittLevelWeight p v) := by
  have h := DegreeBound.applyFrame (Φ := weightedHomogeneousFiltration K (wittLevelWeight p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) B
    (fun l => wittVariables_degreeBound m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_weightedHomogeneousFiltration, one_mul] at h
  rw [wittMatrixFamily_eq_applyFrame]
  exact h

end Frames

section Count

variable {N m : ℕ}

-- Project 11 · P.M44981 · lines 66–114
private def coordPairEquiv : Fin N × Fin (m + 1) ≃ WittCoordIdx (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coordPairEquiv_apply (x : Fin N × Fin (m + 1)) :
    coordPairEquiv x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def multiIndexTupleEquiv :
    WittMultiIndex (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (coordPairEquiv (k, j))
      invFun := fun α v => α (coordPairEquiv.symm v).1 (coordPairEquiv.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem weight_eq_sum_tuple {R : Type} [AddCommMonoid R]
    (w : WittCoordIdx (fun _ : Fin N => m + 1) → R)
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1),
      multiIndexTupleEquiv a k j • w (coordPairEquiv (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1),
          multiIndexTupleEquiv a x.1 x.2 • w (coordPairEquiv (x.1, x.2)) :=
        (Fintype.sum_equiv coordPairEquiv _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => multiIndexTupleEquiv a k j • w (coordPairEquiv (k, j)))

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem weight_level_eq_digitWeightedDegree (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (wittLevelWeight p) a = ((∑ k, digitWeightedDegree p (multiIndexTupleEquiv a k) : ℕ) : ℤ) := by
  rw [weight_eq_sum_tuple]
  simp only [digitWeightedDegree, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [wittLevelWeight, coordPairEquiv_apply, mul_comm]

private theorem indexWeight_eq_digitWeightedDegree (ω : Fin N → ℝ) (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p ω a = (∑ k, ω k * (digitWeightedDegree p (multiIndexTupleEquiv a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, weight_eq_sum_tuple, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [digitWeightedDegree, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coordWeight, coordPairEquiv_apply, nsmul_eq_mul, pow_succ]
  field_simp

private theorem indicator_indexWeight_eq_digitWeightedDegree (i : Fin N)
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p (indicatorWeight {i}) a =
      (digitWeightedDegree p (multiIndexTupleEquiv a i) : ℝ) / (p : ℝ) ^ m := by
  rw [indexWeight_eq_digitWeightedDegree]
  congr 1
  simp [indicatorWeight]

end Count

-- Project 11 · P.M44981 · lines 117–204
/-- Reduction from `CountingMarginSpec` to `AuxiliarySpec`. -/
theorem auxiliary_of_counting_margin : AuxiliaryReduction := by
  classical
  intro hCount p _ K _ _ N q b X m θ B hN hb hX hm hθ
  obtain ⟨S, hS, hMargin⟩ := hCount p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) hMargin)
  have hBadFin : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
      (digitWeightedDegree p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      exact ha.1
  obtain ⟨allIdx, hAllIdx, hAllCard⟩ : ∃ allIdx : Finset (WittMultiIndex fun _ : Fin N => m + 1),
      (∀ a, a ∈ allIdx ↔ ∑ k, digitWeightedDegree p (multiIndexTupleEquiv a k) = S) ∧
      allIdx.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S} :=
    ⟨hfin.toFinset.map multiIndexTupleEquiv.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_ofPred_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨badIdx, hBadIdx, hBadCard⟩ : ∃ badIdx : Fin N → Finset (WittMultiIndex fun _ : Fin N => m + 1),
      (∀ i a, a ∈ badIdx i ↔ ∑ k, digitWeightedDegree p (multiIndexTupleEquiv a k) = S ∧
        (digitWeightedDegree p (multiIndexTupleEquiv a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (badIdx i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
        (digitWeightedDegree p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (hBadFin i).toFinset.map multiIndexTupleEquiv.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_ofPred_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (hBadFin i)]⟩
  have hlt : q * ∑ i, (badIdx i).card < allIdx.card := by
    rw [hAllCard]
    simp only [hBadCard]
    exact hMargin
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ allIdx} → K) →ₗ[K] WittCoordinatePolynomial K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : WittMultiIndex fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : WittMultiIndex fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ allIdx} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ badIdx x.2}) → K),
      ∀ c j, L c j = (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N (B j.1.1)) (Φ c)).coeff
        (j.2 : WittMultiIndex fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : WittMultiIndex fun _ : Fin N => m + 1)).comp
      ((evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N (B j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have hTargetCard : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ badIdx x.2}) = q * ∑ i, (badIdx i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ badIdx x.2}) → K) <
      Module.finrank K ({a // a ∈ allIdx} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hTargetCard,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ allIdx then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        ite_eq_right fun e => hb (Subtype.ext e)]
      exact ite_eq_left rfl
    · exact Finset.sum_eq_zero fun b _ => ite_eq_right fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ allIdx := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dite_eq_right h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dite_eq_left a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (wittLevelWeight p) (S : ℤ) := fun a ha => by
    rw [weight_level_eq_digitWeightedDegree, (hAllIdx a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine mem_exactWeight_iff.2 fun a ha => ?_
    rw [indexWeight_eq_digitWeightedDegree]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (hAllIdx a).1 (hsupp a ha)]
  · refine mem_weightAtLeast_iff.2 fun a ha => ?_
    have hQ := isWeightedHomogeneous_aeval (wittMatrixFamily_isWeightedHomogeneous m N (B f)) hhom
    have hw : Finsupp.weight (wittLevelWeight p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [weight_level_eq_digitWeightedDegree, Nat.cast_inj] at hw
    by_contra hlt_not
    have hlt' : (digitWeightedDegree p (multiIndexTupleEquiv a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← indicator_indexWeight_eq_digitWeightedDegree i a]
      exact not_le.1 hlt_not
    have h0 := congrFun hc ⟨(f, i), ⟨a, (hBadIdx i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

/-! ## Power Series Reduction from Witt Power Truncation (`P.M51462`) -/

section PowerSeriesHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M51462 · lines 15–19
private theorem map_C_degreeBound {ι : Type} {dep : ι → ℕ} (Φ : Filtration (WittCoordinatePolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : DegreeBound Φ 0 m (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) :=
  fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M51462 · lines 23–55
omit [Fact p.Prime] in
private theorem wittVariables_digitFiltration_degreeBound (m : ℕ) (l : ι) :
    DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K l) := by
  simpa using variableWeight (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m

private theorem weightAtMost_of_mem_digitFiltration {m : ℕ}
    {P : WittCoordinatePolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  rw [indicator_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

private theorem mem_digitFiltration_of_weightAtMost {m l : ℕ}
    {P : WittCoordinatePolynomial K fun _ : ι => m + 1}
    (hP : P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_weightFiltration.2 fun a ha => ?_
  rw [weight_cast, one_mul]
  have h1 := scaled_weight_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  rw [indicator_univ] at h1
  have h2 : indexWeight p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := mem_weightAtMost_iff.1 hP a ha
  have h4 : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc indexWeight p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

-- Project 11 · P.M51462 · lines 56–118
private theorem evalWitt_weightAtMost {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittFamily p ι (WittCoordinatePolynomial K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, DegreeBound (digitFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : WittCoordinatePolynomial K fun _ : ι => m + 1} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ) :
    evalWitt K (fun _ : ι => m + 1) z Q ∈ weightAtMost p (fun _ : ι' => m + 1) K 1 (c * γ) :=
  weight_of_substitution (fun _ => le_rfl) hz hQ

omit [Fact p.Prime] in
private theorem monomial_mem_weightAtMost {κ : Type} {dep : κ → ℕ} (b : WittMultiIndex dep) (x : K) :
    monomial b x ∈ weightAtMost p dep K 1 (indexWeight p 1 b) :=
  mem_weightAtMost_iff.2 fun _ ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_pow_mem_weightAtMost {m : ℕ} {κ : Type} (s : Finset κ)
    (f : κ → WittCoordinatePolynomial K fun _ : ι => m + 1) (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : WittMultiIndex fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_weightAtMost (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

end PowerSeriesHelpers

section WittPowerSeries

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M51462 · lines 123–221
private def headCoord (m : ℕ) (l : ι) : WittCoordIdx fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem wittVariables_coeff_zero_pow_mem (m : ℕ) (l : ι) (e : ℕ) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      weightAtMost p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 =
      X (headCoord m l) by simp [wittVariables, headCoord], X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [coordWeight, headCoord, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem wittBinomialTaylor_degreeBound (r m : ℕ) (l : ι) :
    DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (wittBinomialTaylor p r m (wittVariables p (fun _ : ι => m + 1) K l)) := by
  have hU := wittVariables_digitFiltration_degreeBound (p := p) (K := K) m l
  have ht : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((wittVariables p (fun _ : ι => m + 1) K l).coeff 0)) :=
    DegreeBound.teichmuller (by simpa using hU 0 (Nat.zero_le m))
  have hs : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((wittVariables p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.neg
  refine DegreeBound.sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : ι => m + 1))]
    exact map_C_degreeBound _ (fun c => constant_mem _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).congr (by rw [Nat.cast_sub hi']; ring)

omit [Fintype ι] [DecidableEq ι] in
private theorem wittVariables_pow_mul_coeff [CharP K p] (hS : WittPowerTruncationSpec) {m r : ℕ}
    (hm : m ≤ r) (l : ι)
    (W : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (wittVariables p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (wittBinomialTaylor p r m (wittVariables p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (WittCoordinatePolynomial K fun _ : ι => m + 1) r m hm
    (wittVariables p (fun _ : ι => m + 1) K l)
  have ht := truncate_eq_iff.2 h
  have ht' : WittVector.truncate (m + 1) (wittVariables p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVariables p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (wittBinomialTaylor p r m (wittVariables p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [truncate_eq_iff.1 ht' j hj, teichmuller_mul_coeff, ← pow_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem evalWitt_pow_mul_monomial [CharP K p] (hS : WittPowerTruncationSpec) {N m r : ℕ}
    (hm : m ≤ r) (u : Fin N → ι)
    (W : WittFamily p (Fin N) (WittCoordinatePolynomial K fun _ : ι => m + 1))
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    evalWitt K (fun _ : Fin N => m + 1)
        (fun k => wittVariables p (fun _ : ι => m + 1) K (u k) ^ r * W k) (monomial a 1) =
      (∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p a k)) *
        evalWitt K (fun _ : Fin N => m + 1)
          (fun k => wittBinomialTaylor p r m (wittVariables p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show slotDegree p (0 : WittMultiIndex fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hmul : (monomial (a + b) (1 : K) : WittCoordinatePolynomial K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    have hSlotAdd : ∀ k, slotDegree p (a + b) k = slotDegree p a k + slotDegree p b k :=
      fun k => map_add _ _ _
    have hProdSplit :
        ∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p (a + b) k) =
        (∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p a k)) *
          ∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [hSlotAdd k, mul_add, pow_add]
    rw [hmul, map_mul, map_mul, ha, hb, hProdSplit]
    ring
  | single v e =>
    have hSlotSingle : ∀ k, slotDegree p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [slotDegree, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, evalWitt_X, evalWitt_X]
    rw [wittVariables_pow_mul_coeff p hS hm (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [hSlotSingle, ite_eq_right (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), hSlotSingle, ite_eq_left rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem slotDegree_le_of_mem_weightAtLeast {N m c : ℕ}
    {Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight {k}) c)
    {a : WittMultiIndex fun _ : Fin N => m + 1} (ha : a ∈ Q.support) :
    p ^ m * c ≤ slotDegree p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := mem_weightAtLeast_iff.1 hQ a ha
  rw [indexWeight_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [indicatorWeight, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [indicatorWeight, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ slotDegree p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ slotDegree p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ slotDegree p a k := by push_cast; linarith
  exact_mod_cast h4

end WittPowerSeries

-- Project 11 · P.M51462 · lines 224–282
/-- Reduction from `WittPowerTruncationSpec` to `PowerSeriesSpec`. -/
theorem power_series_of_witt_truncation : PowerSeriesReduction := by
  unfold PowerSeriesReduction PowerSeriesSpec
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ hm hW hQγ hQc
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hDegTaylor : ∀ k, DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (wittBinomialTaylor p r m (wittVariables p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((wittBinomialTaylor_degreeBound p r m (u k)).mul (fun l hl =>
        mem_digitFiltration_of_weightAtMost (hW k l (Nat.lt_succ_of_le hl)))).congr
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (slotDegree p a k - p ^ m * c))) * evalWitt K (fun _ : Fin N => m + 1)
        (fun k => wittBinomialTaylor p r m (wittVariables p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have haγ : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQγ a ha
    have ha0 : 0 ≤ indexWeight p 1 a := indexWeight_nonneg (fun _ => zero_le_one) a
    have hmem := mul_mem_weightAtMost
      (prod_pow_mem_weightAtMost Finset.univ (fun k => (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (slotDegree p a k - p ^ m * c))
        (fun k => (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => wittVariables_coeff_zero_pow_mem p m (u k) _))
      (evalWitt_weightAtMost _ (m + 1) hDegTaylor (monomial_mem_weightAtMost (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * indexWeight p 1 a := by
      rw [indexWeight_eq_sum]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) ≤
          ((r - m : ℕ) : ℝ) * slotDegree p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * slotDegree p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((slotDegree p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub hm
    have h5 : ((r : ℝ) + 1) * indexWeight p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left haγ (by positivity)
    refine mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, ha0]
  · have hmono : ∀ a : WittMultiIndex fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : WittCoordinatePolynomial K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, evalWitt_pow_mul_monomial p hS hm u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show liftForm p (fun _ : ι => m + 1) K (X (u k)) =
        (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [liftForm, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (slotDegree_le_of_mem_weightAtLeast p k (hQc k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end EffectiveSubspaceReading
