import EffectiveSubspace.SpineC

/-!
# Effective Subspace Branch C1

Reading edition of project 11 Branch C1 modules:
- `P.M91191` (lines 13–489): Witt polynomial weight calculus, binary-form shear, product-space
  membership (`prod_mem_multiUnitNullSpace_sup_relationSpace`), and binary-form product selection
  (`exists_binaryForm_prod_mem`)
- `P.M60967` (lines 9–303): frame weight budget inequalities (`frame_weight_budget_ineqs`),
  lifted minor relation membership (`multiUnit_lifted_minor_relations_mem`), and binary shear
  approximation (`shearBinaryForm_sub_lifted_minor_mem`)
- `P.M58368` (lines 9–403): `multiUnit_binaryFormCertAssembly` (`MultiUnitBinaryFormCertAssembly`)
- `P.M70515` (lines 7–23): `unitForm_halfWeightBudgetBounds` (`UnitFormHalfWeightBudgetBounds`)
- `P.M98566` (lines 6–22): `multiUnit_halfWeightBudgetBounds` (`MultiUnitHalfWeightBudgetBounds`)
- `P.M41457` (lines 12–203): `unitForm_productClosureAssembly` (`UnitFormProductClosureAssembly`)
- `P.M49762` (lines 13–207): `multiUnit_productClosureAssembly` (`MultiUnitProductClosureAssembly`)
-/

open scoped BigOperators
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Witt Polynomial Weight Calculus (`P.M91191`) -/

section WeightCalculus

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

-- Project 11 · P.M91191 · lines 13–72
omit [Fact p.Prime] in
theorem mem_weightAtMost_of_le {x y : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

omit [Fact p.Prime] in
theorem weightAtMost_le_of_le {x y : ℝ} (h : x ≤ y) :
    weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := fun _ hQ =>
  mem_weightAtMost_of_le hQ h

theorem one_mem_weightAtMost_zero' : (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weightAtMost (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem C_mem_weightAtMost_of_nonneg {x : ℝ} (hx : 0 ≤ x) (c : K) :
    (C c : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω x := by
  rw [← mul_one (C c : WittCoordinatePolynomial K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_weightAtMost_of_le one_mem_weightAtMost_zero' hx)

theorem weightAtMost_mul_le (x y : ℝ) :
    weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

omit [Fact p.Prime] in
theorem mul_mem_mul_of_le {M M' N N' : Submodule K (WittCoordinatePolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') {x : WittCoordinatePolynomial K dep} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_mul_weightAtMost (M : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P Q : WittCoordinatePolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) :
    P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightAtMost p dep K ω x * weightAtMost p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_mem_mul_of_le le_rfl (weightAtMost_mul_le x y) h1

theorem mul_mem_mul_weightAtMost_left (M : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P Q : WittCoordinatePolynomial K dep}
    (hP : P ∈ weightAtMost p dep K ω x) (hQ : Q ∈ M * weightAtMost p dep K ω y) :
    P * Q ∈ M * weightAtMost p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weightAtMost M hQ hP

theorem mul_mem_mul_weightAtMost_both (A B : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P Q : WittCoordinatePolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) :
    P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightAtMost p dep K ω x * (B * weightAtMost p dep K ω y) :=
    Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_mem_mul_of_le le_rfl (weightAtMost_mul_le x y) h1

omit [Fact p.Prime] in
theorem mem_mul_weightAtMost_of_le (M : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P : WittCoordinatePolynomial K dep} (hP : P ∈ M * weightAtMost p dep K ω x) (h : x ≤ y) :
    P ∈ M * weightAtMost p dep K ω y :=
  mul_mem_mul_of_le le_rfl (weightAtMost_le_of_le h) hP

theorem mem_mul_weightAtMost_of_mem (M : Submodule K (WittCoordinatePolynomial K dep)) {x : ℝ}
    (hx : 0 ≤ x) {P : WittCoordinatePolynomial K dep} (hP : P ∈ M) :
    P ∈ M * weightAtMost p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (mem_weightAtMost_of_le (one_mem_weightAtMost_zero' (p := p) (ω := ω)) hx)

theorem prod_mem_weightAtMost_sum' {α : Type} (S : Finset α) (f : α → WittCoordinatePolynomial K dep)
    (c : α → ℝ) (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) :
    ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost_zero'
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

-- Project 11 · P.M91191 · lines 73–140
theorem prod_mem_prod_mul_sup_mul {α : Type} [DecidableEq α]
    (M : Submodule K (WittCoordinatePolynomial K dep))
    (A : α → Submodule K (WittCoordinatePolynomial K dep))
    (y : α → WittCoordinatePolynomial K dep) {a b c e β : ℝ}
    (hEA : e + a ≤ β) (hB : b ≤ β) (hC : c ≤ β)
    (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b)
    (hc : ∀ i, y i ∈ weightAtMost p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔
        M * weightAtMost p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weightAtMost_zero'
    · have h1 : (1 : WittCoordinatePolynomial K dep) ∈ (1 : Submodule K (WittCoordinatePolynomial K dep)) :=
        Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weightAtMost_zero' (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihA, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      mem_weightAtMost_of_le (mul_mem_weightAtMost (hA j hx) (ihA hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hyy⟩ := Submodule.mem_sup.1 (hy j)
    have hx1' : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hv => mul_mem_weightAtMost (ihA hu) hv) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hyy]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost_both _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weightAtMost_of_le M (mul_mem_mul_weightAtMost M hy2 hx1')
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hEA hn])
    · exact mem_mul_weightAtMost_of_le M (mul_mem_mul_weightAtMost_left M (hc j) hx2) (by push_cast; nlinarith)

theorem prod_sub_prod_mem_mul_weightAtMost {α : Type} [DecidableEq α]
    (M : Submodule K (WittCoordinatePolynomial K dep))
    (x y : α → WittCoordinatePolynomial K dep) (b : ℝ) (c : α → ℝ) (S : Finset α)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hxy : ∀ i ∈ S, x i - y i ∈ M * weightAtMost p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ weightAtMost p dep K ω (c i))
    (hy : ∀ i ∈ S, y i ∈ weightAtMost p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * weightAtMost p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have hjMem : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi))
      (fun i hi => hx i (hS i hi)) (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost_left M (hx j hjMem) ih') (by linarith)
    · exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost M (hxy j hjMem)
        (prod_mem_weightAtMost_sum' S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem pow_sub_pow_mem_mul_weightAtMost (M : Submodule K (WittCoordinatePolynomial K dep))
    {x y : WittCoordinatePolynomial K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * weightAtMost p dep K ω b)
    (hx : x ∈ weightAtMost p dep K ω c) (hy : y ∈ weightAtMost p dep K ω c) (n : ℕ) :
    x ^ n - y ^ n ∈ M * weightAtMost p dep K ω (b + n * c) := by
  have key := prod_sub_prod_mem_mul_weightAtMost M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c)
    (Finset.range n) (fun _ _ => hc0) (fun _ _ => mem_mul_weightAtMost_of_le M hxy (by linarith))
    (fun _ _ => hx) (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end WeightCalculus

/-! ## Binary-Form Shear and Pair Bounds (`P.M91191`) -/

section BinaryForms

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

-- Project 11 · P.M91191 · lines 146–188
theorem aeval_sub_aeval_mem_mul_weightAtMost (M : Submodule K (WittCoordinatePolynomial K dep))
    (x y : Fin 2 → WittCoordinatePolynomial K dep) {b c : ℝ} (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * weightAtMost p dep K ω b)
    (hx : ∀ j, x j ∈ weightAtMost p dep K ω c) (hy : ∀ j, y j ∈ weightAtMost p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * weightAtMost p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := prod_sub_prod_mem_mul_weightAtMost M (fun j => x j ^ s j) (fun j => y j ^ s j) b
    (fun j => (s j : ℝ) * c) Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => pow_sub_pow_mem_mul_weightAtMost M hc (hxy j) (hx j) (hy j) (s j))
    (fun j _ => pow_mem_weightAtMost (hx j) (s j)) (fun j _ => pow_mem_weightAtMost (hy j) (s j))
  refine mem_mul_weightAtMost_of_le M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

omit [Fact p.Prime] in
theorem aeval_smul_isHomogeneous {S : Type} [CommRing S] [Algebra K S] {h : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) :
    aeval (fun j => g * v j) h = g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

-- Project 11 · P.M91191 · lines 190–233
def shearBinaryForm {K : Type} [CommRing K] (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

omit [Fact p.Prime] in
theorem aeval_shearBinaryForm {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K)
    (v : Fin 2 → S) :
    aeval v (shearBinaryForm j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [shearBinaryForm, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp
  rw [e]

omit [Fact p.Prime] in
theorem shearBinaryForm_ne_zero (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) :
    shearBinaryForm j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [aeval_shearBinaryForm, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K) j *
          (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
      Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

omit [Fact p.Prime] in
theorem shearBinaryForm_isHomogeneous (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (shearBinaryForm j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [shearBinaryForm, aeval_def]
  exact this

end BinaryForms

/-! ## Multi-Unit Combination & Product Membership (`P.M91191`) -/

section MultiUnitProduct

variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

-- Project 11 · P.M91191 · lines 240–280
theorem liftForm_X_mem_weightAtMost_one {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ) :
    liftForm p (fun _ : κ => n + 1) K (X l) ∈ weightAtMost p (fun _ : κ => n + 1) K 1 1 := by
  simpa using exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (p := p) (K := K)
    (dep := fun _ : κ => n + 1) (fun _ => by omega) (isHomogeneous_X K l))

theorem liftForm_X_pow_mem_weightAtMost {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ) (e : ℕ) :
    liftForm p (fun _ : κ => n + 1) K (X l) ^ e ∈ weightAtMost p (fun _ : κ => n + 1) K 1 e := by
  simpa using pow_mem_weightAtMost (liftForm_X_mem_weightAtMost_one (p := p) (K := K) n l) e

theorem evalWitt_multiUnitRowCombination_mem_weightAtMost (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1}
    {γ : ℝ} (hP : P ∈ exactWeight p _ _ 1 γ) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
        (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
        frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 γ := by
  classical
  have hz : ∀ j, DegreeBound (digitFiltration p
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (frameWittDepth N q t + 1) Finset.univ) 1 (frameWittDepth N q t)
      (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a j) := by
    intro j
    refine DegreeBound.sum fun b _ => ?_
    have h1 : DegreeBound (digitFiltration p
        (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (frameWittDepth N q t + 1) Finset.univ) 0 (frameWittDepth N q t)
        (WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) (a b)) :=
      fun j' _ => by
        rw [WittVector.map_coeff, zero_mul]
        exact filtration_constant _
    have h2 := Membership.variableWeight (p := p) (K := PrimeFieldClosure p)
      (dep := fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (n := frameWittDepth N q t + 1) Finset.univ (MultiUnitElimVar.y b j, i) (frameWittDepth N q t)
    exact (h1.mul h2).congr (by simp)
  simpa using weight_of_substitution (fun _ => le_rfl) hz (exactWeight_implies_upper_bound hP)

theorem multiUnitScaledEval_mem_weightAtMost (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1}
    {γ : ℝ} (hP : P ∈ exactWeight p _ _ 1 γ) :
    multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a P ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
        frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 (frameInitialExponent N q d t + γ) := by
  classical
  exact mul_mem_weightAtMost (liftForm_X_pow_mem_weightAtMost (frameWittDepth N q t) _ _)
    (evalWitt_multiUnitRowCombination_mem_weightAtMost i a hP)

-- Project 11 · P.M91191 · lines 286–363
theorem prod_mem_multiUnitNullSpace_sup_relationSpace (hd : 1 ≤ d)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) {wDs : ℝ} (hDs : 0 ≤ wDs)
    (hk1 : (d : ℝ) * multiUnitEvalWeightBound N q d t ≤ framePrimeCutoff N q d t u)
    (hk2 : (d : ℝ) * (frameInitialExponent N q d t + multiUnitEvalWeightBound N q d t) ≤
      framePrimeCutoff N q d t u)
    (x r : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
    (hr1 : ∀ i, r i ∈ weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t))
    (hr2 : ∀ i, r i ∈ weightAtMost p _ _ (fun x => frameVarWeight N q d t c h' x.1)
      (frameStageTargetWeight N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
      weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t))
    (hxd : ∀ i, x i ∈
      (Submodule.span (PrimeFieldClosure p)
          {liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.prodScale, i)) ^
            frameInitialExponent N q d t} ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
      weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t))
    (hxg : ∀ i, x i ∈ weightAtMost p _ _ 1 (frameInitialExponent N q d t + wDs)) :
    ∏ i, x i ∈
      (multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
          (framePrimeCutoff N q d t u) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
          (frameStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
      weightAtMost p _ _ 1 (d * (frameInitialExponent N q d t + wDs + multiUnitEvalWeightBound N q d t)) := by
  classical
  have hT0 : (0 : ℝ) ≤ frameInitialExponent N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ multiUnitEvalWeightBound N q d t := Nat.cast_nonneg _
  have hd0 : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p)
      {liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (MultiUnitElimVar.prodScale, i)) ^ frameInitialExponent N q d t} ≤
      weightAtMost p _ _ 1 (frameInitialExponent N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact liftForm_X_pow_mem_weightAtMost (frameWittDepth N q t) _ (frameInitialExponent N q d t)
  have hy : ∀ i, r i ∈
      Submodule.span (PrimeFieldClosure p)
        {liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
            frameWittDepth N q t + 1) (PrimeFieldClosure p)
          (X (MultiUnitElimVar.prodScale, i)) ^ frameInitialExponent N q d t} *
        weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t : ℝ) ⊔
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
        weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (prod_mem_prod_mul_sup_mul
    (relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
      (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)))
    _ r (a := (multiUnitEvalWeightBound N q d t : ℝ)) (b := (multiUnitEvalWeightBound N q d t : ℝ))
    (c := (multiUnitEvalWeightBound N q d t : ℝ)) (e := (frameInitialExponent N q d t : ℝ))
    (β := (frameInitialExponent N q d t : ℝ) + (multiUnitEvalWeightBound N q d t : ℝ))
    le_rfl (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have hNull : ∏ i, r i ∈
      multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
        (framePrimeCutoff N q d t u) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
        (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
        (frameStageExponent N q d t u) 1 := by
    simp only [multiUnitNullSpace, nullFiltration, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact mem_weightAtMost_of_le
        (prod_mem_weightAtMost_sum' _ _ (fun _ => (multiUnitEvalWeightBound N q d t : ℝ)) fun i _ => hr1 i)
        (by simpa using hk1)
    · refine mem_weightAtMost_of_le
        (prod_mem_weightAtMost_sum' _ _ (fun _ => frameStageTargetWeight N q d t u h' 0 / d)
          fun i _ => hr2 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hv =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (weightAtMost_le_of_le hk1 hv))
        (Submodule.mul_le.2 fun u hu v hv =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (weightAtMost_le_of_le hk2 hv))) key
  have hdiff := prod_sub_prod_mem_mul_weightAtMost
    (relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
      (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)))
    x r 0 (fun _ => (frameInitialExponent N q d t : ℝ) + wDs + (multiUnitEvalWeightBound N q d t : ℝ))
    Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_mul_weightAtMost_of_le _ (hxr i) (by linarith))
    (fun i _ => mem_weightAtMost_of_le (hxg i) (by linarith))
    (fun i _ => mem_weightAtMost_of_le (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact mul_mem_mul_of_le le_sup_right (weightAtMost_le_of_le (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact mem_mul_weightAtMost_of_mem _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (Submodule.mem_sup_left hNull)

end MultiUnitProduct

/-! ## Binary Selection and Minor Determinant Bounds (`P.M91191`) -/

section BinaryAndPair

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

-- Project 11 · P.M91191 · lines 370–440
theorem exists_binaryForm_prod_mem {d : ℕ} {Chart : Type} (V : Submodule K (WittCoordinatePolynomial K dep))
    (adm : Chart → Prop) (ψ : Fin d → WittCoordinatePolynomial K dep)
    (x : Fin d → Chart → WittCoordinatePolynomial K dep)
    (allowed : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → WittCoordinatePolynomial K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → Chart, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * weightAtMost p dep K 1 δ₀)
    (hAdm : ∃ c, adm c)
    (hElim : ∀ i (J : Submodule K (WittCoordinatePolynomial K dep)), (∀ c, adm c → x i c ∈ J) →
      ∃ h ∈ allowed i, form i h ∈ J * weightAtMost p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ allowed i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * weightAtMost p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K,
      (∀ i ∈ s, h i ∈ allowed i) ∧
      ∀ ch : Fin d → Chart, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈
          V * weightAtMost p dep K 1 (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → Chart) → Fin d → WittCoordinatePolynomial K dep :=
        fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → Chart) → WittCoordinatePolynomial K dep :=
        fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → Chart) (z : WittCoordinatePolynomial K dep)
          (g : Fin d → WittCoordinatePolynomial K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi hgj
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hgj]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let J : Submodule K (WittCoordinatePolynomial K dep) :=
        ⨅ (ch : Fin d → Chart) (_ : ∀ i, adm (ch i)),
          (V * weightAtMost p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hJ : ∀ c, adm c → x j c ∈ J := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨hj0, hjAllowed, hjMem⟩ := hElim j J hJ
      refine ⟨Function.update h j hj0, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hjAllowed
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j hj0) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : J * weightAtMost p dep K 1 b ≤
            (V * weightAtMost p dep K 1 (δ₀ + (insert j s).card * b)).comap
              (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjMem
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := hAdm
  simpa using hh (fun _ => c0) fun _ => hc0

-- Project 11 · P.M91191 · lines 445–489
theorem aeval_mem_weightAtMost_of_totalDegree (x : Fin 2 → WittCoordinatePolynomial K dep)
    {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ weightAtMost p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
    aeval x h ∈ weightAtMost p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weightAtMost_of_le (prod_mem_weightAtMost_sum' _ _ (fun j => (s j : ℝ) * c)
    fun j _ => pow_mem_weightAtMost (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem liftForm_minorDetVarPoly_mem_weightAtMost [Fintype ι] [DecidableEq ι] (m N : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j) ∈
      weightAtMost p (fun _ : ι => m + 1) K 1 ((N - 1 : ℕ) : ℝ) := by
  have e : liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) =>
        liftForm p (fun _ : ι => m + 1) K (X (y b (skipIndex j i)))).det := by
    simp only [minorDetVarPoly, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : WittCoordinatePolynomial K fun _ : ι => m + 1) ∈
      weightAtMost p _ K 1 0 := by
    simpa using pow_mem_weightAtMost (neg_mem (one_mem_weightAtMost_zero' (p := p) (ω := (1 : ι → ℝ))
      (dep := fun _ : ι => m + 1) (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) =>
        liftForm p (fun _ : ι => m + 1) K (X (y b (skipIndex j i)))).det ∈
      weightAtMost p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := prod_mem_weightAtMost_sum' (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        liftForm p (fun _ : ι => m + 1) K (X (y b (skipIndex j i)))) (s i) i) (fun _ => 1)
      (fun i _ => liftForm_X_mem_weightAtMost_one (p := p) (K := K) m _)
    simpa using this
  simpa using mul_mem_weightAtMost h1 h2

end BinaryAndPair

/-! ## Frame Weight Budgets and Minor Relation Approximations (`P.M60967`) -/

-- Project 11 · P.M60967 · lines 9–105
theorem frame_weight_budget_ineqs {N q d t u : ℕ} (hN : 2 ≤ N) (_hd : 1 ≤ d) :
    d * multiUnitEvalWeightBound N q d t ≤ framePrimeCutoff N q d t u ∧
    d * (frameInitialExponent N q d t + multiUnitEvalWeightBound N q d t) ≤ framePrimeCutoff N q d t u ∧
    d * (frameInitialExponent N q d t + framePolyDegreeBound N q d t + multiUnitEvalWeightBound N q d t) +
        d * minorIdealWeightBound N (frameWittDepth N q t) (framePolyDegreeBound N q d t) +
        d * frameMinorDegreeBound N q d t ≤
      multiUnitHalfCutoff N q d t u ∧
    d * ((N + 1) * frameMinorDegreeBound N q d t) +
        d * (frameInitialExponent N q d t + frameMinorDegreeBound N q d t) ≤
      multiUnitHalfCutoff N q d t u ∧
    frameMinorDegreeBound N q d t ≤ framePrimeCutoff N q d t u ∧
    frameMaxExponent N t ≤ framePrimeCutoff N q d t u ∧
    1 ≤ framePrimeCutoff N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + frameWittDepth N q t + frameMaxExponent N t +
      frameHeightScale N q d t + frameInitialExponent N q d t + frameScaleExponent N q d t +
      frameTotalShiftBound N q t + framePolyDegreeBound N q d t + frameMinorDegreeBound N q d t +
      frameStageWeightGap N q d t u + frameStageWeight N q d t u (d + 1) +
      frameStageExponentNext N q d t u (d + 1) + frameLargeWeightBound N q d t +
      frameUnitIndexCard N q t + 10 := ⟨_, rfl⟩
  have hk : framePrimeCutoff N q d t u = S ^ 8 := by rw [hS]; rfl
  have hkHalf : multiUnitHalfCutoff N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h10S : 10 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hdS : d ≤ S := by omega
  have hTS : frameInitialExponent N q d t ≤ S := by omega
  have hBS : framePolyDegreeBound N q d t ≤ S := by omega
  have hDS : frameMinorDegreeBound N q d t ≤ S := by omega
  have hmS : frameWittDepth N q t ≤ S := by omega
  have hrS : frameMaxExponent N t ≤ S := by omega
  have hA1 : 1 ≤ frameHeightScale N q d t := by unfold frameHeightScale; omega
  have hGap : frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) ≤ frameStageWeightGap N q d t u := by
    unfold frameStageWeightGap
    have h1 : frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) ≤
        2 * frameInitialExponent N q d t *
            (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 2 * frameHeightScale N q d t) +
          frameInitialExponent N q d t + 2 * frameMinorDegreeBound N q d t * N := by
      have hSc : frameScaleExponent N q d t ≤
          2 * frameHeightScale N q d t * frameScaleExponent N q d t + 2 * frameHeightScale N q d t := by
        have : frameScaleExponent N q d t ≤ frameHeightScale N q d t * frameScaleExponent N q d t :=
          Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) ≤
          frameInitialExponent N q d t *
              (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 2 * frameHeightScale N q d t) +
            frameInitialExponent N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hSc) _
      have h2b : frameInitialExponent N q d t *
            (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 2 * frameHeightScale N q d t) ≤
          2 * frameInitialExponent N q d t *
            (2 * frameHeightScale N q d t * frameScaleExponent N q d t + 2 * frameHeightScale N q d t) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) +
      framePolyDegreeBound N q d t + frameTotalShiftBound N q t + frameUnitIndexCard N q t + 4 ≤ S := by omega
  have hEvalBound : multiUnitEvalWeightBound N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hMinorWeight : minorIdealWeightBound N (frameWittDepth N q t) (framePolyDegreeBound N q d t) ≤
      4 * S * (S + 1) * (S + S + 1) := by
    have e : minorHeightExpBound (frameWittDepth N q t) (framePolyDegreeBound N q d t) =
        frameMinorDegreeBound N q d t := rfl
    unfold minorIdealWeightBound
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hNS) (by omega)) (by omega)
  have hS4 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h10S
  have hS3 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h10S
  have hS2 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h10S
  have hS58 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h10S 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have hS8 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * multiUnitEvalWeightBound N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hdS hEvalBound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (frameInitialExponent N q d t + multiUnitEvalWeightBound N q d t) ≤ S * (S + S ^ 4) :=
          Nat.mul_le_mul hdS (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkHalf, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (frameInitialExponent N q d t + framePolyDegreeBound N q d t +
        multiUnitEvalWeightBound N q d t) ≤ S * (S + S + S ^ 4) := Nat.mul_le_mul hdS (by omega)
    have h2 : d * minorIdealWeightBound N (frameWittDepth N q t) (framePolyDegreeBound N q d t) ≤
        S * (4 * S * (S + 1) * (S + S + 1)) := Nat.mul_le_mul hdS hMinorWeight
    have h3 : d * frameMinorDegreeBound N q d t ≤ S * S := Nat.mul_le_mul hdS hDS
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkHalf, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * frameMinorDegreeBound N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hdS (Nat.mul_le_mul (by omega) hDS)
    have h2 : d * (frameInitialExponent N q d t + frameMinorDegreeBound N q d t) ≤ S * (S + S) :=
      Nat.mul_le_mul hdS (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact hDS.trans hS8
  · rw [hk]; exact hrS.trans hS8
  · rw [hk]; exact (by omega : 1 ≤ S).trans hS8

section LiftedMinorRelations

variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

-- Project 11 · P.M60967 · lines 110–148
omit [Fact p.Prime] in
private theorem liftForm_C {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (dep : κ → ℕ) (c : K) : liftForm p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem map_rename_multiUnitMinorDetPoly {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : MultiUnitElimVar N q d (frameMaxExponent N t) => (l, i))
        (multiUnitMinorDetPoly (r₁ := frameMaxExponent N t) R j)) =
      minorDetVarPoly K (fun b j' => (MultiUnitElimVar.y b j', i)) j := by
  rw [multiUnitMinorDetPoly, minorDetVarPoly, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg,
    map_one, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem multiUnit_lifted_minor_relations_mem (hR : MultiUnitLiftedRelationsMembership)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ framePrimeCutoff N q d t u) :
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁ -
          X (MultiUnitElimVar.gcdVal, i) * X (MultiUnitElimVar.detOne, i)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) ∧
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂ +
              C (s : PrimeFieldClosure p) *
                minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) -
          X (MultiUnitElimVar.gcdVal, i) * X (MultiUnitElimVar.detTwo, i)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
  have key := fun x => hR N q d t u p R σ B frameSel M M₀ s j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [multiUnitSystem, multiUnitElimEquations, map_rename_multiUnitMinorDetPoly]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [multiUnitSystem, multiUnitElimEquations, map_rename_multiUnitMinorDetPoly]

-- Project 11 · P.M60967 · lines 154–303
theorem shearBinaryForm_sub_lifted_minor_mem (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d)
    (h1 : liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁ -
          X (MultiUnitElimVar.gcdVal, i) * X (MultiUnitElimVar.detOne, i)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)))
    (h2 : liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂ +
              C (s : PrimeFieldClosure p) *
                minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) -
          X (MultiUnitElimVar.gcdVal, i) * X (MultiUnitElimVar.detTwo, i)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^ δ *
        aeval
          ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)),
            liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))]
          (shearBinaryForm (s : PrimeFieldClosure p) h) -
      C (M₀ : PrimeFieldClosure p) ^ δ *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p)
          (aeval
            ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
              minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂] h) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
        weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, liftForm_C] at h1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, liftForm_C, liftForm_C] at h2
  have hLiftAeval : liftForm p
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p)
      (aeval
        ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
          minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂] h) =
      aeval
        ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁),
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => liftForm p
        (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        ((![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂] :
          Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j)) =
        ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁),
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_shearBinaryForm, hLiftAeval, ← aeval_smul_isHomogeneous hh, ← aeval_smul_isHomogeneous hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, liftForm p
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
        frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 1 :=
    fun l => liftForm_X_mem_weightAtMost_one (p := p) (K := PrimeFieldClosure p) (frameWittDepth N q t) l
  refine mem_mul_weightAtMost_of_le _ (aeval_sub_aeval_mem_mul_weightAtMost (b := 0) (c := (N : ℝ) + 1) _ _ _
    (by positivity) ?_ ?_ ?_ h hh.totalDegree_le) (by simp)
  · intro j
    let dep : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℕ :=
      fun _ => frameWittDepth N q t + 1
    fin_cases j
    · refine mem_mul_weightAtMost_of_mem _ le_rfl ?_
      show liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
            liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) ∈ _
      have e : liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
            liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) =
          -(C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) -
            liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
              liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i))) := by ring
      rw [e]
      exact neg_mem h1
    · refine mem_mul_weightAtMost_of_mem _ le_rfl ?_
      show liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
            (liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i)) -
              algebraMap (PrimeFieldClosure p) _ (s : PrimeFieldClosure p) *
                liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i))) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂) ∈ _
      have e : liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
            (liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i)) -
              algebraMap (PrimeFieldClosure p) _ (s : PrimeFieldClosure p) *
                liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i))) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂) =
          -(C (M₀ : PrimeFieldClosure p) * (liftForm p dep (PrimeFieldClosure p)
                (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂) +
              C (s : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
                (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁)) -
            liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
              liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))) +
          (s : PrimeFieldClosure p) • (C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) -
            liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
              liftForm p dep (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem h2) (Submodule.smul_mem _ _ h1)
  · intro j
    fin_cases j
    · show liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
          liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)) ∈ _
      exact mem_weightAtMost_of_le (mul_mem_weightAtMost (hX1 _) (hX1 _)) (by linarith)
    · show liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) *
          (liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i)) -
            algebraMap (PrimeFieldClosure p) _ (s : PrimeFieldClosure p) *
              liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_weightAtMost_of_le
        (mul_mem_weightAtMost (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : PrimeFieldClosure p) * liftForm p _ (PrimeFieldClosure p)
          (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) ∈ _
      exact mem_weightAtMost_of_le
        (mul_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl _)
          (liftForm_minorDetVarPoly_mem_weightAtMost (frameWittDepth N q t) N _ j₁))
        (by linarith)
    · show C (M₀ : PrimeFieldClosure p) * liftForm p _ (PrimeFieldClosure p)
          (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂) ∈ _
      exact mem_weightAtMost_of_le
        (mul_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl _)
          (liftForm_minorDetVarPoly_mem_weightAtMost (frameWittDepth N q t) N _ j₂))
        (by linarith)

end LiftedMinorRelations

/-! ## Multi-Unit Binary Form Certificate Assembly (`P.M58368`) -/

section MultiUnitAssembly

-- Project 11 · P.M58368 · lines 9–30
private theorem mem_weightAtLeast_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {x y : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtLeast p dep K ω x) (h : y ≤ x) : Q ∈ weightAtLeast p dep K ω y :=
  mem_weightAtLeast_iff.2 fun a ha => h.trans (mem_weightAtLeast_iff.1 hQ a ha)

private theorem mem_headExponentAtLeast_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}
    {x y : ℝ} {Q : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1}
    (hQ : Q ∈ headExponentAtLeast p K m N x) (h : y ≤ x) :
    Q ∈ headExponentAtLeast p K m N y := by
  rw [headExponentAtLeast, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem inverseMappedMatrix_det_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {N q d : ℕ}
    {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d) (f : Fin q)
    (h : (σ i (B f).det).coeff 0 ≠ 0) :
    (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [inverseMappedMatrix, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (PrimeFieldClosure p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem liftForm_aeval_eq {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) {K : Type} [Field K] (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    liftForm p dep K (aeval f h) = aeval (fun j => liftForm p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

-- Project 11 · P.M58368 · lines 37–229
private theorem multiUnit_shear_product_mem {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type}
    [CommRing R] (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (hR : MultiUnitLiftedRelationsMembership)
    (hk : 1 ≤ framePrimeCutoff N q d t u)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ frameMinorDegreeBound N q d t) {δ₁ : ℝ}
    (hAux : ∏ i, liftForm p
        (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^ frameInitialExponent N q d t *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p)
          (aeval
            ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
              minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂]
            (h i)) ∈
      (multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
          (framePrimeCutoff N q d t u) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
          (frameStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
        weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 δ₁) :
    multiUnitLiftedProd p N q d t *
        multiUnitLiftedBinaryProd p N q d t (fun i => shearBinaryForm (s : PrimeFieldClosure p) (h i)) ∈
      (multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
          (framePrimeCutoff N q d t u) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
          (frameStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
        weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) 1
          (max (δ₁ + d * frameMinorDegreeBound N q d t)
            (0 + d * ((N + 1) * frameMinorDegreeBound N q d t) +
              d * (frameInitialExponent N q d t + frameMinorDegreeBound N q d t))) := by
  classical
  have hRel := fun i => multiUnit_lifted_minor_relations_mem hR σ B frameSel M M₀ s j₁ j₂ i hk
  have hX1 : ∀ l, liftForm p
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
        frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 1 :=
    fun l => liftForm_X_mem_weightAtMost_one (p := p) (K := PrimeFieldClosure p) (frameWittDepth N q t) l
  have hD0 : (0 : ℝ) ≤ frameMinorDegreeBound N q d t := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ frameInitialExponent N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hDelta : ∀ i, (δ i : ℝ) ≤ frameMinorDegreeBound N q d t := fun i => by exact_mod_cast hle i
  have hProd1 : multiUnitLiftedProd p N q d t =
      ∏ i, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
          frameInitialExponent N q d t *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
          frameMinorDegreeBound N q d t := by
    simp only [multiUnitLiftedProd, map_prod, map_mul, map_pow]
  have hProd2 : multiUnitLiftedBinaryProd p N q d t (fun i => shearBinaryForm (s : PrimeFieldClosure p) (h i)) =
      ∏ i, aeval (fun j => liftForm p
          (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p)
          ((![X (MultiUnitElimVar.detOne, i), X (MultiUnitElimVar.detTwo, i)] :
            Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j))
        (shearBinaryForm (s : PrimeFieldClosure p) (h i)) := by
    simp only [multiUnitLiftedBinaryProd, map_prod, liftForm_aeval_eq]
  have eA : ∀ i, (fun j => liftForm p
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p)
      ((![X (MultiUnitElimVar.detOne, i), X (MultiUnitElimVar.detTwo, i)] :
        Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j)) =
      ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)),
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at hProd2
  rw [hProd1, hProd2, ← Finset.prod_mul_distrib]
  have eT : ∀ i, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
          frameInitialExponent N q d t *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
          frameMinorDegreeBound N q d t *
        aeval
          ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)),
            liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))]
          (shearBinaryForm (s : PrimeFieldClosure p) (h i)) =
      (liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
          frameInitialExponent N q d t *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
          (frameMinorDegreeBound N q d t - δ i)) *
      (liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^ δ i *
        aeval
          ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)),
            liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))]
          (shearBinaryForm (s : PrimeFieldClosure p) (h i))) := by
    intro i
    have e : liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
          frameMinorDegreeBound N q d t =
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
          (frameMinorDegreeBound N q d t - δ i) *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
    fun i => liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^ δ i *
      aeval
        ![liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)),
          liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))]
        (shearBinaryForm (s : PrimeFieldClosure p) (h i)) with hα
  set β : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
    fun i => C (M₀ : PrimeFieldClosure p) ^ δ i *
      liftForm p _ (PrimeFieldClosure p)
        (aeval
          ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂]
          (h i)) with hβ
  set P1 : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
    fun i => liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
        frameInitialExponent N q d t *
      liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
        (frameMinorDegreeBound N q d t - δ i) with hP1
  have hαMem : ∀ i, α i ∈ weightAtMost p _ (PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * frameMinorDegreeBound N q d t) := by
    intro i
    have h1 := aeval_mem_weightAtMost_of_totalDegree (p := p) (ω := 1)
      ![liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.detOne, i)),
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.detTwo, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
      (shearBinaryForm (s : PrimeFieldClosure p) (h i))
      (shearBinaryForm_isHomogeneous _ (hhom i)).totalDegree_le
    refine mem_weightAtMost_of_le (mul_mem_weightAtMost
      (liftForm_X_pow_mem_weightAtMost (frameWittDepth N q t) _ (δ i)) h1) ?_
    nlinarith [hDelta i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hβMem : ∀ i, β i ∈ weightAtMost p _ (PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * frameMinorDegreeBound N q d t) := by
    intro i
    have h1 := aeval_mem_weightAtMost_of_totalDegree (p := p) (ω := 1)
      (fun j => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p)
        ((![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂] :
          Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j))
      (Nat.cast_nonneg (N - 1))
      (fun j => by
        fin_cases j
        · show liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁) ∈ _
          exact liftForm_minorDetVarPoly_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
            (frameWittDepth N q t) N _ j₁
        · show liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂) ∈ _
          exact liftForm_minorDetVarPoly_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
            (frameWittDepth N q t) N _ j₂)
      (h i) (hhom i).totalDegree_le
    rw [← liftForm_aeval_eq] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_weightAtMost_of_le (mul_mem_weightAtMost
      (pow_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl (M₀ : PrimeFieldClosure p)) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ frameMinorDegreeBound N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hDelta i) hN1 (Nat.cast_nonneg _) hD0
    nlinarith
  have hdiff := prod_sub_prod_mem_mul_weightAtMost
    (relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
      (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)))
    α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (frameMinorDegreeBound N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hD0)
    (fun i _ => mem_mul_weightAtMost_of_le _ (shearBinaryForm_sub_lifted_minor_mem hN σ B frameSel M M₀ s
        j₁ j₂ i (hRel i).1 (hRel i).2 (h i) (hhom i)) (by nlinarith [hDelta i]))
    (fun i _ => hαMem i) (fun i _ => hβMem i)
  have hP1Prod : ∏ i, P1 i ∈ weightAtMost p _ (PrimeFieldClosure p) 1
      (∑ _i : Fin d, ((frameInitialExponent N q d t : ℝ) + frameMinorDegreeBound N q d t)) :=
    prod_mem_weightAtMost_sum' _ _ _ fun i _ => mem_weightAtMost_of_le
      (mul_mem_weightAtMost (liftForm_X_pow_mem_weightAtMost (frameWittDepth N q t) _ _)
        (liftForm_X_pow_mem_weightAtMost (frameWittDepth N q t) _ _))
      (by
        have : ((frameMinorDegreeBound N q d t - δ i : ℕ) : ℝ) ≤ frameMinorDegreeBound N q d t :=
          Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have hSumConst : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumConst] at hP1Prod hdiff
  have e2 : (∏ i, P1 i) * ∏ i, α i = (∏ i, P1 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : PrimeFieldClosure p) ^ δ i *
          liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
            (frameMinorDegreeBound N q d t - δ i))) *
        ∏ i, liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
            frameInitialExponent N q d t *
          liftForm p _ (PrimeFieldClosure p)
            (aeval
              ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
                minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂]
              (h i)) := by
    have : (∏ i, P1 i) * ∏ i, β i =
        (∏ i, (C (M₀ : PrimeFieldClosure p) ^ δ i *
            liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
              (frameMinorDegreeBound N q d t - δ i))) *
          ∏ i, liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
              frameInitialExponent N q d t *
            liftForm p _ (PrimeFieldClosure p)
              (aeval
                ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
                  minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂]
                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mul_mem_mul_of_le le_sup_right (weightAtMost_le_of_le (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_mul_weightAtMost_left _ hP1Prod hdiff)
  · have hQ : ∏ i, (C (M₀ : PrimeFieldClosure p) ^ δ i *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.gcdVal, i)) ^
            (frameMinorDegreeBound N q d t - δ i)) ∈
        weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
          frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 (∑ _i : Fin d, (frameMinorDegreeBound N q d t : ℝ)) :=
      prod_mem_weightAtMost_sum' _ _ _ fun i _ => mem_weightAtMost_of_le
        (mul_mem_weightAtMost (pow_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl _) (δ i))
          (liftForm_X_pow_mem_weightAtMost (frameWittDepth N q t) _ _))
        (by
          have : ((frameMinorDegreeBound N q d t - δ i : ℕ) : ℝ) ≤ frameMinorDegreeBound N q d t :=
            Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [hSumConst] at hQ
    exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost_left _ hQ hAux) (le_max_left _ _)

-- Project 11 · P.M58368 · lines 231–403
theorem multiUnit_binaryFormCertAssembly : MultiUnitBinaryFormCertAssembly := by
  intro hAuxPoly hShiftDeriv hFrameDeriv hMinorIdeal hRelMem hWeightedEval hExactEval N q d t u hN hd p _ hp R _
    σ B frameSel M M₀ s j₁ j₂ hs hj hM hM₀ hDet c h' hc hh'
  classical
  obtain ⟨hk1, hk2, hk3, hk4, hDegBound, hMaxBound, hkPos⟩ :=
    frame_weight_budget_ineqs (N := N) (q := q) (d := d) (t := t) (u := u) hN hd
  have hT0 : (0 : ℝ) ≤ frameInitialExponent N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ frameWittDepth N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ frameMaxExponent N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ frameMaxExponent N t := Nat.one_le_iff_ne_zero.2 (by unfold frameMaxExponent frameScaleFactor; positivity)
  have hProdM : (4 * frameWittDepth N q t + 4) * (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1) ≤
      frameInitialExponent N q d t := by unfold frameInitialExponent; omega
  have hTm : ((4 * frameWittDepth N q t + 4) * (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1) : ℝ) ≤
      frameInitialExponent N q d t := by exact_mod_cast hProdM
  have hFourLe : (4 * frameWittDepth N q t + 4 : ℝ) ≤ frameInitialExponent N q d t := by
    have h1 : 4 * frameWittDepth N q t + 4 ≤
        (4 * frameWittDepth N q t + 4) * ((frameWittDepth N q t + 1) * (frameMaxExponent N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hProdM
  have hM12 : (frameWittDepth N q t + 1) * (frameWittDepth N q t + 2) ≤ frameInitialExponent N q d t := by
    have h1 : frameWittDepth N q t + 2 ≤ (4 * frameWittDepth N q t + 4) * (frameMaxExponent N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (frameWittDepth N q t), Nat.zero_le (frameWittDepth N q t * frameMaxExponent N t)]
    have h2 : (frameWittDepth N q t + 1) * (frameWittDepth N q t + 2) ≤
        (4 * frameWittDepth N q t + 4) * (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1) :=
      calc _ ≤ (frameWittDepth N q t + 1) * ((4 * frameWittDepth N q t + 4) * (frameMaxExponent N t + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans hProdM
  have hb : 8 * (q + 1) * N ≤ 2 ^ frameLogParam N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((frameLogParam N q + 1) * N) ≤ 2 ^ frameAuxParam N q := by
    have e : 2 ^ frameAuxParam N q = 2 ^ frameLogParam N q * 2 ^ N * 2 ^ ((frameLogParam N q + 1) * N) := by
      rw [frameAuxParam, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ hP0Ne hP0Weight hγBound hFrameLower hShiftLower using fun i : Fin d =>
    hAuxPoly p (PrimeFieldClosure p) N q (frameMaxExponent N t) (frameLogParam N q) (frameAuxParam N q)
      (frameSeriesShift N q t) (frameWittDepth N q t) (frameInitialExponent N q d t)
      (inverseMappedMatrix p N q d σ B i) (by omega) (lt_of_le_of_lt hMaxBound hp) hb hc' rfl hM12
  have hds : ∀ i, γ i ≤ framePolyDegreeBound N q d t := by
    intro i
    have e : ((framePolyDegreeBound N q d t : ℕ) : ℝ) =
        N * (frameSeriesShift N q t + 3 + (frameLogParam N q + 1 + 2 * frameAuxParam N q)) *
          frameInitialExponent N q d t := by
      simp only [framePolyDegreeBound, frameOverheadParam]; push_cast; ring
    have := hγBound i
    rw [e]; linarith
  have hIndexNonneg : ∀ I : WittMultiIndex fun _ : Fin N => frameWittDepth N q t + 1, 0 ≤ indexWeight p 1 I :=
    fun I => indexWeight_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : WittMultiIndex fun _ : Fin N => frameWittDepth N q t + 1),
      indexWeight p 1 I ≤ 4 * (frameWittDepth N q t : ℝ) + 3 → ∀ j,
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i f))
          (wittDerivative p (PrimeFieldClosure p) I (P0 i)) ∈
        weightAtLeast p (fun _ : Fin N => frameWittDepth N q t + 1) (PrimeFieldClosure p)
          (indicatorWeight {j}) (frameSeriesShift N q t * frameInitialExponent N q d t) := by
    intro i f I hI j
    exact mem_weightAtLeast_of_le (hFrameDeriv p (PrimeFieldClosure p) N _ _ (P0 i) _ _
      (inverseMappedMatrix_det_coeff_zero_ne_zero σ B i f (hDet i f)) (hFrameLower i f) I hI j) (by linarith)
  have hRecover : ∀ i f (I : WittMultiIndex fun _ : Fin N => frameWittDepth N q t + 1),
      indexWeight p 1 I ≤ 4 * (frameWittDepth N q t : ℝ) + 3 →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ frameMaxExponent N t) →
      evalWitt (PrimeFieldClosure p) _
          (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N e)
          (evalWitt (PrimeFieldClosure p) _
            (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i f))
            (wittDerivative p (PrimeFieldClosure p) I (P0 i))) ∈
        headExponentAtLeast p (PrimeFieldClosure p) (frameWittDepth N q t) N
          ((frameSeriesShift N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - frameOverheadParam N q) *
              frameInitialExponent N q d t +
            (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1)) := by
    intro i f I hI e he hle
    have hI' : indexWeight p 1 I ≤ ((4 * frameWittDepth N q t + 3 : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := hShiftDeriv p (PrimeFieldClosure p) N (frameMaxExponent N t) (frameWittDepth N q t)
      (4 * frameWittDepth N q t + 3) (inverseMappedMatrix p N q d σ B i f) e (P0 i) _
      (inverseMappedMatrix_det_coeff_zero_ne_zero σ B i f (hDet i f)) hle (hShiftLower i f e he hle) I hI'
    refine mem_headExponentAtLeast_of_le h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have hOverEq : (frameOverheadParam N q : ℝ) = frameLogParam N q + 2 * frameAuxParam N q + 4 := by
      simp [frameOverheadParam]
    rw [show ((4 * frameWittDepth N q t + 3 : ℕ) : ℝ) = 4 * (frameWittDepth N q t : ℝ) + 3 by push_cast; ring,
      hOverEq]
    nlinarith [mul_le_mul_of_nonneg_right hE hT0, hTm]
  have hFactor : ∀ i (I : WittMultiIndex fun _ : Fin N => frameWittDepth N q t + 1)
      (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)),
      indexWeight p 1 I ≤ 4 * (frameWittDepth N q t : ℝ) + 3 →
      (∃ R' : WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1,
        R' ∈ weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t) ∧
        R' ∈ weightAtMost p _ _ (fun x => frameVarWeight N q d t c h' x.1)
          (frameStageTargetWeight N q d t u h' 0 / d) ∧
        multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a
            (wittDerivative p (PrimeFieldClosure p) I (P0 i)) - R' ∈
          relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
            (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
          weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t)) ∧
      multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a
          (wittDerivative p (PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (PrimeFieldClosure p)
            {liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.prodScale, i)) ^
              frameInitialExponent N q d t} ⊔
          relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
            (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
          weightAtMost p _ _ 1 (multiUnitEvalWeightBound N q d t) ∧
      multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a
          (wittDerivative p (PrimeFieldClosure p) I (P0 i)) ∈
        weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
            frameWittDepth N q t + 1) (PrimeFieldClosure p) 1
          (frameInitialExponent N q d t + (framePolyDegreeBound N q d t : ℝ)) := by
    intro i I a hI
    have hDExact := derivative_exactWeight I (hP0Weight i)
    have hγ' : γ i - indexWeight p 1 I ≤ framePolyDegreeBound N q d t := by
      linarith [hds i, hIndexNonneg I]
    exact ⟨hWeightedEval N q d t u hN hd p hp R σ B frameSel M M₀ s j₁ j₂ hDet c h' hc hh' i a _ _
        hDExact hγ' (fun f j => hframe i f I hI j),
      hExactEval hShiftDeriv N q d t u hN hd p hp R σ B frameSel M M₀ s j₁ j₂ hM hDet i a _ _
        hDExact hγ' (fun f e he hle => hRecover i f I hI e he hle),
      mem_weightAtMost_of_le (multiUnitScaledEval_mem_weightAtMost i a hDExact)
        (by linarith [hIndexNonneg I])⟩
  choose R' hR1 hR2 hRDiff using fun i I a hI => (hFactor i I a hI).1
  have hCut1 : (d : ℝ) * multiUnitEvalWeightBound N q d t ≤ framePrimeCutoff N q d t u := by exact_mod_cast hk1
  have hCut2 : (d : ℝ) * (frameInitialExponent N q d t + multiUnitEvalWeightBound N q d t) ≤
      framePrimeCutoff N q d t u := by exact_mod_cast hk2
  have hChoiceProd : ∀ ch : Fin d → (WittMultiIndex (fun _ : Fin N => frameWittDepth N q t + 1) ×
      (Fin (N - 1) → WittVector p (PrimeFieldClosure p))),
      (∀ i, indexWeight p 1 (ch i).1 ≤ 4 * (frameWittDepth N q t : ℝ) + 3) →
      ∏ i, multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i (ch i).2
          (wittDerivative p (PrimeFieldClosure p) (ch i).1 (P0 i)) ∈
        (multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
            (framePrimeCutoff N q d t u) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
            (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
            (frameStageExponent N q d t u) 1 ⊔
          relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
            (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))) *
          weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
              frameWittDepth N q t + 1) (PrimeFieldClosure p) 1
            (d * (frameInitialExponent N q d t + (framePolyDegreeBound N q d t : ℝ) +
              multiUnitEvalWeightBound N q d t)) := by
    intro ch hch
    exact prod_mem_multiUnitNullSpace_sup_relationSpace hd σ B frameSel M M₀ s j₁ j₂ c h'
      (Nat.cast_nonneg _) hCut1 hCut2 _ (fun i => R' i (ch i).1 (ch i).2 (hch i))
      (fun i => hR1 _ _ _ _) (fun i => hR2 _ _ _ _) (fun i => hRDiff _ _ _ _)
      (fun i => (hFactor i _ _ (hch i)).2.1) (fun i => (hFactor i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N =>
        ((MultiUnitElimVar.y x.1 x.2 : MultiUnitElimVar N q d (frameMaxExponent N t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [MultiUnitElimVar.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hAux⟩ := exists_binaryForm_prod_mem (p := p)
    (dep := fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
    (K := PrimeFieldClosure p)
    (multiUnitNullSpace p N q d (frameMaxExponent N t) σ (frameWittDepth N q t + 1)
        (framePrimeCutoff N q d t u) (multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂)
        (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
        (frameStageExponent N q d t u) 1 ⊔
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)))
    (fun ch : WittMultiIndex (fun _ : Fin N => frameWittDepth N q t + 1) ×
        (Fin (N - 1) → WittVector p (PrimeFieldClosure p)) =>
      indexWeight p 1 ch.1 ≤ 4 * (frameWittDepth N q t : ℝ) + 3)
    (fun i => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
        frameWittDepth N q t + 1) (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^
      frameInitialExponent N q d t)
    (fun i ch => evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
      (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i ch.2)
      (wittDerivative p (PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ frameMinorDegreeBound N q d t})
    (fun i h => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d =>
        frameWittDepth N q t + 1) (PrimeFieldClosure p)
      (aeval ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₁,
        minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (MultiUnitElimVar.y b j', i)) j₂] h))
    (δ₀ := d * (frameInitialExponent N q d t + (framePolyDegreeBound N q d t : ℝ) +
      multiUnitEvalWeightBound N q d t))
    (b := minorIdealWeightBound N (frameWittDepth N q t) (framePolyDegreeBound N q d t))
    (fun ch hch => hChoiceProd ch hch)
    ⟨(0, 0), by
      simp only [indexWeight, map_zero]
      positivity⟩
    (fun i J hJ => by
      obtain ⟨hb', δ', hNe, hHom, hDegLe, hMem⟩ := hMinorIdeal p (PrimeFieldClosure p)
        (MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) N (frameWittDepth N q t)
        (framePolyDegreeBound N q d t) (fun b j => (MultiUnitElimVar.y b j, i)) hN (hinj i)
        (lt_of_le_of_lt hDegBound hp) (P0 i) (γ i) (hP0Ne i) (hP0Weight i) (hds i) J
        (fun a I hI => hJ (I, a) hI) j₁ j₂ hj
      exact ⟨hb', ⟨hNe, δ', hHom, hDegLe⟩, hMem⟩)
  choose δ hδHom hδLe using fun i => (hG i).2
  refine ⟨fun i => shearBinaryForm (s : PrimeFieldClosure p) (h i), δ,
    fun i => ⟨shearBinaryForm_ne_zero _ (hG i).1, shearBinaryForm_isHomogeneous _ (hδHom i), hδLe i⟩, ?_⟩
  have key := multiUnit_shear_product_mem hN σ B frameSel M M₀ s j₁ j₂ c h' hRelMem hkPos h δ
    hδHom hδLe hAux
  refine mem_mul_weightAtMost_of_le _ key ?_
  have hn3 : ((d * (frameInitialExponent N q d t + framePolyDegreeBound N q d t +
        multiUnitEvalWeightBound N q d t) +
      d * minorIdealWeightBound N (frameWittDepth N q t) (framePolyDegreeBound N q d t) +
      d * frameMinorDegreeBound N q d t : ℕ) : ℝ) ≤ multiUnitHalfCutoff N q d t u := by
    exact_mod_cast hk3
  have hn4 : ((d * ((N + 1) * frameMinorDegreeBound N q d t) +
      d * (frameInitialExponent N q d t + frameMinorDegreeBound N q d t) : ℕ) : ℝ) ≤
      multiUnitHalfCutoff N q d t u := by
    exact_mod_cast hk4
  push_cast at hn3 hn4
  exact max_le (by linarith) (by linarith)

end MultiUnitAssembly

/-! ## Half-Eighth Power Budget Bounds (`P.M70515`, `P.M98566`) -/

-- Project 11 · P.M70515 · lines 7–18 · P.M98566 · lines 6–17
private theorem half_eighth_power_budget_aux (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S)
    (hbc : b + c ≤ S) (hSum : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have h6 : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h8 : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ h6
      _ = S ^ 8 := by ring
  omega

-- Project 11 · P.M70515 · lines 20–23
theorem unitForm_halfWeightBudgetBounds : UnitFormHalfWeightBudgetBounds := by
  intro N q d t u _ _
  simp only [unitFormHalfCutoff, auxPrimeCutoff]
  refine half_eighth_power_budget_aux _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

-- Project 11 · P.M98566 · lines 19–22
theorem multiUnit_halfWeightBudgetBounds : MultiUnitHalfWeightBudgetBounds := by
  intro N q d t u _ _
  simp only [multiUnitHalfCutoff, framePrimeCutoff]
  refine half_eighth_power_budget_aux _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

/-! ## Product Closure Assembly (`P.M41457`, `P.M49762`) -/

section ProductClosureHelpers

variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

-- Project 11 · P.M41457 · lines 12–30 · P.M49762 · lines 13–31
private theorem liftForm_X_mem_weightAtMost_of_le (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    liftForm p (fun _ : σ => m + 1) K (X l) ∈ weightAtMost p (fun _ : σ => m + 1) K ω b := by
  have e : liftForm p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [liftForm, aeval_X, ← X_pow_eq_monomial]
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel]
    rfl
  rw [e]
  refine mem_weightAtMost_iff.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (indexWeight_single (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

-- Project 11 · P.M41457 · lines 69–81 · P.M49762 · lines 70–82
private theorem liftForm_prod_X_pow_mem_weightAtMost {m d : ℕ} {ι : Type} (ω : ι × Fin d → ℝ)
    (u v : ι) (T κ : ℕ) {b : ℝ} (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    liftForm p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weightAtMost p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prod_mem_weightAtMost_sum' (p := p) (K := K) (dep := fun _ : ι × Fin d => m + 1) (ω := ω)
    Finset.univ
    (fun i : Fin d => liftForm p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_weightAtMost (pow_mem_weightAtMost (liftForm_X_mem_weightAtMost_of_le _ le_rfl) T)
        (pow_mem_weightAtMost (liftForm_X_mem_weightAtMost_of_le _ le_rfl) κ)
  exact mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 h x hx).trans hb

-- Project 11 · P.M41457 · lines 97–115 · P.M49762 · lines 98–116
private theorem frameHeightScale_ineqs (N q d t : ℕ) (hd : 1 ≤ d) :
    N * (frameSeriesShift N q t + frameOverheadParam N q) ≤ frameHeightScale N q d t ∧
      d * N ≤ frameHeightScale N q d t ∧ 1 ≤ frameSeriesShift N q t + frameOverheadParam N q := by
  have hs : 1 ≤ frameOverheadParam N q := by unfold frameOverheadParam; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (frameSeriesShift N q t + frameOverheadParam N q)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (frameSeriesShift N q t + frameOverheadParam N q)) =
        2 * d * N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) := by ring
    unfold frameHeightScale
    omega
  unfold frameHeightScale
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (frameSeriesShift N q t + frameOverheadParam N q) h1
  omega

end ProductClosureHelpers

section UnitFormProductClosure

-- Project 11 · P.M41457 · lines 86–95
theorem productDegAccum_auxMinorDegreeBound_eq (N q d t u : ℕ) :
    ∀ j, productDegAccum d (auxMinorDegreeBound N q d t) (auxStageExponentNext N q d t u) j =
      auxStageWeight N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [productDegAccum, auxStageWeight, productDegAccum_auxMinorDegreeBound_eq N q d t u (j + 1)]
    rfl

theorem one_le_auxPrimeCutoff (N q d t u : ℕ) : 1 ≤ auxPrimeCutoff N q d t u := by
  unfold auxPrimeCutoff
  exact Nat.one_le_pow _ _ (by omega)

-- Project 11 · P.M41457 · lines 117–145
theorem auxVarWeight_nonneg (N q d t : ℕ) (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : ElimVar N q d) :
    0 ≤ auxVarWeight N q d t c h' x := by
  obtain ⟨hA, hdBound, hls⟩ := frameHeightScale_ineqs N q d t hd
  have hA' : (N : ℝ) * (frameSeriesShift N q t + frameOverheadParam N q) ≤ frameHeightScale N q d t := by
    exact_mod_cast hA
  have hdBound' : (d : ℝ) * N ≤ frameHeightScale N q d t := by exact_mod_cast hdBound
  have hls' : (1 : ℝ) ≤ frameSeriesShift N q t + frameOverheadParam N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * auxScaleExponent N q d t) := by positivity
  have hl : (0 : ℝ) ≤ frameSeriesShift N q t := by positivity
  have hs : (0 : ℝ) ≤ frameOverheadParam N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [auxVarWeight]; norm_num
  · simp only [auxVarWeight]; positivity
  · simp only [auxVarWeight]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * frameHeightScale N q d t := by nlinarith
    linarith
  · simp only [auxVarWeight]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (frameSeriesShift N q t : ℝ) * ∑ i, c ρ i ≤ frameSeriesShift N q t * N :=
      mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [auxVarWeight]; positivity
  · simp only [auxVarWeight]; positivity
  · simp only [auxVarWeight]; positivity
  · fin_cases k <;> simp [auxVarWeight] <;> positivity

-- Project 11 · P.M41457 · lines 149–165
theorem unitForm_lifted_bezout_mem (hR : UnitFormLiftedRelationMembership) (p : ℕ) [Fact p.Prime]
    (N q d t u : ℕ) (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) :
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.bezoutOne, i) * X (ElimVar.detOne, i) +
          X (ElimVar.bezoutTwo, i) * X (ElimVar.detTwo, i) - C (M₀ : PrimeFieldClosure p)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
  have h := hR N q d t u p R σ B frameSel M M₀ s j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
    (one_le_auxPrimeCutoff N q d t u)
  have hx : unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X ElimVar.bezoutOne * X ElimVar.detOne + X ElimVar.bezoutTwo * X ElimVar.detTwo - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
    Function.comp_apply, map_intCast] using h

-- Project 11 · P.M41457 · lines 167–203
theorem unitForm_productClosureAssembly : UnitFormProductClosureAssembly := by
  intro hS hC hBudget hR N q d t u hN hd p _ hp R _ σ B frameSel M M₀ s j₁ j₂ hs hj hM hM₀ hDet c h' hc hh
  classical
  obtain ⟨h, δ, hDelta, hF⟩ := hS N q d t u hN hd p hp R σ B frameSel M M₀ s j₁ j₂ hs hj hM hM₀ hDet c h' hc hh
  obtain ⟨hkHalf, hk⟩ := hBudget N q d t u hN hd
  have hwa : auxVarWeight N q d t c h' ElimVar.detOne = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : auxVarWeight N q d t c h' ElimVar.detTwo = (1 + 1 / (4 * d)) * h' := rfl
  have hwPow : auxVarWeight N q d t c h' ElimVar.powScale =
      (2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
        2 * frameHeightScale N q d t := rfl
  have hwg : auxVarWeight N q d t c h' ElimVar.gcdVal = N := rfl
  obtain ⟨ex, hex⟩ := hC p (ElimVar N q d) (ElimEqIdx N q d) d (auxWittDepth N q t)
    (auxPrimeCutoff N q d t u) (unitFormHalfCutoff N q d t u) (auxMinorDegreeBound N q d t)
    (d * (auxInitialExponent N q d t + auxMinorDegreeBound N q d t))
    (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))
    elimTargetVar (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
    (auxStageExponent N q d t u) (auxStageExponentNext N q d t u)
    ElimVar.detOne ElimVar.detTwo ElimVar.bezoutOne ElimVar.bezoutTwo M₀ (unitFormLiftedProd p N q d t)
    (d * (auxInitialExponent N q d t *
        ((2 * frameHeightScale N q d t + 1 / (2 * auxScaleExponent N q d t)) * auxScaleExponent N q d t +
          2 * frameHeightScale N q d t) +
      auxMinorDegreeBound N q d t * N))
    h δ hd (by simp [ElimVar.detOne, ElimVar.detTwo, ElimVar.aux]) hM₀ (auxVarWeight_nonneg N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, productDegAccum_auxMinorDegreeBound_eq]
      exact le_rfl)
    (by rw [productDegAccum_auxMinorDegreeBound_eq]; exact hkHalf) hk
    (fun i => unitForm_lifted_bezout_mem hR p N q d t u R σ B frameSel M M₀ s j₁ j₂ i) hDelta
    (liftForm_prod_X_pow_mem_weightAtMost _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (liftForm_prod_X_pow_mem_weightAtMost _ _ _ _ _ (by
      simp only [hwPow, hwg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end UnitFormProductClosure

section MultiUnitProductClosure

-- Project 11 · P.M49762 · lines 87–96
theorem productDegAccum_frameMinorDegreeBound_eq (N q d t u : ℕ) :
    ∀ j, productDegAccum d (frameMinorDegreeBound N q d t) (frameStageExponentNext N q d t u) j =
      frameStageWeight N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [productDegAccum, frameStageWeight, productDegAccum_frameMinorDegreeBound_eq N q d t u (j + 1)]
    rfl

theorem one_le_framePrimeCutoff (N q d t u : ℕ) : 1 ≤ framePrimeCutoff N q d t u := by
  unfold framePrimeCutoff
  exact Nat.one_le_pow _ _ (by omega)

-- Project 11 · P.M49762 · lines 118–146
theorem frameVarWeight_nonneg (N q d t : ℕ) (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h')
    (x : MultiUnitElimVar N q d (frameMaxExponent N t)) :
    0 ≤ frameVarWeight N q d t c h' x := by
  obtain ⟨hA, hdBound, hls⟩ := frameHeightScale_ineqs N q d t hd
  have hA' : (N : ℝ) * (frameSeriesShift N q t + frameOverheadParam N q) ≤ frameHeightScale N q d t := by
    exact_mod_cast hA
  have hdBound' : (d : ℝ) * N ≤ frameHeightScale N q d t := by exact_mod_cast hdBound
  have hls' : (1 : ℝ) ≤ frameSeriesShift N q t + frameOverheadParam N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * frameScaleExponent N q d t) := by positivity
  have hl : (0 : ℝ) ≤ frameSeriesShift N q t := by positivity
  have hs : (0 : ℝ) ≤ frameOverheadParam N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [frameVarWeight]; norm_num
  · simp only [frameVarWeight]; positivity
  · simp only [frameVarWeight]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * frameHeightScale N q d t := by nlinarith
    linarith
  · simp only [frameVarWeight]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (frameSeriesShift N q t : ℝ) * ∑ i, c ρ i ≤ frameSeriesShift N q t * N :=
      mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [frameVarWeight]; positivity
  · simp only [frameVarWeight]; positivity
  · simp only [frameVarWeight]; positivity
  · fin_cases k <;> simp [frameVarWeight] <;> positivity

-- Project 11 · P.M49762 · lines 150–167
theorem multiUnit_lifted_bezout_mem (hR : MultiUnitLiftedRelationsMembership) (p : ℕ) [Fact p.Prime]
    (N q d t u : ℕ) (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) :
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (X (MultiUnitElimVar.bezoutOne, i) * X (MultiUnitElimVar.detOne, i) +
          X (MultiUnitElimVar.bezoutTwo, i) * X (MultiUnitElimVar.detTwo, i) - C (M₀ : PrimeFieldClosure p)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
  have h := hR N q d t u p R σ B frameSel M M₀ s j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
    (one_le_framePrimeCutoff N q d t u)
  have hx : multiUnitSystem N q d t R B frameSel M M₀ s j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X MultiUnitElimVar.bezoutOne * X MultiUnitElimVar.detOne +
        X MultiUnitElimVar.bezoutTwo * X MultiUnitElimVar.detTwo - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
    Function.comp_apply, map_intCast] using h

-- Project 11 · P.M49762 · lines 169–207
theorem multiUnit_productClosureAssembly : MultiUnitProductClosureAssembly := by
  intro hS hC hBudget hR N q d t u hN hd p _ hp R _ σ B frameSel M M₀ s j₁ j₂ hs hj hM hM₀ hDet c h' hc hh
  classical
  obtain ⟨h, δ, hDelta, hF⟩ := hS N q d t u hN hd p hp R σ B frameSel M M₀ s j₁ j₂ hs hj hM hM₀ hDet c h' hc hh
  obtain ⟨hkHalf, hk⟩ := hBudget N q d t u hN hd
  have hwa : frameVarWeight N q d t c h' MultiUnitElimVar.detOne = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : frameVarWeight N q d t c h' MultiUnitElimVar.detTwo = (1 + 1 / (4 * d)) * h' := rfl
  have hwPow : frameVarWeight N q d t c h' MultiUnitElimVar.powScale =
      (2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
        2 * frameHeightScale N q d t := rfl
  have hwg : frameVarWeight N q d t c h' MultiUnitElimVar.gcdVal = N := rfl
  obtain ⟨ex, hex⟩ := hC p (MultiUnitElimVar N q d (frameMaxExponent N t))
    (MultiUnitElimEqIdx N q d (frameMaxExponent N t)) d (frameWittDepth N q t)
    (framePrimeCutoff N q d t u) (multiUnitHalfCutoff N q d t u) (frameMinorDegreeBound N q d t)
    (d * (frameInitialExponent N q d t + frameMinorDegreeBound N q d t))
    (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))
    multiUnitElimTargetVar (frameVarWeight N q d t c h') (frameStageTargetWeight N q d t u h')
    (frameStageExponent N q d t u) (frameStageExponentNext N q d t u)
    MultiUnitElimVar.detOne MultiUnitElimVar.detTwo MultiUnitElimVar.bezoutOne MultiUnitElimVar.bezoutTwo M₀
    (multiUnitLiftedProd p N q d t)
    (d * (frameInitialExponent N q d t *
        ((2 * frameHeightScale N q d t + 1 / (2 * frameScaleExponent N q d t)) * frameScaleExponent N q d t +
          2 * frameHeightScale N q d t) +
      frameMinorDegreeBound N q d t * N))
    h δ hd (by simp [MultiUnitElimVar.detOne, MultiUnitElimVar.detTwo, MultiUnitElimVar.aux]) hM₀ (frameVarWeight_nonneg N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, productDegAccum_frameMinorDegreeBound_eq]
      exact le_rfl)
    (by rw [productDegAccum_frameMinorDegreeBound_eq]; exact hkHalf) hk
    (fun i => multiUnit_lifted_bezout_mem hR p N q d t u R σ B frameSel M M₀ s j₁ j₂ i) hDelta
    (liftForm_prod_X_pow_mem_weightAtMost _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (liftForm_prod_X_pow_mem_weightAtMost _ _ _ _ _ (by
      simp only [hwPow, hwg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end MultiUnitProductClosure

end EffectiveSubspaceReading
