import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Height.NumberField

/-!
# Early Subspace Branch B: Frame-Change Estimates and Volume-Filtered Normalized Reduction

Reading edition of project 11:
- `P.M96138` (lines 11–261): product-formula bounds at infinite/finite places and explicit
  frame-change estimates for integral linear forms (`frameTransferConst`,
  `infinitePlace_evalIntegralForm_change_frame`, `frameTransferConst_pow_le_exp`)
- `P.M82554` (lines 11–363): degenerate-row height bound
  (`affineHeight_le_log_matrixEntryHouse_of_zero_form`) and `volumeFilteredNormalizedReduction`
  (`VolumeFilteredNormalizedReduction`)
-/

open scoped BigOperators
open NumberField

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Product-Formula and Frame-Change Estimates (`P.M96138`) -/

section FrameChangeEstimates

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M96138 · lines 11–30
theorem finprod_le_eval {α : Type*} {f : α → ℝ} (hf : (Function.mulSupport f).Finite)
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) (a : α) : ∏ᶠ b, f b ≤ f a := by
  classical
  have hs : Function.mulSupport f ⊆ ↑(insert a hf.toFinset) := by
    intro b hb
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Set.mem_insert_of_mem _ hb
  rw [finprod_eq_prod_of_mulSupport_subset f hs,
    ← Finset.mul_prod_erase _ f (Finset.mem_insert_self a _)]
  calc f a * ∏ b ∈ (insert a hf.toFinset).erase a, f b ≤ f a * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun b _ => h0 b) (fun b _ => h1 b)) (h0 a)
    _ = f a := mul_one _

theorem finprod_le_one {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ b, f b ≤ 1 := by
  classical
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp)]
    exact Finset.prod_le_one₀ (fun b _ => h0 b) (fun b _ => h1 b)
  · exact (finprod_of_infinite_mulSupport hf).le

-- Project 11 · P.M96138 · lines 32–96
theorem finitePlace_int_le_one (v : FinitePlace F) (x : 𝓞 F) : v (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F v.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  exact norm_embedding_le_house x w.embedding

theorem one_le_prod_infinitePlace_int (x : 𝓞 F) (hx : x ≠ 0) :
    1 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hx' : (x : F) ≠ 0 := by simpa using hx
  have hp := prod_abs_eq_one hx'
  have hle : ∏ᶠ v : FinitePlace F, v (x : F) ≤ 1 :=
    finprod_le_one (fun _ => apply_nonneg _ _) (fun v => finitePlace_int_le_one v x)
  have h0 : 0 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
  calc (1 : ℝ) = _ := hp.symm
    _ ≤ _ := mul_le_of_le_one_right h0 hle

theorem one_le_prod_infinitePlace_mul_finitePlace_int (x : 𝓞 F) (hx : x ≠ 0) (v : FinitePlace F) :
    1 ≤ (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * v (x : F) := by
  have hx' : (x : F) ≠ 0 := by simpa using hx
  have hp := prod_abs_eq_one hx'
  have hle : ∏ᶠ v' : FinitePlace F, v' (x : F) ≤ v (x : F) :=
    finprod_le_eval (FinitePlace.hasFiniteMulSupport_int hx) (fun _ => apply_nonneg _ _)
      (fun v' => finitePlace_int_le_one v' x) v
  have h0 : 0 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
  calc (1 : ℝ) = _ := hp.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle h0

theorem one_le_infinitePlace_mul_pow_finrank (x : 𝓞 F) (hx : x ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d)
    {R : ℝ} (hR : 1 ≤ R) (hxR : ∀ w : InfinitePlace F, w (x : F) ≤ R) (w : InfinitePlace F)
    (hw : w (x : F) ≤ 1) : 1 ≤ w (x : F) * R ^ d := by
  classical
  subst hd
  have h1 := one_le_prod_infinitePlace_int x hx
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at h1
  have hEraseLe : ∏ u ∈ Finset.univ.erase w, u (x : F) ^ u.mult ≤ R ^ Module.finrank ℚ F := by
    calc ∏ u ∈ Finset.univ.erase w, u (x : F) ^ u.mult ≤ ∏ u ∈ Finset.univ.erase w, R ^ u.mult :=
          Finset.prod_le_prod₀ (fun u _ => pow_nonneg (AbsoluteValue.nonneg u.1 _) _)
            (fun u _ => pow_le_pow_left₀ (AbsoluteValue.nonneg u.1 _) (hxR u) _)
      _ = R ^ ∑ u ∈ Finset.univ.erase w, u.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ ∑ u : InfinitePlace F, u.mult :=
          pow_le_pow_right₀ hR (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      _ = R ^ Module.finrank ℚ F := by rw [InfinitePlace.sum_mult_eq]
  have hPowLe : w (x : F) ^ w.mult ≤ w (x : F) :=
    pow_le_of_le_one (AbsoluteValue.nonneg w.1 _) hw InfinitePlace.mult_ne_zero
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ w (x : F) * R ^ Module.finrank ℚ F :=
        mul_le_mul hPowLe hEraseLe
          (Finset.prod_nonneg fun u _ => pow_nonneg (AbsoluteValue.nonneg u.1 _) _)
          (AbsoluteValue.nonneg w.1 _)

theorem one_le_pow_finrank_mul_finitePlace (x : 𝓞 F) (hx : x ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d)
    {R : ℝ} (_hR : 0 ≤ R) (hxR : ∀ w : InfinitePlace F, w (x : F) ≤ R) (v : FinitePlace F) :
    1 ≤ R ^ d * v (x : F) := by
  subst hd
  have h1 := one_le_prod_infinitePlace_mul_finitePlace_int x hx v
  have hProdLe : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ R ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, R ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _)
            (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (hxR w) _)
      _ = R ^ Module.finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  exact h1.trans (mul_le_mul_of_nonneg_right hProdLe (apply_nonneg _ _))

-- Project 11 · P.M96138 · lines 98–117
theorem one_le_matrixEntryHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) :
    1 ≤ matrixEntryHouse B :=
  le_max_left _ _

theorem house_matrixEntry_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ matrixEntryHouse B := by
  unfold matrixEntryHouse
  refine le_max_of_le_right ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove f ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove j le_rfl

omit [NumberField F] in
theorem exists_ringInt_evalIntegralForm {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (i : Fin N) (z : Fin N → 𝓞 F) : ∃ x : 𝓞 F, (x : F) = evalIntegralForm B g i (fun j => (z j : F)) :=
  ⟨∑ j, B g i j * z j, by
    rw [evalIntegralForm, RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul]⟩

def frameTransferConst (N d : ℕ) (H : ℝ) : ℝ :=
  N * H * (N * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1))

-- Project 11 · P.M96138 · lines 119–201
theorem infinitePlace_coord_le_of_evalIntegralForm {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (g : Fin q) (hB : (B g).det ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (x : Fin N → F) {R : ℝ} (_hR : 0 ≤ R) (hx : ∀ i, w (evalIntegralForm B g i x) ≤ R) (j : Fin N) :
    w (x j) ≤ N * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ (d + 1) * R := by
  classical
  have hHouseGe1 := one_le_matrixEntryHouse B
  have hP1 : 1 ≤ (Nat.factorial N : ℝ) * matrixEntryHouse B ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hHouseGe1)
  let A : Matrix (Fin N) (Fin N) F := fun a b => ((B g a b : 𝓞 F) : F)
  have hA : ∀ (w' : InfinitePlace F) a b, w' (A a b) ≤ matrixEntryHouse B := fun w' a b =>
    (infinitePlace_le_house w' _).trans (house_matrixEntry_le B g a b)
  have hDetCast : A.det = (((B g).det : 𝓞 F) : F) :=
    (RingHom.map_det (algebraMap (𝓞 F) F) (B g)).symm
  have hDetLe : ∀ w' : InfinitePlace F, w' A.det ≤ (Nat.factorial N : ℝ) * matrixEntryHouse B ^ N := by
    intro w'
    calc w' A.det ≤ (Fintype.card (Fin N)).factorial • matrixEntryHouse B ^ Fintype.card (Fin N) :=
          Matrix.det_le (abv := w'.1) (hA w')
      _ = (Nat.factorial N : ℝ) * matrixEntryHouse B ^ N := by rw [Fintype.card_fin, nsmul_eq_mul]
  have hadj : ∀ a b, w (A.adjugate a b) ≤ (Nat.factorial N : ℝ) * matrixEntryHouse B ^ N := by
    intro a b
    rw [Matrix.adjugate_apply]
    have hUpdateLe : ∀ k l, w.1 ((A.updateRow b (Pi.single a 1)) k l) ≤ matrixEntryHouse B := by
      intro k l
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hl : l = a <;> simp [hl] <;> linarith
      · exact hA w k l
    calc w (A.updateRow b (Pi.single a 1)).det
        ≤ (Fintype.card (Fin N)).factorial • matrixEntryHouse B ^ Fintype.card (Fin N) :=
          Matrix.det_le (abv := w.1) hUpdateLe
      _ = (Nat.factorial N : ℝ) * matrixEntryHouse B ^ N := by rw [Fintype.card_fin, nsmul_eq_mul]
  have hDetLower : 1 ≤ w A.det * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ d := by
    by_cases h1 : w A.det ≤ 1
    · rw [hDetCast] at h1 ⊢
      exact one_le_infinitePlace_mul_pow_finrank ((B g).det) hB hd hP1
        (fun w' => by rw [← hDetCast]; exact hDetLe w') w h1
    · push Not at h1
      exact one_le_mul_of_one_le_of_one_le h1.le (one_le_pow₀ hP1)
  have hCramer : A.det * x j = ∑ k, A.adjugate j k * evalIntegralForm B g k x := by
    have h : A.adjugate.mulVec (A.mulVec x) = A.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    rfl
  have hsum : w (A.det * x j) ≤ N * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N * R) := by
    rw [hCramer]
    calc w (∑ k, A.adjugate j k * evalIntegralForm B g k x)
        ≤ ∑ k, w (A.adjugate j k * evalIntegralForm B g k x) := IsAbsoluteValue.abv_sum w.1 _ _
      _ = ∑ k, w (A.adjugate j k) * w (evalIntegralForm B g k x) :=
          Finset.sum_congr rfl fun k _ => AbsoluteValue.map_mul w.1 _ _
      _ ≤ ∑ _k : Fin N, (Nat.factorial N : ℝ) * matrixEntryHouse B ^ N * R :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul (hadj j k) (hx k) (AbsoluteValue.nonneg w.1 _) (by linarith)
      _ = N * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : w (A.det * x j) = w A.det * w (x j) := AbsoluteValue.map_mul w.1 _ _
  have hxj := AbsoluteValue.nonneg w.1 (x j)
  have hPowNonneg : 0 ≤ ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ d := pow_nonneg (by linarith) _
  calc w (x j) ≤ w (x j) * (w A.det * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ d) :=
        le_mul_of_one_le_right hxj hDetLower
    _ = ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ d * w (A.det * x j) := by rw [hm]; ring
    _ ≤ ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ d *
          (N * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N * R)) :=
        mul_le_mul_of_nonneg_left hsum hPowNonneg
    _ = N * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ (d + 1) * R := by ring

theorem infinitePlace_evalIntegralForm_change_frame {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (g : Fin q) (hB : (B g).det ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (x : Fin N → F) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, w (evalIntegralForm B g i x) ≤ R) (g' : Fin q)
    (i : Fin N) : w (evalIntegralForm B g' i x) ≤ frameTransferConst N d (matrixEntryHouse B) * R := by
  have hHouseNonneg : 0 ≤ matrixEntryHouse B := zero_le_one.trans (one_le_matrixEntryHouse B)
  unfold evalIntegralForm frameTransferConst
  calc w (∑ j, ((B g' i j : 𝓞 F) : F) * x j) ≤ ∑ j, w (((B g' i j : 𝓞 F) : F) * x j) :=
        IsAbsoluteValue.abv_sum w.1 _ _
    _ = ∑ j, w ((B g' i j : 𝓞 F) : F) * w (x j) :=
        Finset.sum_congr rfl fun j _ => AbsoluteValue.map_mul w.1 _ _
    _ ≤ ∑ _j : Fin N, matrixEntryHouse B * (N * ((Nat.factorial N : ℝ) * matrixEntryHouse B ^ N) ^ (d + 1) * R) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul ((infinitePlace_le_house w _).trans (house_matrixEntry_le B g' i j))
            (infinitePlace_coord_le_of_evalIntegralForm B g hB hd w x hR hx j) (AbsoluteValue.nonneg w.1 _)
            hHouseNonneg
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

-- Project 11 · P.M96138 · lines 203–261
theorem one_le_frameTransferConst {N : ℕ} (hN : 1 ≤ N) (d : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    1 ≤ frameTransferConst N d H := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP1 : 1 ≤ (Nat.factorial N : ℝ) * H ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hH)
  unfold frameTransferConst
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hH)
    (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hP1))

theorem frameTransferConst_pow_le_exp {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) {H : ℝ} (hH : 1 ≤ H) :
    frameTransferConst N d H ^ d ≤ Real.exp (6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : 0 ≤ Real.log H := Real.log_nonneg hH
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = N * H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le hN1 hH
  have hNX : (N : ℝ) ≤ X := hX ▸ le_mul_of_one_le_right (by linarith) hH
  have hfac : (Nat.factorial N : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hP0 : 0 ≤ (Nat.factorial N : ℝ) * H ^ N :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hP : (Nat.factorial N : ℝ) * H ^ N ≤ X ^ N := by
    rw [hX, mul_pow]
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (by linarith) _)
  have hC : frameTransferConst N d H ≤ X ^ (2 + N * (d + 1)) := by
    unfold frameTransferConst
    rw [← hX]
    have h1 : ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1) ≤ (X ^ N) ^ (d + 1) :=
      pow_le_pow_left₀ hP0 hP _
    have h2 : (N : ℝ) * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1) ≤ X * (X ^ N) ^ (d + 1) :=
      mul_le_mul hNX h1 (pow_nonneg hP0 _) (by linarith)
    calc X * ((N : ℝ) * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1)) ≤ X * (X * (X ^ N) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = X ^ (2 + N * (d + 1)) := by rw [← pow_mul, pow_add, pow_two]; ring
  have hXExp : X ≤ Real.exp (N + Real.log H) := by
    rw [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < H), hX]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (N : ℝ)]) (by linarith)
  have hConstNonneg : 0 ≤ frameTransferConst N d H := zero_le_one.trans (one_le_frameTransferConst (by omega) d hH)
  have hExpCoeff : ((d * (2 + N * (d + 1)) : ℕ) : ℝ) * (N + Real.log H) ≤
      6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H) := by
    push_cast
    have hNLeND : (N : ℝ) ≤ N * d := le_mul_of_one_le_right (by linarith) hd1
    have h2 : (2 : ℝ) ≤ N * d := by nlinarith
    have e1 : (2 : ℝ) + N * (d + 1) ≤ 3 * N * d := by nlinarith
    have e2 : (N : ℝ) + Real.log H ≤ N * (1 + Real.log H) := by nlinarith
    calc (d : ℝ) * (2 + N * (d + 1)) * (N + Real.log H) ≤ d * (3 * N * d) * (N * (1 + Real.log H)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) e2 (by linarith) (by positivity)
      _ ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H) := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (N : ℝ)))
            (by linarith : (0 : ℝ) ≤ 1 + Real.log H)]
  calc frameTransferConst N d H ^ d ≤ (X ^ (2 + N * (d + 1))) ^ d := pow_le_pow_left₀ hConstNonneg hC d
    _ = X ^ (d * (2 + N * (d + 1))) := by rw [← pow_mul, mul_comm]
    _ ≤ Real.exp (N + Real.log H) ^ (d * (2 + N * (d + 1))) :=
        pow_le_pow_left₀ (by linarith) hXExp _
    _ = Real.exp (((d * (2 + N * (d + 1)) : ℕ) : ℝ) * (N + Real.log H)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 hExpCoeff

end FrameChangeEstimates

/-! ## Volume-Filtered Normalized Reduction (`P.M82554`) -/

section NormalizedReduction

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M82554 · lines 11–14
private theorem relativeLogHeight_eq_mulHeight {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

-- Project 11 · P.M82554 · lines 16–89
theorem affineHeight_le_log_matrixEntryHouse_of_zero_form {q N : ℕ} (hN : 2 ≤ N)
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (hDot : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : affineHeight ξ ≤ Real.log (matrixEntryHouse B) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hHouseGe1 := one_le_matrixEntryHouse B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have hSpanRank : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact hSpanRank
  have hKerRank : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 hKerRank ⟨ξ, hmem ξ hDot⟩
  have hScaled : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using hScaled)
  have hFinrankPos : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hInfLe : ∀ w : InfinitePlace F, infiniteNorm w r ≤ matrixEntryHouse B := fun w =>
    ciSup_le fun j => (infinitePlace_le_house w _).trans (house_matrixEntry_le B f i j)
  have hInfNonneg : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have hFinLe : ∀ v : FinitePlace F, finiteNorm v r ≤ 1 := fun v =>
    ciSup_le fun j => finitePlace_int_le_one v (B f i j)
  have hFinNonneg : ∀ v : FinitePlace F, 0 ≤ finiteNorm v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ matrixEntryHouse B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ ∏ w : InfinitePlace F, matrixEntryHouse B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hInfNonneg w) _)
            (fun w _ => pow_le_pow_left₀ (hInfNonneg w) (hInfLe w) _)
      _ = matrixEntryHouse B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeLogHeight r ≤ matrixEntryHouse B ^ Module.finrank ℚ F := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finiteNorm v r
        ≤ matrixEntryHouse B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (finprod_le_one hFinNonneg hFinLe)
            (finprod_nonneg fun v => hFinNonneg v) (pow_nonneg (by linarith) _)
      _ = matrixEntryHouse B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeLogHeight r := by
    rw [relativeLogHeight_eq_mulHeight r hr0]
    exact Height.mulHeight_pos r
  rw [hScaled]
  unfold affineHeight
  rw [relativeLogHeight_eq_mulHeight _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← relativeLogHeight_eq_mulHeight r hr0, div_le_iff₀ hFinrankPos]
  calc Real.log (relativeLogHeight r) ≤ Real.log (matrixEntryHouse B ^ Module.finrank ℚ F) :=
        Real.log_le_log hpos hrel
    _ = Real.log (matrixEntryHouse B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

-- Project 11 · P.M82554 · lines 91–112
theorem sum_update_add_eq {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (hv : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) hv
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) hv
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem sum_update_pred_add_one {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

-- Project 11 · P.M82554 · lines 114–363
theorem volumeFilteredNormalizedReduction : VolumeFilteredNormalizedReduction := by
  classical
  intro bound hR N q d t u hN K _ _ hd B hB T fI fF y hy c a J hc1 hw hv hvol hJ hVolT ξ hξ hDot
  replace hVolT := PLift.up hVolT
  have hdPos : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hHouseGe1 := one_le_matrixEntryHouse B
  have hℓ : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg hHouseGe1
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hHouseLeOver : 1 + Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B := by
    unfold integralMatrixOverhead; linarith
  have hJExpanded : ((bound N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) *
      integralMatrixOverhead B ≤ J := by
    have h := hJ
    simp only [excessBoundShift] at h
    push_cast at h
    linarith
  have hBoundNonneg : (0 : ℝ) ≤ bound N q d t u := Nat.cast_nonneg _
  have hOverNonneg : 0 ≤ integralMatrixOverhead B := by linarith
  have huOverLeJ : ((u : ℝ) + 1) * integralMatrixOverhead B ≤ J := by
    nlinarith [mul_nonneg hBoundNonneg hOverNonneg, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hOverNonneg]
  have hQuadOverLeJ : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * integralMatrixOverhead B ≤ J := by
    nlinarith [mul_nonneg hBoundNonneg hOverNonneg, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hOverNonneg]
  have hBoundOverLeJ : (bound N q d t u : ℝ) * integralMatrixOverhead B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hOverNonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hOverNonneg]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hJPos : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ integralMatrixOverhead B) zero_le_one (by linarith)]
  by_cases hDegenerate : ∃ f i, ∀ b, evalIntegralForm B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := hDegenerate
    have key := affineHeight_le_log_matrixEntryHouse_of_zero_form hN B hB y hy f i hfi ξ hξ hDot
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push Not at hDegenerate
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = frameTransferConst N d (matrixEntryHouse B) := ⟨_, rfl⟩
  have hQGe1 : 1 ≤ Q := hQ ▸ one_le_frameTransferConst (by omega) d hHouseGe1
  have hQPowLeExp : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (frameTransferConst_pow_le_exp hN hdPos hHouseGe1).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left hHouseLeOver (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (evalIntegralForm B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact infinitePlace_evalIntegralForm_change_frame B (fI w) (hB (fI w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left hJPos.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le hQGe1 (Real.one_le_exp hJPos.le)
  have hRExpLe : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right hQPowLeExp (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have hcFloor : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb⟩ := hDegenerate (fI w) i
    obtain ⟨x₀, hxo⟩ := exists_ringInt_evalIntegralForm B (fI w) i (y b)
    have hx₀Ne : x₀ ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have hcJNonpos : c w i * J ≤ 0 := by nlinarith
    have hwx : w (x₀ : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have hwxLe1 : w (x₀ : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 hcJNonpos)
    have h1 := one_le_infinitePlace_mul_pow_finrank x₀ hx₀Ne hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (fI w) i b)
      w hwxLe1
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx hRExpLe (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have hSmall : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left hN2 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) hJPos,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) hJPos.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', ha'Le, ha'Vol, ha'Sum⟩ := Nat.find_spec hex
  have ha'Min : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [ha'Sum]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have ha'Tight : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → finitePlaceExcessSum T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v hvMem h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have hrSum : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_update_pred_add_one _ hi
    have ha''Le : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (ha'Le _ _)
        · rw [Function.update_of_ne hj]
          exact ha'Le _ _
      · rw [Function.update_of_ne hx]
        exact ha'Le x j
    have ha''Sum : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_update_add_eq T (fun _ n => n) a' hvMem r
      rw [← ha''] at h
      omega
    have ha''Excess : finitePlaceExcessSum T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        finitePlaceExcessSum T a' := by
      have h := sum_update_add_eq T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' hvMem r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold finitePlaceExcessSum
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := ha'Min a'' ha''Le hV
      omega
    push Not at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have hMemT' : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have hExcessT' : finitePlaceExcessSum T' a' = finitePlaceExcessSum T a' := by
    rw [hT']
    unfold finitePlaceExcessSum
    refine Finset.sum_filter_of_ne fun v _ hv => ?_
    by_contra h
    push Not at h
    apply hv
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have hNormGe1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hLogNormLe : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨hvMem, h2⟩ := (hMemT' v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := hDegenerate (fF v) i
    obtain ⟨x₀, hxo⟩ := exists_ringInt_evalIntegralForm B (fF v) i (y b)
    have hx₀Ne : x₀ ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hNormPos : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [hNormGe1 v]
    have hai : a v i ≠ 0 := by have := ha'Le v i; omega
    have hvx : v (x₀ : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (hv v hvMem i b).trans (inv_anti₀ hNormPos (le_self_pow₀ (hNormGe1 v) hai))
    have h1 := one_le_pow_finrank_mul_finitePlace x₀ hx₀Ne hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (fF v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul hRExpLe hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 hNormPos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hNormPos.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp hNormPos).2 h4
  have hCSumLe : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : finitePlaceTotalSum T' a' ≤ 6 * (d : ℝ) * N * J := by
    have hTotLe2Exc : finitePlaceTotalSum T' a' ≤ 2 * finitePlaceExcessSum T' a' := by
      unfold finitePlaceTotalSum finitePlaceExcessSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have h2 := ((hMemT' v).1 hv).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have hsGe2 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases hNonempty : T'.Nonempty
    · obtain ⟨v, hv⟩ := hNonempty
      obtain ⟨hvMem, h2⟩ := (hMemT' v).1 hv
      have hk := ha'Tight v hvMem h2
      have hNormV := hLogNormLe v hv
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) hJPos.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have hCSumJ := mul_le_mul_of_nonneg_right hCSumLe hJPos.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left hN2
              (mul_nonneg (Nat.cast_nonneg _) hJPos.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right hd1 hJPos.le
      have hdNJNonneg : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) hJPos.le
      rw [hExcessT'] at hTotLe2Exc
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hNonempty
      rw [hNonempty]
      simp only [finitePlaceTotalSum, Finset.sum_empty]
      exact mul_nonneg (by positivity) hJPos.le
  have hv' : ∀ v ∈ T', ∀ i b, v (evalIntegralForm B (fF v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have hvMem := ((hMemT' v).1 hvm).1
    exact (hv v hvMem i b).trans
      (inv_anti₀ (pow_pos (by linarith [hNormGe1 v]) _) (pow_le_pow_right₀ (hNormGe1 v) (ha'Le v i)))
  have hVolT' : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finitePlaceExcessSum T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [hExcessT']; exact ha'Vol
  have hsub : Real.log (placeNormProduct T') ≤ Real.log (placeNormProduct T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (placeNormProduct S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (hNormGe1 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ((hMemT' v).1 hv).1) fun v _ _ =>
        Real.log_nonneg (hNormGe1 v)
  exact hR N q d t u hN K hd B hB T' fI fF y hy c a' J hc1 hcFloor hDegenerate
    (fun v hv => ((hMemT' v).1 hv).2) hLogNormLe horder hw hv' hVolT' hBoundOverLeJ
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) hVolT.down) ξ hξ hDot

end NormalizedReduction

end EffectiveSubspaceReading
