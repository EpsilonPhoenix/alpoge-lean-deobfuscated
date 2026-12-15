import EffectiveSubspace.Basic
import EffectiveSubspace.SeriesBounds
import EffectiveSubspace.WittAuxiliary

/-!
# Witt Power Truncation and Top-Level Effective Subspace Reduction

Reading edition of project 11:
- `P.M23324` (lines 8–49): binomial truncation identity for Witt vector powers, proving
  `witt_power_truncation_spec : WittPowerTruncationSpec`
- `P.M55077` (lines 18–71): positivity of `relativeLogHeight x` for `x ≠ 0`
- `P.M50883` (lines 12–36): combines `partition_series_bound`, `counting_margin_of_partition_series`,
  `auxiliary_of_counting_margin`, `power_series_of_witt_truncation`, and `witt_power_truncation_spec`
  with the `P.M21481` core implication (`AuxiliarySpec → PowerSeriesSpec → SubspaceCoreBound`) to
  derive `EffectiveSubspaceStatement`
-/

open NumberField

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Witt Power Truncation (`P.M23324`) -/

-- Project 11 · P.M23324 · lines 8–28
theorem add_pow_truncate_identity {A : Type*} [CommRing A] (T V : A) {r m : ℕ}
    (hV : V ^ (m + 1) = 0) (hm : m ≤ r) :
    (T + V) ^ r = T ^ (r - m) * ∑ i ∈ Finset.range (m + 1),
        (r.choose i : A) * T ^ (m - i) * V ^ i := by
  rw [add_comm T V, add_pow]
  have hr : r + 1 = (m + 1) + (r - m) := by omega
  rw [hr, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (r - m), V ^ (m + 1 + x) * T ^ (r - (m + 1 + x)) *
      ((r.choose (m + 1 + x) : ℕ) : A) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [pow_add, hV]
    ring
  rw [h2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hT : T ^ (r - i) = T ^ (r - m) * T ^ (m - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hT]
  ring

-- Project 11 · P.M23324 · lines 30–49
/-- Truncated binomial Taylor formula for Witt vector powers in characteristic `p`. -/
theorem witt_power_truncation_spec : WittPowerTruncationSpec := by
  intro p _ S _ _ r m hm u j hj
  have hv : (u - WittVector.teichmuller p (u.coeff 0)).coeff 0 = 0 := sub_teichmuller_coeff_zero u
  have hvm : WittVector.truncate (m + 1) ((u - WittVector.teichmuller p
      (u.coeff 0)) ^ (m + 1)) = 0 :=
    (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate (m + 1) _).mpr
      (fun i hi => pow_coeff_eq_zero_of_lt hv hi))
  rw [map_pow] at hvm
  have key : WittVector.truncate (m + 1) (u ^ r) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          (u.coeff 0) ^ (r - m) * wittBinomialTaylor p r m u) := by
    rw [show u ^ r = (WittVector.teichmuller p (u.coeff 0) +
        (u - WittVector.teichmuller p (u.coeff 0))) ^ r by
      ring]
    rw [map_pow, map_add, add_pow_truncate_identity _ _ hvm hm, wittBinomialTaylor]
    simp only [map_mul, map_pow, map_sum, map_natCast]
  have h2 := congrArg (fun z : TruncatedWittVector p (m + 1) S =>
      z.coeff ⟨j, Nat.lt_succ_of_le hj⟩) key
  simpa only [WittVector.coeff_truncate] using h2

/-! ## Positivity of `relativeLogHeight` (`P.M55077`) -/

section HeightPositivity

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M55077 · lines 19–71
omit [NumberField K] in
private theorem infiniteNorm_le (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem finiteNorm_le (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem infiniteNorm_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (infiniteNorm_le w x i)

private theorem finiteNorm_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (finiteNorm_le v x i)

theorem relativeLogHeight_pos {x : Fin n → K} (hx : x ≠ 0) : 0 < relativeLogHeight x := by
  unfold relativeLogHeight
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (infiniteNorm_pos w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => finiteNorm_pos v hx

end HeightPositivity

/-! ## Top-Level Reduction (`P.M50883`) -/

-- Project 11 · P.M50883 · lines 12–14
/-- Instantiates `SubspaceCoreBound` from the `P.M21481` core implication using the proved
series, auxiliary, power-series, and Witt truncation components. -/
theorem subspace_core_of_specs
    (hCore : AuxiliarySpec → PowerSeriesSpec → SubspaceCoreBound) :
    SubspaceCoreBound :=
  hCore
    (auxiliary_of_counting_margin (counting_margin_of_partition_series partition_series_bound))
    (power_series_of_witt_truncation witt_power_truncation_spec)

-- Project 11 · P.M50883 · lines 16–35
/-- Top-level reduction from the `P.M21481` core theorem (`AuxiliarySpec → PowerSeriesSpec →
SubspaceCoreBound`) to the verbatim public statement `EffectiveSubspaceStatement`. -/
theorem effective_subspace_of_core
    (hCore : AuxiliarySpec → PowerSeriesSpec → SubspaceCoreBound) :
    EffectiveSubspaceStatement := by
  intro r R n K _ _ L T fI fF hr hF x hx hle hlt
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := subspace_core_of_specs hCore r R _ n hr K rfl L T fI fF hF x hx
    (by
      rw [Real.rpow_def_of_pos (relativeLogHeight_pos hx)]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [affineHeight]
      field_simp)
    (by
      rw [subspaceOverhead, placeNormProduct, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end EffectiveSubspaceReading
