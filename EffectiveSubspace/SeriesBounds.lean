import EffectiveSubspace.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Partition Series Bounds and Counting Margin for Effective Subspace

Reading edition of project 11:
- `P.M17711` (lines 9–103): geometric factorization and parameter-scaling bound for
  `partitionSeries`, proving `partition_series_bound : PartitionSeriesBoundSpec`
- `P.M56745` (lines 8–466): Chernoff-style exponential-weight counting margin over tuples of
  digit-weighted exponent vectors, proving `counting_margin_of_partition_series : CountingReduction`
-/

open Finset
open scoped ENNReal BigOperators

noncomputable section

namespace EffectiveSubspaceReading

-- Project 11 · P.M56745 · lines 14–22 · P.M17711 · lines 9–16
private lemma tsum_prod_fin {β : Type*} : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞),
    ∑' a : Fin n → β, ∏ k, f k (a k) = ∏ k, ∑' b, f k b
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact tsum_eq_single (Fin.elim0 : Fin 0 → β) fun b hb => absurd (funext fun i => i.elim0) hb
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => β).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_prod_fin n fun k => f k.succ]

/-! ## Partition Series Bound (`P.M17711`) -/

section PartitionSeries

-- Project 11 · P.M17711 · lines 18–33
private theorem inv_one_sub_exp_mul_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (1 - Real.exp (-(c * t)))⁻¹ ≤ Real.exp (c * t) / c * (1 - Real.exp (-t))⁻¹ := by
  have hct : 0 < c * t := mul_pos hc ht
  have hA : 0 < 1 - Real.exp (-(c * t)) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 hct); rw [Real.exp_zero] at this; linarith
  have hB : 0 < 1 - Real.exp (-t) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 ht); rw [Real.exp_zero] at this; linarith
  have hE : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by rw [← Real.exp_add]; simp
  have hMul : Real.exp (c * t) * (1 - Real.exp (-(c * t))) = Real.exp (c * t) - 1 := by
    rw [mul_sub, mul_one, hE]
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.add_one_le_exp (c * t)
  have h3 : c * (1 - Real.exp (-t)) ≤ c * t := mul_le_mul_of_nonneg_left (by linarith) hc.le
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hA (mul_pos hc hB), hMul]
  linarith

-- Project 11 · P.M17711 · lines 35–42
private theorem geom_sum_le_two_mul {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range (m + 1), p ^ j ≤ 2 * p ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ p ^ m := by positivity
    nlinarith

-- Project 11 · P.M17711 · lines 44–101
/-- Geometric factorization and parameter-scaling inequality for `partitionSeries`. -/
theorem partition_series_bound : PartitionSeriesBoundSpec := by
  intro p m θ c hp hθ hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set y : Fin (m + 1) → ℝ := fun j => (p : ℝ) ^ (j : ℕ) / (θ * (p : ℝ) ^ m) with hy
  have hy0 : ∀ j, 0 < y j := fun j => by simp only [hy]; positivity
  have hA : ∀ d : ℝ, 0 < d → ∀ j, 0 < 1 - Real.exp (-(d * y j)) := fun d hd j => by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 (mul_pos hd (hy0 j)))
    rw [Real.exp_zero] at this; linarith
  have hFactor : ∀ (d : ℝ) (α : Fin (m + 1) → ℕ),
      ENNReal.ofReal (Real.exp (-(d * digitWeightedDegree p α / (θ * p ^ m)))) =
      ∏ j, ENNReal.ofReal (Real.exp (-(d * y j))) ^ α j := by
    intro d α
    have hj : ∀ j, ENNReal.ofReal (Real.exp (-(d * y j))) ^ α j =
        ENNReal.ofReal (Real.exp (α j * -(d * y j))) := fun j => by
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
    rw [prod_congr rfl (fun j _ => hj j), ← ENNReal.ofReal_prod_of_nonneg
        (fun j _ => Real.exp_nonneg _),
      ← Real.exp_sum]
    congr 2
    simp only [digitWeightedDegree, hy]
    push_cast
    rw [mul_sum, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  have hClosed : ∀ d : ℝ, 0 < d → partitionSeries p m θ d =
      ENNReal.ofReal (∏ j, (1 - Real.exp (-(d * y j)))⁻¹) := by
    intro d hd
    simp only [partitionSeries]
    simp_rw [hFactor d]
    rw [tsum_prod_fin (m + 1) (fun j k => ENNReal.ofReal (Real.exp (-(d * y j))) ^ k),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => (inv_pos.2 (hA d hd j)).le)]
    refine prod_congr rfl (fun j _ => ?_)
    rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (hA d hd j),
        ENNReal.ofReal_sub _ (Real.exp_nonneg _),
      ENNReal.ofReal_one]
  have hM : 0 < ∏ j, (1 - Real.exp (-(1 * y j)))⁻¹ := prod_pos fun j _ => inv_pos.2 (hA 1 one_pos j)
  have hsum : ∑ j, c * y j ≤ 2 * c / θ := by
    have hs := geom_sum_le_two_mul (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
    have hDenom : 0 < θ * (p : ℝ) ^ m := by positivity
    rw [← mul_sum]
    simp only [hy]
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ j) (m + 1), mul_div_assoc',
      div_le_div_iff₀ hDenom hθ]
    have := mul_le_mul_of_nonneg_left hs (mul_pos hc hθ).le
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hClosed 1 one_pos]; exact (ENNReal.ofReal_pos.2 hM).ne'
  · rw [hClosed 1 one_pos]; exact ENNReal.ofReal_ne_top
  · rw [hClosed c hc, hClosed 1 one_pos, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc ∏ j, (1 - Real.exp (-(c * y j)))⁻¹
        ≤ ∏ j, (Real.exp (c * y j) / c * (1 - Real.exp (-(1 * y j)))⁻¹) :=
          prod_le_prod₀ (fun j _ => (inv_pos.2 (hA c hc j)).le)
            (fun j _ => by rw [one_mul]; exact inv_one_sub_exp_mul_le hc (hy0 j))
      _ = (∏ j, Real.exp (c * y j) / c) * ∏ j, (1 - Real.exp (-(1 * y j)))⁻¹ := prod_mul_distrib
      _ ≤ Real.exp (2 * c / θ) / c ^ (m + 1) * ∏ j, (1 - Real.exp (-(1 * y j)))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ hM.le
          rw [prod_div_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 hsum) (by positivity)

end PartitionSeries

/-! ## Counting Margin from Partition Series (`P.M56745`) -/

section CountingMargin

-- Project 11 · P.M56745 · lines 8–12
private def slotTermWeight (p m : ℕ) (θ c : ℝ) (α : Fin (m + 1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * digitWeightedDegree p α / (θ * p ^ m))))

private def totalDegreeWeight (p m : ℕ) (θ : ℝ) (S : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 * (S : ℝ) / (θ * p ^ m))))

-- Project 11 · P.M56745 · lines 24–95
private lemma ncard_eq_tsum_ite {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (S : ℕ)
    (hs : {a | D a = S ∧ P a}.Finite) :
    ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) = ∑' a, if D a = S ∧ P a then 1 else 0 := by
  have hx' : ∀ x ∈ hs.toFinset, D x = S ∧ P x := fun x hx => hs.mem_toFinset.mp hx
  rw [tsum_eq_sum (f := fun a => if D a = S ∧ P a then (1 : ℝ≥0∞) else 0)
      (s := hs.toFinset) fun x hx => ite_eq_right fun h => hx (hs.mem_toFinset.mpr h),
    Set.ncard_eq_toFinset_card _ hs, Finset.sum_ite_of_true hx']
  simp

private lemma coord_le_digitWeightedDegree {p m : ℕ} (hp : 0 < p) (α : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    α j ≤ digitWeightedDegree p α :=
  calc α j ≤ p ^ (j : ℕ) * α j := Nat.le_mul_of_pos_left _ (pow_pos hp _)
    _ ≤ ∑ i : Fin (m + 1), p ^ (i : ℕ) * α i :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => p ^ (i : ℕ) * α i)
          (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    _ = digitWeightedDegree p α := rfl

private lemma finite_tuple_sum_eq (p m N S : ℕ) (hp : 0 < p) :
    {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S}.Finite := by
  refine (Fintype.piFinset fun _ : Fin N =>
    Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (S + 1)).finite_toSet.subset ?_
  intro a ha
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  refine Nat.lt_succ_of_le ?_
  calc a k j ≤ digitWeightedDegree p (a k) := coord_le_digitWeightedDegree hp _ _
    _ ≤ ∑ k, digitWeightedDegree p (a k) :=
      Finset.single_le_sum (f := fun k => digitWeightedDegree p (a k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
    _ = S := ha

private lemma prod_slotTermWeight_eq (p m N : ℕ) (θ c : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, slotTermWeight p m θ c (a k) =
      ENNReal.ofReal (Real.exp (-(c * ((∑ k, digitWeightedDegree p (a k) : ℕ) : ℝ) / (θ * p ^ m)))) := by
  have h : -(c * ((∑ k, digitWeightedDegree p (a k) : ℕ) : ℝ) / (θ * p ^ m)) =
      ∑ k, -(c * (digitWeightedDegree p (a k) : ℝ) / (θ * p ^ m)) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [h, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := fun k => Real.exp (-(c * (digitWeightedDegree p (a k) : ℝ) / (θ * p ^ m)))) fun _ _ =>
        (Real.exp_pos _).le]
  rfl

private lemma prod_slotTermWeight_one_eq (p m N : ℕ) (θ : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, slotTermWeight p m θ 1 (a k) = totalDegreeWeight p m θ (∑ k, digitWeightedDegree p (a k)) := by
  rw [prod_slotTermWeight_eq, totalDegreeWeight]

private lemma sum_range_weight_mul_ncard {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (F : γ → ℝ≥0∞)
    (e : ℕ → ℝ≥0∞) (hF : ∀ a, F a = e (D a)) (V : ℕ) (hfin : ∀ S, {a | D a = S ∧ P a}.Finite) :
    ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
      ∑' a, if D a ≤ V ∧ P a then F a else 0 := by
  calc ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
        ∑ S ∈ Finset.range (V + 1), ∑' a, if D a = S ∧ P a then F a else 0 :=
        Finset.sum_congr rfl fun S _ => by
          rw [ncard_eq_tsum_ite D P S (hfin S), ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a => ?_
          split_ifs with h
          · rw [mul_one, hF, h.1]
          · rw [mul_zero]
    _ = ∑' a, ∑ S ∈ Finset.range (V + 1), if D a = S ∧ P a then F a else 0 :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' a, if D a ≤ V ∧ P a then F a else 0 := tsum_congr fun a => by
        by_cases hP : P a
        · simp only [hP, and_true]
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_range]
        · simp [hP]

-- Project 11 · P.M56745 · lines 96–217
private lemma exp_chernoff_lower_tilt {x n d T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hd : d < n * (1 - x) * T) :
    Real.exp (-(1 * d / T)) ≤ Real.exp (x * (n * (1 - x))) * Real.exp (-((1 + x) * d / T)) := by
  have h : d / T ≤ n * (1 - x) := by
    rw [div_le_iff₀ hT]
    linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : (1 + x) * d / T = d / T + x * (d / T) := by ring
  rw [e, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h hx]

private lemma exp_chernoff_upper_tilt {x s U T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hs : U ≤ s) :
    Real.exp (-(1 * s / T)) ≤ Real.exp (-(x * U / T)) * Real.exp (-((1 - x) * s / T)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : x * U / T ≤ x * s / T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hx) hT.le
  have e : (1 - x) * s / T = s / T - x * s / T := by ring
  rw [e, one_mul]
  linarith

private lemma chernoff_lower_factor_le {x θ : ℝ} {m b : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) :
    Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) ≤
      2 / 2 ^ b := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - 5 / 8 * x ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyx : y ≤ x := by rw [hy]; nlinarith
  have hExpY : Real.exp y ≤ 1 + x := by
    have h := Real.exp_bound' (n := 3) hy0 (by linarith) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hyx 2
    have h3 : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0 hyx 3
    have h4 : x ^ 3 ≤ x ^ 2 / 16 := by nlinarith
    nlinarith [sq_nonneg x]
  have hPowY : Real.exp (((m : ℝ) + 1) * y) ≤ (1 + x) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos y).le hExpY _
  have hTheta : 2 * (1 + x) / θ ≤ 17 / 64 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he1 : Real.exp (2 * (1 + x) / θ) ≤ 2 :=
    calc Real.exp (2 * (1 + x) / θ) ≤ Real.exp (17 / 64) := Real.exp_le_exp.mpr hTheta
      _ ≤ 1 / (1 - 17 / 64) := (Real.exp_bound_div_one_sub_of_interval' (by norm_num)
          (by norm_num)).le
      _ ≤ 2 := by norm_num
  have hPow2 : (2 : ℝ) ^ b ≤ Real.exp (3 / 4 * b) := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
    norm_num at this ⊢
    linarith
  have hExpNeg : Real.exp (-(3 / 4 * b)) ≤ 1 / 2 ^ b := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hPow2
  have hsub : x * (((m : ℝ) + 1) * (1 - x)) - ((m : ℝ) + 1) * y = -(3 / 4 * b) := by
    rw [hy]
    linear_combination (-3 / 8 : ℝ) * hb
  calc Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) =
        Real.exp (2 * (1 + x) / θ) * Real.exp
            (x * (((m : ℝ) + 1) * (1 - x))) / (1 + x) ^ (m + 1) := by
        ring
    _ ≤ Real.exp (2 * (1 + x) / θ) * Real.exp (x * (((m : ℝ) + 1) * (1 - x))) /
        Real.exp (((m : ℝ) + 1) * y) := div_le_div_of_nonneg_left (by positivity)
            (Real.exp_pos _) hPowY
    _ = Real.exp (2 * (1 + x) / θ) * Real.exp (-(3 / 4 * b)) := by
        rw [mul_div_assoc, ← Real.exp_sub, hsub]
    _ ≤ 2 * (1 / 2 ^ b) := mul_le_mul he1 hExpNeg (Real.exp_pos _).le (by norm_num)
    _ = 2 / 2 ^ b := by ring

private lemma chernoff_upper_factor_le {x θ : ℝ} {m b N : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) (hb3 : 3 ≤ b) (hN : 1 ≤ N) :
    Real.exp (-(x * (N * ((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ^ N ≤ 1 / 4 := by
  have h1x : 0 < 1 - x := by linarith
  have hBase : 1 ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) := by
    have h := Real.add_one_le_exp (x / (1 - x))
    have hq : x / (1 - x) ≤ x + 16 / 15 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith
    have e : (1 - x) * (x / (1 - x) + 1) = 1 := by field_simp; ring
    calc (1 : ℝ) = (1 - x) * (x / (1 - x) + 1) := e.symm
      _ ≤ (1 - x) * Real.exp (x / (1 - x)) := mul_le_mul_of_nonneg_left h h1x.le
      _ ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) h1x.le
  have hρ : Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1) ≤
      Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
    rw [div_le_iff₀ (pow_pos h1x _)]
    have hPow : 1 ≤ (1 - x) ^ (m + 1) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
      rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
      exact one_le_pow₀ hBase
    have he : Real.exp (2 * (1 - x) / θ) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hPow (Real.exp_pos (1 / 4)).le]
  have hA : Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤ 1 / 4 :=
    calc Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
          (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤
          Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
            (Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2))) :=
          mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le
      _ = Real.exp (1 / 4 - 28 / 15 * b) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          linear_combination (-14 / 15 : ℝ) * hb
      _ ≤ Real.exp (-5) := by
          apply Real.exp_le_exp.mpr
          have : (3 : ℝ) ≤ b := by exact_mod_cast hb3
          linarith
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 5])
  have hNonneg : 0 ≤ Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (pow_pos h1x _).le)
  rw [show -(x * (N * ((m : ℝ) + 1) * (1 + 2 * x))) =
      (N : ℝ) * -(x * (((m : ℝ) + 1) * (1 + 2 * x))) by ring,
    Real.exp_nat_mul, ← mul_pow]
  exact (pow_le_of_le_one hNonneg (by linarith) (by omega)).trans hA

-- Project 11 · P.M56745 · lines 218–332
private lemma sum_mul_const_sum_comm {ι κ : Type*} (s : Finset κ) (t : Finset ι) (e : κ → ℝ≥0∞) (c : ℝ≥0∞)
    (B : ι → κ → ℝ≥0∞) :
    ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
  calc ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = ∑ S ∈ s, ∑ i ∈ t, c * (e S * B i S) :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

private lemma tsum_slot_lt_le (p m N : ℕ) (θ c L : ℝ) (K R : ℝ≥0∞) (i : Fin N)
    (hw : ∀ α : Fin (m + 1) → ℕ, (digitWeightedDegree p α : ℝ) < L →
        slotTermWeight p m θ 1 α ≤ K * slotTermWeight p m θ c α)
    (hPart : partitionSeries p m θ c ≤ R * partitionSeries p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (digitWeightedDegree p (a i) : ℝ) < L then ∏ k, slotTermWeight p m θ 1 (a k) else 0) ≤
      K * R * partitionSeries p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (digitWeightedDegree p (a i) : ℝ) < L then ∏ k, slotTermWeight p m θ 1 (a k) else 0) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ,
        K * ∏ k, (if k = i then slotTermWeight p m θ c else slotTermWeight p m θ 1) (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · calc ∏ k, slotTermWeight p m θ 1 (a k) ≤
                ∏ k, ((if k = i then K else 1) *
                  (if k = i then slotTermWeight p m θ c else slotTermWeight p m θ 1) (a k)) :=
                Finset.prod_le_prod fun k _ => by
                  split_ifs with hk
                  · subst hk
                    exact hw (a k) h
                  · rw [one_mul]
              _ = K * ∏ k, (if k = i then slotTermWeight p m θ c else slotTermWeight p m θ 1) (a k) := by
                rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i)]
          · simp
    _ = K * ∏ k, ∑' α, (if k = i then slotTermWeight p m θ c else slotTermWeight p m θ 1) α := by
        rw [ENNReal.tsum_mul_left, tsum_prod_fin]
    _ ≤ K * ∏ k : Fin N, ((if k = i then R else 1) * partitionSeries p m θ 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun k _ => ?_) (by simp)
        split_ifs
        · exact hPart
        · rw [one_mul]
          exact le_rfl
    _ = K * R * partitionSeries p m θ 1 ^ N := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma tsum_tail_gt_le (p m N V : ℕ) (θ c : ℝ) (K R : ℝ≥0∞)
    (hw : ∀ a : Fin N → Fin (m + 1) → ℕ, V < ∑ k, digitWeightedDegree p (a k) →
      ∏ k, slotTermWeight p m θ 1 (a k) ≤ K * ∏ k, slotTermWeight p m θ c (a k))
    (hPart : partitionSeries p m θ c ≤ R * partitionSeries p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, digitWeightedDegree p (a k) ≤ V ∧ True then 0 else ∏ k, slotTermWeight p m θ 1 (a k)) ≤
      K * R ^ N * partitionSeries p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, digitWeightedDegree p (a k) ≤ V ∧ True then 0 else ∏ k, slotTermWeight p m θ 1 (a k)) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ, K * ∏ k, slotTermWeight p m θ c (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · simp
          · exact hw a (by simpa using h)
    _ = K * partitionSeries p m θ c ^ N := by
        rw [ENNReal.tsum_mul_left, tsum_prod_fin N (fun _ => slotTermWeight p m θ c), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rfl
    _ ≤ K * (R * partitionSeries p m θ 1) ^ N := by gcongr
    _ = K * R ^ N * partitionSeries p m θ 1 ^ N := by rw [mul_pow, mul_assoc]

private lemma sum_range_slot_lt_le (p m N V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p) (i : Fin N)
    (hTail : ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (digitWeightedDegree p (a i) : ℝ) < L then ∏ k, slotTermWeight p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), totalDegreeWeight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
            (digitWeightedDegree p (a i) : ℝ) < L}.ncard : ℝ≥0∞) ≤
      K := by
  have h := sum_range_weight_mul_ncard (γ := Fin N → Fin (m + 1) → ℕ)
    (fun a => ∑ k : Fin N, digitWeightedDegree p (a k))
    (fun a => (digitWeightedDegree p (a i) : ℝ) < L)
    (fun a => ∏ k : Fin N, slotTermWeight p m θ 1 (a k))
    (totalDegreeWeight p m θ)
    (fun a => prod_slotTermWeight_one_eq p m N θ a) V fun S =>
        (finite_tuple_sum_eq p m N S hp).subset fun a ha => ha.1
  refine h.trans_le (le_trans (ENNReal.tsum_le_tsum fun a => ?_) hTail)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · simp
  · exact le_rfl

private lemma sum_range_all_le_of_bad_cover (p m N q V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p)
    (hcon : ∀ S ≤ V, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S}.ncard ≤
      q * ∑ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
        (digitWeightedDegree p (a i) : ℝ) < L}.ncard)
    (hTail : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (digitWeightedDegree p (a i) : ℝ) < L then ∏ k, slotTermWeight p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), totalDegreeWeight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      q * (N * K) := by
  calc ∑ S ∈ Finset.range (V + 1), totalDegreeWeight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      ∑ S ∈ Finset.range (V + 1), totalDegreeWeight p m θ S * ((q : ℝ≥0∞) * ∑ i : Fin N,
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
          (digitWeightedDegree p (a i) : ℝ) < L}.ncard : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by simp)
        have h := hcon S (Nat.lt_succ_iff.mp (Finset.mem_range.mp hS))
        simp only [and_true]
        exact_mod_cast h
    _ = q * ∑ i : Fin N, ∑ S ∈ Finset.range (V + 1), totalDegreeWeight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, digitWeightedDegree p (a k) = S ∧
          (digitWeightedDegree p (a i) : ℝ) < L}.ncard : ℝ≥0∞) := sum_mul_const_sum_comm _ _ _ _ _
    _ ≤ q * ∑ _i : Fin N, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            sum_range_slot_lt_le p m N V θ L K hp i (hTail i)) (by simp)
    _ = q * (N * K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Project 11 · P.M56745 · lines 334–464
/-- Reduction from `PartitionSeriesBoundSpec` to `CountingMarginSpec`. -/
theorem counting_margin_of_partition_series : CountingReduction := by
  intro hM p N q b X m θ hp hN hb hX hm hθ
  have hp0 : 0 < p := by omega
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hp0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ8 : (8 : ℝ) ≤ θ := by nlinarith
  have hθPos : 0 < θ := by linarith
  have hDenom : 0 < θ * (p : ℝ) ^ m := mul_pos hθPos (pow_pos hpPos m)
  have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hXne : (X : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hx0 : (0 : ℝ) < 1 / (X : ℝ) := div_pos one_pos (by linarith)
  have hx1 : (1 : ℝ) / (X : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hX16
  have hScale : ((m : ℝ) + 1) * (1 / (X : ℝ)) ^ 2 = 2 * (b : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hm
    push_cast at h
    rw [h]
    calc (X : ℝ) ^ 2 * (2 * (b : ℝ)) * (1 / (X : ℝ)) ^ 2 =
          2 * (b : ℝ) * ((X : ℝ) * (1 / (X : ℝ))) ^ 2 := by
          ring
      _ = 2 * (b : ℝ) := by rw [mul_one_div_cancel hXne, one_pow, mul_one]
  have hb3 : 3 ≤ b := by
    have hbPow : 8 ≤ 2 ^ b := le_trans (by nlinarith) hb
    by_contra h
    push Not at h
    interval_cases b <;> norm_num at hbPow
  obtain ⟨hZne0, hZneTop, -⟩ := hM p m θ 1 hp hθPos one_pos
  have hPartUpper := (hM p m θ (1 + 1 / (X : ℝ)) hp hθPos (by linarith)).2.2
  have hPartLower := (hM p m θ (1 - 1 / (X : ℝ)) hp hθPos (by linarith)).2.2
  by_contra hcon
  push Not at hcon
  set U : ℝ := (N : ℝ) * ((m : ℝ) + 1) * (1 + 2 / (X : ℝ)) * θ * (p : ℝ) ^ m with hU
  set L : ℝ := ((m : ℝ) + 1) * (1 - 1 / (X : ℝ)) * θ * (p : ℝ) ^ m with hL
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = ⌊U⌋₊ := ⟨_, rfl⟩
  obtain ⟨KL, hKL⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (1 / (X : ℝ) * (((m : ℝ) + 1) * (1 - 1 / (X : ℝ))))) :=
    ⟨_, rfl⟩
  obtain ⟨KU, hKU⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (-(1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m)))) := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 + 1 / (X : ℝ)) / θ) / (1 + 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  obtain ⟨RT, hRT⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 - 1 / (X : ℝ)) / θ) / (1 - 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  rw [← hRA] at hPartUpper
  rw [← hRT] at hPartLower
  have hSlotBound : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (digitWeightedDegree p (a i) : ℝ) < L then ∏ k, slotTermWeight p m θ 1 (a k) else 0) ≤
        KL * RA * partitionSeries p m θ 1 ^ N := by
    intro i
    refine tsum_slot_lt_le p m N θ (1 + 1 / (X : ℝ)) L KL RA i (fun α h => ?_) hPartUpper
    rw [hKL]
    unfold slotTermWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (exp_chernoff_lower_tilt hx0.le hDenom (lt_of_lt_of_eq h (by rw [hL]; ring)))
  have htail := tsum_tail_gt_le p m N V θ (1 - 1 / (X : ℝ)) KU RT (fun a h => by
      have hSumU : U ≤ ((∑ k, digitWeightedDegree p (a k) : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one U
        have h2 : (V : ℝ) + 1 ≤ ((∑ k, digitWeightedDegree p (a k) : ℕ) : ℝ) := by
          have h3 := Nat.succ_le_of_lt h
          exact_mod_cast h3
        rw [← hV] at h1
        linarith
      rw [prod_slotTermWeight_eq, prod_slotTermWeight_eq, hKU, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_chernoff_upper_tilt hx0.le hDenom hSumU)) hPartLower
  have hHead := sum_range_all_le_of_bad_cover p m N q V θ L (KL * RA * partitionSeries p m θ 1 ^ N) hp0
    (fun S hS => hcon S (by rw [hV] at hS; exact (Nat.le_floor_iff hU0).mp hS)) hSlotBound
  have hsplit : partitionSeries p m θ 1 ^ N ≤ q * (N * (KL * RA * partitionSeries p m θ 1 ^ N)) +
      KU * RT ^ N * partitionSeries p m θ 1 ^ N := by
    have hZPow : ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, slotTermWeight p m θ 1 (a k) =
        partitionSeries p m θ 1 ^ N := by
      rw [tsum_prod_fin N (fun _ => slotTermWeight p m θ 1), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rfl
    have hRangeEq := sum_range_weight_mul_ncard (fun a : Fin N → Fin (m + 1) → ℕ => ∑ k, digitWeightedDegree p (a k))
        (fun _ => True)
      (fun a => ∏ k, slotTermWeight p m θ 1 (a k)) (totalDegreeWeight p m θ)
      (prod_slotTermWeight_one_eq p m N θ) V fun S => (finite_tuple_sum_eq p m N S hp0).subset fun a ha => ha.1
    rw [← hZPow]
    calc ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, slotTermWeight p m θ 1 (a k) =
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, digitWeightedDegree p (a k) ≤ V ∧ True then ∏ k, slotTermWeight p m θ 1 (a k) else 0) +
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, digitWeightedDegree p (a k) ≤ V ∧ True then 0 else ∏ k, slotTermWeight p m θ 1 (a k)) := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun a => by split_ifs <;> simp
      _ ≤ _ := by
          rw [hZPow]
          exact add_le_add (hRangeEq.symm.le.trans hHead) htail
  have hLowerProd : KL * RA ≤ ENNReal.ofReal (2 / 2 ^ b) := by
    rw [hKL, hRA, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (chernoff_lower_factor_le hx0 hx1 hθ8 hScale)
  have hUT : 1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m) =
      1 / (X : ℝ) * (N * ((m : ℝ) + 1) * (1 + 2 * (1 / (X : ℝ)))) := by
    rw [mul_div_assoc]
    congr 1
    rw [div_eq_iff hDenom.ne', hU]
    ring
  have hUpperProd : KU * RT ^ N ≤ ENNReal.ofReal (1 / 4) := by
    have h1x : (0 : ℝ) ≤ 1 - 1 / (X : ℝ) := by linarith
    rw [hKU, hRT, ← ENNReal.ofReal_pow (div_nonneg (Real.exp_pos _).le (pow_nonneg h1x _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, hUT]
    exact ENNReal.ofReal_le_ofReal (chernoff_upper_factor_le hx0 hx1 hθ8 hScale hb3 hN)
  have hBadMass : (q : ℝ≥0∞) * N * (KL * RA) ≤ ENNReal.ofReal (1 / 4) := by
    have hbPowR : (8 : ℝ) * (q + 1) * N ≤ 2 ^ b := by exact_mod_cast hb
    calc (q : ℝ≥0∞) * N * (KL * RA) ≤ (q : ℝ≥0∞) * N * ENNReal.ofReal (2 / 2 ^ b) := by gcongr
      _ = ENNReal.ofReal (q * N * (2 / 2 ^ b)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have hq0 : (0 : ℝ) ≤ q := by positivity
          nlinarith
  have hSumLtOne : (q : ℝ≥0∞) * N * (KL * RA) + KU * RT ^ N < 1 := by
    calc (q : ℝ≥0∞) * N * (KL * RA) + KU * RT ^ N ≤
          ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add hBadMass hUpperProd
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hZPow0 : partitionSeries p m θ 1 ^ N ≠ 0 := pow_ne_zero _ hZne0
  have hZPowTop : partitionSeries p m θ 1 ^ N ≠ ⊤ := ENNReal.pow_ne_top_iff.2 (.inl hZneTop)
  have hlt := ENNReal.mul_lt_mul_right hZPow0 hZPowTop hSumLtOne
  have heq : (q : ℝ≥0∞) * (N * (KL * RA * partitionSeries p m θ 1 ^ N)) + KU * RT ^ N * partitionSeries p m
      θ 1 ^ N =
      ((q : ℝ≥0∞) * N * (KL * RA) + KU * RT ^ N) * partitionSeries p m θ 1 ^ N := by ring
  rw [mul_one, mul_comm (partitionSeries p m θ 1 ^ N), ← heq] at hlt
  exact absurd (lt_of_le_of_lt hsplit hlt) (lt_irrefl _)

end CountingMargin

end EffectiveSubspaceReading
