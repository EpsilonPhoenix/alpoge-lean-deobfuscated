import MordellPlaneCurves.Basic
import MordellPlaneCurves.ValuationCore

/-!
# Local derivative expansion at places of a function field

Standalone translation of project 11 `P.M70179` (lines 1–94).
Proves `MordellPlaneCurvesReading.derivative_expansion : DerivativeExpansionProp`
(`w389273 : w626652`) using normalized uniformizer derivations from `ValuationCore`.
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M70179 · lines 7–13
private theorem mul_derivation_zpow {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Derivation AlgebraicNumbers Ω Ω) {z : Ω} (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) :
    z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

-- Project 11 · P.M70179 · lines 15–24
private theorem weighted_derivative_zpow_cancel {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Derivation AlgebraicNumbers Ω Ω) {z : Ω} (hz : z ≠ 0) (hD : D z = 1)
    (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := mul_derivation_zpow D hz hD n
  have h2 := mul_derivation_zpow D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

-- Project 11 · P.M70179 · lines 26–91
/-- Local expansion of the curve-model derivation `C.d` at a place `v` over `t = b`. -/
theorem derivative_expansion : DerivativeExpansionProp := by
  intro Ω _ _ C v b e j w hwSpec hw
  have : FunctionField.HasParameter AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : FunctionField.Place AlgebraicNumbers Ω := v
  have hPv : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := FunctionField.dualDerivation AlgebraicNumbers z
  have hzs := FunctionField.uniformizer_is_separating P
  have hDz : D z = 1 := FunctionField.deriv_self_of_separating hzs
  have hzNe : z ≠ 0 := P.uniformizer_spec.2.2
  have hvz : v.1 z = exp (-1 : ℤ) := P.uniformizer_spec.1
  have hValZPow : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, hvz, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap AlgebraicNumbers Ω b with hxDef
  set c := C.d z
  have hDerivEq : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [FunctionField.derivation_eq_smul_normalized hzs C.d]
    rfl
  have hDxEq : D x = D C.t := by
    rw [hxDef, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [hDxEq, ← hDerivEq, C.dtEqOne]
  have hvx : v.1 x = exp (-(e : ℤ)) := hwSpec.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have hOrdX : P.ord x = e := by
    rw [FunctionField.Place.ord, hPv, hvx, log_exp, neg_neg]
  have hn : ((P.ord x : ℤ) : AlgebraicNumbers) ≠ 0 := by
    rw [hOrdX]; exact_mod_cast hwSpec.1.ne'
  obtain ⟨hxVanish, hPlace⟩ := FunctionField.deriv_order_eq_order_sub_one P hx0 hn
  have hValDx : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← hPv, P.val_eq_exp_neg_ord hxVanish, hPlace, hOrdX, neg_sub]
  obtain ⟨w₁, hw1Val, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, hValZPow, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ hzNe, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, hx1Val, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, hValZPow, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ hzNe, neg_add_cancel, zpow_zero, mul_one]
  have hDw1Le : v.1 (D w₁) ≤ 1 := FunctionField.uniformizer_deriv_preserves_integral P hw1Val.le
  have hDx1Le : v.1 (D x₁) ≤ 1 := FunctionField.uniformizer_deriv_preserves_integral P hx1Val.le
  set E := (e : Ω) * x * D w - j * w * D x with hEEq
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := weighted_derivative_zpow_cancel D hzNe hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [hEEq, hww, hxx, this]
  have hValELe : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, hValZPow, hValZPow, ← exp_add,
      show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, hx1Val, mul_one, ← map_natCast (algebraMap AlgebraicNumbers Ω)]
      exact mul_le_one' (FunctionField.valuation_constant_le_one P _) hDw1Le
    · rw [map_mul, map_mul, hw1Val, mul_one, ← map_intCast (algebraMap AlgebraicNumbers Ω)]
      exact mul_le_one' (FunctionField.valuation_constant_le_one P _) hDx1Le
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [hDerivEq, hEEq]
    linear_combination (↑e * x * D w) * hc
  have hScaledValuationLe :
      v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← hValDx, ← map_mul, hgoal]
    exact hValELe
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans hScaledValuationLe
  rw [← exp_add, exp_le_exp] at this
  omega

end MordellPlaneCurvesReading
