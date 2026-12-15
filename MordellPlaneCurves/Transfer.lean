import MordellPlaneCurves.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height Transfer and Nonnegativity Lemmas

Reading edition of project 11, `P.M10611` (lines 22–59, 194–204):
- `absoluteLogHeight_nonneg`: nonnegativity of `absoluteLogHeight`
- `log_abs_discr_nonneg`: nonnegativity of `Real.log |(discr F : ℝ)|`
- `height_transfer_mul` & `height_transfer`: algebraic transfer inequalities
  combining change-of-model height bounds with the arithmetic height bound
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Real

-- Project 11 · P.M10611 · lines 19–27
section

variable {F : Type} [Field F] [NumberField F]

/-- The normalized absolute logarithmic height is nonnegative. -/
theorem absoluteLogHeight_nonneg (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
/-- For any number field `F`, `0 ≤ Real.log |(discr F : ℝ)|`. -/
theorem log_abs_discr_nonneg : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end

-- Project 11 · P.M10611 · lines 36–59
/-- Multiplicative height-transfer inequality without an additive error term. -/
theorem height_transfer_mul {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hY0 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L))
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ hY0).trans
      (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans
      (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) :=
        hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

-- Project 11 · P.M10611 · lines 194–204
/-- Full height-transfer inequality combining multiplicative and additive bounds. -/
theorem height_transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hY0 : 0 ≤ Y) (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e')
    (hf : f + k ≤ f') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L) + B)
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := height_transfer_mul (T := T - B) (h := h - X ^ k * B) hX hH hL hY0 hY he hS
    (by linarith) (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

end MordellPlaneCurvesReading
