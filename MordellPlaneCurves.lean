import MordellPlaneCurves.Basic
import MordellPlaneCurves.Transfer
import MordellPlaneCurves.Reduction
import MordellPlaneCurves.PoleClearing
import MordellPlaneCurves.BranchLocus
import MordellPlaneCurves.ModelAssembly
import MordellPlaneCurves.FunctionFieldPlaces
import MordellPlaneCurves.DiffOpPolyApprox
import MordellPlaneCurves.FunctionFieldDivisors
import MordellPlaneCurves.FunctionFieldMorphisms
import MordellPlaneCurves.ValuationCore
import MordellPlaneCurves.DerivativeExpansion
import MordellPlaneCurves.HouseBounds
import MordellPlaneCurves.AlgRelHelpers1
import MordellPlaneCurves.AlgRelHelpers2
import MordellPlaneCurves.AlgebraicRelation
import MordellPlaneCurves.GoodElementHelpers
import MordellPlaneCurves.GoodElementReduction
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.WeightedHomogeneous
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.WronskianBounds
import MordellPlaneCurves.Arith.ResultantBounds
import MordellPlaneCurves.Arith.WittModelSpecs
import MordellPlaneCurves.Arith.WeightedBivariate
import MordellPlaneCurves.Arith.WittDepthTwo
import MordellPlaneCurves.Arith.SmoothPlaneShear
import MordellPlaneCurves.Arith.SmoothPlaneForms
import MordellPlaneCurves.Arith.SmoothPlaneHeights

/-!
# Effective Mordell for Plane Curves

Reading edition of project 11, `P.M09518` (lines 6–14), `P.M00823` (lines 25–70),
`P.M10611` (lines 22–59, 194–204), `P.M39105`, `P.M57201`, `P.M96308`, `P.M09888`,
`P.M97649`, `P.M10993`, and `Statements.MordellPlaneCurves`.

The top-level theorem `mordell_plane_curves_of_model_and_arithmetic` deduces the
public `MordellPlaneCurvesStatement` (identical to `Statements.MordellPlaneCurves.Statement`)
from `ChangeOfModelProp` and `ArithmeticHeightProp`, and `mordell_plane_curves_of_geometry_and_arithmetic`
wires in the completed change-of-model assembly (`weighted_model_of_auxiliary_results`) and
resultant-degree bound (`data_of_norm_denominator_bound`).
-/

noncomputable section

namespace MordellPlaneCurvesReading

-- Project 11 · P.M09518 · lines 6–14 · adapted
/-- Top-level reduction from `ChangeOfModelProp` and `ArithmeticHeightProp` to the
public Effective Mordell statement for plane curves `MordellPlaneCurvesStatement`. -/
theorem mordell_plane_curves_of_model_and_arithmetic
    (hModel : ChangeOfModelProp) (hArith : ArithmeticHeightProp) :
    MordellPlaneCurvesStatement := by
  intro δ K _ _ i G η hδ hG hη x y h
  have both := coordinate_height_bound_of_model_and_arithmetic hModel hArith
    _ δ K i G η rfl hδ hG hη ![x, y] h
  exact max_le (both 0) (both 1)

/-- Reduction from the remaining five geometric ingredients (`IntegralModelExistenceProp`,
`ModelRamificationProp`, `GoodElementExistenceProp`, `AlgebraicRelationProp`,
`GenusDerivativeProp`) and `ArithmeticHeightProp` to the verbatim public
`MordellPlaneCurvesStatement`, discharging `ResultantDegreeBoundProp` and
`ChangeOfModelReductionProp`. -/
theorem mordell_plane_curves_of_geometry_and_arithmetic
    (hInt : IntegralModelExistenceProp)
    (hRam : ModelRamificationProp)
    (hGood : GoodElementExistenceProp)
    (hRel : AlgebraicRelationProp)
    (hGen : GenusDerivativeProp)
    (hArith : ArithmeticHeightProp) :
    MordellPlaneCurvesStatement :=
  mordell_plane_curves_of_model_and_arithmetic
    (weighted_model_of_auxiliary_results hInt hRam hGood hRel hGen data_of_norm_denominator_bound)
    hArith

/-- Sharper reduction discharging `FunctionFieldOverPlacesProp`, `DerivativeExpansionProp`,
`DiffOpIntegralityProp`, `DiffOpPolyApproxProp`, `GoodElementReductionProp`,
`AlgebraicRelationProp`, `ResultantDegreeBoundProp`, and `ChangeOfModelReductionProp`, leaving
strictly three geometric inputs (`IntegralModelExistenceProp`, `ModelRamificationProp`,
`GenusDerivativeProp`) and `ArithmeticHeightProp` for `Statements.MordellPlaneCurves.Statement`. -/
theorem mordell_plane_curves_of_three_geometry_and_arithmetic
    (hInt : IntegralModelExistenceProp)
    (hRam : ModelRamificationProp)
    (hGen : GenusDerivativeProp)
    (hArith : ArithmeticHeightProp) :
    MordellPlaneCurvesStatement :=
  mordell_plane_curves_of_geometry_and_arithmetic hInt hRam
    (good_element_reduction
      function_field_over_places
      derivative_expansion
      (pole_clearing_of_local_derivative derivative_expansion)
      hRam
      diff_op_poly_approx)
    algebraic_relation hGen hArith

end MordellPlaneCurvesReading
