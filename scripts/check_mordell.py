"""Build and audit MordellPlaneCurves, optionally comparing original project 11 declarations."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "absoluteLogHeight_nonneg",
    "log_abs_discr_nonneg",
    "height_transfer_mul",
    "height_transfer",
    "coordinate_height_bound_of_model_and_arithmetic",
    "pole_clearing_of_local_derivative",
    "weighted_model_of_auxiliary_results",
    "data_of_norm_denominator_bound",
    "function_field_over_places",
    "diff_op_poly_approx",
    "derivative_expansion",
    "algebraic_relation",
    "good_element_reduction",
    "Arith.homogenize_dvd_of_dvd_dehomogenize",
    "Arith.nat_degree_gcd_dehomogenize_add_lt",
    "Arith.differential_equation_of_product",
    "Arith.le_natDegree_gcd_add_sylvester_rank",
    "Arith.integral_house_norm_le_of_log_bound",
    "Arith.house_det_le",
    "Arith.dvd_algebraNorm",
    "Arith.isWeightedHomogeneous_pderiv",
    "Arith.exists_weighted_homogeneous_coeffs",
    "Arith.exists_homogeneous_pow_decomposition",
    "Arith.witt_add_carry_is_homogeneous",
    "Arith.pderiv_one_witt_add_carry",
    "Arith.resultantNorm_isHomogeneous",
    "Arith.wronskian_and_syzygy_rank_dichotomy",
    "Arith.dvd_sub_const_mul_derivative",
    "Arith.irreducible_map_superellipticForm",
    "Arith.totalDegree_eq_zero_of_dvd_superelliptic_resultants",
    "Arith.weightedDegCalculus_holds",
    "Arith.weightedDegFactor_holds",
    "Arith.jacobianBracket_nonvanishing",
    "Arith.wittLiftCongruence_one",
    "Arith.absoluteLogHeight_ratio_le_or_exists_shear_root",
    "Arith.irreducible_liftBivariateForm_normalizedShear",
    "Arith.bivariatePolyHeight_normalizedShear_le",
    "mordell_plane_curves_of_model_and_arithmetic",
    "mordell_plane_curves_of_geometry_and_arithmetic",
    "mordell_plane_curves_of_three_geometry_and_arithmetic",
]

AUDIT = (
    "section\n"
    "open MordellPlaneCurvesReading\n\n"
    "run_cmd do\n"
    "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n"
    "  for decl in ["
    + ", ".join(f"``MordellPlaneCurvesReading.{name}" for name in THEOREMS)
    + "] do\n"
    "    let axioms ← Lean.collectAxioms decl\n"
    "    let unexpected := axioms.filter fun ax => !allowed.contains ax\n"
    "    unless unexpected.isEmpty do\n"
    '      throwError "{decl} depends on unexpected axioms {unexpected}"\n'
    '    Lean.logInfo m!"{decl} uses {axioms}"\n'
    "end\n"
)

DEFINITION_RFL_CHECKS = """
section
open MordellPlaneCurvesReading

-- Statements.MordellPlaneCurves, P.M71087, P.M10993 definitions
example : @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @absoluteLogHeight := rfl
example : @w351061.ht = @absoluteLogHeight := rfl
example : MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = AlgebraicNumbers := rfl
example : w439130.w845435.w340002 = AlgebraicNumbers := rfl
example : @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @Place := rfl
example : @w439130.w845435.w877358 = @Place := rfl
example : @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @Genus := rfl
example : @w439130.w845435.w541206 = @Genus := rfl
example : @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @HasLargeHeight := rfl
example : @w439130.w845435.w650212 = @HasLargeHeight := rfl
example : w439130.w845435.w363232 = PlaneCurveHeightBound := rfl
example : MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le =
    MordellPlaneCurvesStatement := rfl
example : MordellPlaneCurves.Statement = MordellPlaneCurvesStatement := rfl

-- P.M40876, P.M97649, P.M92723 definitions
example : @w439130.D.w387038 = @BivariatePoly := rfl
example : @w439130.D.w042895 = @IsBivariateForm := rfl
example : @w439130.D.v163401 = @resultantNorm := rfl
example : @w439130.D.w269440 = @pderivPoly := rfl
example : @w439130.D.w900527 = @diffForm := rfl
example : @w439130.D.v999155 = @ModelData := rfl
example : @w439130.D.v088786 = @mvPolyHeight := rfl
example : @w439130.D.v152075 = @bivariatePolyHeight := rfl
example : @w439130.D.v074802 = @polyHeight := rfl
example : @w439130.v849713.w371349 = @ArithmeticHeightBound := rfl
example : w439130.w180618.v406768 = ArithmeticHeightProp := rfl
example : w439130.w180618.w209440 = CoordinateHeightBoundProp := rfl

-- P.M39105 definitions
example : @w403962.w578840.w569116 = @CurveModel := rfl
example : @w403962.w578840.w569116.v838020 = @CurveModel.deg := rfl
example : @w403962.w578840.w569116.Over = @CurveModel.Over := rfl
example : @w403962.w578840.w569116.w166974 = @CurveModel.unramifiedAtInf := rfl
example : @w403962.w578840.w569116.w332782 = @CurveModel.GoodDifferentialElement := rfl
example : @w403962.w578840.w569116.v407508 = @CurveModel.diffOp := rfl
example : @w403962.w578840.v686540 = @polyHeightBound := rfl
example : @w403962.w578840.v080867 = @evalModel := rfl
example : @w403962.w578840.v827334 = @IntegralModel := rfl
example : @w403962.w578840.v827334.w597018 = @IntegralModel.IsModel := rfl
example : w403962.w578840.w993289 = FunctionFieldOverPlacesProp := rfl
example : w403962.w578840.w626652 = DerivativeExpansionProp := rfl
example : w403962.w578840.w228358 = DiffOpIntegralityProp := rfl
example : w403962.w578840.w309656 = DiffOpSpecProp := rfl
example : w403962.w578840.w970938 = ModelRamificationProp := rfl
example : w403962.w578840.v269328 = GenusDerivativeProp := rfl
example : w403962.w578840.w462383 = ResultantDegreeBoundProp := rfl
example : w403962.w578840.w016441 = IntegralModelExistenceProp := rfl
example : w403962.w578840.w259900 = DiffOpPolyApproxProp := rfl
example : w403962.w578840.w768806 = GoodElementExistenceProp := rfl
example : w403962.w578840.w002584 = GoodElementReductionProp := rfl
example : w403962.w578840.w154517 = AlgebraicRelationProp := rfl
example : w403962.w578840.w632277 = ChangeOfModelProp := rfl
example : w403962.w578840.w809937 = ChangeOfModelReductionProp := rfl

-- P.M10611 transfer helper type matches
example : (type_of% @w403962.w180618.w552000) = (type_of% @absoluteLogHeight_nonneg) := rfl
example : (type_of% @w403962.w180618.w564298) = (type_of% @log_abs_discr_nonneg) := rfl
example : (type_of% @w403962.w180618.w222861) = (type_of% @height_transfer_mul) := rfl
example : (type_of% @w403962.w180618.transfer) = (type_of% @height_transfer) := rfl

-- Top-level reductions target the exact original specifications & Statements.MordellPlaneCurves.Statement
example (hModel : w403962.w578840.w632277) (hArith : w439130.w180618.v406768) :
    w439130.w180618.w209440 :=
  coordinate_height_bound_of_model_and_arithmetic hModel hArith

example (hModel : w403962.w578840.w632277) (hArith : w439130.w180618.v406768) :
    MordellPlaneCurves.Statement :=
  mordell_plane_curves_of_model_and_arithmetic hModel hArith

example : w403962.w578840.w309656 := pole_clearing_of_local_derivative
example : w403962.w578840.w462383 := data_of_norm_denominator_bound
example : w403962.w578840.w809937 := weighted_model_of_auxiliary_results
example : w403962.w578840.w993289 := function_field_over_places
example : w403962.w578840.w259900 := diff_op_poly_approx
example : w403962.w578840.w626652 := derivative_expansion
example : w403962.w578840.w154517 := algebraic_relation
example : w403962.w578840.w002584 := good_element_reduction

example : w403962.w180618.m09518Statement = MordellPlaneCurves.Statement := rfl

end
"""

PAIRS = [
    ("MordellPlaneCurves.AbcStatement.absoluteLogHeight", "MordellPlaneCurvesReading.absoluteLogHeight"),
    ("w351061.ht", "MordellPlaneCurvesReading.absoluteLogHeight"),
    ("MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers", "MordellPlaneCurvesReading.AlgebraicNumbers"),
    ("w439130.w845435.w340002", "MordellPlaneCurvesReading.AlgebraicNumbers"),
    ("MordellPlaneCurves.Arithmetic.PlaneModel.Place", "MordellPlaneCurvesReading.Place"),
    ("w439130.w845435.w877358", "MordellPlaneCurvesReading.Place"),
    ("MordellPlaneCurves.Arithmetic.PlaneModel.Genus", "MordellPlaneCurvesReading.Genus"),
    ("w439130.w845435.w541206", "MordellPlaneCurvesReading.Genus"),
    ("MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight", "MordellPlaneCurvesReading.HasLargeHeight"),
    ("w439130.w845435.w650212", "MordellPlaneCurvesReading.HasLargeHeight"),
    ("w439130.w845435.w363232", "MordellPlaneCurvesReading.PlaneCurveHeightBound"),
    ("MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le",
     "MordellPlaneCurvesReading.MordellPlaneCurvesStatement"),
    ("MordellPlaneCurves.Statement", "MordellPlaneCurvesReading.MordellPlaneCurvesStatement"),
    ("w439130.D.w387038", "MordellPlaneCurvesReading.BivariatePoly"),
    ("w439130.D.w042895", "MordellPlaneCurvesReading.IsBivariateForm"),
    ("w439130.D.v163401", "MordellPlaneCurvesReading.resultantNorm"),
    ("w439130.D.w269440", "MordellPlaneCurvesReading.pderivPoly"),
    ("w439130.D.w900527", "MordellPlaneCurvesReading.diffForm"),
    ("w439130.D.v999155", "MordellPlaneCurvesReading.ModelData"),
    ("w439130.D.v088786", "MordellPlaneCurvesReading.mvPolyHeight"),
    ("w439130.D.v152075", "MordellPlaneCurvesReading.bivariatePolyHeight"),
    ("w439130.D.v074802", "MordellPlaneCurvesReading.polyHeight"),
    ("w439130.v849713.w371349", "MordellPlaneCurvesReading.ArithmeticHeightBound"),
    ("w439130.w180618.v406768", "MordellPlaneCurvesReading.ArithmeticHeightProp"),
    ("w439130.w180618.w209440", "MordellPlaneCurvesReading.CoordinateHeightBoundProp"),
    ("w403962.w578840.w569116", "MordellPlaneCurvesReading.CurveModel"),
    ("w403962.w578840.w569116.v838020", "MordellPlaneCurvesReading.CurveModel.deg"),
    ("w403962.w578840.w569116.Over", "MordellPlaneCurvesReading.CurveModel.Over"),
    ("w403962.w578840.w569116.w166974", "MordellPlaneCurvesReading.CurveModel.unramifiedAtInf"),
    ("w403962.w578840.w569116.w332782", "MordellPlaneCurvesReading.CurveModel.GoodDifferentialElement"),
    ("w403962.w578840.w569116.v407508", "MordellPlaneCurvesReading.CurveModel.diffOp"),
    ("w403962.w578840.v686540", "MordellPlaneCurvesReading.polyHeightBound"),
    ("w403962.w578840.v080867", "MordellPlaneCurvesReading.evalModel"),
    ("w403962.w578840.v827334", "MordellPlaneCurvesReading.IntegralModel"),
    ("w403962.w578840.v827334.w597018", "MordellPlaneCurvesReading.IntegralModel.IsModel"),
    ("w403962.w578840.w993289", "MordellPlaneCurvesReading.FunctionFieldOverPlacesProp"),
    ("w403962.w578840.w626652", "MordellPlaneCurvesReading.DerivativeExpansionProp"),
    ("w403962.w578840.w228358", "MordellPlaneCurvesReading.DiffOpIntegralityProp"),
    ("w403962.w578840.w309656", "MordellPlaneCurvesReading.DiffOpSpecProp"),
    ("w403962.w578840.w970938", "MordellPlaneCurvesReading.ModelRamificationProp"),
    ("w403962.w578840.v269328", "MordellPlaneCurvesReading.GenusDerivativeProp"),
    ("w403962.w578840.w462383", "MordellPlaneCurvesReading.ResultantDegreeBoundProp"),
    ("w403962.w578840.w016441", "MordellPlaneCurvesReading.IntegralModelExistenceProp"),
    ("w403962.w578840.w259900", "MordellPlaneCurvesReading.DiffOpPolyApproxProp"),
    ("w403962.w578840.w768806", "MordellPlaneCurvesReading.GoodElementExistenceProp"),
    ("w403962.w578840.w002584", "MordellPlaneCurvesReading.GoodElementReductionProp"),
    ("w403962.w578840.w154517", "MordellPlaneCurvesReading.AlgebraicRelationProp"),
    ("w403962.w578840.w632277", "MordellPlaneCurvesReading.ChangeOfModelProp"),
    ("w403962.w578840.w809937", "MordellPlaneCurvesReading.ChangeOfModelReductionProp"),
    ("w403962.w180618.w552000", "MordellPlaneCurvesReading.absoluteLogHeight_nonneg"),
    ("w403962.w180618.w564298", "MordellPlaneCurvesReading.log_abs_discr_nonneg"),
    ("w403962.w180618.w222861", "MordellPlaneCurvesReading.height_transfer_mul"),
    ("w403962.w180618.transfer", "MordellPlaneCurvesReading.height_transfer"),
    ("w403962.w180618.m09518Statement", "MordellPlaneCurvesReading.MordellPlaneCurvesStatement"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let names : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in names do
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    let ty := reading.type.instantiateLevelParams reading.levelParams params
    unless ← isDefEq source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {names.size} declaration types and {definitions} definitions"
"""


@cache
def project_sources(directory):
    """Load project 11 once, with one sequential pass over the archives."""
    rows = (row for row in inventory.indexed_rows() if row["project"] == "project-11")
    return {row["module"]: source for row, source in inventory.verified_sources(directory, rows)}


@cache
def read_source(directory, module):
    try:
        return project_sources(directory)[module].decode("utf-8")
    except KeyError:
        raise SystemExit(f"Unknown module project-11 {module}") from None


def original(directory, module, *ranges):
    """Select inclusive source lines."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def strip_imports(text):
    return re.sub(r"^(?:import [\w.]+\n)+", "", text, flags=re.M)


def normalize_ws(text):
    return re.sub(r"\s+", " ", text).strip()


def verify_structures(directory):
    """Verify that the four shared structures match project 11 up to identifier renaming."""
    basic_text = (ROOT / "MordellPlaneCurves/Basic.lean").read_text(encoding="utf-8")

    # 1. IsBivariateForm = P.M40876 w042895
    s1 = original(directory, "P.M40876", (13, 16))
    s1 = s1.replace("w042895", "IsBivariateForm").replace("w387038", "BivariatePoly")
    if normalize_ws(s1) not in normalize_ws(basic_text):
        raise SystemExit("IsBivariateForm structure differs from P.M40876 w042895")

    # 2. ModelData = P.M40876 v999155
    s2 = original(directory, "P.M40876", (26, 32))
    s2 = (
        s2.replace("v999155", "ModelData")
        .replace("w042895", "IsBivariateForm")
        .replace("w387038", "BivariatePoly")
        .replace("w605702", "lamHom")
        .replace("w403806", "irred")
        .replace("v163401", "resultantNorm")
        .replace("w900527", "diffForm")
    )
    if normalize_ws(s2) not in normalize_ws(basic_text):
        raise SystemExit("ModelData structure differs from P.M40876 v999155")

    # 3. CurveModel = P.M39105 w569116
    s3 = original(directory, "P.M39105", (9, 14))
    s3 = (
        s3.replace("w569116", "CurveModel")
        .replace("w340002", "AlgebraicNumbers")
        .replace("w503969", "dtEqOne")
    )
    if normalize_ws(s3) not in normalize_ws(basic_text):
        raise SystemExit("CurveModel structure differs from P.M39105 w569116")

    # 4. IntegralModel = P.M39105 v827334
    if original(directory, "P.M39105", (40, 40)).strip() != "variable (K) in":
        raise SystemExit("Expected `variable (K) in` before P.M39105 v827334")
    s4 = original(directory, "P.M39105", (41, 54))
    s4 = (
        s4.replace("v827334", "IntegralModel")
        .replace("w096180", "derivDiv")
        .replace("v686540", "polyHeightBound")
        .replace("C Δ", "Polynomial.C Δ")
        .replace("C R", "Polynomial.C R")
    )
    if normalize_ws(s4) not in normalize_ws(basic_text):
        raise SystemExit("IntegralModel structure differs from P.M39105 v827334")


def comparisons(directory):
    """Replay original project-11 MordellPlaneCurves declarations and compare with MordellPlaneCurvesReading."""
    verify_structures(directory)

    m71087 = strip_imports(original(directory, "P.M71087")) + "\nend\n"
    m10993 = strip_imports(original(directory, "P.M10993")) + "\nend\n"

    # P.M40876: share structures IsBivariateForm (= w042895) and ModelData (= v999155)
    m40876_parts = [
        original(directory, "P.M40876", (4, 12)),
        "abbrev w042895 (a N : ℕ) (G : (w387038 F)[X]) : Prop := "
        "MordellPlaneCurvesReading.IsBivariateForm a N G\n",
        original(directory, "P.M40876", (18, 25)),
        "abbrev v999155 (a N : ℕ) (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : Prop := "
        "MordellPlaneCurvesReading.ModelData a N G α β lam\n",
        original(directory, "P.M40876", (34, 85)),
        "\nend\n",
    ]
    m40876 = "".join(m40876_parts)

    m97649 = strip_imports(original(directory, "P.M97649")) + "\nend\n"
    m92723 = strip_imports(original(directory, "P.M92723")) + "\nend\n"

    # P.M39105: share structures CurveModel (= w569116) and IntegralModel (= v827334).
    # Expand dot-notation on defs of w569116 / v827334 so Lean resolves them via the alias namespace.
    m39105_body = "".join([
        original(directory, "P.M39105", (4, 8)),
        "abbrev w569116 (Ω : Type) [Field Ω] [Algebra w340002 Ω] :=\n"
        "  MordellPlaneCurvesReading.CurveModel Ω\n",
        original(directory, "P.M39105", (16, 39)),
        "variable (K) in\n"
        "abbrev v827334 (δ : ℕ) (Λ : ℝ) :=\n"
        "  MordellPlaneCurvesReading.IntegralModel K δ Λ\n",
        original(directory, "P.M39105", (56, 156)),
        "\nend\n",
    ])
    for fn in ("v838020", "Over", "w166974", "w332782", "v407508"):
        m39105_body = re.sub(rf"\bC\.{fn}\b", f"(w569116.{fn} C)", m39105_body)
    m39105_body = re.sub(r"\bM\.w597018\b", "(v827334.w597018 M)", m39105_body)

    # P.M10611 transfer helpers (lines 19-28, 34-59, 194-206)
    m10611_transfer = "\n".join([
        "noncomputable section",
        "namespace w403962.w180618",
        "open w439130 w439130.w180618",
        "open _root_.NumberField Polynomial D",
        original(directory, "P.M10611", (19, 28), (34, 59), (194, 206)),
        "end w403962.w180618",
        "end",
    ])

    # P.M09518 statement (lines 6-12)
    m09518_stmt_lines = original(directory, "P.M09518", (6, 12)).strip()
    assert m09518_stmt_lines.startswith("theorem w921537 ")
    assert m09518_stmt_lines.endswith(":=")
    m09518_body = m09518_stmt_lines.removeprefix("theorem w921537 ").removesuffix(":=").strip()
    idx = m09518_body.rfind(") :")
    assert idx != -1
    m09518_prop = m09518_body[:idx + 1] + "," + m09518_body[idx + 3:]
    m09518_stmt = "\n".join([
        "section",
        "set_option linter.unusedVariables false",
        "namespace w403962.w180618",
        "open NumberField Module w439130 _root_.w351061",
        f"def m09518Statement : Prop := ∀ {m09518_prop}",
        "end w403962.w180618",
        "end",
    ])

    stmt = "section\n" + strip_imports(original(directory, "Statements.MordellPlaneCurves")) + "\nend\n"
    pair_literals = ",\n    ".join(f"(`{a}, `{b})" for a, b in PAIRS)
    return "\n".join([
        m71087,
        m10993,
        m40876,
        m97649,
        m92723,
        m39105_body,
        m10611_transfer,
        m09518_stmt,
        stmt,
        DEFINITION_RFL_CHECKS,
        CHECK_PAIRS.replace("PAIRS", pair_literals),
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    imports = "import MordellPlaneCurves\nimport Lean.Util.CollectAxioms\n"
    if args.directory:
        imports += "import Mathlib.Computability.Partrec\n"
    code = imports + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "MordellPlaneCurves"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        print("Replayed Statements.MordellPlaneCurves, P.M71087, P.M10993, P.M40876, P.M97649, "
              "P.M92723, P.M39105, P.M10611 (transfer helpers), and P.M09518 (statement) and "
              "verified all listed MordellPlaneCurves declarations match project 11.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
