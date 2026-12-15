"""Build and audit EffectiveSubspace, optionally comparing original project 11 declarations."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "geom_sum_witt_helper",
    "sub_teichmuller_coeff_zero",
    "neg_coeff_zero",
    "exists_verschiebung_of_coeff_zero",
    "pow_eq_iterate_verschiebung",
    "pow_coeff_eq_zero_of_lt",
    "sub_coeff_eq_of_lt",
    "witt_pseudo_inv_spec",
    "partition_series_bound",
    "counting_margin_of_partition_series",
    "auxiliary_of_counting_margin",
    "power_series_of_witt_truncation",
    "add_pow_truncate_identity",
    "witt_power_truncation_spec",
    "relativeLogHeight_pos",
    "subspace_core_of_specs",
    "effective_subspace_of_core",
    "auxUnitPower_le_auxTotalShiftBound",
    "volumeFilteredExcessReduction",
    "volumeFilteredNormalized_of_unitForm_specs",
    "volumeFilteredNormalizedReduction",
]

AUDIT = (
    "section\n"
    "open EffectiveSubspaceReading\n\n"
    "run_cmd do\n"
    "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n"
    "  for decl in ["
    + ", ".join(f"``EffectiveSubspaceReading.{name}" for name in THEOREMS)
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
open EffectiveSubspaceReading

-- Statements.EffectiveSubspace and P.M47247 / P.M55144 definitions
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @infiniteNorm := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @finiteNorm := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @relativeLogHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @affineHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @formHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @listHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @leftHandSide := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @Frames := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @singleBound := rfl
example : EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound =
    EffectiveSubspaceStatement := rfl
example : EffectiveSubspace.Statement = EffectiveSubspaceStatement := rfl

example : @w439130.v447140.v804606.w467041 = @infiniteNorm := rfl
example : @w439130.v447140.v804606.w369295 = @finiteNorm := rfl
example : @w439130.v447140.v804606.w126728 = @relativeLogHeight := rfl
example : @w439130.v447140.v804606.v818239 = @affineHeight := rfl
example : @w439130.v447140.v804606.w819823 = @formHeight := rfl
example : @w439130.v447140.v804606.w224273 = @listHeight := rfl
example : @w439130.v447140.v804606.w285502 = @placeNormProduct := rfl
example : @w439130.v447140.v804606.v674267 = @subspaceOverhead := rfl
example : @w439130.v447140.v804606.lhs = @leftHandSide := rfl
example : @w439130.v447140.v804606.v249888 = @Frames := rfl
example : @w439130.v447140.v804606.w311950 = @singleBound := rfl
example : w439130.v447140.v804606.w937552 = SubspaceCoreBound := rfl

-- Top-level reductions target exact original specs and Statements.EffectiveSubspace.Statement
example : w403962.w560503.m50883Statement = EffectiveSubspace.Statement := rfl

example (hCore : w403962.w560503.w338905.w722405 →
    w403962.w560503.w338905.w185718 → w439130.v447140.v804606.w937552) :
    w439130.v447140.v804606.w937552 :=
  subspace_core_of_specs hCore

example (hCore : w403962.w560503.w338905.w722405 →
    w403962.w560503.w338905.w185718 → w439130.v447140.v804606.w937552) :
    EffectiveSubspace.Statement :=
  effective_subspace_of_core hCore

-- All 6 proved component theorems match original project 11 specifications
example : w403962.w560503.w944449 := witt_pseudo_inv_spec
example : w403962.w560503.w551268 := witt_power_truncation_spec
example : w403962.w560503.w338905.w340040 := partition_series_bound
example : w403962.w560503.w338905.w889990 := counting_margin_of_partition_series
example : w403962.w560503.w338905.w898942 := auxiliary_of_counting_margin
example : w403962.w560503.w338905.w044932 := power_series_of_witt_truncation

end
"""

PAIRS = [
    # Statements.EffectiveSubspace
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm", "EffectiveSubspaceReading.infiniteNorm"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm", "EffectiveSubspaceReading.finiteNorm"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight", "EffectiveSubspaceReading.relativeLogHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight", "EffectiveSubspaceReading.affineHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight", "EffectiveSubspaceReading.formHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight", "EffectiveSubspaceReading.listHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide", "EffectiveSubspaceReading.leftHandSide"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.Frames", "EffectiveSubspaceReading.Frames"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound", "EffectiveSubspaceReading.singleBound"),
    ("EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound",
     "EffectiveSubspaceReading.EffectiveSubspaceStatement"),
    ("EffectiveSubspace.Statement", "EffectiveSubspaceReading.EffectiveSubspaceStatement"),
    # P.M47247 & P.M55144
    ("w439130.v447140.v804606.w467041", "EffectiveSubspaceReading.infiniteNorm"),
    ("w439130.v447140.v804606.w369295", "EffectiveSubspaceReading.finiteNorm"),
    ("w439130.v447140.v804606.w126728", "EffectiveSubspaceReading.relativeLogHeight"),
    ("w439130.v447140.v804606.v818239", "EffectiveSubspaceReading.affineHeight"),
    ("w439130.v447140.v804606.w819823", "EffectiveSubspaceReading.formHeight"),
    ("w439130.v447140.v804606.w224273", "EffectiveSubspaceReading.listHeight"),
    ("w439130.v447140.v804606.w285502", "EffectiveSubspaceReading.placeNormProduct"),
    ("w439130.v447140.v804606.v674267", "EffectiveSubspaceReading.subspaceOverhead"),
    ("w439130.v447140.v804606.lhs", "EffectiveSubspaceReading.leftHandSide"),
    ("w439130.v447140.v804606.v249888", "EffectiveSubspaceReading.Frames"),
    ("w439130.v447140.v804606.w465868", "EffectiveSubspaceReading.SubspaceBoundAt"),
    ("w439130.v447140.v804606.w981469", "EffectiveSubspaceReading.SubspaceExistentialBound"),
    ("w439130.v447140.v804606.w609771", "EffectiveSubspaceReading.SubspaceExplicitBound"),
    ("w439130.v447140.v804606.w244157", "EffectiveSubspaceReading.SubspaceComputableBound"),
    ("w439130.v447140.v804606.w487686", "EffectiveSubspaceReading.SubspaceDecoupledBoundAt"),
    ("w439130.v447140.v804606.w546890", "EffectiveSubspaceReading.SubspaceDecoupledExistentialBound"),
    ("w439130.v447140.v804606.w824932", "EffectiveSubspaceReading.SubspaceDecoupledBound"),
    ("w439130.v447140.v804606.w405231", "EffectiveSubspaceReading.SubspaceDecoupledComputableBound"),
    ("w439130.v447140.v804606.w311950", "EffectiveSubspaceReading.singleBound"),
    ("w439130.v447140.v804606.w937552", "EffectiveSubspaceReading.SubspaceCoreBound"),
    ("w439130.v447140.v804606.w646365", "EffectiveSubspaceReading.intSupNorm"),
    ("w439130.v447140.v804606.w682728", "EffectiveSubspaceReading.archimedeanOverhead"),
    ("w439130.v447140.v804606.w028134", "EffectiveSubspaceReading.ArchimedeanSubspaceBoundAt"),
    ("w439130.v447140.v804606.w835405", "EffectiveSubspaceReading.ArchimedeanExistentialBound"),
    ("w439130.v447140.v804606.w243343", "EffectiveSubspaceReading.ArchimedeanExplicitBound"),
    ("w439130.v447140.v804606.w780551", "EffectiveSubspaceReading.ArchimedeanComputableBound"),
    # P.M51821
    ("w439130.v447140.v804606.w715702", "EffectiveSubspaceReading.matrixEntryHouse"),
    ("w439130.v447140.v804606.w577833", "EffectiveSubspaceReading.evalIntegralForm"),
    ("w439130.v447140.v804606.w386711", "EffectiveSubspaceReading.integralFrameOverhead"),
    ("w439130.v447140.v804606.w155753", "EffectiveSubspaceReading.IntegralOrthogonalVectorBound"),
    ("w439130.v447140.v804606.w908331", "EffectiveSubspaceReading.singleMatrixOverhead"),
    ("w439130.v447140.v804606.w382396", "EffectiveSubspaceReading.RationalOrthogonalVectorBound"),
    # P.M45749
    ("w403962.w560503.w295913", "EffectiveSubspaceReading.ElimVar"),
    ("w403962.w560503.w295913.y", "EffectiveSubspaceReading.ElimVar.y"),
    ("w403962.w560503.w295913.f670928", "EffectiveSubspaceReading.ElimVar.scale"),
    ("w403962.w560503.w295913.n", "EffectiveSubspaceReading.ElimVar.scaledCoord"),
    ("w403962.w560503.w295913.n'", "EffectiveSubspaceReading.ElimVar.scaledScalar"),
    ("w403962.w560503.w295913.u", "EffectiveSubspaceReading.ElimVar.unitDenom"),
    ("w403962.w560503.w295913.y'", "EffectiveSubspaceReading.ElimVar.unitCoord"),
    ("w403962.w560503.w295913.A", "EffectiveSubspaceReading.ElimVar.coprimeCoeff"),
    ("w403962.w560503.w295913.v122109", "EffectiveSubspaceReading.ElimVar.aux"),
    ("w403962.w560503.w295913.w456816", "EffectiveSubspaceReading.ElimVar.baseScale"),
    ("w403962.w560503.w295913.v034202", "EffectiveSubspaceReading.ElimVar.powScale"),
    ("w403962.w560503.w295913.v054334", "EffectiveSubspaceReading.ElimVar.prodScale"),
    ("w403962.w560503.w295913.a", "EffectiveSubspaceReading.ElimVar.detOne"),
    ("w403962.w560503.w295913.v337716", "EffectiveSubspaceReading.ElimVar.detTwo"),
    ("w403962.w560503.w295913.g", "EffectiveSubspaceReading.ElimVar.gcdVal"),
    ("w403962.w560503.w295913.v356608", "EffectiveSubspaceReading.ElimVar.bezoutOne"),
    ("w403962.w560503.w295913.v356603", "EffectiveSubspaceReading.ElimVar.bezoutTwo"),
    ("w403962.w560503.w291855", "EffectiveSubspaceReading.ElimEqIdx"),
    ("w403962.w560503.w539149", "EffectiveSubspaceReading.skipIndex"),
    ("w403962.w560503.w327987", "EffectiveSubspaceReading.linearFormPoly"),
    ("w403962.w560503.w947365", "EffectiveSubspaceReading.minorDetPoly"),
    ("w403962.w560503.w745381", "EffectiveSubspaceReading.otherUnitProdPoly"),
    ("w403962.w560503.w071081", "EffectiveSubspaceReading.elimEquations"),
    ("w403962.w560503.w359502", "EffectiveSubspaceReading.elimTargetVar"),
    # P.M86354
    ("w403962.w560503.w229949", "EffectiveSubspaceReading.wittPseudoInv"),
    ("w403962.w560503.w988884", "EffectiveSubspaceReading.wittBinomialTaylor"),
    ("w403962.w560503.w944449", "EffectiveSubspaceReading.WittPseudoInvSpec"),
    ("w403962.w560503.w223327", "EffectiveSubspaceReading.frameWittFamily"),
    ("w403962.w560503.w700534", "EffectiveSubspaceReading.minorDetVarPoly"),
    ("w403962.w560503.w244155", "EffectiveSubspaceReading.minorHeightExpBound"),
    ("w403962.w560503.w189719", "EffectiveSubspaceReading.minorIdealWeightBound"),
    ("w403962.w560503.w891440", "EffectiveSubspaceReading.MinorEliminationIdealSpec"),
    # P.M78864
    ("w403962.w560503.w258180", "EffectiveSubspaceReading.wittMatrixFamily"),
    ("w403962.w560503.w486480", "EffectiveSubspaceReading.monomialShiftFamily"),
    ("w403962.w560503.w610794", "EffectiveSubspaceReading.headExponentAtLeast"),
    ("w403962.w560503.w951290", "EffectiveSubspaceReading.FrameAuxiliaryPolySpec"),
    ("w403962.w560503.w909731", "EffectiveSubspaceReading.MonomialShiftDerivativeSpec"),
    ("w403962.w560503.w484407", "EffectiveSubspaceReading.FrameDerivativeSpec"),
    # P.M42929
    ("w403962.w560503.w338905.w355209", "EffectiveSubspaceReading.digitWeightedDegree"),
    ("w403962.w560503.w338905.w424600", "EffectiveSubspaceReading.partitionSeries"),
    ("w403962.w560503.w338905.w340040", "EffectiveSubspaceReading.PartitionSeriesBoundSpec"),
    ("w403962.w560503.w338905.w849243", "EffectiveSubspaceReading.CountingMarginSpec"),
    ("w403962.w560503.w338905.w722405", "EffectiveSubspaceReading.AuxiliarySpec"),
    ("w403962.w560503.w338905.w185718", "EffectiveSubspaceReading.PowerSeriesSpec"),
    ("w403962.w560503.w551268", "EffectiveSubspaceReading.WittPowerTruncationSpec"),
    ("w403962.w560503.w338905.w044932", "EffectiveSubspaceReading.PowerSeriesReduction"),
    ("w403962.w560503.w338905.w889990", "EffectiveSubspaceReading.CountingReduction"),
    ("w403962.w560503.w338905.w898942", "EffectiveSubspaceReading.AuxiliaryReduction"),
    # P.M76977 & P.M50883 theorem types
    ("w403962.w560503.w721877", "EffectiveSubspaceReading.witt_pseudo_inv_spec"),
    ("w403962.w560503.m50883Statement", "EffectiveSubspaceReading.EffectiveSubspaceStatement"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option smartUnfolding false in
set_option maxHeartbeats 8000000 in
run_meta do
  let names : Array (Name × Name) := #[PAIRS]
  let env ← getEnv
  let resolveDecl (n : Name) : MetaM Name := do
    let candidates := [n, mkPrivateNameCore env.mainModule n]
    match candidates.filter (fun c => env.contains c) with
    | [c] => return c
    | [] => throwError "Missing declaration {n}"
    | _ => throwError "Ambiguous declaration {n}"
  let mut definitions : Nat := 0
  for (a, b) in names do
    let a ← resolveDecl a
    let b ← resolveDecl b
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


def comparisons(directory):
    """Replay original project-11 Effective Subspace declarations and compare."""
    witt_sources = "\n".join([
        "noncomputable section",
        original(directory, "P.M36453", (8, 36), (38, 38), (40, 43), (45, 45), (47, 47), (55, 78),
                 (88, 89), (93, 93), (95, 95), (106, 106)),
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        "end",
    ])
    m47247 = strip_imports(original(directory, "P.M47247")) + "\nend\nend\n"
    m55144 = strip_imports(original(directory, "P.M55144"))
    m51821 = strip_imports(original(directory, "P.M51821")) + "\nend\nend\n"
    m45749 = strip_imports(original(directory, "P.M45749")) + "\nend\nend\n"
    m86354 = strip_imports(original(directory, "P.M86354")) + "\nend\nend\n"
    m78864 = strip_imports(original(directory, "P.M78864")) + "\nend\nend\n"
    m42929 = strip_imports(original(directory, "P.M42929")) + "\nend\n"
    m76977 = strip_imports(original(directory, "P.M76977")) + "\nend\nend\n"

    # Extract P.M50883 theorem header (lines 16-23) as m50883Statement
    m50883_lines = original(directory, "P.M50883", (16, 23)).strip()
    if not m50883_lines.startswith("theorem w268253 ") or not m50883_lines.endswith(":= by"):
        raise SystemExit("Unexpected theorem header in P.M50883:16–23")
    m50883_body = m50883_lines.removeprefix("theorem w268253 ").removesuffix(":= by").strip()
    idx = m50883_body.rfind(") :")
    if idx == -1:
        raise SystemExit("Missing final binder in P.M50883:16–23")
    m50883_prop = m50883_body[:idx + 1] + "," + m50883_body[idx + 3:]
    m50883_stmt = "\n".join([
        "section",
        "set_option linter.unusedVariables false",
        "namespace w403962.w560503",
        "open w439130 w439130.v447140 w439130.v447140.v804606",
        "open w338905 _root_.NumberField Module",
        f"def m50883Statement : Prop := ∀ {m50883_prop}",
        "end w403962.w560503",
        "end",
    ])

    stmt = strip_imports(original(directory, "Statements.EffectiveSubspace"))
    pair_literals = ",\n    ".join(f"(`{a}, `{b})" for a, b in PAIRS)
    return "\n".join([
        witt_sources,
        m47247,
        m55144,
        m51821,
        m45749,
        m86354,
        m78864,
        m42929,
        m76977,
        m50883_stmt,
        stmt,
        DEFINITION_RFL_CHECKS,
        CHECK_PAIRS.replace("PAIRS", pair_literals),
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    imports = "import EffectiveSubspace\nimport Lean.Util.CollectAxioms\n"
    if args.directory:
        imports += "import Mathlib.RingTheory.WittVector.Identities\n"
    code = imports + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "EffectiveSubspace"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        print("Replayed the selected project 11 Effective Subspace declarations and compared all "
              "definitions, specs, proved component theorems, and top-level conditional reductions.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
