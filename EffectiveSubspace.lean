import EffectiveSubspace.Basic
import EffectiveSubspace.SeriesBounds
import EffectiveSubspace.WittAuxiliary
import EffectiveSubspace.Reduction
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB

/-!
# Standalone Reading Edition of Effective Subspace Theorem (Part 1: Foundation)

This library translates the foundational definitions, Witt-coordinate auxiliary constructions,
Chernoff counting bounds, power-series bounds, and top-level reduction of the Effective
Subspace Theorem from project 11:
- `EffectiveSubspace.Basic`: `Statements.EffectiveSubspace`, `P.M47247`, `P.M55144`, `P.M51821`,
  `P.M45749`, `P.M86354`, `P.M78864`, `P.M42929`, and `P.M76977`
- `EffectiveSubspace.SeriesBounds`: `P.M17711` (`partition_series_bound`) and `P.M56745`
  (`counting_margin_of_partition_series`)
- `EffectiveSubspace.WittAuxiliary`: `P.M44981` (`auxiliary_of_counting_margin`) and `P.M51462`
  (`power_series_of_witt_truncation`)
- `EffectiveSubspace.Reduction`: `P.M23324` (`witt_power_truncation_spec`), `P.M55077`
  (`relativeLogHeight_pos`), and `P.M50883` (`subspace_core_of_specs` and
  `effective_subspace_of_core`)

The top-level theorem `EffectiveSubspaceReading.effective_subspace_of_core` derives the verbatim
public statement `EffectiveSubspaceStatement` (which equals `Statements.EffectiveSubspace.Statement`
by `rfl`) from the single remaining `P.M21481` core implication
`AuxiliarySpec → PowerSeriesSpec → SubspaceCoreBound`.
-/
