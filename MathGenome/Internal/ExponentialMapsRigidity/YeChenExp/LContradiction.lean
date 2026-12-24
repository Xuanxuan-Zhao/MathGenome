import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LContradiction
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAreaBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSourceSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SingularRecurrence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAreaBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSourceSet
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

/-- The final area contradiction, conditional on the source-set construction
and the product-limit area estimate. -/
theorem no_standing_conditional :
    Specs.YeChenExp.LSourceSet.exists_compact_first_entry_source_type →
    Specs.YeChenExp.LAreaBound.competitionAreaBound_type →
    Specs.YeChenExp.LContradiction.no_standing_type := by
  intro sourceSet areaBound c μ standing
  have regime : Specs.YeChenExp.MRegime.MRegime c μ :=
    ⟨standing, singular_recurrence c μ standing⟩
  obtain ⟨_, _, _, _, _, _, k, _, boundary, _, _⟩ :=
    two_bands standing.1 (∅ : Set ℂ) isCompact_empty
  obtain ⟨E, Ecompact, source⟩ := sourceSet c μ
    (Specs.YeChenExp.TwoBands.highBandBoundary c k) regime boundary
  obtain ⟨R, hR⟩ := source.1.subset_ball (0 : ℂ)
  obtain ⟨U⟩ := (freeUltrafilter_nonempty : Nonempty Specs.YeChenExp.Limits.FreeUltrafilter)
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have scale : Specs.YeChenExp.Scales.IsScale U r :=
    ⟨fun n => by dsimp [r]; positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left U.2⟩
  obtain ⟨_, α, radius⟩ := choose_entry_radius c μ U r regime scale
  obtain ⟨ν, law, _⟩ := entryDistributionLimitExists source scale radius
  obtain ⟨V⟩ := (freeUltrafilter_nonempty : Nonempty Specs.YeChenExp.Limits.FreeUltrafilter)
  let A : ℕ → ℕ := fun h => h + 1
  have hA : Tendsto A (Specs.YeChenExp.Limits.freeFilter V) atTop :=
    (tendsto_atTop_mono (fun h => Nat.le_succ h) tendsto_id).mono_left V.2
  obtain ⟨_, _, _, stretch⟩ :=
    areaBound V (A := A) regime boundary scale source radius law (fun _ => Nat.succ_pos _) hA 0
  let mass := (Specs.YeChenExp.Base.planeArea E).toReal
  have hfinite : Specs.YeChenExp.Base.planeArea E ≠ ∞ := (Ecompact.measure_lt_top).ne
  have hmass : 0 < mass := ENNReal.toReal_pos source.2.2.1.ne' hfinite
  let bound := Real.pi * (R + 1) ^ 2
  have hbound : 0 ≤ bound := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  let N := max 1 (bound / (mass / 2)) + 1
  have hN : 1 < N := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hlarge : bound / (mass / 2) < N :=
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  obtain ⟨_, _, _, _, inequality⟩ := stretch R hR N hN
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top inequality
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (zero_le_one.trans hN.le),
    ENNReal.toReal_ofReal hbound, ENNReal.toReal_ofNat] at hreal
  exact (not_lt_of_ge hreal) ((div_lt_iff₀ (half_pos hmass)).mp hlarge)

end YeChenExp

theorem _root_.«YeChenExp».«no_standing» : _root_.«Specs».«YeChenExp».«LContradiction».«no_standing_type» :=
  @_root_.«YeChenExp».«no_standing_conditional» (@_root_.«YeChenExp».«exists_compact_first_entry_source») (@_root_.«YeChenExp».«competitionAreaBound»)
