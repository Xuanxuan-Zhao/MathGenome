import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntries
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

namespace Specs.YeChenExp.LChooseRadius

/-- The fixed points of positive effective-time limit germs are countable.
A circle of radius in `(1, 2)` avoids all these points and all singular candidates. -/
def choose_entry_radius_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ),
    MRegime.MRegime c μ → Scales.IsScale U r →
    (LEntries.entryFixedPoints c U r).Countable ∧
      ∃ α : ℝ, LEntries.IsEntryRadius c U r α

end Specs.YeChenExp.LChooseRadius
