import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Specs.FourVolumeAnalysis.AN17

universe u

/-- AN17-C04-05. Any norm gives the usual finite-dimensional topology. -/
def brouwerFixedPoint : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set E), C.Nonempty → IsCompact C → Convex ℝ C →
    ∀ T : C → C, Continuous T → ∃ x : C, T x = x

end Specs.FourVolumeAnalysis.AN17
