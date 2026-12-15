import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic
import Mathlib.Analysis.LocallyConvex.WeakSpace

open Filter
open scoped Topology

namespace Geo05.MWeakGradientLimitSpec

open MTorusSpec (PlaneNorm)
open MPeriodicSpec (TorusL2 TorusVectorL2 HasDistributionalGradient fieldEnergy)

/-- Bounded field energy gives a weakly convergent subsequence whose limit
is a distributional gradient of the strong scalar limit. -/
def WeakGradientLimit : Prop :=
  ∀ (F : PlaneNorm) (f : ℕ → TorusL2) (u : TorusL2) (G : ℕ → TorusVectorL2),
    Tendsto f atTop (𝓝 u) →
    (∀ n, HasDistributionalGradient (f n) (G n)) →
    (∃ C : ℝ, ∀ n, fieldEnergy F (G n) ≤ C) →
    ∃ (V : TorusVectorL2) (r : ℕ → ℕ), StrictMono r ∧
      Tendsto (fun n => toWeakSpace ℝ TorusVectorL2 (G (r n))) atTop
        (𝓝 (toWeakSpace ℝ TorusVectorL2 V)) ∧
      HasDistributionalGradient u V

end Geo05.MWeakGradientLimitSpec
