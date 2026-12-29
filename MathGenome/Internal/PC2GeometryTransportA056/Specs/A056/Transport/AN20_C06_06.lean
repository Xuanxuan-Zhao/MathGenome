import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_05
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Set
open scoped Topology

namespace A056.Transport.Expected
universe u

def eviContraction : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {k : ℝ} {f h : ℝ → Z},
    EVI F k f → EVI F k h →
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) → Tendsto h (𝓝[>] 0) (𝓝 (h 0)) →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      dist (f t) (h t) ≤ Real.exp (-k * (t - s)) * dist (f s) (h s)

end A056.Transport.Expected
