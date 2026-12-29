import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Filter
open scoped Topology ENNReal

namespace A056.InfiniteConeProjectionSpec

def statement : Prop :=
  ∀ {n m : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)}, IsCompact A → H m A < ∞ →
    ∀ {δ : ℝ}, 0 < δ → ∀ V : G n (n - m),
    H m (perpProj V '' {x : E n |
      limsup (fun s : ℝ => ⨆ r ∈ Set.Ioo (0 : ℝ) δ,
        (H m).restrict A (Metric.ball x r ∩ X x V s) / ENNReal.ofReal (r*s) ^ m)
        (𝓝[>] 0) = ∞}) = 0

end A056.InfiniteConeProjectionSpec
