import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropyLSC
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianEntropy

open MeasureTheory Filter Topology
open scoped ENNReal

namespace A056.OT.Spec

def entropy_le_liminf : Prop :=
  ∀ {d : ℕ} {p : ℕ → ProbabilityMeasure (E d)} {q : ProbabilityMeasure (E d)}
    {M : ℝ≥0∞}, Tendsto p atTop (𝓝 q) → M < ∞ →
    (∀ j, secondMoment (p j) ≤ M) →
    entropy q ≤ liminf (fun j => entropy (p j)) atTop

end A056.OT.Spec
