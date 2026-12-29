import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEmbeddingEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropyLSC
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_02

open Filter Topology MeasureTheory
open scoped unitInterval
namespace A056.OT.Spec

def compactW2Topology : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (a : ℕ → Pp Z 2 (by norm_num)) (b : Pp Z 2 (by norm_num)),
    Tendsto (fun j => Wp (a j) b) atTop (𝓝 0) ↔ Tendsto (fun j => (a j).law) atTop (𝓝 b.law)

def entropyPath {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (m : ProbabilityMeasure X) (K : ℝ) (γ : I → Pp X 2 (by norm_num)) : Prop :=
  (∀ s t : I, Wp (γ s) (γ t) = |(s : ℝ) - t| * Wp (γ 0) (γ 1)) ∧
  ∀ t : I, relativeEntropy (γ t).law m ≤
    ↑(1 - (t : ℝ)) * relativeEntropy (γ 0).law m +
    ↑(t : ℝ) * relativeEntropy (γ 1).law m -
    ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp (γ 0) (γ 1) ^ 2 : ℝ) : EReal)

/-- Ambient narrow convergence is equivalent to W₂ convergence by compactW2Topology.
Finite limiting entropy forces support, even without convergence of the sets. -/
def limitGeodesic : Prop :=
  ∀ {Z X : Type*} {Y : ℕ → Type*}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [∀ j, MetricSpace (Y j)] [∀ j, CompactSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    {i : X → Z} {e : ∀ j, Y j → Z}, Isometry i → (∀ j, Isometry (e j)) →
    ∀ (m : ProbabilityMeasure X) (n : ∀ j, ProbabilityMeasure (Y j))
      (K : ℝ) (a b : Pp X 2 (by norm_num)) (γ : ∀ j, I → Pp (Y j) 2 (by norm_num)),
    Tendsto (fun j => (n j).map (e j)) atTop (𝓝 (m.map i)) →
    (∀ j, entropyPath (n j) K (γ j)) →
    Tendsto (fun j => (γ j 0).law.map (e j)) atTop (𝓝 (a.law.map i)) →
    Tendsto (fun j => (γ j 1).law.map (e j)) atTop (𝓝 (b.law.map i)) →
    relativeEntropy a.law m ≠ ⊤ → relativeEntropy b.law m ≠ ⊤ →
    Tendsto (fun j => relativeEntropy (γ j 0).law (n j)) atTop (𝓝 (relativeEntropy a.law m)) →
    Tendsto (fun j => relativeEntropy (γ j 1).law (n j)) atTop (𝓝 (relativeEntropy b.law m)) →
    ∃ δ : I → Pp X 2 (by norm_num), δ 0 = a ∧ δ 1 = b ∧ entropyPath m K δ

end A056.OT.Spec
