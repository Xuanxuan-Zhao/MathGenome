import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_13
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

universe u v

/-- Baire's theorem for complete metric spaces (TOP-01, Lemma 2.13). -/
theorem PC2D1.TOP01.completeMetricBaire {X : Type u} [MetricSpace X] [CompleteSpace X]
    {ι : Type v} [Countable ι] {G : ι → Set X}
    (ho : ∀ i, IsOpen (G i)) (hd : ∀ i, Dense (G i)) : Dense (⋂ i, G i) :=
  dense_iInter_of_isOpen ho hd
