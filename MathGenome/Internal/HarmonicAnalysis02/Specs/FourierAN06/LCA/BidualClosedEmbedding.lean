import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData

/-! Closedness of the evaluation embedding and regularity of the transported measure. -/

open MeasureTheory Topology

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- With a regular Haar measure and its compatible dual measure, the
evaluation homomorphism is a closed embedding and transports regularity. -/
def bidualEvalClosedEmbeddingProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    IsClosedEmbedding (bidualEvalValue (G := G)) ∧
      (Measure.map (bidualEvalValue (G := G)) μ).Regular

end Specs.FourierAN06.LCA
