import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar

open MeasureTheory AN06.Groups.Haar

namespace Specs.JointExpansions.AN16

universe u

/-- Common Haar normalization for the ambient group and the compact fiber groups. -/
def groupProbability : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    IsProbabilityMeasure (compactHaar G) ∧
    (compactHaar G).Regular ∧ (compactHaar G).IsHaarMeasure ∧
    (∀ μ : Measure G, μ.Regular → μ.IsMulLeftInvariant → IsProbabilityMeasure μ →
      μ = compactHaar G) ∧
    (∀ a : G, MeasurePreserving (fun x => a * x) (compactHaar G) (compactHaar G)) ∧
    (∀ a : G, MeasurePreserving (fun x => x * a) (compactHaar G) (compactHaar G)) ∧
    MeasurePreserving (fun x : G => x⁻¹) (compactHaar G) (compactHaar G)

end Specs.JointExpansions.AN16
