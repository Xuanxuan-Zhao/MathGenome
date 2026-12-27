import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.BadMartingale
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.DentableDensity

open MeasureTheory
namespace JointAnalysis.AN08

/-- AN08-D02-06. For complex spaces use the underlying real Banach space. -/
theorem dentabilityCharacterization.{v,u} (X : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    (AN03.C03_12.RNP.{v,u} X ↔
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (d : PartitionMartingale μ X), ConvergesL1 μ d.u) ∧
    (AN03.C03_12.RNP.{v,u} X ↔
      ∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
        Convex ℝ C → Dentable C) := by
  have forward (hr : AN03.C03_12.RNP.{v,u} X) (Ω : Type u) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (d : PartitionMartingale μ X) :
      ConvergesL1 μ d.u :=
    D02_04.partitionMartingaleConverges hr d
  have geometric (hc : ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (d : PartitionMartingale μ X), ConvergesL1 μ d.u)
      (C : Set X) (hn : C.Nonempty) (hb : Bornology.IsBounded C)
      (hcl : IsClosed C) (hcv : Convex ℝ C) : Dentable C := by
    by_contra h
    obtain ⟨hμ, d, hdiv, _⟩ := badMartingale.{v,u} C hn hb hcl hcv h
    exact hdiv (@hc _ _ _ hμ d)
  exact ⟨⟨forward, fun hc => rnp_of_dentable (geometric hc)⟩,
    ⟨fun hr => geometric (forward hr), rnp_of_dentable⟩⟩

end JointAnalysis.AN08
