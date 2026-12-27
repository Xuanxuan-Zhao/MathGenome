import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Slices
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12
import Mathlib.Analysis.Convex.Basic

open MeasureTheory
namespace Specs.JointAnalysis.AN08
open _root_.JointAnalysis.AN08

/-- AN08-D02-06. Both measure-theoretic tests use the same domain universe. -/
def dentabilityCharacterization.{v,u} : Prop :=
  ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (AN03.C03_12.RNPValue.{v,u} X ↔
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (d : PartitionMartingale μ X), Spec.ConvergesL1Value μ d.u) ∧
    (AN03.C03_12.RNPValue.{v,u} X ↔
      ∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
        Convex ℝ C → Dentable C)

end Specs.JointAnalysis.AN08
