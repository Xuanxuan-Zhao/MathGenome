import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12

open MeasureTheory
namespace Specs.JointAnalysis.AN08
open _root_.JointAnalysis.AN08

universe u v

/-- AN08-D02-04, convergence of uniformly bounded finite-partition martingales. -/
def partitionMartingaleConverges : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    AN03.C03_12.RNPValue.{v,u} X → ∀ d : PartitionMartingale μ X,
      Spec.ConvergesL1Value μ d.u

end Specs.JointAnalysis.AN08
