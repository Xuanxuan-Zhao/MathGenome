import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionData
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

open MeasureTheory Filter
open scoped ENNReal Topology

namespace JointAnalysis.AN08.Spec

def partitionMeasure : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (d : PartitionMartingale μ X),
    let G : MeasurableSpace Ω := MeasurableSpace.generateFrom {A | ∃ n, A ∈ d.partitions.cells n}
    letI := mΩ
    ∃ (h : G ≤ mΩ) (m : @VectorMeasure Ω G X _ _),
      m.variation ≤ ENNReal.ofReal d.bound • μ.trim h ∧
      (∀ n A, A ∈ d.partitions.cells n → m A = ∫ ω in A, d.u n ω ∂μ) ∧
      ∀ A, MeasurableSet[G] A →
        Tendsto (fun n => ∫ ω in A, d.u n ω ∂μ) atTop (𝓝 (m A))

end JointAnalysis.AN08.Spec
