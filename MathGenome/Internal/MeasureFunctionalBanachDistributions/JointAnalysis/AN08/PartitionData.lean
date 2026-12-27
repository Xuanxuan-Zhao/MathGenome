import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionData

open MeasureTheory Filter
open scoped Topology

namespace JointAnalysis.AN08

universe u v

abbrev PartitionData {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :=
  PartitionMartingale μ X

def ConvergesL1 {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Type v} [NormedAddCommGroup X] (f : ℕ → Ω → X) : Prop :=
  (∀ n, Integrable (f n) μ) ∧ ∃ g : Ω → X, Integrable g μ ∧
    Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ∂μ) atTop (𝓝 0)

/-- Cell constancy already gives integrability, even without the uniform bound. -/
theorem PartitionMartingale.integrable {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (d : PartitionData μ X) (n : ℕ) : Integrable (d.u n) μ := by
  rw [← integrableOn_univ, ← d.partitions.cover n, integrableOn_finset_iUnion]
  intro A hA
  obtain ⟨x, hx⟩ := d.constant n A hA
  exact (integrable_const x).integrableOn.congr_fun
    (fun ω hω => (hx ω hω).symm) (d.partitions.measurable n A hA)

end JointAnalysis.AN08
