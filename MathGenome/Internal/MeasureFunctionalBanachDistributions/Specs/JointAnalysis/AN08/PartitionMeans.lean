import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionData

open MeasureTheory Filter
open scoped Topology

namespace JointAnalysis.AN08.RefiningPartitions

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : RefiningPartitions Ω)

def generated : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | ∃ n, A ∈ P.cells n}

theorem generated_le : P.generated ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro A ⟨n, h⟩
  exact P.measurable n A h

/-- The cell average is set to zero on null cells. -/
noncomputable def means {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (μ : Measure Ω) (f : Ω → X) (n : ℕ) : Ω → X :=
  ∑ A ∈ P.cells n, A.indicator (fun _ => (μ.real A)⁻¹ • ∫ x in A, f x ∂μ)

end JointAnalysis.AN08.RefiningPartitions

namespace Specs.JointAnalysis.AN08
open _root_.JointAnalysis.AN08

def partitionMeans : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : RefiningPartitions Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : Ω → X), Integrable f (μ.trim P.generated_le) →
    Integrable f μ ∧ (∀ n, Integrable (P.means μ f n) (μ.trim P.generated_le)) ∧
    (∀ n, Integrable (P.means μ f n) μ) ∧
    Tendsto (fun n => ∫ x, ‖P.means μ f n x - f x‖ ∂(μ.trim P.generated_le)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ‖P.means μ f n x - f x‖ ∂μ) atTop (𝓝 0)

end Specs.JointAnalysis.AN08
