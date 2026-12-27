import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter
open scoped Topology

namespace JointAnalysis.AN08

universe u v

/-- The partitions alone, also usable for averaging arbitrary integrable functions. -/
structure RefiningPartitions (Ω : Type u) [MeasurableSpace Ω] where
  cells : ℕ → Finset (Set Ω)
  measurable : ∀ n A, A ∈ cells n → MeasurableSet A
  cover : ∀ n, ⋃ A ∈ cells n, A = Set.univ
  disjoint : ∀ n, Set.PairwiseDisjoint (↑(cells n) : Set (Set Ω)) id
  refine : ∀ n B, B ∈ cells (n + 1) → ∃ A ∈ cells n, B ⊆ A

/-- AN08-D02-04. Use the underlying real Banach space also for complex ranges. -/
structure PartitionMartingale {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] where
  partitions : RefiningPartitions Ω
  u : ℕ → Ω → X
  constant : ∀ n A, A ∈ partitions.cells n → ∃ x, ∀ ω ∈ A, u n ω = x
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ n, ∀ᵐ ω ∂μ, ‖u n ω‖ ≤ bound
  consistent : ∀ n A, A ∈ partitions.cells n →
    (∫ ω in A, u (n + 1) ω ∂μ) = ∫ ω in A, u n ω ∂μ

namespace Spec

def PartitionDataType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X], Type (max u v)

def PartitionDataValue : PartitionDataType.{u,v} := @PartitionMartingale

def ConvergesL1Type :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (_μ : Measure Ω)
    {X : Type v} [NormedAddCommGroup X], (ℕ → Ω → X) → Prop

/-- Convergence in Bochner L¹, expressed on representatives as in AN03-D01-01. -/
def ConvergesL1Value {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Type v} [NormedAddCommGroup X] (f : ℕ → Ω → X) : Prop :=
  (∀ n, Integrable (f n) μ) ∧ ∃ g : Ω → X, Integrable g μ ∧
    Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ∂μ) atTop (𝓝 0)

end Spec
end JointAnalysis.AN08
