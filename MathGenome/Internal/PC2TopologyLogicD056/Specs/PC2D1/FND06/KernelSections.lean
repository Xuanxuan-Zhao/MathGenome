import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.Real

namespace Specs.PC2D1.FND06.KernelSections
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic MeasureTheory ProbabilityTheory Set
universe u v

def borelEvaluation : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] {B : Set (X × Y)}, MeasurableSet B →
    Measurable fun x => (κ x).real (Prod.mk x ⁻¹' B)

def closedBoundedProjection : Prop :=
  ∀ {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {F : Set (Y × Baire)},
    IsClosed F → IsClosed {p : Y × Baire | ∃ z : Baire, (p.1,z) ∈ F ∧ z ≤ p.2}

def singleBound : Prop :=
  ∀ {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {F : Set (Y × Baire)}, IsClosed F →
    ∀ {t : ℝ}, t < μ.real (Prod.fst '' F) →
      ∃ b : Baire, t < μ.real {y | ∃ z : Baire, (y,z) ∈ F ∧ z ≤ b}

def analyticEvaluation : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {A : Set (X × Y)}, analytic A →
    (∀ x, NullMeasurableSet (Prod.mk x ⁻¹' A) (κ x)) ∧
    ∀ t : ℝ, analytic {x | t < (κ x).real (Prod.mk x ⁻¹' A)}
end Specs.PC2D1.FND06.KernelSections
