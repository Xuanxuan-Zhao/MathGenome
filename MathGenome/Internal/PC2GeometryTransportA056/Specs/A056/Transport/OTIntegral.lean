import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.EReal.Operations

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace A056.OT

/-- AN-20 domain for a Borel representative. The positive part may have infinite mass. -/
def Admissible {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → EReal) : Prop :=
  Measurable h ∧ (∀ x, h x ≠ ⊥) ∧ (∫⁻ x, (-h x).toENNReal ∂μ) < ∞

/-- The extended integral, used on admissible inputs or their a.e. equivalents.
The two masses are embedded separately, before subtraction. -/
def integral {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → EReal) : EReal :=
  ((∫⁻ x, (h x).toENNReal ∂μ) : EReal) - ((∫⁻ x, (-h x).toENNReal ∂μ) : EReal)

namespace Spec

def domainType := ∀ {X : Type*} [MeasurableSpace X], Measure X → (X → EReal) → Prop
def integralType := ∀ {X : Type*} [MeasurableSpace X], Measure X → (X → EReal) → EReal

def narrow : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {I : Type*} {l : Filter I}
    {p : I → ProbabilityMeasure X} {q : ProbabilityMeasure X},
    Tendsto p l (𝓝 q) ↔ ∀ f : X →ᵇ ℝ,
      Tendsto (fun i => ∫ x, f x ∂(p i : Measure X)) l (𝓝 (∫ x, f x ∂(q : Measure X)))

def productBorel : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y],
    BorelSpace (X × Y)

def representative : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {μ : Measure X} {f : X → Y},
    AEMeasurable f μ → ∃ g : X → Y, Measurable g ∧ f =ᵐ[μ] g

def completedSet : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {s : Set X}, NullMeasurableSet s μ ↔
      ∃ t : Set X, MeasurableSet t ∧ s =ᵐ[μ] t

def zeroDimension : Prop :=
  (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 ∧
  (∀ h : EuclideanSpace ℝ (Fin 0) → EReal, integral volume h = h 0) ∧
  (∀ f : EuclideanSpace ℝ (Fin 0) → ℝ, ∀ x, gradient f x = 0) ∧
  (∀ A : Matrix (Fin 0) (Fin 0) ℝ, A.det = 1)

end Spec
end A056.OT
