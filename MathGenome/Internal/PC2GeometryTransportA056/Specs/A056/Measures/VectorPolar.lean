import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory
open scoped ENNReal CompactlySupported
namespace A056.VectorPolarSpec

def density : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] 
    (ν : Measure X) (hν : IsRadon ν) (a : X → V) (ha : LocallyIntegrable a ν),
    (∃ μ : LocalVectorMeasure X V, ∀ U, μ.val U = (ν.restrict U.val).withDensityᵥ a) ∧
    ∀ μ : LocalVectorMeasure X V, (∀ U, μ.val U = (ν.restrict U.val).withDensityᵥ a) →
      μ.variation = ν.withDensity (fun x => ‖a x‖ₑ)

def polar : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : LocalVectorMeasure X V),
    ∃ σ : X → V, @Measurable X V _ (borel V) σ ∧
      (∀ᵐ x ∂μ.variation, ‖σ x‖ = 1) ∧
      ∀ U, μ.val U = (μ.variation.restrict U.val).withDensityᵥ σ

def variation_dual : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : LocalVectorMeasure X V) (σ : X → V)
    (hm : @Measurable X V _ (borel V) σ)
    (hu : ∀ᵐ x ∂μ.variation, ‖σ x‖ = 1)
    (hp : ∀ U, μ.val U = (μ.variation.restrict U.val).withDensityᵥ σ)
    (s : Set X) (hs : IsOpen s),
    μ.variation s = ⨆ f : C_c(X, V →L[ℝ] ℝ), ⨆ (_ : tsupport f ⊆ s),
      ⨆ (_ : ∀ x, ‖f x‖ ≤ 1), ENNReal.ofReal (∫ x, f x (σ x) ∂μ.variation)

end A056.VectorPolarSpec
