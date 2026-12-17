import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open Filter MeasureTheory MeasurableSpace TopologicalSpace

namespace ComplexShiftLimits.CountableFactors.Specs

/-- Real L² for a standard Borel probability and for its completion is separable. -/
def StandardBorelL2Separable : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ],
    SeparableSpace (Lp ℝ 2 μ) ∧ SeparableSpace (Lp ℝ 2 μ.completion)

/-- Every subfield of the completed probability space has a countably generated
subfield representing all its events almost surely. -/
def CountablyGeneratedModuloNull : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω),
    m ≤ eventuallyMeasurableSpace mΩ (ae μ) →
      ∃ n : MeasurableSpace Ω, n ≤ m ∧ @CountablyGenerated Ω n ∧
        ∀ A : Set Ω, MeasurableSet[m] A → ∃ B : Set Ω, MeasurableSet[n] B ∧ A =ᵐ[μ] B

/-- A standard Borel observation measurable for a field modulo ambient null sets
has a representative measurable for the original field. -/
def MeasurableVersion : Prop :=
  ∀ {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (f : Ω → Z),
    EventuallyMeasurable m (ae μ) f ↔
      ∃ F : Ω → Z, Measurable[m] F ∧ f =ᵐ[μ] F

/-- Countably many observations measurable in the completion have Borel versions
that agree with them on one common conull set. -/
def BorelVersions : Prop :=
  ∀ {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Countable ι] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    [∀ i, StandardBorelSpace (Z i)] (f : ∀ i, Ω → Z i),
    (∀ i, NullMeasurable (f i) μ) →
      ∃ F : ∀ i, Ω → Z i, (∀ i, Measurable (F i)) ∧ ∀ᵐ x ∂μ, ∀ i, f i x = F i x

/-- Dependence on the information in V modulo null sets is equivalent to
measurable factorization through V almost surely. -/
def Factorization : Prop :=
  ∀ {Ω V Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSpace Z] [StandardBorelSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (f : Ω → Z),
    EventuallyMeasurable (MeasurableSpace.comap v inferInstance) (ae μ) f ↔
      ∃ g : V → Z, Measurable g ∧ f =ᵐ[μ] fun x => g (v x)

/-- Countably many observations depending on V admit simultaneous Borel
factorizations, with a Borel version of V before completion. -/
def BorelFactorizations : Prop :=
  ∀ {Ω V ι : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable ι]
    {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)]
    (v : Ω → V) (f : ∀ i, Ω → Z i),
    NullMeasurable v μ →
    (∀ i, EventuallyMeasurable (MeasurableSpace.comap v inferInstance) (ae μ) (f i)) →
      ∃ (v₀ : Ω → V) (g : ∀ i, V → Z i), Measurable v₀ ∧ (∀ i, Measurable (g i)) ∧
        ∀ᵐ x ∂μ, v x = v₀ x ∧ ∀ i, f i x = g i (v₀ x)

end ComplexShiftLimits.CountableFactors.Specs
