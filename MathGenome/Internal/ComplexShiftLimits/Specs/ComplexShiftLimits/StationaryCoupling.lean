import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalLaws
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Dynamics.Ergodic.MeasurePreserving

open Filter Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.StationaryCoupling.Specs

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

-- The three spaces can live in distinct universes.
set_option linter.checkUnivs false in
def RelativeProductType :=
  ∀ {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V],
    Measure V → Kernel V A → Kernel V B → Measure (A × B)

/-- Draw the factor once and draw from the two fibre kernels independently. -/
noncomputable def relativeProduct {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] (ν : Measure V) (κ : Kernel V A) (η : Kernel V B) :
    Measure (A × B) :=
  (κ ×ₖ η) ∘ₘ ν

/-- The two marginal laws, common factor value, and conditional product law. -/
def HasRelativeProduct {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] (μ : Measure A) (ρ : Measure B) (v : A → V) (w : B → V)
    (κ : Kernel V A) (η : Kernel V B) : Prop :=
  let π := relativeProduct (μ.map v) κ η
  IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ρ ∧
    (∀ᵐ p ∂π, v p.1 = w p.2) ∧
    Disintegrates π (v ∘ Prod.fst) id (κ ×ₖ η)

/-- Conditional laws are equivariant under measure-preserving maps when the
factor map has a measurable almost-sure left inverse. -/
def Equivariance : Prop :=
  ∀ {A V : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace V] [StandardBorelSpace V] (μ : Measure A) [IsProbabilityMeasure μ]
    (v : A → V) (T : A → A) (S S_inv : V → V) (κ : Kernel V A) [IsMarkovKernel κ],
    AEMeasurable v μ → MeasurePreserving T μ μ → MeasurePreserving S (μ.map v) (μ.map v) →
    Measurable S_inv → (S_inv ∘ S =ᵐ[μ.map v] id) →
    (v ∘ T =ᵐ[μ] S ∘ v) → Disintegrates μ v id κ →
    ∀ᵐ b ∂μ.map v, (κ b).map T = κ (S b)

/-- The relatively independent coupling exists over any common factor law. -/
def CommonLawCoupling : Prop :=
  ∀ {A B V : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ]
    (v : A → V) (w : B → V), AEMeasurable v μ → AEMeasurable w ρ →
    μ.map v = ρ.map w →
    ∃ (κ : Kernel V A) (η : Kernel V B), IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      Disintegrates μ v id κ ∧ Disintegrates ρ w id η ∧
      HasRelativeProduct μ ρ v w κ η

/-- The relative product is preserved by the product of the transformations. -/
def Stationarity : Prop :=
  ∀ {A B V : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ]
    (v : A → V) (w : B → V) (T : A → A) (U : B → B) (S S_inv : V → V),
    AEMeasurable v μ → AEMeasurable w ρ → μ.map v = ρ.map w →
    MeasurePreserving T μ μ → MeasurePreserving U ρ ρ →
    MeasurePreserving S (μ.map v) (μ.map v) →
    Measurable S_inv → (S_inv ∘ S =ᵐ[μ.map v] id) →
    (v ∘ T =ᵐ[μ] S ∘ v) → (w ∘ U =ᵐ[ρ] S ∘ w) →
    ∃ (κ : Kernel V A) (η : Kernel V B), IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      Disintegrates μ v id κ ∧ Disintegrates ρ w id η ∧
      HasRelativeProduct μ ρ v w κ η ∧
      MeasurePreserving (Prod.map T U) (relativeProduct (μ.map v) κ η)
        (relativeProduct (μ.map v) κ η)

/-- Agreement in two independent conditional copies forces the observable to
factor through the conditioning variable up to a null set. -/
def ObservableFactorization : Prop :=
  ∀ {A V Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace V]
    [StandardBorelSpace V] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure A) [IsProbabilityMeasure μ] (v : A → V) (y : A → Y)
    (κ : Kernel V A) [IsMarkovKernel κ],
    AEMeasurable v μ → AEMeasurable y μ → Disintegrates μ v id κ →
    (∀ᵐ p ∂relativeProduct (μ.map v) κ κ, y p.1 = y p.2) →
    ∃ g : V → Y, Measurable g ∧ y =ᵐ[μ] g ∘ v

end ComplexShiftLimits.StationaryCoupling.Specs
