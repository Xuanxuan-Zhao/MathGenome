import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.AEMeasurable

open MeasureTheory
universe u v

namespace Specs.JointAnalysis.AN03.C02_03

def real_version : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (f : X → ℝ),
    @Measurable X ℝ (eventuallyMeasurableSpace m (ae μ)) _ f →
      ∃ g : X → ℝ, Measurable g ∧ f =ᵐ[μ] g

def complex_version : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (f : X → ℂ),
    @Measurable X ℂ (eventuallyMeasurableSpace m (ae μ)) _ f →
      ∃ g : X → ℂ, Measurable g ∧ f =ᵐ[μ] g

def ereal_version : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (f : X → EReal),
    @Measurable X EReal (eventuallyMeasurableSpace m (ae μ)) _ f →
      ∃ g : X → EReal, Measurable g ∧ f =ᵐ[μ] g

def modification : Prop :=
  ∀ {X : Type u} {Y : Type v} [m : MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f g : X → Y), Measurable f → f =ᵐ[μ] g →
      @Measurable X Y (eventuallyMeasurableSpace m (ae μ)) _ g

def modification_of_complete : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [μ.IsComplete] (f g : X → Y),
    Measurable f → f =ᵐ[μ] g → Measurable g

end Specs.JointAnalysis.AN03.C02_03
