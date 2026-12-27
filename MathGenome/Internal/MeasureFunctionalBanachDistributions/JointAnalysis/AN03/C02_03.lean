import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.AEMeasurable

open MeasureTheory
universe u v

namespace JointAnalysis.AN03.C02_03

theorem real_version :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (f : X → ℝ),
    @Measurable X ℝ (eventuallyMeasurableSpace m (ae μ)) _ f →
      ∃ g : X → ℝ, Measurable g ∧ f =ᵐ[μ] g := by
  intro X m μ f hf
  have hn : NullMeasurable f μ := hf
  exact hn.aemeasurable

theorem complex_version :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (f : X → ℂ),
    @Measurable X ℂ (eventuallyMeasurableSpace m (ae μ)) _ f →
      ∃ g : X → ℂ, Measurable g ∧ f =ᵐ[μ] g := by
  intro X m μ f hf
  have hn : NullMeasurable f μ := hf
  exact hn.aemeasurable

theorem ereal_version :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (f : X → EReal),
    @Measurable X EReal (eventuallyMeasurableSpace m (ae μ)) _ f →
      ∃ g : X → EReal, Measurable g ∧ f =ᵐ[μ] g := by
  intro X m μ f hf
  have hn : NullMeasurable f μ := hf
  exact hn.aemeasurable

theorem modification :
  ∀ {X : Type u} {Y : Type v} [m : MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f g : X → Y), Measurable f → f =ᵐ[μ] g →
      @Measurable X Y (eventuallyMeasurableSpace m (ae μ)) _ g := by
  intro X Y m n μ f g hf hfg
  exact hf.eventuallyMeasurable_of_eventuallyEq hfg.symm

theorem modification_of_complete :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [μ.IsComplete] (f g : X → Y),
    Measurable f → f =ᵐ[μ] g → Measurable g := by
  intro X Y m n μ hμ f g hf hfg
  exact hf.congr_ae hfg

end JointAnalysis.AN03.C02_03
