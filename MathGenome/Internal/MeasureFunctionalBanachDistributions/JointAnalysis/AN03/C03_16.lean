import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_16
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.CountableDensities
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14ReflexiveExamples
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

open MeasureTheory
namespace JointAnalysis.AN03.C03_16

private theorem variation_ac {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] {μ : Measure X} {m : VectorMeasure X E}
    (h : Variation.AbsolutelyContinuous m μ) : m.variation ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hμ
  exact (VectorMeasure.variation_apply_eq_zero hA).mpr fun B hBA hB =>
    h B hB (measure_mono_null hBA hμ)

private theorem real_rnp.{u} : C03_12.RNP.{0,u} ℝ := by
  intro X _ μ _ m _ ha
  obtain ⟨f, hf, _⟩ := C03_05.rn_signed μ m (variation_ac ha)
  exact ⟨f, memLp_one_iff_integrable.mp (Lp.memLp f), fun A hA => (hf A hA).1⟩

private theorem complex_rnp.{u} : C03_12.RNP.{0,u} ℂ := by
  intro X _ μ _ m _ ha
  obtain ⟨f, hf, _⟩ := C03_05.rn_complex μ m (variation_ac ha)
  exact ⟨f, memLp_one_iff_integrable.mp (Lp.memLp f), fun A hA => (hf A hA).1⟩

theorem sequence_l1.{u} : Specs.JointAnalysis.AN03.C03_16.sequence_l1.{u} :=
  ⟨⟨CountableDensities.rnp_lp_one (E := fun _ : ℕ => ℝ) (fun _ => real_rnp.{u}),
    ExpandedFA.P1.C14ReflexiveExamples.l1_not_reflexive ℝ⟩,
   ⟨CountableDensities.rnp_lp_one (E := fun _ : ℕ => ℂ) (fun _ => complex_rnp.{u}),
    ExpandedFA.P1.C14ReflexiveExamples.l1_not_reflexive ℂ⟩⟩

end JointAnalysis.AN03.C03_16
