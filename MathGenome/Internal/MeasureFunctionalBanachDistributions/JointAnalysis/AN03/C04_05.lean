import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_05

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04
open scoped ENNReal
universe u v

namespace JointAnalysis.AN03.C04_05

noncomputable abbrev kernelProduct {S : Type u} {T : Type v}
    [MeasurableSpace S] [MeasurableSpace T] (μ : Measure S) (K : Kernel S T) :=
  kernelMeasure μ K

theorem family_iff : Specs.JointAnalysis.AN03.C04_05.family_iff.{u,v} := by
  intro S T m n F
  exact family_iff_exists_kernel F

theorem standardBorel_iff : Specs.JointAnalysis.AN03.C04_05.standardBorel_iff.{u} :=
  isStandardBorel_iff

theorem section_eval : Specs.JointAnalysis.AN03.C04_05.section_eval.{u,v} := by
  intro S T m n K hK A hA
  exact kernel_section_eval_measurable K A hA

theorem product_laws : Specs.JointAnalysis.AN03.C04_05.product_laws.{u,v} := by
  intro S T m n μ hμ K hK
  exact ⟨inferInstance, kernelMeasure_apply μ K⟩

theorem tonelli : Specs.JointAnalysis.AN03.C04_05.tonelli.{u,v} := by
  intro S T m n μ hμ K hK f hf
  exact ⟨kernel_lintegral_measurable K f hf, kernel_lintegral μ K f hf⟩

private theorem fubini (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] : Specs.JointAnalysis.AN03.C04_05.fubini.{u,v} E := by
  intro S T m n μ hμ K hK f hf hi
  have h := (Measure.integrable_compProd_iff (μ := μ) (κ := K)
    (f := f) hi.aestronglyMeasurable).mp hi
  have hm : Measurable (fun s => ∫ t, f (s,t) ∂K s) :=
    hf.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hb : ∀ s, ‖∫ t, f (s,t) ∂K s‖ ≤ ∫ t, ‖f (s,t)‖ ∂K s :=
    fun _ => norm_integral_le_integral_norm _
  exact ⟨measurableSet_kernel_integrable (κ := K) (f := fun s t => f (s,t))
      hf.stronglyMeasurable, h.1, fun _ hn => integral_undef hn, hm, hb,
    h.2.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb),
    Measure.integral_compProd (μ := μ) (κ := K) hi⟩

theorem real_fubini : Specs.JointAnalysis.AN03.C04_05.real_fubini.{u,v} :=
  fubini ℝ

theorem complex_fubini : Specs.JointAnalysis.AN03.C04_05.complex_fubini.{u,v} :=
  fubini ℂ

end JointAnalysis.AN03.C04_05
