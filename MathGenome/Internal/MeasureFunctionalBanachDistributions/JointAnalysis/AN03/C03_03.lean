import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_03
import MathGenome.Internal.RealAnalysis.D11.Ch14.IntegralVariationBound
import MathGenome.Internal.RealAnalysis.D11.Ch14.DensityMeasureVariation

open MeasureTheory Filter
open scoped Topology
universe u
noncomputable section
namespace JointAnalysis.AN03.C03_03

def signedIntegrable := @D11.Ch14.ScalarIntegration.signedIntegrable.{u}

def signedIntegral := @D11.Ch14.ScalarIntegration.signedIntegral.{u}

theorem signedIntegrable_iff : Specs.JointAnalysis.AN03.C03_03.signedIntegrable_iff.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegrable_iff.{u}

theorem signed_parts_integrable : Specs.JointAnalysis.AN03.C03_03.signed_parts_integrable.{u} :=
  @D11.Ch14.ScalarIntegration.signed_parts_integrable.{u}

theorem signedIntegrable_add : Specs.JointAnalysis.AN03.C03_03.signedIntegrable_add.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegrable_add.{u}

theorem signedIntegrable_const_mul : Specs.JointAnalysis.AN03.C03_03.signedIntegrable_const_mul.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegrable_const_mul.{u}

theorem signedIntegral_add : Specs.JointAnalysis.AN03.C03_03.signedIntegral_add.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegral_add.{u}

theorem signedIntegral_const_mul : Specs.JointAnalysis.AN03.C03_03.signedIntegral_const_mul.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegral_const_mul.{u}

theorem signedIntegrable_add_measure : Specs.JointAnalysis.AN03.C03_03.signedIntegrable_add_measure.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegrable_add_measure.{u}

theorem signedIntegral_add_measure : Specs.JointAnalysis.AN03.C03_03.signedIntegral_add_measure.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegral_add_measure.{u}

theorem signedIntegrable_smul_measure : Specs.JointAnalysis.AN03.C03_03.signedIntegrable_smul_measure.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegrable_smul_measure.{u}

theorem signedIntegral_smul_measure : Specs.JointAnalysis.AN03.C03_03.signedIntegral_smul_measure.{u} :=
  @D11.Ch14.ScalarIntegration.signedIntegral_smul_measure.{u}

def complexIntegrable := @D11.Ch14.ScalarIntegration.complexIntegrable.{u}

def complexIntegral := @D11.Ch14.ScalarIntegration.complexIntegral.{u}

theorem complexIntegrable_iff : Specs.JointAnalysis.AN03.C03_03.complexIntegrable_iff.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegrable_iff.{u}

theorem complex_parts_integrable : Specs.JointAnalysis.AN03.C03_03.complex_parts_integrable.{u} :=
  @D11.Ch14.ScalarIntegration.complex_parts_integrable.{u}

theorem complexIntegrable_add : Specs.JointAnalysis.AN03.C03_03.complexIntegrable_add.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegrable_add.{u}

theorem complexIntegrable_const_mul : Specs.JointAnalysis.AN03.C03_03.complexIntegrable_const_mul.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegrable_const_mul.{u}

theorem complexIntegral_add : Specs.JointAnalysis.AN03.C03_03.complexIntegral_add.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegral_add.{u}

theorem complexIntegral_const_mul : Specs.JointAnalysis.AN03.C03_03.complexIntegral_const_mul.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegral_const_mul.{u}

theorem complexIntegrable_add_measure : Specs.JointAnalysis.AN03.C03_03.complexIntegrable_add_measure.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegrable_add_measure.{u}

theorem complexIntegral_add_measure : Specs.JointAnalysis.AN03.C03_03.complexIntegral_add_measure.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegral_add_measure.{u}

theorem complexIntegrable_smul_measure : Specs.JointAnalysis.AN03.C03_03.complexIntegrable_smul_measure.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegrable_smul_measure.{u}

theorem complexIntegral_smul_measure : Specs.JointAnalysis.AN03.C03_03.complexIntegral_smul_measure.{u} :=
  @D11.Ch14.ScalarIntegration.complexIntegral_smul_measure.{u}

theorem signed_integral_variation_bound : Specs.JointAnalysis.AN03.C03_03.signed_integral_variation_bound.{u} :=
  @D11.Ch14.IntegralVariationBound.signed_integral_variation_bound.{u}

theorem signed_dominated_convergence : Specs.JointAnalysis.AN03.C03_03.signed_dominated_convergence.{u} :=
  @D11.Ch14.IntegralVariationBound.signed_dominated_convergence.{u}

theorem complex_integral_variation_bound : Specs.JointAnalysis.AN03.C03_03.complex_integral_variation_bound.{u} :=
  @D11.Ch14.IntegralVariationBound.complex_integral_variation_bound.{u}

theorem complex_dominated_convergence : Specs.JointAnalysis.AN03.C03_03.complex_dominated_convergence.{u} :=
  @D11.Ch14.IntegralVariationBound.complex_dominated_convergence.{u}

def densityMeasure := @D11.Ch14.DensityMeasureVariation.densityMeasure.{u}

theorem densityMeasure_apply : Specs.JointAnalysis.AN03.C03_03.densityMeasure_apply.{u} :=
  @D11.Ch14.DensityMeasureVariation.densityMeasure_apply.{u}

theorem densityMeasure_finite : Specs.JointAnalysis.AN03.C03_03.densityMeasure_finite.{u} :=
  @D11.Ch14.DensityMeasureVariation.densityMeasure_finite.{u}

theorem densityMeasure_countable_additivity : Specs.JointAnalysis.AN03.C03_03.densityMeasure_countable_additivity.{u} :=
  @D11.Ch14.DensityMeasureVariation.densityMeasure_countable_additivity.{u}

theorem densityMeasure_variation_apply : Specs.JointAnalysis.AN03.C03_03.densityMeasure_variation_apply.{u} :=
  @D11.Ch14.DensityMeasureVariation.densityMeasure_variation_apply.{u}

theorem real_complex_bound : Specs.JointAnalysis.AN03.C03_03.real_complex_bound.{u} := by
  intro X m ν f hf
  obtain ⟨hm, hi⟩ := (D11.Ch06.ScalarIntegral.scalarIntegrable_iff ν.variation f).mp hf
  have hc : complexIntegrable ν (fun x => (f x : ℂ)) :=
    (D11.Ch14.ScalarIntegration.complexIntegrable_iff _ _).mpr
      ⟨Complex.continuous_ofReal.measurable.comp hm, hi.ofReal⟩
  refine ⟨hc, ?_⟩
  intro E hE
  obtain ⟨he, hb⟩ := D11.Ch14.IntegralVariationBound.complex_integral_variation_bound
    ν (fun x => (f x : ℂ)) hc E hE
  refine ⟨he, ?_⟩
  simp only [Complex.norm_real] at hb
  exact hb

theorem real_complex_convergence :
    Specs.JointAnalysis.AN03.C03_03.real_complex_convergence.{u} := by
  intro X m ν F f g hF hf hg hdom hlim
  obtain ⟨hseq, hfin, _, _, ht⟩ :=
    D11.Ch14.IntegralVariationBound.complex_dominated_convergence ν
      (fun n x => (F n x : ℂ)) (fun x => (f x : ℂ)) g
      (fun n => Complex.continuous_ofReal.measurable.comp (hF n))
      (Complex.continuous_ofReal.measurable.comp hf) hg
      (fun n => by simp only [Complex.norm_real]; exact hdom n)
      (hlim.mono fun x hx => (Complex.continuous_ofReal.tendsto (f x)).comp hx)
  exact ⟨hseq, hfin, ht⟩

end JointAnalysis.AN03.C03_03
