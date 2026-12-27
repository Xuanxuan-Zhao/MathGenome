import MathGenome.Internal.RealAnalysis.Specs.D11.Ch14.IntegralVariationBound
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch14.DensityMeasureVariation

open MeasureTheory Filter
open scoped Topology
universe u
noncomputable section
namespace Specs.JointAnalysis.AN03.C03_03

def signedIntegrable_type := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_type.{u}
def signedIntegrable_value := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_value.{u}
def signedIntegral_type := @Specs.D11.Ch14.ScalarIntegration.signedIntegral_type.{u}
def signedIntegral_value := @Specs.D11.Ch14.ScalarIntegration.signedIntegral_value.{u}
def signedIntegrable_iff : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_iff.{u}
def signed_parts_integrable : Prop := @Specs.D11.Ch14.ScalarIntegration.signed_parts_integrable.{u}
def signedIntegrable_add : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_add.{u}
def signedIntegrable_const_mul : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_const_mul.{u}
def signedIntegral_add : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegral_add.{u}
def signedIntegral_const_mul : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegral_const_mul.{u}
def signedIntegrable_add_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_add_measure.{u}
def signedIntegral_add_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegral_add_measure.{u}
def signedIntegrable_smul_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegrable_smul_measure.{u}
def signedIntegral_smul_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.signedIntegral_smul_measure.{u}
def complexIntegrable_type := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_type.{u}
def complexIntegrable_value := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_value.{u}
def complexIntegral_type := @Specs.D11.Ch14.ScalarIntegration.complexIntegral_type.{u}
def complexIntegral_value := @Specs.D11.Ch14.ScalarIntegration.complexIntegral_value.{u}
def complexIntegrable_iff : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_iff.{u}
def complex_parts_integrable : Prop := @Specs.D11.Ch14.ScalarIntegration.complex_parts_integrable.{u}
def complexIntegrable_add : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_add.{u}
def complexIntegrable_const_mul : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_const_mul.{u}
def complexIntegral_add : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegral_add.{u}
def complexIntegral_const_mul : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegral_const_mul.{u}
def complexIntegrable_add_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_add_measure.{u}
def complexIntegral_add_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegral_add_measure.{u}
def complexIntegrable_smul_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegrable_smul_measure.{u}
def complexIntegral_smul_measure : Prop := @Specs.D11.Ch14.ScalarIntegration.complexIntegral_smul_measure.{u}

def signed_integral_variation_bound : Prop := @Specs.D11.Ch14.IntegralVariationBound.signed_integral_variation_bound.{u}
def signed_dominated_convergence : Prop := @Specs.D11.Ch14.IntegralVariationBound.signed_dominated_convergence.{u}
def complex_integral_variation_bound : Prop := @Specs.D11.Ch14.IntegralVariationBound.complex_integral_variation_bound.{u}
def complex_dominated_convergence : Prop := @Specs.D11.Ch14.IntegralVariationBound.complex_dominated_convergence.{u}

def densityMeasure_type := @Specs.D11.Ch14.DensityMeasureVariation.densityMeasure_type.{u}
def densityMeasure_value := @Specs.D11.Ch14.DensityMeasureVariation.densityMeasure_value.{u}
def densityMeasure_apply : Prop := @Specs.D11.Ch14.DensityMeasureVariation.densityMeasure_apply.{u}
def densityMeasure_finite : Prop := @Specs.D11.Ch14.DensityMeasureVariation.densityMeasure_finite.{u}
def densityMeasure_countable_additivity : Prop := @Specs.D11.Ch14.DensityMeasureVariation.densityMeasure_countable_additivity.{u}
def densityMeasure_variation_apply : Prop := @Specs.D11.Ch14.DensityMeasureVariation.densityMeasure_variation_apply.{u}

open Specs.D11.Ch06.ScalarIntegral

def real_complex_bound : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : ComplexMeasure X) (f : X → ℝ),
    scalarIntegrable_value ν.variation f →
    complexIntegrable_value ν (fun x => (f x : ℂ)) ∧
    ∀ E : Set X, MeasurableSet E →
      ∃ h : complexIntegrable_value ν (E.indicator fun x => (f x : ℂ)),
        ‖complexIntegral_value ν _ h‖ ≤ ∫ x in E, ‖f x‖ ∂ν.variation

def real_complex_convergence : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : ComplexMeasure X)
    (F : ℕ → X → ℝ) (f g : X → ℝ),
    (∀ n, Measurable (F n)) → Measurable f → scalarIntegrable_value ν.variation g →
    (∀ n, ∀ᵐ x ∂ν.variation, ‖F n x‖ ≤ g x) →
    (∀ᵐ x ∂ν.variation, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    ∃ (hF : ∀ n, complexIntegrable_value ν (fun x => (F n x : ℂ)))
      (hf : complexIntegrable_value ν (fun x => (f x : ℂ))),
      Tendsto (fun n => complexIntegral_value ν _ (hF n)) atTop
        (𝓝 (complexIntegral_value ν _ hf))

end Specs.JointAnalysis.AN03.C03_03
