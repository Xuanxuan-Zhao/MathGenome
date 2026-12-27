import MathGenome.Internal.RealAnalysis.Specs.D11.Ch05.SimpleIntegral
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch05.NonnegativeIntegral
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch05.AlgebraNull
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch06.ScalarIntegral
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch06.LinearityOrder
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch06.DominationInvariance

open Set MeasureTheory
open scoped ENNReal NNReal
universe u v w
noncomputable section
namespace Specs.JointAnalysis.AN03.C02_04

def simpleIntegral_type := @Specs.D11.Ch05.SimpleIntegral.simpleIntegral_type.{u}
def simpleIntegral_value := @Specs.D11.Ch05.SimpleIntegral.simpleIntegral_value.{u}
def nonnegativeIntegral_type := @Specs.D11.Ch05.NonnegativeIntegral.nonnegativeIntegral_type.{u}
def nonnegativeIntegral_value := @Specs.D11.Ch05.NonnegativeIntegral.nonnegativeIntegral_value.{u}
def scalarIntegrable_type := @Specs.D11.Ch06.ScalarIntegral.scalarIntegrable_type.{u}
def scalarIntegrable_value := @Specs.D11.Ch06.ScalarIntegral.scalarIntegrable_value.{u}
def scalarIntegral_type := @Specs.D11.Ch06.ScalarIntegral.scalarIntegral_type.{u}
def scalarIntegral_value := @Specs.D11.Ch06.ScalarIntegral.scalarIntegral_value.{u}

def representation_formula : Prop := Specs.D11.Ch05.SimpleIntegral.representation_formula.{u,v}
def representation_independent : Prop := Specs.D11.Ch05.SimpleIntegral.representation_independent.{u,v,w}
def level_formula : Prop := Specs.D11.Ch05.SimpleIntegral.level_formula.{u}
def finite_simple_supremum : Prop := Specs.D11.Ch05.NonnegativeIntegral.finite_simple_supremum.{u}
def eq_lintegral : Prop := Specs.D11.Ch05.NonnegativeIntegral.eq_lintegral.{u}
def simple_agreement : Prop := Specs.D11.Ch05.NonnegativeIntegral.simple_agreement.{u}
def additivity : Prop := Specs.D11.Ch05.AlgebraNull.additivity.{u}
def homogeneity : Prop := Specs.D11.Ch05.AlgebraNull.homogeneity.{u}
def monotonicity : Prop := Specs.D11.Ch05.AlgebraNull.monotonicity.{u}
def restriction_indicator : Prop := Specs.D11.Ch05.AlgebraNull.restriction_indicator.{u}
def restriction_indicator_mul : Prop := Specs.D11.Ch05.AlgebraNull.restriction_indicator_mul.{u}
def restriction_subtype : Prop := Specs.D11.Ch05.AlgebraNull.restriction_subtype.{u}
def ae_invariance : Prop := Specs.D11.Ch05.AlgebraNull.ae_invariance.{u}
def scalarIntegrable_iff : Prop := Specs.D11.Ch06.ScalarIntegral.scalarIntegrable_iff.{u}
def real_integrable_iff_parts : Prop := Specs.D11.Ch06.ScalarIntegral.real_integrable_iff_parts.{u}
def real_integral_formula : Prop := Specs.D11.Ch06.ScalarIntegral.real_integral_formula.{u}
def complex_integrable_iff_coordinates : Prop := Specs.D11.Ch06.ScalarIntegral.complex_integrable_iff_coordinates.{u}
def complex_integral_formula : Prop := Specs.D11.Ch06.ScalarIntegral.complex_integral_formula.{u}
def linearity : Prop := Specs.D11.Ch06.LinearityOrder.linearity.{u}
def absolute_value_bound : Prop := Specs.D11.Ch06.LinearityOrder.absolute_value_bound.{u}
def ae_integrable_iff : Prop := Specs.D11.Ch06.DominationInvariance.ae_integrable_iff.{u}
def ae_integral_eq : Prop := Specs.D11.Ch06.DominationInvariance.ae_integral_eq.{u}
def restriction : Prop := Specs.D11.Ch06.DominationInvariance.restriction.{u}
def scalar_restriction_subtype : Prop := Specs.D11.Ch06.DominationInvariance.restriction_subtype.{u}

def trace_nonnegative : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : Set X),
    MeasurableSet E → ∀ f : E → ℝ≥0∞, Measurable f →
    ∃ g : X → ℝ≥0∞, Measurable g ∧ (∀ x : E, g x = f x) ∧ E.indicator g = g ∧
      nonnegativeIntegral_value (μ.comap (Subtype.val : E → X)) f =
        nonnegativeIntegral_value μ g ∧
      nonnegativeIntegral_value (μ.restrict E) g = nonnegativeIntegral_value μ g

def trace_scalar : Prop :=
  ∀ {X : Type u} {𝕜 : Type} [MeasurableSpace X] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (E : Set X),
    MeasurableSet E → ∀ f : E → 𝕜, Measurable f →
    ∃ g : X → 𝕜, Measurable g ∧ (∀ x : E, g x = f x) ∧ E.indicator g = g ∧
      (scalarIntegrable_value (μ.comap (Subtype.val : E → X)) f ↔
        scalarIntegrable_value μ g) ∧
      (scalarIntegrable_value (μ.restrict E) g ↔ scalarIntegrable_value μ g) ∧
      (∫ x, f x ∂(μ.comap (Subtype.val : E → X))) = (∫ x, g x ∂μ) ∧
      (∫ x in E, g x ∂μ) = (∫ x, g x ∂μ)

end Specs.JointAnalysis.AN03.C02_04
