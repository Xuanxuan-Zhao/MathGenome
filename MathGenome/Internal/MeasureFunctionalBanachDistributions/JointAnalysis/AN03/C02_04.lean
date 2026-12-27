import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_04
import MathGenome.Internal.RealAnalysis.D11.Ch06.DominationInvariance

open Set MeasureTheory
open scoped ENNReal NNReal
universe u v w
noncomputable section
namespace JointAnalysis.AN03.C02_04

def simpleIntegral : Specs.JointAnalysis.AN03.C02_04.simpleIntegral_type.{u} := @D11.Ch05.SimpleIntegral.simpleIntegral.{u}
def nonnegativeIntegral : Specs.JointAnalysis.AN03.C02_04.nonnegativeIntegral_type.{u} := @D11.Ch05.NonnegativeIntegral.nonnegativeIntegral.{u}
def scalarIntegrable : Specs.JointAnalysis.AN03.C02_04.scalarIntegrable_type.{u} := @D11.Ch06.ScalarIntegral.scalarIntegrable.{u}
def scalarIntegral : Specs.JointAnalysis.AN03.C02_04.scalarIntegral_type.{u} := @D11.Ch06.ScalarIntegral.scalarIntegral.{u}

theorem representation_formula : Specs.JointAnalysis.AN03.C02_04.representation_formula.{u,v} :=
  @D11.Ch05.SimpleIntegral.representation_formula.{u,v}

theorem representation_independent : Specs.JointAnalysis.AN03.C02_04.representation_independent.{u,v,w} :=
  @D11.Ch05.SimpleIntegral.representation_independent.{u,v,w}

theorem level_formula : Specs.JointAnalysis.AN03.C02_04.level_formula.{u} :=
  @D11.Ch05.SimpleIntegral.level_formula.{u}

theorem finite_simple_supremum : Specs.JointAnalysis.AN03.C02_04.finite_simple_supremum.{u} :=
  @D11.Ch05.NonnegativeIntegral.finite_simple_supremum.{u}

theorem eq_lintegral : Specs.JointAnalysis.AN03.C02_04.eq_lintegral.{u} :=
  @D11.Ch05.NonnegativeIntegral.eq_lintegral.{u}

theorem simple_agreement : Specs.JointAnalysis.AN03.C02_04.simple_agreement.{u} :=
  @D11.Ch05.NonnegativeIntegral.simple_agreement.{u}

theorem additivity : Specs.JointAnalysis.AN03.C02_04.additivity.{u} :=
  @D11.Ch05.AlgebraNull.additivity.{u}

theorem homogeneity : Specs.JointAnalysis.AN03.C02_04.homogeneity.{u} :=
  @D11.Ch05.AlgebraNull.homogeneity.{u}

theorem monotonicity : Specs.JointAnalysis.AN03.C02_04.monotonicity.{u} :=
  @D11.Ch05.AlgebraNull.monotonicity.{u}

theorem restriction_indicator : Specs.JointAnalysis.AN03.C02_04.restriction_indicator.{u} :=
  @D11.Ch05.AlgebraNull.restriction_indicator.{u}

theorem restriction_indicator_mul : Specs.JointAnalysis.AN03.C02_04.restriction_indicator_mul.{u} :=
  @D11.Ch05.AlgebraNull.restriction_indicator_mul.{u}

theorem restriction_subtype : Specs.JointAnalysis.AN03.C02_04.restriction_subtype.{u} :=
  @D11.Ch05.AlgebraNull.restriction_subtype.{u}

theorem ae_invariance : Specs.JointAnalysis.AN03.C02_04.ae_invariance.{u} :=
  @D11.Ch05.AlgebraNull.ae_invariance.{u}

theorem scalarIntegrable_iff : Specs.JointAnalysis.AN03.C02_04.scalarIntegrable_iff.{u} :=
  @D11.Ch06.ScalarIntegral.scalarIntegrable_iff.{u}

theorem real_integrable_iff_parts : Specs.JointAnalysis.AN03.C02_04.real_integrable_iff_parts.{u} :=
  @D11.Ch06.ScalarIntegral.real_integrable_iff_parts.{u}

theorem real_integral_formula : Specs.JointAnalysis.AN03.C02_04.real_integral_formula.{u} :=
  @D11.Ch06.ScalarIntegral.real_integral_formula.{u}

theorem complex_integrable_iff_coordinates : Specs.JointAnalysis.AN03.C02_04.complex_integrable_iff_coordinates.{u} :=
  @D11.Ch06.ScalarIntegral.complex_integrable_iff_coordinates.{u}

theorem complex_integral_formula : Specs.JointAnalysis.AN03.C02_04.complex_integral_formula.{u} :=
  @D11.Ch06.ScalarIntegral.complex_integral_formula.{u}

theorem linearity : Specs.JointAnalysis.AN03.C02_04.linearity.{u} :=
  @D11.Ch06.LinearityOrder.linearity.{u}

theorem absolute_value_bound : Specs.JointAnalysis.AN03.C02_04.absolute_value_bound.{u} :=
  @D11.Ch06.LinearityOrder.absolute_value_bound.{u}

theorem ae_integrable_iff : Specs.JointAnalysis.AN03.C02_04.ae_integrable_iff.{u} :=
  @D11.Ch06.DominationInvariance.ae_integrable_iff.{u}

theorem ae_integral_eq : Specs.JointAnalysis.AN03.C02_04.ae_integral_eq.{u} :=
  @D11.Ch06.DominationInvariance.ae_integral_eq.{u}

theorem restriction : Specs.JointAnalysis.AN03.C02_04.restriction.{u} :=
  @D11.Ch06.DominationInvariance.restriction.{u}

theorem scalar_restriction_subtype : Specs.JointAnalysis.AN03.C02_04.scalar_restriction_subtype.{u} :=
  @D11.Ch06.DominationInvariance.restriction_subtype.{u}

private theorem extend_zero {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] [Zero Y] {E : Set X} (hE : MeasurableSet E)
    {f : E → Y} (hf : Measurable f) :
    ∃ g : X → Y, Measurable g ∧ (∀ x : E, g x = f x) ∧ E.indicator g = g := by
  classical
  let g : X → Y := fun x => if h : x ∈ E then f ⟨x, h⟩ else 0
  refine ⟨g, hf.dite (g := fun _ => 0) measurable_const hE, ?_, ?_⟩
  · intro x
    simp [g, x.property]
  · funext x
    by_cases hx : x ∈ E <;> simp [Set.indicator, g, hx]

theorem trace_nonnegative : Specs.JointAnalysis.AN03.C02_04.trace_nonnegative.{u} := by
  intro X _ μ E hE f hf
  obtain ⟨g, hg, he, hz⟩ := extend_zero hE hf
  refine ⟨g, hg, he, hz, ?_, ?_⟩
  · have h := restriction_subtype μ g E hg hE
    rw [funext he, hz] at h
    exact h
  · have h := restriction_indicator μ g E hg hE
    rw [hz] at h
    exact h

theorem trace_scalar : Specs.JointAnalysis.AN03.C02_04.trace_scalar.{u} := by
  intro X 𝕜 _ _ _ _ μ E hE f hf
  obtain ⟨g, hg, he, hz⟩ := extend_zero hE hf
  have hi : Integrable g μ ↔ IntegrableOn g E μ := by
    simpa only [hz] using (integrable_indicator_iff (μ := μ) (f := g) hE)
  have heq : (∫ x in E, g x ∂μ) = ∫ x, g x ∂μ := by
    simpa only [hz] using (integral_indicator (μ := μ) (f := g) hE).symm
  refine ⟨g, hg, he, hz, ?_, ?_, ?_, heq⟩
  · refine (D11.Ch06.ScalarIntegral.native_integrable_iff _ f hf).trans ?_
    refine Iff.trans ?_ (D11.Ch06.ScalarIntegral.native_integrable_iff μ g hg).symm
    rw [hi, integrableOn_iff_comap_subtypeVal hE, ← funext he]
    exact Iff.rfl
  · exact (D11.Ch06.ScalarIntegral.native_integrable_iff _ g hg).trans
      (hi.symm.trans (D11.Ch06.ScalarIntegral.native_integrable_iff μ g hg).symm)
  · rw [← funext he]
    exact (integral_subtype_comap hE g).trans heq

end JointAnalysis.AN03.C02_04
