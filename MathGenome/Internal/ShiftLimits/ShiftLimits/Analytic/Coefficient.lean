import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Coefficient
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticCoefficients

namespace ShiftLimits.Analytic.Coefficient

theorem epsilonThree_values : Spec.epsilonThreeValues :=
  OrdinaryV89.epsilonThree_values

theorem epsilonThree_primitive : Spec.epsilonThreePrimitive :=
  OrdinaryV89.epsilonThree_primitive

/-- The absolute coefficient bound in Appendix B, Lemma B.1. -/
theorem prime_power_coefficients : Spec.primePowerCoefficients := by
  obtain ⟨m₀, hm₀, h⟩ := OrdinaryV89.SexticMoment.prime_power_coefficients
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm q _ ψ v hprimitive hexception hheight
  have heligible : ¬ OrdinaryV89.sexticExceptional ψ v := by
    simpa only [OrdinaryV89.sexticExceptional, OrdinaryV89.sexticExceptionalCharacters,
      Set.mem_insert_iff, Set.mem_singleton_iff] using hexception
  exact h m hm ψ v hprimitive heligible hheight

end ShiftLimits.Analytic.Coefficient
