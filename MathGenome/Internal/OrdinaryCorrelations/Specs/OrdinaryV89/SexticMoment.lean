import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

/-! The prime-power coefficient estimate of Appendix B, Lemma B.1. -/

namespace OrdinaryV89.SexticMoment.Spec

/-- The threshold is absolute and the bound is uniform over the eligible
primitive characters and real twists. -/
def primePowerCoefficients : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ (m : ℕ), m₀ ≤ m →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
        ψ.IsPrimitive → ¬ sexticExceptional ψ v →
        Real.log (sexticHeight ψ v) ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) →
        ‖sexticCoefficient ψ v m‖ ≤ Real.exp (-(5 / 10 ^ 7 : ℝ) * m)

end OrdinaryV89.SexticMoment.Spec
