import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalOrthogonality

open Filter OrdinaryV89
open scoped Topology

namespace ShiftLimits.Analytic.LocalUniformSpec

open LocalUniformity (NilpotentLieGroup FilteredNilmanifold AdaptedIntegralBasis)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)

/-- Uniform decay of the normalized real-window integral for each fixed nil test. -/
def localOrthogonalityStatement.{u,v} : Prop :=
  ∀ (b : ArithmeticSequence), (OneBounded b ∧ Multiplicative b ∧ D b) ∨ ZeroOnPositive b →
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ H₀ : ℝ → ℝ, Tendsto H₀ atTop atTop → (∀ᶠ X in atTop, H₀ X ≤ X) →
      Tendsto (fun X => sSup ((fun H => localUniformity F b X H / (X * H)) ''
        Set.Icc (H₀ X) X)) atTop (𝓝 0)

/-- Uniform decay with a fixed bounded periodic multiplier on the arithmetic input. -/
def periodicLocalOrthogonalityStatement.{u,v} : Prop :=
  ∀ (b : ArithmeticSequence), (OneBounded b ∧ Multiplicative b ∧ D b) ∨ ZeroOnPositive b →
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ w : ArithmeticSequence, BoundedPeriodic w →
    ∀ H₀ : ℝ → ℝ, Tendsto H₀ atTop atTop → (∀ᶠ X in atTop, H₀ X ≤ X) →
      Tendsto (fun X => sSup ((fun H =>
        localUniformity F (fun n => b n * w n) X H / (X * H)) ''
        Set.Icc (H₀ X) X)) atTop (𝓝 0)

/-- The direct implication (D) ⇒ (U), with real cutoffs and integer word lengths. -/
def distanceImpliesUniformityStatement : Prop :=
  ∀ (b : ArithmeticSequence), (OneBounded b ∧ Multiplicative b ∧ D b) ∨ ZeroOnPositive b →
    ∀ s : ℕ, 2 ≤ s →
      Tendsto (fun p : ℝ × ℕ => dyadicCubeAverage s p.2 b p.1) ordinaryWindows (𝓝 0)

end ShiftLimits.Analytic.LocalUniformSpec
