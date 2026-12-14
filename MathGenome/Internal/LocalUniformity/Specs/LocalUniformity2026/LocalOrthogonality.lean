import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import Mathlib.Topology.Order.Basic

open Filter
open scoped Topology

namespace LocalUniformity.LocalOrthogonalitySpec

/-- Uniform local orthogonality of Liouville and Möbius for every
positive divergent lower cutoff that eventually lies below the centre. -/
def localOrthogonalityStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ L : ℝ → ℝ, (∀ X, 0 < L X) → Tendsto L atTop atTop →
      (∀ᶠ X in atTop, L X ≤ X) →
      Tendsto (fun X => sSup ((fun H =>
        (AtomSpec.localUniformity F liouville X H + AtomSpec.localUniformity F moebius X H) /
          (X * H)) '' Set.Icc (L X) X)) atTop (𝓝 0)

/-- The two multiplicative functions can carry independently chosen fixed
bounded periodic weights, including the constant weight one. -/
def periodicLocalOrthogonalityStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ wLiouville wMoebius : ArithmeticSequence, BoundedPeriodic wLiouville → BoundedPeriodic wMoebius →
    ∀ L : ℝ → ℝ, (∀ X, 0 < L X) → Tendsto L atTop atTop →
      (∀ᶠ X in atTop, L X ≤ X) →
      Tendsto (fun X => sSup ((fun H =>
        (AtomSpec.localUniformity F (fun n => liouville n * wLiouville n) X H +
          AtomSpec.localUniformity F (fun n => moebius n * wMoebius n) X H) /
          (X * H)) '' Set.Icc (L X) X)) atTop (𝓝 0)

end LocalUniformity.LocalOrthogonalitySpec
