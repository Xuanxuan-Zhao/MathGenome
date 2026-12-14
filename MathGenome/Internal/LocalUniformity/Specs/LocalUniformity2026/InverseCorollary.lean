import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

open Filter
open scoped Topology

namespace LocalUniformity.InverseCorollarySpec

/-- Corollary 1.6 along arbitrary admissible sequences of real centres and lengths.
Divergence of the minimum is expressed by the eventual strict lower bound on all
values in its defining range. -/
def inverseCorollaryStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ f : ArithmeticSequence, OneBounded f → CoprimeMultiplicative f →
    ∀ X H : ℕ → ℝ, Tendsto H atTop atTop →
    (∀ᶠ j in atTop, ShortAdmissible (X j) (H j)) →
    (∀ (Q : ℕ) (C : ℝ), 1 ≤ Q → 1 ≤ C → ∀ D : ℝ,
      ∀ᶠ j in atTop, ∀ (ξ : ModelCharacter) (τ : ℝ),
        ξ.character.conductor ≤ Q → |τ| ≤ C * (X j / H j) ^ (k + 1) →
        D < pretentiousDistanceSq f (characterTwist ξ.character τ) (X j)) →
    Tendsto (fun j => AtomSpec.localUniformity F f (X j) (H j) / (X j * H j)) atTop (𝓝 0)

/-- The constant multiplicative function and constant observable have full
asymptotic correlation, with the error from counting integer points. -/
def constantCorrelationStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d), 1 ≤ k →
    OneBounded (fun _ => 1) ∧ CoprimeMultiplicative (fun _ => 1) ∧
    AtomSpec.IsFixedObservable B (fun _ => 1) ∧
    (∀ X H : ℝ, ShortAdmissible X H →
      |AtomSpec.localUniformity (M := M) (fun _ => 1) (fun _ => 1) X H / (X * H) - 1| ≤
        1 / H) ∧
    (∀ X H : ℕ → ℝ, Tendsto H atTop atTop →
      (∀ᶠ j in atTop, ShortAdmissible (X j) (H j)) →
      Tendsto (fun j => AtomSpec.localUniformity (M := M) (fun _ => 1) (fun _ => 1)
        (X j) (H j) / (X j * H j)) atTop (𝓝 1))

end LocalUniformity.InverseCorollarySpec
