import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The two congruence-saturation assertions of SA14. -/

namespace TopicsUA.CSP.Strong.ChainCongruenceSaturationSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u

/-- Saturating the domains of a relative strong chain gives a strong chain.
The monotone surjection identifies the successive equal domains that are skipped. -/
def strongChainSaturation : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C B : Set A}
    (α : Congruence M), isStrong M () B →
    ∀ c : Chain M () C B,
      ∃ d : Chain M () (saturation α C) (saturation α B),
        ∃ index : Fin (c.length + 1) → Fin (d.length + 1),
          Monotone index ∧ Function.Surjective index ∧
            ∀ i, d.domain (index i) = saturation α (c.domain i)

/-- Saturation by a smaller congruence preserves an individual dividing step
at its original congruence and with its original dividing type. -/
def dividingStepSaturation : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C B : Set A}
    {α σ : Congruence M} {t : DividingType}, α ≤ σ →
      dividingStep () t σ C B →
      dividingStep () t σ (saturation α C) (saturation α B)

end TopicsUA.CSP.Strong.ChainCongruenceSaturationSpec
