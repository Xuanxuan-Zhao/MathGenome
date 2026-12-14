import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Circle
import Mathlib.Analysis.Asymptotics.Defs

open Filter
open scoped Asymptotics

namespace LocalUniformity.HeightExampleSpec

/-- The twist at height `(X/H)^j` has a fixed positive normalized local
polynomial bias, but its squared distance from all bounded-conductor primitive
twists diverges uniformly on every smaller-order height range. -/
def heightExampleStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∃ η : ℝ, 0 < η ∧
      ∀ (X H : ℕ → ℝ), Tendsto X atTop atTop → Tendsto H atTop atTop →
        H =o[atTop] X →
        let τ := fun i => (X i / H i) ^ j
        let f := fun i => archimedeanTwist (τ i)
        (∀ i, OneBounded (f i) ∧ CompletelyMultiplicative (f i)) ∧
        (∀ᶠ i in atTop, η ≤ CircleSpec.polynomialCorrelation j (f i) (X i) (H i)) ∧
        ∀ (Q : ℝ) (V : ℕ → ℝ), V =o[atTop] τ →
          ∀ A : ℝ, ∀ᶠ i in atTop,
            ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
              ξ.IsPrimitive → (ξ.conductor : ℝ) ≤ Q →
              ∀ v : ℝ, |v| ≤ V i →
                A ≤ pretentiousDistanceSq (f i) (characterTwist ξ v) (X i)

end LocalUniformity.HeightExampleSpec
