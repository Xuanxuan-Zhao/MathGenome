import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Separate

open Filter LocalUniformity

namespace OrdinaryV89.SeparationSpec

/-- Lemma 28.2 and the quantitative bound and uniqueness conclusion for close pairs.
One constant and one eventual range work simultaneously for all the inputs. -/
def separationStatement : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧
    ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
      ModelSpec.AdmissiblePair X a → ModelSpec.AdmissiblePair X b →
      ((a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) →
        20 * γ * modelLogLog X ≤
          roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
            b.xi.character b.tau) ∧
      (∀ f : ArithmeticSequence, OneBounded f →
        roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ 2 * γ * modelLogLog X →
        roughDistanceSq X (modelCutoff X) f b.xi.character b.tau ≤ 2 * γ * modelLogLog X →
        roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
          b.xi.character b.tau ≤ 8 * γ * modelLogLog X ∧
        a.xi = b.xi ∧ |a.tau - b.tau| < 1)

/-- The companion interface used by downstream model arguments. -/
def companionSeparationStatement : Prop := LocalUniformity.SeparateSpec.separationStatement

end OrdinaryV89.SeparationSpec
