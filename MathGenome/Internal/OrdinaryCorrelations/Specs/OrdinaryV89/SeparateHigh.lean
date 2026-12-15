import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs

namespace OrdinaryV89.SeparateHighSpec

open Filter LocalUniformity

/-- The large frequency difference case of Lemma 28.2, uniformly over
all admissible pairs at a sufficiently large real scale. -/
def separateHighStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    ∀ a b : ModelPair, ModelSpec.AdmissiblePair X a → ModelSpec.AdmissiblePair X b →
      Real.exp (modelLog X ^ (1 / 3 : ℝ)) < |a.tau - b.tau| →
      c * modelLogLog X ≤
        roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
          b.xi.character b.tau

end OrdinaryV89.SeparateHighSpec
