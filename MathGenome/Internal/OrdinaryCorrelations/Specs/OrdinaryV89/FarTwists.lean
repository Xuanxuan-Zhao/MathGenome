import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FarTwists

namespace OrdinaryV89.FarTwistsSpec

open Filter Set LocalUniformity LocalUniformity.ModelSpec LocalUniformity.RoughSpec

/-- The far-twist bounds for both complete models, with the separation constant
from Lemma 28.2 and a saving exponent independent of the test bounds. -/
def farTwistsStatement : Prop :=
  ∃ γ κ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧ LocalUniformity.FarTwistsSpec.IsSeparationConstant γ ∧
    0 < κ ∧ ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ¬ ZeroOnPositive f → IsMaximizer f X a →
        ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
          ∀ v : ℝ, |v| ≤ X ^ A →
            let T := modelLog X ^ (1 / 50 : ℝ)
            ((⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
              ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨ 2 * T < |v - a.tau|) →
            ∀ b : ArithmeticSequence,
              (b = completeExtension f ∨ b = complete f X a) →
              (γ * modelLogLog X < minimumDistance X (modelCutoff X) b ψ.character v T) ∧
              ∀ Z ∈ Icc (modelLower X) (modelUpper X),
                ‖twistedRoughSum (modelCutoff X) Z b ψ.character v‖ / Z ≤ K * modelLog X ^ (-κ)

/-- The canonical companion interface with the same separation witness. -/
def companionFarTwistsStatement : Prop := LocalUniformity.FarTwistsSpec.farTwistsStatement

end OrdinaryV89.FarTwistsSpec
