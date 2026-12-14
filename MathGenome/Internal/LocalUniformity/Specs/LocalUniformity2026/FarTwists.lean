import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rough

namespace LocalUniformity.FarTwistsSpec

open Filter Set

noncomputable section

/-- The scalar bound, with the additive error tending to zero uniformly in the input. -/
def coefficientBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
      ModelSpec.IsMaximizer f X a →
      ‖ModelSpec.coefficient f X a‖ ≤
        K * Real.exp (-roughDistanceSq X (modelCutoff X) f a.xi.character a.tau / 2) + ε

/-- The separation and close-pair uniqueness estimates for the same witness γ. -/
def IsSeparationConstant (γ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop,
    ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
      (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂),
      ψ₁.IsPrimitive → ψ₂.IsPrimitive →
      (ψ₁.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) →
      (ψ₂.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) →
      ∀ v₁ v₂ : ℝ, |v₁| ≤ modelHeight X → |v₂| ≤ modelHeight X →
        ((⟨q₁, ψ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, ψ₂⟩ ∨
            1 ≤ |v₁ - v₂| →
          20 * γ * modelLogLog X ≤
            roughDistanceSq X (modelCutoff X) (characterTwist ψ₁ v₁) ψ₂ v₂) ∧
        (∀ f : ArithmeticSequence, OneBounded f → CoprimeMultiplicative f →
          roughDistanceSq X (modelCutoff X) f ψ₁ v₁ ≤ 2 * γ * modelLogLog X →
          roughDistanceSq X (modelCutoff X) f ψ₂ v₂ ≤ 2 * γ * modelLogLog X →
          (⟨q₁, ψ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨q₂, ψ₂⟩ ∧
            |v₁ - v₂| < 1)

/-- Distance lower bounds and rough sum estimates for all twists outside the model's
character and frequency window. The saving exponent is independent of A and C. -/
def farTwistsStatement : Prop :=
  ∃ γ κ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧ IsSeparationConstant γ ∧ 0 < κ ∧
    ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
        ModelSpec.IsMaximizer f X a →
        ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
          ∀ v : ℝ, |v| ≤ X ^ A →
            let T := modelLog X ^ (1 / 50 : ℝ)
            ((⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
              ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨ 2 * T < |v - a.tau|) →
            ∀ b : ArithmeticSequence,
              (b = completeExtension f ∨ b = ModelSpec.complete f X a) →
              (∀ β ∈ Icc (-T) T,
                γ * modelLogLog X < roughDistanceSq X (modelCutoff X) b ψ.character (v + β)) ∧
              ∀ Z ∈ Icc (modelLower X) (modelUpper X),
                ‖RoughSpec.twistedRoughSum (modelCutoff X) Z b ψ.character v‖ ≤
                  K * (Z * modelLog X ^ (-κ))

end

end LocalUniformity.FarTwistsSpec
