import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData

open Filter

namespace LocalUniformity.SeparateSpec

/-- One fixed constant works for separation and for uniqueness of close pairs,
with the cutoff in X independent of the characters, twists and function. -/
def separationStatement : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧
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

end LocalUniformity.SeparateSpec
