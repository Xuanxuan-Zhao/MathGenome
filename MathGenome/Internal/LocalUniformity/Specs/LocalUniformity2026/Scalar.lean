import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FarTwists
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dil

namespace LocalUniformity.ScalarSpec

open Filter Set

noncomputable section

def completeRemainder (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) :
    ArithmeticSequence :=
  fun n => completeExtension f n - ModelSpec.coefficient f X a * ModelSpec.complete f X a n

def coefficientSizeStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
      ModelSpec.IsMaximizer f X a → ‖ModelSpec.coefficient f X a‖ ≤ 1 + ε

def nearAtCenterStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 1 ≤ A → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
      ModelSpec.IsMaximizer f X a →
      |a.tau| ≤ X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) →
      ∀ Z ∈ Icc (modelLower X) (modelUpper X),
        ‖RoughSpec.twistedRoughSum (modelCutoff X) Z (completeRemainder f X a)
            a.xi.character a.tau‖ ≤ K * (Z * modelLog X ^ (-(1 / 5 : ℝ)))

def roughDifferenceStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
        ModelSpec.IsMaximizer f X a →
        ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
          ∀ v : ℝ, |v| ≤ X ^ A →
            ∀ Z ∈ Icc (X * Real.exp (-(modelLogLog X ^ 5) / 2)) (modelUpper X),
              ‖RoughSpec.twistedRoughSum (modelCutoff X) Z (completeRemainder f X a)
                  ψ.character v‖ ≤ K * (Z * modelLog X ^ (-κ))

def longSumsStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
        ModelSpec.IsMaximizer f X a →
        DilSpec.LongTwistBound A C D κ K X (completeRemainder f X a) ∧
        (((a.xi.character.conductor : ℝ) > modelLog X ^ C ∨
            X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) < |a.tau|) →
          DilSpec.LongTwistBound A C D κ K X (completeExtension f))

end

end LocalUniformity.ScalarSpec
