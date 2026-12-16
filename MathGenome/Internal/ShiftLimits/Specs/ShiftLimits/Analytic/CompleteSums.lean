import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Power

namespace ShiftLimits.Analytic.CompleteSumsSpec

open Filter Set LocalUniformity
open LocalUniformity.ModelSpec (IsMaximizer)
open LocalUniformity.RoughSpec (minimumDistance twistedRoughSum)
open LocalUniformity.ScalarSpec (completeRemainder)
open LocalUniformity.PowerSpec (centered)

/-- For a far twist, both complete models have large minimum distance and
a power saving in their normalized rough means. -/
def farTwistsStatement : Prop :=
  ∃ γ κ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧ 0 < κ ∧
    ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → f 1 = 1 → IsMaximizer f X a →
        ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
          ∀ v : ℝ, |v| ≤ X ^ A →
            let T := modelLog X ^ (1 / 50 : ℝ)
            (ψ ≠ a.xi ∨ 2 * T < |v - a.tau|) →
            ∀ b : ArithmeticSequence, (b = completeExtension f ∨ b = ModelSpec.complete f X a) →
              γ * modelLogLog X < minimumDistance X (modelCutoff X) b ψ.character v T ∧
                ∀ Z ∈ Icc (modelLower X) (modelUpper X),
                  ‖twistedRoughSum (modelCutoff X) Z b ψ.character v‖ / Z ≤
                    K * modelLog X ^ (-κ)

/-- The complete difference at the selected frequency on the full window,
and at the nearby tested frequency on the shorter window. -/
def nearTwistsStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ A C : ℝ, 1 ≤ A → 1 ≤ C →
      ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → f 1 = 1 → IsMaximizer f X a →
        ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
          ∀ v : ℝ, |v| ≤ X ^ A →
            let T := modelLog X ^ (1 / 50 : ℝ)
            ψ = a.xi → |v - a.tau| ≤ 2 * T →
            (∀ Z ∈ Icc (modelLower X) (modelUpper X),
              ‖twistedRoughSum (modelCutoff X) Z (completeRemainder f X a)
                ψ.character a.tau‖ / Z ≤ K * modelLog X ^ (-(1 / 5 : ℝ))) ∧
            (∀ Z ∈ Icc (X * Real.exp (-(modelLogLog X ^ 5) / 2)) (modelUpper X),
              ‖twistedRoughSum (modelCutoff X) Z (completeRemainder f X a)
                ψ.character v‖ / Z ≤
                  K * ((1 + T) * modelLog X ^ (-(1 / 5 : ℝ)) + (modelLog X ^ 2)⁻¹))

/-- A common power saving for the complete difference and for the complete
extension when the selected pair lies beyond the test box. -/
def longSumsStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → f 1 = 1 → IsMaximizer f X a →
        DilSpec.LongTwistBound A C D κ K X (completeRemainder f X a) ∧
          ((modelLog X ^ C < (a.xi.character.conductor : ℝ) ∨
            X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) < |a.tau|) →
            DilSpec.LongTwistBound A C D κ K X (completeExtension f))

/-- The centered remainder is one-bounded and its small-prime dilation law
holds on every positive integer. -/
def remainderDilationStatement : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
    OneBounded f → CoprimeMultiplicative f → f 1 = 1 → IsMaximizer f X a →
    OneBounded (centered f X a) ∧ DilSpec.ExactPrimeDilations (modelCutoff X) (centered f X a) f

/-- Uniform cancellation at the fixed divisor scale, using the remainder whose
model and scalar were chosen at the original scale. -/
def centeredTransferStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ S : ℝ,
      ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        S ≤ X → S ≤ H → ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f → f 1 = 1 → IsMaximizer f X a →
        |AtomSpec.localUniformity F (centered f X a) (X / d) (H / d) /
          ((X / d) * (H / d))| < ε

end ShiftLimits.Analytic.CompleteSumsSpec
