import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongProduct

open Filter
open scoped BigOperators

namespace OrdinaryV89.ModelLongTwistSpec

open LocalUniformity (modelCutoff modelSequence primesUpTo)
open LocalUniformity.LongProductSpec
  (twistedModel eulerFactor dyadicMean HasDivisorCoefficients)

noncomputable section

/-- The normalized branch of the selected model uses the prime-power model
for the selected primitive character and the same frequency. -/
def modelSequenceStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (pair : LocalUniformity.ModelPair),
    Multiplicative f →
      LocalUniformity.ModelSpec.model f X pair =
        modelSequence (modelCutoff X) f pair.xi.character pair.tau

/-- Above the inducing level, the cutoff gives a divisor expansion supported on smooth integers. -/
def divisorCoefficientsStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
      (τ : ℝ) (h : q ∣ Q), (Q : ℝ) ≤ R →
        HasDivisorCoefficients R (twistedModel R f ξ τ h)

/-- The Euler product approximates the mean on the real interval `(X, 2X]`.
The error tends to zero uniformly over the inputs and either permitted level. -/
def modelMeanStatement : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q),
      ξ.IsPrimitive → ∀ (τ : ℝ) (h : q ∣ Q), q ≤ B →
        (Q = Nat.lcm 2 q ∨ (Q = q ∧ CompletelyMultiplicative f)) →
        let a := twistedModel (modelCutoff X) f ξ τ h
        ‖dyadicMean a X - ∏ p ∈ primesUpTo (modelCutoff X), eulerFactor a p‖ ≤ ε

def oddFactorStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
      (τ : ℝ) (h : q ∣ Q) (p : ℕ), p.Prime → (p : ℝ) ≤ R → 3 ≤ p → ¬ p ∣ Q →
      let E := eulerFactor (twistedModel R f ξ τ h) p
      0 < ‖E‖ ∧
        |Real.log ‖E‖ +
          (1 - (f p * star (characterTwist ξ τ p)).re) / (p : ℝ)| ≤ C / (p : ℝ) ^ 2

/-- A prime dividing the induced level contributes `1 - 1/p`, in particular
one half at two when the level is `lcm 2 q`. -/
def levelFactorStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q Q : ℕ} [NeZero q] [NeZero Q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (h : q ∣ Q) (p : ℕ), p.Prime → p ∣ Q →
      eulerFactor (twistedModel R f ξ τ h) p = 1 - (p : ℂ)⁻¹

/-- The unpadded level is allowed for completely multiplicative inputs. -/
def twoFactorStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → CompletelyMultiplicative f →
    ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (τ : ℝ), 2 ≤ R →
      let a := twistedModel R f ξ τ (dvd_refl q)
      eulerFactor a 2 = (1 - (2 : ℂ)⁻¹) / (1 - a 2 / 2) ∧
        1 / 3 ≤ ‖eulerFactor a 2‖

/-- A fixed bound on the full squared distance gives a uniform positive
lower bound for both the Euler product and the twisted model mean. -/
def modelLowerBoundStatement : Prop :=
  ∀ (B : ℕ) (D : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q),
      ξ.IsPrimitive → ∀ (τ : ℝ) (h : q ∣ Q), q ≤ B →
        (Q = Nat.lcm 2 q ∨ (Q = q ∧ CompletelyMultiplicative f)) →
        pretentiousDistanceSq f (characterTwist ξ τ) X ≤ D →
        let a := twistedModel (modelCutoff X) f ξ τ h
        c ≤ ‖∏ p ∈ primesUpTo (modelCutoff X), eulerFactor a p‖ ∧
          c ≤ ‖dyadicMean a X‖

end
end OrdinaryV89.ModelLongTwistSpec
