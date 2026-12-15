import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimePowers

open scoped BigOperators

namespace OrdinaryV89.CorrectionSpec

noncomputable section

abbrev completeExtension := LocalUniformity.completeExtension
abbrev primePowerCorrection := LocalUniformity.PrimePowersSpec.primePowerCorrection
abbrev dirichletConvolution := LocalUniformity.PrimePowersSpec.dirichletConvolution
abbrev correctionBound := LocalUniformity.PrimePowersSpec.correctionBound

def completeExtensionType := ArithmeticSequence → ArithmeticSequence
def primePowerCorrectionType := ArithmeticSequence → ArithmeticSequence
def dirichletConvolutionType := ArithmeticSequence → ArithmeticSequence → ArithmeticSequence
def correctionBoundType := ℝ

def completeExtensionStatement : Prop :=
  ∀ f : ArithmeticSequence,
    CompletelyMultiplicative (completeExtension f) ∧
    (∀ p : ℕ, p.Prime → completeExtension f p = f p) ∧
    (OneBounded f → OneBounded (completeExtension f))

def primePowerCorrectionStatement : Prop :=
  ∀ f : ArithmeticSequence,
    Multiplicative (primePowerCorrection f) ∧
    ∀ p a : ℕ, p.Prime → 0 < a →
      primePowerCorrection f (p ^ a) = f (p ^ a) - f p * f (p ^ (a - 1))

def correctionAtPrimeStatement : Prop :=
  ∀ f : ArithmeticSequence, Multiplicative f →
    ∀ p : ℕ, p.Prime → primePowerCorrection f p = 0

def correctionAtPrimePowerBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f →
    ∀ p a : ℕ, p.Prime → 0 < a → ‖primePowerCorrection f (p ^ a)‖ ≤ 2

def convolutionExtensionStatement : Prop :=
  ∀ f : ArithmeticSequence, Multiplicative f →
    ∀ n : ℕ, 0 < n →
      f n = dirichletConvolution (primePowerCorrection f) (completeExtension f) n

def eulerProductStatement : Prop :=
  Multipliable (fun p : Nat.Primes =>
    1 + 2 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (p.val : ℝ) ^ (-(3 / 4 : ℝ))))

def weightedCorrectionBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, Multiplicative f → OneBounded f →
    let weight := fun d : ℕ => ‖primePowerCorrection f d‖ / (d : ℝ) ^ (3 / 4 : ℝ)
    Summable weight ∧ (∑' d, weight d) ≤ correctionBound

def correctionOverIndexBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, Multiplicative f → OneBounded f →
    let weight := fun d : ℕ => ‖primePowerCorrection f d‖ / (d : ℝ)
    Summable weight ∧ (∑' d, weight d) ≤ correctionBound

def dominatedTailBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, Multiplicative f → OneBounded f →
    ∀ w : ArithmeticSequence, (∀ d : ℕ, 0 < d → ‖w d‖ ≤ ‖primePowerCorrection f d‖) →
      ∀ D : ℝ, 0 < D →
        let weight := fun d : ℕ => if D < (d : ℝ) then ‖w d‖ / (d : ℝ) else 0
        Summable weight ∧ (∑' d, weight d) ≤ correctionBound * D ^ (-(1 / 4 : ℝ))

def correctionTailBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, Multiplicative f → OneBounded f →
    ∀ D : ℝ, 0 < D →
      let weight := fun d : ℕ =>
        if D < (d : ℝ) then ‖primePowerCorrection f d‖ / (d : ℝ) else 0
      Summable weight ∧ (∑' d, weight d) ≤ correctionBound * D ^ (-(1 / 4 : ℝ))

end
end OrdinaryV89.CorrectionSpec
