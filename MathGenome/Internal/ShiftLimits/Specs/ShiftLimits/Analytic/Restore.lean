import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Correction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongRemainder

namespace ShiftLimits.Analytic.RestoreSpec

open LocalUniformity PrimePowersSpec

noncomputable section

/-- The completely multiplicative extension uses the prime values of the original input. -/
def completeExtensionStatement : Prop :=
  ∀ f : ArithmeticSequence,
    OrdinaryV89.CompletelyMultiplicative (completeExtension f) ∧
    (∀ p : ℕ, p.Prime → completeExtension f p = f p) ∧
    (OneBounded f → OneBounded (completeExtension f))

/-- The correction is the normalized multiplicative extension of its prime-power values. -/
def correctionStatement : Prop :=
  ∀ f : ArithmeticSequence,
    OrdinaryV89.Multiplicative (primePowerCorrection f) ∧
    ∀ p a : ℕ, p.Prime → 0 < a →
      primePowerCorrection f (p ^ a) = f (p ^ a) - f p * f (p ^ (a - 1))

def correctionAtPrimeStatement : Prop :=
  ∀ f : ArithmeticSequence, OrdinaryV89.Multiplicative f →
    ∀ p : ℕ, p.Prime → primePowerCorrection f p = 0

def correctionAtPrimePowerBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f →
    ∀ p a : ℕ, p.Prime → 0 < a → ‖primePowerCorrection f (p ^ a)‖ ≤ 2

/-- The constant C₀ is the convergent, input-independent product in the companion proof. -/
def eulerProductStatement : Prop :=
  Multipliable (fun p : Nat.Primes =>
    1 + 2 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (p.val : ℝ) ^ (-(3 / 4 : ℝ)))) ∧
    1 ≤ correctionBound

def weightedCorrectionBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, OrdinaryV89.Multiplicative f → OneBounded f →
    let weight := fun d : ℕ => ‖primePowerCorrection f d‖ / (d : ℝ) ^ (3 / 4 : ℝ)
    Summable weight ∧ (∑' d, weight d) ≤ correctionBound

def reciprocalCorrectionBoundStatement : Prop :=
  ∀ f : ArithmeticSequence, OrdinaryV89.Multiplicative f → OneBounded f →
    let weight := fun d : ℕ => ‖primePowerCorrection f d‖ / (d : ℝ)
    Summable weight ∧ (∑' d, weight d) ≤ correctionBound

/-- The coefficient-tail bound applies also to any pointwise dominated coefficients. -/
def correctionTailStatement : Prop :=
  ∀ f : ArithmeticSequence, OrdinaryV89.Multiplicative f → OneBounded f →
    ∀ w : ArithmeticSequence, (∀ d : ℕ, 0 < d → ‖w d‖ ≤ ‖primePowerCorrection f d‖) →
      ∀ D₀ : ℝ, 0 < D₀ →
        let weight := fun d : ℕ => if D₀ < (d : ℝ) then ‖w d‖ / (d : ℝ) else 0
        Summable weight ∧ (∑' d, weight d) ≤ correctionBound * D₀ ^ (-(1 / 4 : ℝ))

def convolutionExtensionStatement : Prop :=
  ∀ f : ArithmeticSequence, OrdinaryV89.Multiplicative f →
    ∀ n : ℕ, 0 < n →
      f n = dirichletConvolution (primePowerCorrection f) (completeExtension f) n

open ModelSpec in
/-- The two restoring identities for the model and scalar evaluated at the original X. -/
def modelConvolutionsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair), OrdinaryV89.Multiplicative f →
    let u := primePowerCorrection f
    let uR := smoothCorrection (modelCutoff X) f
    let g := model f X a
    let gc := complete f X a
    let c := coefficient f X a
    let rc : ArithmeticSequence := fun n => (completeExtension f n - c * gc n) / 3
    ∀ n : ℕ, 0 < n →
      g n = dirichletConvolution uR gc n ∧
      f n - c * g n =
        3 * dirichletConvolution u rc n + c * dirichletConvolution (fun d => u d - uR d) gc n

/-- All positive indices of the second correction convolution are above the cutoff. -/
def correctionDifferenceSupportStatement : Prop :=
  ∀ (f : ArithmeticSequence) (R : ℝ) (d : ℕ), 0 < d → (d : ℝ) ≤ R →
    primePowerCorrection f d - smoothCorrection R f d = 0

def integratedTailStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ), AtomSpec.IsFixedObservable B F →
    ∀ f : ArithmeticSequence, OrdinaryV89.Multiplicative f → OneBounded f →
    ∀ w a : ArithmeticSequence, OneBounded a →
      (∀ d : ℕ, 0 < d → ‖w d‖ ≤ ‖primePowerCorrection f d‖) →
      ∀ X H D₀ : ℝ, 0 < H → H ≤ X → 0 < D₀ →
        AtomSpec.localUniformity F (convolutionTail w a D₀) X H ≤
          3 * correctionBound * X * H * D₀ ^ (-(1 / 4 : ℝ))

def normalizedDilationStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ), AtomSpec.IsFixedObservable B F →
    ∀ w a : ArithmeticSequence, OneBounded a → ∀ d : ℕ, 0 < d →
      ∀ X H : ℝ, 0 < H → H ≤ X →
        AtomSpec.localUniformity F (convolutionTerm w a d) X H / (X * H) ≤
          (‖w d‖ / (d : ℝ)) *
            (AtomSpec.localUniformity F a (X / d) (H / d) / ((X / d) * (H / d)))

/-- The truncation threshold can be fixed using only the original bias threshold. -/
def truncationCutoffStatement : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ 3 * correctionBound * D₀ ^ (-(1 / 4 : ℝ)) ≤ η / 2

def extensionBiasStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ), AtomSpec.IsFixedObservable B F →
    ∀ η D₀ : ℝ, 0 < η → 1 ≤ D₀ →
      3 * correctionBound * D₀ ^ (-(1 / 4 : ℝ)) ≤ η / 2 →
      ∀ (X H : ℝ) (f : ArithmeticSequence), 0 < H → H ≤ X →
        OneBounded f → OrdinaryV89.Multiplicative f →
        η * X * H ≤ AtomSpec.localUniformity F f X H →
        ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ D₀ ∧
          η / (2 * correctionBound) * (X / d) * (H / d) ≤
            AtomSpec.localUniformity F (completeExtension f) (X / d) (H / d)

end

end ShiftLimits.Analytic.RestoreSpec
