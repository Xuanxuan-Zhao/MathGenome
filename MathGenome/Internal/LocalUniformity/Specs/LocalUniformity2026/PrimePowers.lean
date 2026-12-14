import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace LocalUniformity.PrimePowersSpec

open MeasureTheory
noncomputable section


set_option linter.checkUnivs false

def dirichletConvolution (w a : ArithmeticSequence) : ArithmeticSequence :=
  fun n => ∑ dm ∈ n.divisorsAntidiagonal, w dm.1 * a dm.2

def primePowerCorrection (f : ArithmeticSequence) : ArithmeticSequence :=
  fun n => if n = 0 then 0 else
    ∏ p ∈ n.primeFactors,
      (f (p ^ n.factorization p) - f p * f (p ^ (n.factorization p - 1)))

def smoothCorrection (R : ℝ) (f : ArithmeticSequence) : ArithmeticSequence :=
  (smoothNumbers R).indicator (primePowerCorrection f)

def convolutionTail (w a : ArithmeticSequence) (D₀ : ℝ) : ArithmeticSequence :=
  dirichletConvolution (Set.indicator {d : ℕ | D₀ < (d : ℝ)} w) a

def convolutionTerm (w a : ArithmeticSequence) (d : ℕ) : ArithmeticSequence :=
  fun n => if d ∣ n then w d * a (n / d) else 0

def correctionWeight (f : ArithmeticSequence) (d : ℕ) : ℝ :=
  ‖primePowerCorrection f d‖ / (d : ℝ) ^ (3 / 4 : ℝ)

def eulerFactor (p : ℕ) : ℝ :=
  1 + 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))

def correctionBound : ℝ := ∏' p : Nat.Primes, eulerFactor p

def dirichletConvolutionType := type_of% @dirichletConvolution
def primePowerCorrectionType := type_of% @primePowerCorrection
def smoothCorrectionType := type_of% @smoothCorrection
def convolutionTailType := type_of% @convolutionTail
def convolutionTermType := type_of% @convolutionTerm

def correctionStatement : Prop :=
  ∀ f, primePowerCorrection f 1 = 1 ∧ CoprimeMultiplicative (primePowerCorrection f) ∧
    ∀ p a : ℕ, p.Prime → 0 < a →
      primePowerCorrection f (p ^ a) = f (p ^ a) - f p * f (p ^ (a - 1))

def convolutionExtensionStatement : Prop :=
  ∀ f, CoprimeMultiplicative f → (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
    ∀ n : ℕ, 0 < n → f n = dirichletConvolution (primePowerCorrection f) (completeExtension f) n

def convolutionModelStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ),
    f 1 = 1 → ∀ n : ℕ, 0 < n →
      modelSequence R f ξ τ n =
        dirichletConvolution (smoothCorrection R f) (completeModel R f ξ τ) n

def convolutionResidualStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (c : ℂ),
    CoprimeMultiplicative f → (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
    let g := modelSequence R f ξ τ
    let g_c := completeModel R f ξ τ
    let v := primePowerCorrection f
    let v_R := smoothCorrection R f
    let r_c := fun n => (completeExtension f n - c * g_c n) / 3
    (∀ n : ℕ, 0 < n → f n - c * g n =
      3 * dirichletConvolution v r_c n +
        c * dirichletConvolution (fun d => v d - v_R d) g_c n) ∧
    ∀ d : ℕ, 0 < d → (d : ℝ) ≤ R → v d - v_R d = 0

def correctionBoundStatement : Prop :=
  Multipliable (fun p : Nat.Primes => eulerFactor p) ∧
  ∀ f, f 1 = 1 → OneBounded f →
    Summable (correctionWeight f) ∧ (∑' d, correctionWeight f d) ≤ correctionBound

def correctionTailStatement : Prop :=
  ∀ (f w : ArithmeticSequence), f 1 = 1 → OneBounded f → (∀ d : ℕ, 0 < d → ‖w d‖ ≤ ‖primePowerCorrection f d‖) →
    ∀ D₀ : ℝ, 0 < D₀ →
      let weight := fun d : ℕ => if D₀ < (d : ℝ) then ‖w d‖ / (d : ℝ) else 0
      Summable weight ∧ (∑' d, weight d) ≤ correctionBound * D₀ ^ (-(1 / 4 : ℝ))

/-- Only the coefficients of positive index at most three times the top scale
can contribute to the integral, even when the full series diverges. -/
def integratedTailStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ), AtomSpec.IsFixedObservable B F →
    ∀ w a, OneBounded a → ∀ X H D₀ : ℝ, 0 < H → H ≤ X →
      AtomSpec.localUniformity F (convolutionTail w a D₀) X H ≤
        3 * X * H * ∑ d ∈ (initialSegment ⌊3 * X⌋₊).filter (fun d : ℕ => D₀ < (d : ℝ)),
          ‖w d‖ / (d : ℝ)

/-- The full nonnegative tail series is allowed to take the value infinity. -/
def integratedTailSeriesStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ), AtomSpec.IsFixedObservable B F →
    ∀ w a, OneBounded a → ∀ X H D₀ : ℝ, 0 < H → H ≤ X →
      ENNReal.ofReal (AtomSpec.localUniformity F (convolutionTail w a D₀) X H) ≤
        ENNReal.ofReal (3 * X * H) *
          ∑' d : ℕ, if D₀ < (d : ℝ) then ENNReal.ofReal (‖w d‖ / (d : ℝ)) else 0

def normalizedDilationStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ), AtomSpec.IsFixedObservable B F →
    ∀ w a, OneBounded a → ∀ (d : ℕ), 0 < d → ∀ X H : ℝ, 0 < H → H ≤ X →
      AtomSpec.localUniformity F (convolutionTerm w a d) X H / (X * H) ≤
        (‖w d‖ / (d : ℝ)) *
          (AtomSpec.localUniformity F a (X / (d : ℝ)) (H / (d : ℝ)) /
            ((X / (d : ℝ)) * (H / (d : ℝ))))

end

end LocalUniformity.PrimePowersSpec
