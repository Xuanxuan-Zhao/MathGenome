import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Padic
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Tail

open Filter MeasureTheory
open scoped Topology BigOperators Classical

namespace LocalUniformity.TruncCubeSpec

noncomputable section

abbrev PrimeCoordinates (R : ℝ) :=
  (p : PadicSpec.cutoffPrimes R) → @PadicInt p.val.val ⟨p.val.property⟩

def diagonal (R : ℝ) (n : ℕ) : PrimeCoordinates R :=
  fun p => (n : @PadicInt p.val.val ⟨p.val.property⟩)

def shift {R : ℝ} (x : PrimeCoordinates R) (a : ℕ) : PrimeCoordinates R :=
  fun p => x p + diagonal R a p

def localModel (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (n : ℕ) : ℂ :=
  modelSequence R f ξ τ n * archimedeanTwist (-τ) n

def localProduct {R : ℝ} {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (z : ℕ → ℂ) (x : PrimeCoordinates R) : ℂ :=
  ∏ p : PadicSpec.cutoffPrimes R,
    @PadicSpec.localFactor q ξ f τ p.val.val ⟨p.val.property⟩ (z p.val.val) (x p)

def coefficient (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (d : ℕ) : ℂ :=
  if d ∈ smoothNumbers R then
    ∏ p ∈ d.primeFactors,
      (localModel R ξ f τ (p ^ d.factorization p) -
        characterSequence ξ p * localModel R ξ f τ (p ^ (d.factorization p - 1)))
  else 0

def term {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (d n : ℕ) : ℂ :=
  if d ∣ n then characterSequence ξ (n / d) else 0

def congruent {R : ℝ} (m : ℕ) (x : PrimeCoordinates R) (n : ℕ) : Prop :=
  ∀ p : PadicSpec.cutoffPrimes R,
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    Compatible.residue p.val.val (m.factorization p.val.val) (x p) =
      (n : ZMod (p.val.val ^ m.factorization p.val.val))

/-- A canonical representative of the residues at the prime powers of the period. -/
def representative {R : ℝ} (m : ℕ) (x : PrimeCoordinates R) : ℕ :=
  if h : ∃ n, congruent m x n then Nat.find h else 0

def padicTerm {R : ℝ} {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (d : ℕ) (x : PrimeCoordinates R) : ℂ :=
  term ξ d (representative (d*q) x)

def truncated (X : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ (Finset.Icc 1 ⌊modelDivisorCutoff X⌋₊).filter (· ∈ smoothNumbers (modelCutoff X)),
    coefficient (modelCutoff X) ξ f τ d * term ξ d n

def padicTruncated (X : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) (x : PrimeCoordinates (modelCutoff X)) : ℂ :=
  ∑ d ∈ (Finset.Icc 1 ⌊modelDivisorCutoff X⌋₊).filter (· ∈ smoothNumbers (modelCutoff X)),
    coefficient (modelCutoff X) ξ f τ d * padicTerm ξ d x

def padicSmoothPart {R : ℝ} (x : PrimeCoordinates R) : ℕ :=
  ∏ p : PadicSpec.cutoffPrimes R, p.val.val ^ (@PadicInt.valuation p.val.val ⟨p.val.property⟩ (x p))

def integerMajorant (R : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo R, (1 + 2 * (n.factorization p : ℝ))

def padicMajorant {R : ℝ} (x : PrimeCoordinates R) : ℝ :=
  ∏ p : PadicSpec.cutoffPrimes R, (1 + 2 * ((@PadicInt.valuation p.val.val ⟨p.val.property⟩ (x p)) : ℝ))

def centers (X : ℝ) : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊2*X⌋₊

def integerConvStatement : Prop :=
  ∀ (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence), OneBounded f → ∀ (τ : ℝ),
    coefficient R ξ f τ 1 = 1 ∧ CoprimeMultiplicative (coefficient R ξ f τ) ∧
    (∀ d, d ∉ smoothNumbers R → coefficient R ξ f τ d = 0) ∧
    (∀ d, ‖coefficient R ξ f τ d‖ ≤ (2 : ℝ) ^ d.primeFactors.card) ∧
    ∀ n, 0 < n → localModel R ξ f τ n =
      ∑ d ∈ n.divisors, coefficient R ξ f τ d * characterSequence ξ (n/d)

def periodicStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (d : ℕ),
    Function.Periodic (term ξ d) (d*q)

def padicConvStatement : Prop :=
  ∀ (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q),
    ξ.IsPrimitive → (∀ p ∈ q.primeFactors, (p : ℝ) ≤ R) →
    ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
    (∃ n, 0 < n ∧ f n ≠ 0) → ∀ (τ : ℝ) (z : ℕ → ℂ),
    (∀ p ∈ primesUpTo R, ‖z p‖ ≤ 1) →
    ∀ᵐ x : PrimeCoordinates R ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R),
      localProduct ξ f τ z x =
        ∑ d ∈ (padicSmoothPart x).divisors, coefficient R ξ f τ d * padicTerm ξ d x

def momentsStatement : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ᶠ X : ℝ in atTop, ∀ a : ℕ,
    1 ≤ a → (a : ℝ) ≤ X + 1 →
    (∑ n ∈ centers X, integerMajorant (modelCutoff X) (n+a) ^ m) / X ≤
      C * Real.log (modelCutoff X) ^ K ∧
    Integrable (fun x : PrimeCoordinates (modelCutoff X) => padicMajorant (shift x a) ^ m)
      (Compatible.primeLaw (PadicSpec.cutoffPrimes (modelCutoff X))) ∧
    (∫ x : PrimeCoordinates (modelCutoff X), padicMajorant (shift x a) ^ m
      ∂Compatible.primeLaw (PadicSpec.cutoffPrimes (modelCutoff X))) ≤
      C * Real.log (modelCutoff X) ^ K

def productTerm {k : ℕ} (e : Fin k → Bool) (v : Fin k → ℂ) : ℂ :=
  ∏ i, if e i then conjugate (v i) else v i

def truncationStatement : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q),
    ξ.IsPrimitive → (∀ p ∈ q.primeFactors, (p : ℝ) ≤ modelCutoff X) →
    ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
    (∃ n, 0 < n ∧ f n ≠ 0) → ∀ (τ : ℝ) (z : ℕ → ℂ),
    (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
    ∀ (a : Fin k → ℕ), (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ X + 1) →
    ∀ (e : Fin k → Bool),
    (∑ n ∈ centers X, ‖productTerm e (fun i => localModel (modelCutoff X) ξ f τ (n+a i)) -
        productTerm e (fun i => truncated X ξ f τ (n+a i))‖) / X ≤ ε ∧
    (∫ x : PrimeCoordinates (modelCutoff X),
      ‖productTerm e (fun i => localProduct ξ f τ z (shift x (a i))) -
        productTerm e (fun i => padicTruncated X ξ f τ (shift x (a i)))‖
      ∂Compatible.primeLaw (PadicSpec.cutoffPrimes (modelCutoff X))) ≤ ε

end
end LocalUniformity.TruncCubeSpec
