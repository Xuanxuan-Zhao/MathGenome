import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimePowers

open scoped BigOperators

namespace OrdinaryV89.AffineConvolutionsSpec

noncomputable section

/-- Completely multiplicative extension of the unit phases at the primes. -/
def unitPhase (b : ArithmeticSequence) : ArithmeticSequence := by
  classical
  exact LocalUniformity.completeExtension (fun n => if b n = 0 then 1 else b n / (‖b n‖ : ℂ))

/-- Restriction to the odd integers, with zero on the even integers. -/
def oddPart (b : ArithmeticSequence) : ArithmeticSequence :=
  fun n => if 2 ∣ n then 0 else b n

abbrev convolution := LocalUniformity.PrimePowersSpec.dirichletConvolution

/-- Extend local prime-power data by multiplying over the factorization. -/
def extendPrimePowers (a : ℕ → ℕ → ℂ) : ArithmeticSequence :=
  fun n => if n = 0 then 0 else n.factorization.prod a

/-- The coefficient of the forward convolution at each prime power. -/
def forwardCoefficient (b : ArithmeticSequence) : ArithmeticSequence :=
  extendPrimePowers (fun p j => b (p ^ j) - unitPhase b p * b (p ^ (j - 1)))

/-- Coefficients of the formal quotient (V/B) at an odd prime.
The recurrence uses the constant coefficient (b(1)=1). -/
def reverseLocalCoefficient (b : ArithmeticSequence) (p : ℕ) (j : ℕ) : ℂ :=
  if j = 0 then 1 else
    unitPhase b p ^ j - ∑ i : Fin j, reverseLocalCoefficient b p i * b (p ^ (j - i))
termination_by j

/-- The coefficient of the reverse convolution. The prime two contributes (V)
because the odd restriction has local series (1) there. -/
def reverseCoefficient (b : ArithmeticSequence) : ArithmeticSequence :=
  extendPrimePowers (fun p j => if p = 2 then unitPhase b p ^ j else reverseLocalCoefficient b p j)

def sequenceOperatorType := ArithmeticSequence → ArithmeticSequence
def convolutionType := ArithmeticSequence → ArithmeticSequence → ArithmeticSequence

def convolutionDivisorsStatement : Prop :=
  ∀ (w f : ArithmeticSequence) (n : ℕ), 0 < n →
    convolution w f n = ∑ d ∈ n.divisors, w d * f (n / d)

def forwardCoefficientStatement : Prop :=
  ∀ b : ArithmeticSequence, Multiplicative (forwardCoefficient b) ∧
    ∀ p j : ℕ, p.Prime → 0 < j →
      forwardCoefficient b (p ^ j) = b (p ^ j) - unitPhase b p * b (p ^ (j - 1))

def reverseCoefficientStatement : Prop :=
  ∀ b : ArithmeticSequence, Multiplicative (reverseCoefficient b) ∧
    (∀ j : ℕ, reverseCoefficient b (2 ^ j) = unitPhase b 2 ^ j) ∧
    (∀ p j : ℕ, p.Prime → p ≠ 2 →
      reverseCoefficient b (p ^ j) = reverseLocalCoefficient b p j)

def convolutionIdentitiesStatement : Prop :=
  ∀ b : ArithmeticSequence, Multiplicative b → ∀ n : ℕ, 0 < n →
    (b n = convolution (forwardCoefficient b) (unitPhase b) n) ∧
    (unitPhase b n = convolution (reverseCoefficient b) (oddPart b) n)

end
end OrdinaryV89.AffineConvolutionsSpec
