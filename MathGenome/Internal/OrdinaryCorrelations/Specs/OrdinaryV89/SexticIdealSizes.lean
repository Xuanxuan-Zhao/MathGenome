import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdeals
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZResidue

namespace OrdinaryV89.SexticIdealSizes.Spec

open LocalUniformity.Eisenstein

noncomputable section

def normIndex : Prop := EisSpec.normIndexStatement

def normalizedGeneratorMultiplicative : Prop := EisSpec.normalizedGeneratorMultiplicativeStatement

def ramifiedNormalization : Prop := EisSpec.ramifiedStatement

def idealCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |(Nat.card (idealsUpTo x) : ℝ) - Real.pi / (3 * Real.sqrt 3) * x|
      ≤ C * Real.sqrt x

def divisorPower : Prop := ZCountSpec.divisorPowerStatement
def reciprocalSum : Prop := ZCountSpec.reciprocalSumStatement
def divisorReciprocalSum : Prop := ZCountSpec.divisorReciprocalSumStatement

def elementsUpTo (x : ℝ) : Set Integer :=
  {z | z ≠ 0 ∧ normSquared (embedding z) ≤ x}

def elementCount : Prop :=
  (∀ x, (elementsUpTo x).Finite ∧
    Nat.card (elementsUpTo x) = 6 * Nat.card (idealsUpTo x)) ∧
  (∀ x < 1, elementsUpTo x = ∅) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (Nat.card (elementsUpTo x) : ℝ) ≤ C * x

def idealBand (a b Y : ℝ) : Set NonzeroIdeal :=
  {I | a * Y ≤ (idealNorm I : ℝ) ∧ (idealNorm I : ℝ) ≤ b * Y}

def bandReciprocal : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y →
      (∑ᶠ I : idealBand a b Y, (idealNorm I.val : ℝ)⁻¹) ≤ C

def normSeries : Prop :=
  Summable (fun I : NonzeroIdeal => (idealNorm I : ℝ) ^ (-(3 / 2) : ℝ))

def radialSum : Prop :=
  ∀ Φ f CΦ, OrdinaryV89.SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A →
      Summable (fun z : Integer => Φ (normSquared (embedding z) / A)) ∧
      (∑' z : Integer, Φ (normSquared (embedding z) / A)) ≤ C * A

def splitPrimes : Prop := ResidueSpec.splitStatement
def inertPrimes : Prop := ResidueSpec.inertStatement

def primesOverThree : Prop :=
  ∃ P : NonzeroIdeal, P.val = principal ramifiedInteger ∧ P.val.IsPrime ∧
    (3 : Integer) ∈ P.val ∧ idealNorm P = 3 ∧ normalizedGenerator P = ramifiedInteger ∧
    ∀ Q : Ideal Integer, Q.IsPrime → (3 : Integer) ∈ Q → Q = P.val

def rationalPrimeBelow : Prop :=
  ∀ P : NonzeroIdeal, P.val.IsPrime →
    ∃! p : ℕ, p.Prime ∧ (p : Integer) ∈ P.val

def rationalPrimeCases : Prop :=
  ∀ p : ℕ, p.Prime → p = 3 ∨ p % 3 = 1 ∨ p % 3 = 2

end

end OrdinaryV89.SexticIdealSizes.Spec
