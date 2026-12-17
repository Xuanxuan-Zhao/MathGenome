import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPieces
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueHaar
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.LocalRatioSpec

open ShiftSpec (Phase Path)
open ResidueSpec LocalPairsSpec CosetTestSpec RadialSpec
open OrdinaryV89 (PrimeIntegers)

noncomputable section

def AdmissibleDisplacement (B : Set Nat.Primes) (χ : ModelCharacter) (w : Phase)
    (a : ProfiniteInt) : Prop :=
  (∀ p : B, residue p.val.val a = 0) ∧
  ∀ p, PhaseActive B χ w p → a p = 0

def badCentreTerm (w₁ w₂ : Phase) (p : Nat.Primes) : ℝ :=
  (principalAngle w₁ p - principalAngle w₂ p) / ((p.val : ℝ) - 1)

def badCentre (B : Set Nat.Primes) (w₁ w₂ : Phase) : Circle :=
  Circle.exp (-∑' p : B, badCentreTerm w₁ w₂ p.val)

def RatioIdentity (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter)
    (w₁ w₂ : Phase) (c : Circle) (a z : ProfiniteInt) : Prop :=
  ∀ h : ℤ, let y := translate h z
    y ∈ radialLiveSet B →
      localFactorPath χ₁ w₁ z h / localFactorPath χ₂ w₂ (z + a) h =
        c * comparisonRatio B k χ₁ χ₂ w₁ w₂
          (residue (comparisonModulus B k χ₁ χ₂ : ℕ) a)
          (residue (comparisonModulus B k χ₁ χ₂ : ℕ) y)

def badCentreSummableStatement : Prop :=
  ∀ (B : Set Nat.Primes) (w₁ w₂ : Phase),
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    Summable (fun p : B => |badCentreTerm w₁ w₂ p.val|)

def localRatioStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) →
    ∀ a, AdmissibleDisplacement B χ₁ w₁ a →
    ∀ᵐ z ∂residueHaar, RatioIdentity B k χ₁ χ₂ w₁ w₂ (badCentre B w₁ w₂) a z

def localRatioNormalizedStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) →
    (∀ p ∈ B, w₁ p.val = 1 ∧ w₂ p.val = 1) →
    ∀ a, AdmissibleDisplacement B χ₁ w₁ a →
    ∀ᵐ z ∂residueHaar, RatioIdentity B k χ₁ χ₂ w₁ w₂ 1 a z

/-- A joint law with conditional Haar residue has product form, with arbitrary
probability law for the displacement. -/
def localRatioRandomStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) →
    ∀ (ν : Measure ProfiniteInt) [IsProbabilityMeasure ν],
    (∀ᵐ a ∂ν, AdmissibleDisplacement B χ₁ w₁ a) →
    ∀ᵐ x ∂ν.prod residueHaar,
      RatioIdentity B k χ₁ χ₂ w₁ w₂ (badCentre B w₁ w₂) x.1 x.2

/-- The full local path factors through the retained coordinates, and is
independent of the joint projection onto the inactive good coordinates. -/
def localFactorIgnoresInactiveStatement : Prop :=
  ∀ (B : Set Nat.Primes) (χ : ModelCharacter) (w : Phase), AdmissiblePhase w →
    let S : Set Nat.Primes := {p | p ∈ B ∨ PhaseActive B χ w p}
    ∃ F : ((p : S) → PrimeIntegers p.val) → Path Circle,
      Measurable F ∧
      (∀ᵐ z ∂residueHaar, localFactorPath χ w z = F (fun p => z p.val)) ∧
      IndepFun (localFactorPath χ w)
        (fun z (p : ↑(Sᶜ)) => (z : ProfiniteInt) p.val) residueHaar

end
end ComplexShiftLimits.LocalRatioSpec
