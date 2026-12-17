import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveModulus
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopCoordinates
import Mathlib.Data.PNat.Prime

open scoped BigOperators

namespace ComplexShiftLimits.CosetTestSpec

noncomputable section

open ResidueSpec (ModelCharacter principalAngle)
open ShiftSpec (Path Phase)

/-- The comparison modulus uses the least common multiple of the two conductors. -/
def comparisonModulus (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) : ℕ+ :=
  LiveModulusSpec.liveModulus B k (χ₁.level.lcm χ₂.level)

/-- The residues divisible by every prime dividing the comparison modulus. -/
def IsAllowedDisplacement (L : ℕ+) (a : ZMod (L : ℕ)) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ (L : ℕ) → (ZMod.cast a : ZMod p.val) = 0

open Classical in
/-- Evaluate the CRT factor at the residue reduced to its prime-power conductor.
The factor is trivial away from the conductor. Nonunits are assigned one. -/
def residuePrimeCharacter (χ : ModelCharacter) (p : Nat.Primes)
    {L : ℕ+} (x : ZMod (L : ℕ)) : Circle :=
  if hp : p.val ∈ (χ.level : ℕ).primeFactors then
    let r : ZMod (p.val ^ (χ.level : ℕ).factorization p.val) := ZMod.cast x
    let ψ := LocalPairsSpec.conductorPrimeCharacter χ ⟨p.val, hp⟩
    if hr : IsUnit r then
      ⟨ψ r, (mem_sphere_zero_iff_norm).2
        (by rw [← hr.unit_spec]; exact ψ.unit_norm_eq_one hr.unit)⟩
    else 1
  else 1

open Classical in
/-- The centering rotation in the ratio of the two local backgrounds.
Matching good local pairs make the angle difference vanish off the two conductors. -/
def comparisonCentre (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) : Circle :=
  Circle.exp (-∑ p ∈ ((↑(χ₁.level.lcm χ₂.level) : ℕ).primeFactors.subtype Nat.Prime).filter
      (· ∉ B), (principalAngle w₁ p - principalAngle w₂ p) / ((p.val : ℝ) - 1))

/-- The paper's H₁₂,ₐ on unit residues, for an allowed displacement a. -/
def comparisonRatio (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase)
    (a x : ZMod (comparisonModulus B k χ₁ χ₂ : ℕ)) : Circle :=
  comparisonCentre B χ₁ χ₂ w₁ w₂ *
    ∏ p ∈ LiveModulusSpec.liveModulusPrimes B k (χ₁.level.lcm χ₂.level),
      residuePrimeCharacter χ₁ p (L := comparisonModulus B k χ₁ χ₂) x /
        residuePrimeCharacter χ₂ p (L := comparisonModulus B k χ₁ χ₂) (x + a)

/-- The displacement and phase polynomial pairs passing all the unit congruences. -/
def comparisonCandidates (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) :
    Set (ZMod (comparisonModulus B k χ₁ χ₂ : ℕ) × Path Circle) :=
  {c | IsAllowedDisplacement (comparisonModulus B k χ₁ χ₂) c.1 ∧
    TopCoordinatesSpec.IsPhasePolynomial k c.2 ∧
    ∀ n : ℤ, IsUnit (n : ZMod (comparisonModulus B k χ₁ χ₂ : ℕ)) →
      c.2 n = comparisonRatio B k χ₁ χ₂ w₁ w₂ c.1 n}

/-- The set Ξ₁₂ of top differences attained by passing pairs.
In degree zero the leading difference is the value of the constant path. -/
def comparisonPhases (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) :
    Set Circle :=
  (fun c => TopCoordinatesSpec.leadingDifference k c.2) ''
    comparisonCandidates B k χ₁ χ₂ w₁ w₂

/-- The cardinality m of the phases in the self-comparison. -/
def ambiguityOrder (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) (w : Phase) : ℕ :=
  (comparisonPhases B k χ χ w w).ncard

abbrev comparisonModulusType := type_of% @comparisonModulus
abbrev IsAllowedDisplacementType := type_of% @IsAllowedDisplacement
abbrev residuePrimeCharacterType := type_of% @residuePrimeCharacter
abbrev comparisonCentreType := type_of% @comparisonCentre
abbrev comparisonRatioType := type_of% @comparisonRatio
abbrev comparisonCandidatesType := type_of% @comparisonCandidates
abbrev comparisonPhasesType := type_of% @comparisonPhases
abbrev ambiguityOrderType := type_of% @ambiguityOrder

end
end ComplexShiftLimits.CosetTestSpec
