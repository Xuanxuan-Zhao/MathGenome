import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs

open Filter MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.LocalPiecesSpec

open ResidueSpec LocalPairsSpec
open OrdinaryV89 (PrimeIntegers)

noncomputable section

/-- Keep only the coordinates outside the selected finite set of primes. -/
abbrev Outside (s : Finset Nat.Primes) :=
  (p : {p : Nat.Primes // p ∉ s}) → PrimeIntegers p.val

def outside (s : Finset Nat.Primes) (z : ProfiniteInt) : Outside s :=
  fun p => z p.val

/-- Restore selected coordinates with the unit one. -/
def fill (s : Finset Nat.Primes) (x : Outside s) : ProfiniteInt :=
  fun p => if hp : p ∈ s then 1 else x ⟨p, hp⟩

/-- The simultaneous decomposition with the exact centre of the selected primes.
The real remainder is the centred sum over the complementary primes. -/
def localPiecesStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : ShiftSpec.Phase), AdmissiblePhase w →
    ∀ s : Finset Nat.Primes, ∃ tail : Outside s → ℝ, Measurable tail ∧
      (∀ h : ℤ, TendstoInMeasure residueHaar
        (fun N z => ∑ p ∈ primesThrough N \ s,
          principalAngle w p * ((valuation p (translate h z) : ℝ) - valuationMean p))
        atTop (fun z => tail (outside s (translate h z)))) ∧
      ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
        let y := translate h z
        localFactorPath χ w z h =
          (∏ p ∈ s, localPhasePiece χ w p (y p)) *
            (localCharacter χ (fill s (outside s y)) *
              Circle.exp (tail (outside s y) - ∑ p ∈ s, principalAngle w p * valuationMean p))

/-- In particular the one-coordinate factor has a measurable complementary factor. -/
def localPieceStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : ShiftSpec.Phase), AdmissiblePhase w →
    ∀ p : Nat.Primes, ∃ c : Outside {p} → Circle, Measurable c ∧
      ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
        localFactorPath χ w z h =
          localPhasePiece χ w p (translate h z p) * c (outside {p} (translate h z))

end
end ComplexShiftLimits.LocalPiecesSpec
