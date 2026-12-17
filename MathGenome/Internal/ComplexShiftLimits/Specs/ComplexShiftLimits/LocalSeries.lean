import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.LocalSeriesSpec

open ResidueSpec

noncomputable section

abbrev centredTerm (a : Nat.Primes → ℝ) (h : ℤ) (p : Nat.Primes)
    (z : ProfiniteInt) : ℝ :=
  a p * ((valuation p (translate h z) : ℝ) - valuationMean p)

abbrev varianceWeight (a : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  a p ^ 2 * ((p.val : ℝ) / ((p.val : ℝ) - 1) ^ 2)

def centredBlockVarianceStatement : Prop :=
  ∀ (a : Nat.Primes → ℝ) (h : ℤ) (s : Finset Nat.Primes),
    let f : ProfiniteInt → ℝ := ∑ p ∈ s, centredTerm a h p
    MemLp f 2 residueHaar ∧
      (∫ z, f z ∂residueHaar) = 0 ∧
      variance f residueHaar = ∑ p ∈ s, varianceWeight a p

def centredSeriesL2Statement : Prop :=
  ∀ (a : Nat.Primes → ℝ), SquareSummablePrimeWeights a → ∀ h : ℤ,
    let f := fun z => centredSeries a (translate h z)
    Measurable f ∧ MemLp f 2 residueHaar ∧
      Tendsto (fun N => eLpNorm
        (fun z => centredPrimeSum a N (translate h z) - f z) 2 residueHaar)
        atTop (𝓝 0)

def centredSeriesTailStatement : Prop :=
  ∀ (a : Nat.Primes → ℝ), SquareSummablePrimeWeights a → ∀ (h : ℤ) (N : ℕ),
    let tail := fun z => centredSeries a (translate h z) - centredPrimeSum a N (translate h z)
    (∫ z, tail z ∂residueHaar) = 0 ∧
      variance tail residueHaar = ∑' p : {p : Nat.Primes // N < p.val}, varianceWeight a p.val

def stripConductorUnitStatement : Prop :=
  ∀ (χ : ModelCharacter) (z : ProfiniteInt),
    (∀ p : (χ.level : ℕ).primeFactors, z (OrdinaryV89.ProfiniteInt.primeIndex p) ≠ 0) →
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    (conductorPart χ z : ProfiniteInt) * stripConductor χ z = z ∧
      IsUnit (residue (χ.level : ℕ) (stripConductor χ z))

def stripConductorAEStatement : Prop :=
  ∀ χ : ModelCharacter, ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
    let y := translate h z
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    (conductorPart χ y : ProfiniteInt) * stripConductor χ y = y ∧
      IsUnit (residue (χ.level : ℕ) (stripConductor χ y))

def localCharacterDiagonalStatement : Prop :=
  ∀ (χ : ModelCharacter) (n : ℕ), 0 < n →
    localCharacter χ (diagonal (n : ℤ)) = characterStar χ n

def localFactorVersionsStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : ShiftSpec.Phase), AdmissiblePhase w →
    Measurable (localFactorPath χ w) ∧
      ∀ h : ℤ, TendstoInMeasure residueHaar
        (fun N z => localCharacter χ (translate h z) *
          Circle.exp (centredPrimeSum (principalAngle w) N (translate h z)))
        atTop (fun z => localFactorPath χ w z h)

end
end ComplexShiftLimits.LocalSeriesSpec
