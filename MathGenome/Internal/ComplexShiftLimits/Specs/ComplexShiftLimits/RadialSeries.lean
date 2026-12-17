import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalSeries

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.RadialSeriesSpec

open ResidueSpec RadialSpec

noncomputable section

/-- Erase a site only when one of the bad primes no larger than the cutoff divides it. -/
def cutoffMask (B : Set Nat.Primes) (N : ℕ) : ProfiniteInt → ℝ :=
  ({z | ∀ p : B, p.val.val ≤ N → residue p.val.val z ≠ 0} : Set ProfiniteInt).indicator
    (fun _ => 1)

/-- Use both logarithmic sums restricted to the same finite set of primes. -/
def cutoffUnmaskedRadius (B : Set Nat.Primes) (a : RadialLogWeights B) (N : ℕ)
    (z : ProfiniteInt) : ℝ :=
  Real.exp (centredPrimeSum (smallRadialWeight B a) N z +
    ∑ p ∈ primesThrough N, largeRadialWeight B a p * (valuation p z : ℝ))

def cutoffRadius (B : Set Nat.Primes) (a : RadialLogWeights B) (N : ℕ)
    (z : ProfiniteInt) : ℝ :=
  cutoffMask B N z * cutoffUnmaskedRadius B a N z

abbrev cutoffMaskType := type_of% @cutoffMask
abbrev cutoffUnmaskedRadiusType := type_of% @cutoffUnmaskedRadius
abbrev cutoffRadiusType := type_of% @cutoffRadius

def largeTermsFiniteStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B), AdmissibleRadial B a →
    ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
      {p : Nat.Primes | largeRadialWeight B a p * (valuation p (translate h z) : ℝ) ≠ 0}.Finite

def smallSeriesL2Statement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B), AdmissibleRadial B a → ∀ h : ℤ,
    let f := fun z => centredSeries (smallRadialWeight B a) (translate h z)
    Measurable f ∧ MemLp f 2 residueHaar ∧
      Tendsto (fun N => eLpNorm
        (fun z => centredPrimeSum (smallRadialWeight B a) N (translate h z) - f z) 2 residueHaar)
        atTop (𝓝 0)

def smallSeriesTailStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B), AdmissibleRadial B a → ∀ (h : ℤ) (N : ℕ),
    let a₀ := smallRadialWeight B a
    let tail := fun z => centredSeries a₀ (translate h z) - centredPrimeSum a₀ N (translate h z)
    (∫ z, tail z ∂residueHaar) = 0 ∧
      variance tail residueHaar =
        ∑' p : {p : Nat.Primes // N < p.val}, LocalSeriesSpec.varianceWeight a₀ p.val

/-- The density is the live probability for the Haar residue sample. -/
def liveDensityStatement : Prop :=
  ∀ (B : Set Nat.Primes), Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    residueHaar.real (radialLiveSet B) = radialDensity B ∧ 0 < radialDensity B

/-- All sites in the window use one Haar sample and one prime cutoff. -/
def cutoffConvergenceStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B), AdmissibleRadial B a →
    ∀ J : Finset ℤ,
      TendstoInMeasure residueHaar
        (fun N z (h : J) => let y := translate h.val z
          (cutoffMask B N y, cutoffUnmaskedRadius B a N y, cutoffRadius B a N y))
        atTop
        (fun z (h : J) => let y := translate h.val z
          (radialMask B y, unmaskedRadius B a y, radialRadius B a y))

end
end ComplexShiftLimits.RadialSeriesSpec
