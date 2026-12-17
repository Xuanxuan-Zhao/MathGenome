import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.RadialSpec

noncomputable section

open ResidueSpec (ProfiniteInt residue translate valuation valuationMean
  primesThrough centredSeries)

/-- The real logarithmic weights are specified only at good primes. -/
abbrev RadialLogWeights (B : Set Nat.Primes) := {p : Nat.Primes // p ∉ B} → ℝ

def AdmissibleRadial (B : Set Nat.Primes) (a : RadialLogWeights B) : Prop :=
  Summable (fun p : B => 1 / (p.val.val : ℝ)) ∧
    Summable (fun p : {p : Nat.Primes // p ∉ B} => min 1 ((a p) ^ 2) / (p.val.val : ℝ))

/-- The residue points at which no bad prime divides the sample. -/
def radialLiveSet (B : Set Nat.Primes) : Set ProfiniteInt :=
  {z | ∀ p : B, residue p.val.val z ≠ 0}

def radialMask (B : Set Nat.Primes) : ProfiniteInt → ℝ :=
  (radialLiveSet B).indicator (fun _ => 1)

def radialDensity (B : Set Nat.Primes) : ℝ :=
  ∏' p : B, (1 - 1 / (p.val.val : ℝ))

open Classical in
/-- Extend the small good-prime logarithms by zero to all primes. -/
def smallRadialWeight (B : Set Nat.Primes) (a : RadialLogWeights B) (p : Nat.Primes) : ℝ :=
  if hp : p ∉ B then
    if |a ⟨p, hp⟩| ≤ 1 then a ⟨p, hp⟩ else 0
  else 0

open Classical in
/-- Extend the large good-prime logarithms by zero to all primes. -/
def largeRadialWeight (B : Set Nat.Primes) (a : RadialLogWeights B) (p : Nat.Primes) : ℝ :=
  if hp : p ∉ B then
    if 1 < |a ⟨p, hp⟩| then a ⟨p, hp⟩ else 0
  else 0

def radialCentre (B : Set Nat.Primes) (a : RadialLogWeights B) (N : ℕ) : ℝ :=
  ∑ p ∈ primesThrough N, smallRadialWeight B a p * valuationMean p

/-- The large-prime logarithmic sum, given by a finite sum whenever only
finitely many terms contribute. -/
def largeRadialSeries (B : Set Nat.Primes) (a : RadialLogWeights B) (z : ProfiniteInt) : ℝ :=
  ∑' p : Nat.Primes, largeRadialWeight B a p * (valuation p z : ℝ)

/-- Positive radius before erasing sites that have a bad prime divisor.
The small-prime sum uses the same Borel limit convention as the phase factor. -/
def unmaskedRadius (B : Set Nat.Primes) (a : RadialLogWeights B) (z : ProfiniteInt) : ℝ :=
  Real.exp (centredSeries (smallRadialWeight B a) z + largeRadialSeries B a z)

def radialRadius (B : Set Nat.Primes) (a : RadialLogWeights B) (z : ProfiniteInt) : ℝ :=
  radialMask B z * unmaskedRadius B a z

def unmaskedRadiusPath (B : Set Nat.Primes) (a : RadialLogWeights B) (z : ProfiniteInt) :
    ShiftSpec.Path ℝ :=
  fun h => unmaskedRadius B a (translate h z)

def radialRadiusPath (B : Set Nat.Primes) (a : RadialLogWeights B) (z : ProfiniteInt) :
    ShiftSpec.Path ℝ :=
  fun h => radialRadius B a (translate h z)

def measurableRadialLiveSetStatement : Prop := ∀ B, MeasurableSet (radialLiveSet B)

def measurableRadialMaskStatement : Prop := ∀ B, Measurable (radialMask B)

def measurableLargeRadialSeriesStatement : Prop :=
  ∀ B a, Measurable (largeRadialSeries B a)

def measurableUnmaskedRadiusStatement : Prop := ∀ B a, Measurable (unmaskedRadius B a)

def measurableRadialRadiusStatement : Prop := ∀ B a, Measurable (radialRadius B a)

def measurableUnmaskedRadiusPathStatement : Prop := ∀ B a, Measurable (unmaskedRadiusPath B a)

def measurableRadialRadiusPathStatement : Prop := ∀ B a, Measurable (radialRadiusPath B a)

def unmaskedRadiusPosStatement : Prop := ∀ B a z, 0 < unmaskedRadius B a z

def radialRadiusPosIffStatement : Prop :=
  ∀ B a z, 0 < radialRadius B a z ↔ z ∈ radialLiveSet B

abbrev RadialLogWeightsType := type_of% @RadialLogWeights
abbrev AdmissibleRadialType := type_of% @AdmissibleRadial
abbrev radialLiveSetType := type_of% @radialLiveSet
abbrev radialMaskType := type_of% @radialMask
abbrev radialDensityType := type_of% @radialDensity
abbrev smallRadialWeightType := type_of% @smallRadialWeight
abbrev largeRadialWeightType := type_of% @largeRadialWeight
abbrev radialCentreType := type_of% @radialCentre
abbrev largeRadialSeriesType := type_of% @largeRadialSeries
abbrev unmaskedRadiusType := type_of% @unmaskedRadius
abbrev radialRadiusType := type_of% @radialRadius
abbrev unmaskedRadiusPathType := type_of% @unmaskedRadiusPath
abbrev radialRadiusPathType := type_of% @radialRadiusPath

end
end ComplexShiftLimits.RadialSpec
