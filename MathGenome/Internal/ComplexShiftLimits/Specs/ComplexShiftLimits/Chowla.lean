import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiouvilleIndex
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ChowlaSpec

open ShiftSpec ResidueSpec
open ShiftLimits.SignHarmonicsSpec (fairSign)

noncomputable section

def liouvilleValue (n : Positive) : ℂ := (ArithmeticFunction.liouville n.val : ℂ)

def moebiusValue (n : Positive) : ℂ := (ArithmeticFunction.moebius n.val : ℂ)

abbrev SignSample := ProfiniteInt × Path Circle

def signSampleLaw : ProbabilityMeasure SignSample :=
  ⟨residueHaar.prod (ShiftLimits.ProcessSpec.iid fairSign : Measure (Path Circle)), inferInstance⟩

open Classical in
def squarefreeMask (z : ProfiniteInt) : ℂ :=
  if ∀ p : Nat.Primes, residue (p.val ^ 2) z ≠ 0 then 1 else 0

def limitObservation (x : SignSample) : ProfiniteInt × Path (ℂ × ℂ) :=
  (x.1, fun h => ((x.2 h : ℂ), (x.2 h : ℂ) * squarefreeMask (translate h x.1)))

def pairedEmpiricalLaw (N : Positive) : ProbabilityMeasure (ProfiniteInt × Path (ℂ × ℂ)) :=
  (uniformPrefix N).map fun n : ℕ =>
    ((n : ProfiniteInt), fun h =>
      (extend liouvilleValue ((n : ℤ) + h), extend moebiusValue ((n : ℤ) + h)))

def jointLimitStatement : Prop :=
  Tendsto pairedEmpiricalLaw atTop (𝓝 (signSampleLaw.map limitObservation))

def correlationAverage (f : Positive → ℂ) (H : Finset ℤ) (a : ℤ → ℕ)
    (N : Positive) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N.val, ∏ h ∈ H, extend f ((n : ℤ) + h) ^ a h) / (N.val : ℂ)

def correlationsStatement : Prop :=
  ∀ (H : Finset ℤ) (a : ℤ → ℕ), (∀ h ∈ H, 0 < a h) →
    (∃ h ∈ H, Odd (a h)) →
    Tendsto (correlationAverage liouvilleValue H a) atTop (𝓝 0) ∧
    Tendsto (correlationAverage moebiusValue H a) atTop (𝓝 0)

end
end ComplexShiftLimits.ChowlaSpec
