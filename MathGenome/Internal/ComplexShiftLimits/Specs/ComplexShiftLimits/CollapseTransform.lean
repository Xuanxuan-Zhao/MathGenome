import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.PNat.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped BigOperators ContDiff Topology

namespace ComplexShiftLimits.CollapseTransformSpec

noncomputable section

/-- The smooth weights allowed in the prime-only collapse test. -/
def IsCollapseWeight (W : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ W ∧
    Function.support W ⊆ Set.Icc (0 : ℝ) 1 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < W x) ∧
    ∀ x, W x ≤ 1

/-- The Mellin transform of the collapse weight on the unit interval.
The endpoint at zero has Lebesgue measure zero. -/
def collapseWeightMellin (W : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioc (0 : ℝ) 1, (W x : ℂ) * (x : ℂ) ^ (z - 1)

/-- The local series for a prime, with zero-valued prime powers omitted.
The exponent index begins at zero, so the constant term uses (f(1)). -/
def collapseLocalFactor (f : ShiftSpec.Positive → ℂ) (p : ShiftSpec.Positive)
    (s v : ℝ) : ℂ :=
  ∑' ν : ℕ, if f (p ^ ν) = 0 then 0
    else (‖f (p ^ ν)‖ : ℂ) ^ ((s : ℂ) * Complex.I) *
      ((p : ℕ) : ℂ) ^ (-((ν : ℂ) * (1 + (v : ℂ) * Complex.I)))

/-- The product over every prime at most the cutoff, including primes
where (f(p)=0) but some higher powers may still contribute. -/
def collapseEulerProduct (f : ShiftSpec.Positive → ℂ) (N : ShiftSpec.Positive)
    (s v : ℝ) : ℂ :=
  ∏ p ∈ (Finset.Icc 1 N).filter (fun (p : ShiftSpec.Positive) => Nat.Prime (p : ℕ)),
    collapseLocalFactor f p s v

/-- The finite-prime Mellin integral (F_N(s)) of the collapse test. -/
def collapseTransform (f : ShiftSpec.Positive → ℂ) (W : ℝ → ℝ)
    (N : ShiftSpec.Positive) (s : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ,
    collapseWeightMellin W (1 + (v : ℂ) * Complex.I) *
      ((N : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I) * collapseEulerProduct f N s v

/-- The expression in the collapse criterion. The integral correction
is real and is included in (mathbb C) to add it to (F_N(0)/2). -/
def collapseTest (f : ShiftSpec.Positive → ℂ) (W : ℝ → ℝ)
    (N : ShiftSpec.Positive) : ℂ :=
  collapseTransform f W N 0 / 2 + (1 / (Real.pi : ℂ)) *
    ((∫ s : ℝ in Set.Ioi (0 : ℝ),
      Real.exp (-s) * (collapseTransform f W N s).im / s : ℝ) : ℂ)

abbrev IsCollapseWeightType := type_of% IsCollapseWeight
abbrev collapseWeightMellinType := type_of% collapseWeightMellin
abbrev collapseLocalFactorType := type_of% collapseLocalFactor
abbrev collapseEulerProductType := type_of% collapseEulerProduct
abbrev collapseTransformType := type_of% collapseTransform
abbrev collapseTestType := type_of% collapseTest

end
end ComplexShiftLimits.CollapseTransformSpec
