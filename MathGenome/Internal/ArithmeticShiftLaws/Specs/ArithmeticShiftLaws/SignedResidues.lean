import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace ArithmeticShiftLaws.SignedResiduesSpec

open ResidueSpecs ScaleReadingsSpec

noncomputable section
open scoped Classical

def primesThrough (y : ℕ) : Finset Nat.Primes :=
  (Finset.range (y + 1)).subtype Nat.Prime

def squarefreePartial (y : ℕ) (z : profiniteIntValue) : ℝ := by
  classical
  exact ∏ p ∈ primesThrough y,
    (if dividesValue (p.val ^ 2) z then 0 else 1 : ℝ)

def totientPartial (y : ℕ) (z : profiniteIntValue) : ℝ := by
  classical
  exact ∏ p ∈ primesThrough y,
    (if dividesValue p.val z then 1 - (p.val : ℝ)⁻¹ else 1)

def squarefreeDensityPartial (y : ℕ) : ℝ :=
  ∏ p ∈ primesThrough y, (1 - ((p.val : ℝ) ^ 2)⁻¹)

def squarefreeMask (z : profiniteIntValue) : ℝ := ⨅ y, squarefreePartial y z

def totientMask (z : profiniteIntValue) : ℝ := ⨅ y, totientPartial y z

def squarefreeDensity : ℝ := ⨅ y, squarefreeDensityPartial y

def omittedSquare (y : ℕ) (z : profiniteIntValue) : Prop :=
  ∃ p : Nat.Primes, y < p.val ∧ dividesValue (p.val ^ 2) z

def primeSquareTail (y : ℕ) : ℝ := by
  classical
  exact ∑' p : Nat.Primes, if y < p.val then ((p.val : ℝ) ^ 2)⁻¹ else 0

def weightedPrimeHit (p : Nat.Primes) (z : profiniteIntValue) : ℝ := by
  classical
  exact if dividesValue p.val z then (p.val : ℝ)⁻¹ else 0

def primitiveMaskSample (f : profiniteIntValue → ℝ) (s : ℚ) (n : ℕ) : ℝ :=
  CoreSpec.signedExtension 0 (fun m => f (m : profiniteIntValue)) (primitiveArgument s n)

def primitiveTailConstant (s : ℚ) : ℕ :=
  (primitiveSlope s : ℕ) + (primitiveIntercept s).natAbs

def maskProductsConvergeStatement : Prop :=
  (∀ z, Tendsto (fun y => squarefreePartial y z) atTop (𝓝 (squarefreeMask z)) ∧
    Tendsto (fun y => totientPartial y z) atTop (𝓝 (totientMask z))) ∧
  Tendsto squarefreeDensityPartial atTop (𝓝 squarefreeDensity)

def squarefreeMask_eqStatement : Prop :=
  ∀ z, squarefreeMask z = (if ∀ p : Nat.Primes, ¬ dividesValue (p.val ^ 2) z
    then (1 : ℝ) else 0)

def moebius_eq_mask_mulStatement : Prop :=
  ∀ n : ℕ, 0 < n → (ArithmeticFunction.moebius n : ℂ) =
    (squarefreeMask (n : profiniteIntValue) : ℂ) * (CountRowsSpec.liouvillePhase n : ℂ)

def totient_ratio_eq_maskStatement : Prop :=
  ∀ n : ℕ, 0 < n → (CountRowsSpec.eulerTotient n : ℝ) / n =
    totientMask (n : profiniteIntValue)

def weightedPrimeHits_summableStatement : Prop :=
  ∀ᵐ z ∂haarValue, Summable (fun p => weightedPrimeHit p z)

def squarefreeMask_probabilityStatement : Prop :=
  haarValue.real {z | squarefreeMask z = 1} = squarefreeDensity

def primeSquareTail_tendstoStatement : Prop :=
  Tendsto primeSquareTail atTop (𝓝 0)

def maskMeasurabilityStatement : Prop :=
  (∀ y, Continuous (squarefreePartial y) ∧ Continuous (totientPartial y)) ∧
  Measurable squarefreeMask ∧ Measurable totientMask

def primitiveResidueMaskTailsStatement : Prop :=
  ∀ s y,
    haarValue.real {z | omittedSquare y (primitiveResidue s z)} ≤
      (primitiveSlope s : ℕ) * primeSquareTail y ∧
    (∫ z, |squarefreePartial y (primitiveResidue s z) -
      squarefreeMask (primitiveResidue s z)| ∂haarValue) ≤
      (primitiveSlope s : ℕ) * primeSquareTail y ∧
    (∫ z, |totientPartial y (primitiveResidue s z) -
      totientMask (primitiveResidue s z)| ∂haarValue) ≤
      (primitiveSlope s : ℕ) * primeSquareTail y

def primitiveEmpiricalMaskTailsStatement : Prop :=
  ∀ (s : ℚ) (y : ℕ) (N : ℕ+),
    let μ := (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ)
    let C := (primitiveTailConstant s : ℝ)
    μ.real {n | 0 < primitiveArgument s n ∧
      omittedSquare y ((primitiveArgument s n).toNat : profiniteIntValue)} ≤
      C * primeSquareTail y ∧
    (∫ n, |primitiveMaskSample (squarefreePartial y) s n -
      primitiveMaskSample squarefreeMask s n| ∂μ) ≤ C * primeSquareTail y ∧
    (∫ n, |primitiveMaskSample (totientPartial y) s n -
      primitiveMaskSample totientMask s n| ∂μ) ≤ C * primeSquareTail y ∧
    μ.real {n | primitiveArgument s n ≤ 0} ≤ (primitiveIntercept s).natAbs / (N : ℕ)

def adjoinSignedResidueMasksStatement : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (row : ℕ → ℕ → E) (μ : ProbabilityMeasure (E × profiniteIntValue)),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j).val (N j).pos).map
      (fun n : ℕ => (row j n, (n : profiniteIntValue)))) atTop (𝓝 μ) →
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j).val (N j).pos).map
      (fun n : ℕ => ((row j n, (n : profiniteIntValue)), fun s : ℚ =>
        (primitiveMaskSample squarefreeMask s n, primitiveMaskSample totientMask s n))))
      atTop (𝓝 (μ.map (fun x => (x, fun s : ℚ =>
        (squarefreeMask (primitiveResidue s x.2), totientMask (primitiveResidue s x.2))))))

abbrev squarefreePartialType := type_of% squarefreePartial
abbrev totientPartialType := type_of% totientPartial
abbrev squarefreeDensityPartialType := type_of% squarefreeDensityPartial
abbrev squarefreeMaskType := type_of% squarefreeMask
abbrev totientMaskType := type_of% totientMask
abbrev squarefreeDensityType := type_of% squarefreeDensity
abbrev omittedSquareType := type_of% omittedSquare
abbrev primeSquareTailType := type_of% primeSquareTail
abbrev weightedPrimeHitType := type_of% weightedPrimeHit
abbrev primitiveMaskSampleType := type_of% primitiveMaskSample
abbrev primitiveTailConstantType := type_of% primitiveTailConstant

end
end ArithmeticShiftLaws.SignedResiduesSpec
