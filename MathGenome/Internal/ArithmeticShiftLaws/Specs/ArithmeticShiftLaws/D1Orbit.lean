import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DilationOrbit

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.D1OrbitSpec

open DAffineDataSpec (Model PositiveRecord raw reference completedSpace completedReference
  primeDilationInvariant project)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.CodingModelSpec (Cutoff)
open OrdinaryV89.AffineReferenceSpec (prefixWeight)
open OrdinaryV89.AffineFieldsSpec (smoothScales)
open OrdinaryV89.AffineStrataSpec (orbitBase smoothPart unitLocus)
open OrdinaryV89.AffineOrbitSpec (firstPrimes)
open ComplexShiftLimits.Companion.DilationOrbitSpec (exponentialWeight)

noncomputable section

/-- The raw time law is Lebesgue measure on positive times. Exponential weighting
gives a probability in the common measure class of the prefixes. -/
def referenceLawStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v),
    let P := A.prefixModel.toPrefixData
    Measure.map P.u (raw P) = volume.restrict (Ioi (0 : ℝ)) ∧
    reference A = (raw P).withDensity (fun y => ENNReal.ofReal (Real.exp (-P.u y))) ∧
    IsProbabilityMeasure (reference A) ∧
    (reference A ≪ raw P ∧ raw P ≪ reference A) ∧
    (reference A ≪ P.reference ∧ P.reference ≪ reference A)

/-- At a positive real cutoff the density is exp(u)/t on u ≤ t and zero above t. -/
def prefixDensityStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (t : Cutoff),
    Measurable (prefixWeight A t) ∧
    (∀ y, prefixWeight A t y ≤ ENNReal.ofReal (Real.exp t.val / t.val)) ∧
    A.prefixModel.M t = (reference A).withDensity (prefixWeight A t) ∧
    (A.prefixModel.M t).rnDeriv (reference A) =ᵐ[reference A] prefixWeight A t

/-- The strata indexed by J-smooth scales cover the finite-valuation locus,
which has full measure. Each stratum is the dilate of the unit locus modulo null sets. -/
abbrev partitionStatement : Prop :=
  ComplexShiftLimits.Companion.DilationOrbitSpec.partitionStatement

/-- The representative is formed using the inverse at the product of the
selected prime powers. It belongs to the unit locus almost everywhere. -/
def orbitBaseStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes),
    let P := A.prefixModel.toPrefixData
    Measurable (orbitBase A J) ∧
    (∀ a : smoothScales J, ∀ᵐ x ∂(raw P).restrict (unitLocus A J),
      orbitBase A J (P.D a.val x) = x) ∧
    ∀ᵐ y ∂reference A, orbitBase A J y ∈ unitLocus A J ∧
      P.D (smoothPart A J y) (orbitBase A J y) = y ∧
      ∀ p ∈ J, orbitBase A J (P.D ⟨p.val, p.property.pos⟩ y) = orbitBase A J y

/-- The real exponential weights are summable, and their sum is positive. -/
def denominatorStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes) (x : PositiveRecord k),
    Summable (fun a : smoothScales J => exponentialWeight A x a.val) ∧
      0 < ∑' a : smoothScales J, exponentialWeight A x a.val

/-- The conditional expectation on the completed finite-prime invariant field
is the normalized orbit sum, whose numerator converges absolutely almost everywhere. -/
def orbitFormulaStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    Measurable[completedSpace A] F →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    ∀ᵐ y ∂completedReference A,
      let x := orbitBase A J y
      (Summable fun a : smoothScales J =>
        ‖exponentialWeight A x a.val • F (A.prefixModel.D a.val x)‖) ∧
      condExp (primeDilationInvariant A J) (completedReference A) F y =
        (∑' a : smoothScales J, exponentialWeight A x a.val)⁻¹ •
          (∑' a : smoothScales J, exponentialWeight A x a.val • F (A.prefixModel.D a.val x))

/-- Conditioning on the first r primes converges in L² to the full projection. -/
def orbitConvergenceStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    Measurable[completedSpace A] F →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    Tendsto
      (fun r => eLpNorm
        (condExp (primeDilationInvariant A (firstPrimes r)) (completedReference A) F -
          project A F) 2 (completedReference A))
      atTop (𝓝 0)

end

end ArithmeticShiftLaws.D1OrbitSpec
