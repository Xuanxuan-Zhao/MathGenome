import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Orbit

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.Companion.DilationOrbitSpec

open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineStrataSpec (orbitBase)
open OrdinaryV89.AffineFieldsSpec (smoothScales)
open OrdinaryV89.AffineOrbitSpec (firstPrimes)
open ArrayProjectionSpec (reference completedReference primeDilationInvariant project)

noncomputable section

abbrev referenceLawStatement := ShiftLimits.Coding.OrbitSpec.referenceLawStatement
abbrev prefixDensityStatement := ShiftLimits.Coding.OrbitSpec.prefixDensityStatement
abbrev rawDilationStatement := ShiftLimits.Coding.OrbitSpec.rawDilationStatement
abbrev partitionStatement := ShiftLimits.Coding.OrbitSpec.partitionStatement
abbrev orbitBaseStatement := ShiftLimits.Coding.OrbitSpec.orbitBaseStatement
abbrev integralStatement := ShiftLimits.Coding.OrbitSpec.integralStatement

variable {k : ℕ} {v : Factors k}

/-- The source's real weight at the point obtained by dilating the orbit representative. -/
def exponentialWeight (A : Model v) (x : PositiveRecord k) (a : ℕ+) : ℝ :=
  Real.exp (-(a.val : ℝ) * A.prefixModel.u x)

/-- The smooth-scale series of real weights has finite, strictly positive sum. -/
def denominatorStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes) (x : PositiveRecord k),
    Summable (fun a : smoothScales J => exponentialWeight A x a.val) ∧
      0 < ∑' a : smoothScales J, exponentialWeight A x a.val

/-- The conditional expectation is the normalized real-weighted orbit sum.
Absolute summability holds at almost every orbit representative. -/
def orbitFormulaStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    AEMeasurable F (reference A) →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    ∀ᵐ y ∂completedReference A,
      let x := orbitBase A J y
      (Summable fun a : smoothScales J =>
        ‖exponentialWeight A x a.val • F (A.prefixModel.D a.val x)‖) ∧
      condExp (primeDilationInvariant A J) (completedReference A) F y =
        (∑' a : smoothScales J, exponentialWeight A x a.val)⁻¹ •
          (∑' a : smoothScales J, exponentialWeight A x a.val • F (A.prefixModel.D a.val x))

/-- The finite-prime conditional expectations converge to the full projection in L². -/
def orbitConvergenceStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    AEMeasurable F (reference A) →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    Tendsto
      (fun r => eLpNorm
        (condExp (primeDilationInvariant A (firstPrimes r)) (completedReference A) F -
          project A F) 2 (completedReference A))
      atTop (𝓝 0)

end

end ComplexShiftLimits.Companion.DilationOrbitSpec
