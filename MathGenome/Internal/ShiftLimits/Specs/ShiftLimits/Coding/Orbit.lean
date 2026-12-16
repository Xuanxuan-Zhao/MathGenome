import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineOrbit
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReference

open Filter MeasureTheory Set
open scoped ENNReal Function Topology

namespace ShiftLimits.Coding.OrbitSpec

open OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
  OrdinaryV89.AffineFieldsSpec OrdinaryV89.AffineStrataSpec OrdinaryV89.AffineOrbitSpec
  OrdinaryV89.AffineReferenceSpec OrdinaryV89.CodingModelSpec OrdinaryV89.CodingRawSpec

noncomputable section

/-- The raw time marginal and the equivalent probability used in §25. -/
def referenceLawStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v),
    let P := A.prefixModel.toPrefixData
    Measure.map P.u (raw P) = volume.restrict (Ioi (0 : ℝ)) ∧
    reference A = (raw P).withDensity (fun y => ENNReal.ofReal (Real.exp (-P.u y))) ∧
    IsProbabilityMeasure (reference A) ∧
    (reference A ≪ raw P ∧ raw P ≪ reference A) ∧
    (reference A ≪ P.reference ∧ P.reference ≪ reference A)

/-- At every positive real cutoff the prefix density is bounded by `exp(t)/t`. -/
def prefixDensityStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (t : Cutoff),
    Measurable (prefixWeight A t) ∧
    (∀ y, prefixWeight A t y ≤ ENNReal.ofReal (Real.exp t.val / t.val)) ∧
    A.prefixModel.M t = (reference A).withDensity (prefixWeight A t) ∧
    (A.prefixModel.M t).rnDeriv (reference A) =ᵐ[reference A] prefixWeight A t

/-- Raw dilation pushes the raw measure to its restriction to the divisible phase. -/
def rawDilationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (a : ℕ+),
    let P := A.prefixModel.toPrefixData
    Measure.map (P.D a) (raw P) = (raw P).restrict (P.phase a)

/-- Projection onto the full dilation-invariant field fixes each central reading. -/
def projectCentralStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k),
    project A (fun y => centralReading j y.val) =ᵐ[completedReference A]
      fun y => centralReading j y.val

/-- The images of the unit locus give the measurable valuation strata modulo null
sets. The locus of finite valuations has full measure, including when `J` is empty. -/
def partitionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes),
    let P := A.prefixModel.toPrefixData
    unitLocus A J = stratum A J 1 ∧
    (∀ a : smoothScales J, MeasurableSet (stratum A J a.val)) ∧
    Pairwise (Disjoint on fun a : smoothScales J => stratum A J a.val) ∧
    (⋃ a : smoothScales J, stratum A J a.val) = finitePart A J ∧
    (∀ᵐ y ∂raw P, y ∈ finitePart A J) ∧
    (∀ᵐ y ∂reference A, y ∈ finitePart A J) ∧
    (∀ a : smoothScales J, P.D a.val '' unitLocus A J =ᵐ[reference A] stratum A J a.val)

/-- Dividing by the smooth part recovers the representative in the unit locus. -/
def orbitBaseStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes),
    let P := A.prefixModel.toPrefixData
    Measurable (orbitBase A J) ∧
    (∀ a : smoothScales J, ∀ᵐ x ∂(raw P).restrict (unitLocus A J),
      orbitBase A J (P.D a.val x) = x) ∧
    ∀ᵐ y ∂reference A, orbitBase A J y ∈ unitLocus A J ∧
      P.D (smoothPart A J y) (orbitBase A J y) = y ∧
      ∀ p ∈ J, orbitBase A J (P.D ⟨p.val, p.property.pos⟩ y) = orbitBase A J y

/-- Integrate on the unit locus with the sum of the exponential weights over smooth scales. -/
def integralStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    (G : PositiveRecord k → ℝ≥0∞), AEMeasurable G (reference A) →
    (∫⁻ y, G y ∂reference A) =
      ∫⁻ x in unitLocus A J, (∑' a : smoothScales J,
        weight A a.val x * G (A.prefixModel.D a.val x)) ∂raw A.prefixModel.toPrefixData

def weightSumStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes) (x : PositiveRecord k),
    0 < (∑' a : smoothScales J, weight A a.val x) ∧
      (∑' a : smoothScales J, weight A a.val x) < ∞

/-- The numerator of the orbit formula is absolutely summable almost everywhere. -/
def numeratorSummableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    ∀ᵐ y ∂reference A,
      Summable fun a : smoothScales J =>
        ‖(weight A a.val (orbitBase A J y)).toReal • F (A.prefixModel.D a.val (orbitBase A J y))‖

/-- The normalized exponential orbit sum represents conditional expectation.
The scalar action in `orbitAverage` divides by the positive real sum of weights
for either real or complex observables. -/
def orbitFormulaStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    AEMeasurable F (reference A) →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    condExp (primeDilationInvariant A J) (completedReference A) F
      =ᵐ[completedReference A] orbitAverage A J F

/-- The first-prime conditional expectations converge in `L²` to the
conditional expectation for all positive dilations. -/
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

end ShiftLimits.Coding.OrbitSpec
