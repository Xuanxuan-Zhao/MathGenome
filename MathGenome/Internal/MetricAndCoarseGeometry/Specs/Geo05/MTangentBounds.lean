import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRadon

open MeasureTheory

namespace Specs.Geo05

universe u

/-- The clamped density test, with value (R) on the singular carrier. -/
noncomputable def clampedEntropyTest {X : Type u} [MeasurableSpace X]
    (μ m : Measure X) (A : Set X) (ε R : ℝ) (x : X) : ℝ :=
  @ite ℝ (x ∈ A) (Classical.propDecidable _) R (min R (max (entropyDensity μ m x) ε))

def ClampedEntropyTestType : Type (u + 1) :=
  ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Set X → ℝ → ℝ → X → ℝ

def powerEntropy_le_test : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (p : ℝ),
    0 < p → p < 1 → ∀ (h : X → ℝ), IsEntropyTest h →
      powerEntropy p μ m ≤ powerEntropyTest p h μ m

def isEntropyTest_clampedEntropyTest : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X) (A : Set X),
    MeasurableSet A → ∀ (ε R : ℝ), 0 < ε → ε ≤ R →
      IsEntropyTest (clampedEntropyTest μ m A ε R)

def clampedEntropyTest_error : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (p : ℝ),
    0 < p → p < 1 → ∀ (A : Set X), MeasurableSet A → m A = 0 →
    entropySingularPart μ m Aᶜ = 0 → ∀ (ε R : ℝ), 0 < ε → ε ≤ R →
      let error := powerEntropyTest p (clampedEntropyTest μ m A ε R) μ m - powerEntropy p μ m
      0 ≤ error ∧
        error ≤ ε ^ p + R ^ (p - 1) * (∫ x, entropyDensity μ m x ∂m) +
          p * R ^ (p - 1) * ((entropySingularPart μ m) Set.univ).toReal

end Specs.Geo05
