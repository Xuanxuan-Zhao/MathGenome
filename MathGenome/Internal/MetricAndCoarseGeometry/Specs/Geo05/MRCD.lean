import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MWMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Support

/-! The weak entropy and quadratic energy conditions in D03.08. -/

open MeasureTheory unitInterval
open scoped ENNReal

namespace Geo05.Specs.MRCD

universe u

def relativeEntropyType :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m], EReal

/-- Relative entropy using the extended integral of the signed integrand. -/
noncomputable def relativeEntropyValue {X : Type u} [MeasurableSpace X]
    (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m] : EReal := by
  classical
  exact
    if _root_.Specs.Geo05.entropySingularPart μ m = 0 then
      let ρ := _root_.Specs.Geo05.entropyDensity μ m
      let f := fun x => ρ x * Real.log (ρ x)
      ((∫⁻ x, ENNReal.ofReal (f x) ∂m) : EReal) -
        ((∫⁻ x, ENNReal.ofReal (-f x) ∂m) : EReal)
    else ⊤

def weakCDType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Nonempty X] (m : Measure X) [IsProbabilityMeasure m], ℝ → Prop

/-- Weak displacement convexity of relative entropy along a single geodesic for each
pair of endpoints of finite entropy. The bound is compared in the extended reals. -/
noncomputable def weakCDValue {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] (m : Measure X) [IsProbabilityMeasure m] (K : ℝ) : Prop :=
  SegmentSpec.Geodesic X ∧ m.support = Set.univ ∧
    ∀ μ₀ μ₁ : ProbabilityMeasure X,
      relativeEntropyValue μ₀.toMeasure m < ⊤ → relativeEntropyValue μ₁.toMeasure m < ⊤ →
      ∃ μ : I → ProbabilityMeasure X,
        μ 0 = μ₀ ∧ μ 1 = μ₁ ∧
        (∀ s t : I, MCouplings.w2Value (μ s) (μ t) =
          |(s : ℝ) - (t : ℝ)| * MCouplings.w2Value μ₀ μ₁) ∧
        ∀ t : I, relativeEntropyValue (μ t).toMeasure m ≤
          (((1 - (t : ℝ)) * (relativeEntropyValue μ₀.toMeasure m).toReal +
            (t : ℝ) * (relativeEntropyValue μ₁.toMeasure m).toReal -
            (K / 2) * (t : ℝ) * (1 - (t : ℝ)) * (MCouplings.w2Value μ₀ μ₁) ^ 2 : ℝ) : EReal)

def rcdType := weakCDType.{u}

/-- The compact Riemannian curvature-dimension condition. -/
noncomputable def rcdValue {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] (m : Measure X) [IsProbabilityMeasure m] (K : ℝ) : Prop :=
  weakCDValue m K ∧ _root_.Specs.Geo05.MCheeger.CheegerQuadraticValue m

/-- Finiteness of the negative part makes the extended entropy integral well defined. -/
def negativePartFinite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m],
      (∫⁻ x, ENNReal.ofReal
        (-(_root_.Specs.Geo05.entropyDensity μ m x *
          Real.log (_root_.Specs.Geo05.entropyDensity μ m x))) ∂m) < ⊤

end Geo05.Specs.MRCD
