import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter MeasureTheory
open scoped NNReal Topology

namespace Specs.Geo05

universe u

abbrev HasFullSupportType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    ProbabilityMeasure X → Prop

/-- A Borel probability has full support if every nonempty open set has positive mass. -/
def HasFullSupport : HasFullSupportType.{u} :=
  fun m => m.toMeasure.IsOpenPosMeasure

abbrev NarrowConvergesType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    (ℕ → ProbabilityMeasure X) → ProbabilityMeasure X → Prop

/-- Narrow convergence uses the weak topology on probability measures. -/
def NarrowConverges : NarrowConvergesType.{u} :=
  fun mₙ m => Tendsto mₙ atTop (𝓝 m)

def narrowConverges_iff_integral_tendsto : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {mₙ : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X},
    NarrowConverges mₙ m ↔ ∀ g : C(X, ℝ),
      Tendsto (fun n => ∫ x, g x ∂(mₙ n).toMeasure) atTop (𝓝 (∫ x, g x ∂m.toMeasure))

abbrev MeasuredGHCriterionType :=
  ∀ {Xₙ : ℕ → Type u} {X : Type u}
    [∀ n, MetricSpace (Xₙ n)] [∀ n, CompactSpace (Xₙ n)]
    [∀ n, MeasurableSpace (Xₙ n)] [∀ n, BorelSpace (Xₙ n)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X],
    ((n : ℕ) → ProbabilityMeasure (Xₙ n)) → ProbabilityMeasure X → Prop

/-- One compact metric space realizes the Hausdorff and narrow limits. -/
def HasCommonMeasuredRealization : MeasuredGHCriterionType.{u} :=
  fun {Xₙ} {X} _ _ _ _ _ _ _ _ mₙ m =>
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (iₙ : (n : ℕ) → Xₙ n → Z) (i : X → Z),
      (∀ n, Isometry (iₙ n)) ∧ Isometry i ∧
      Tendsto (fun n => Metric.hausdorffDist (Set.range (iₙ n)) (Set.range i)) atTop (𝓝 0) ∧
      NarrowConverges (fun n => (mₙ n).map (iₙ n)) (m.map i)

/-- Borel maps to the target have vanishing distortion and density errors,
and their pushforwards converge narrowly. -/
def HasMeasuredApproximationMaps : MeasuredGHCriterionType.{u} :=
  fun {Xₙ} {X} _ _ _ _ _ _ _ _ mₙ m =>
    ∃ (f : (n : ℕ) → Xₙ n → X) (ε : ℕ → ℝ≥0),
      (∀ n, Measurable (f n)) ∧
      Tendsto (fun n => distortion (f n)) atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ n, IsDenseWithin (ε n) Set.univ (Set.range (f n))) ∧
      NarrowConverges (fun n => (mₙ n).map (f n)) m

end Specs.Geo05
