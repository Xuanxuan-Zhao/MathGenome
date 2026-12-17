import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction

namespace ComplexShiftLimits.CompactTestsSpec

def countableProduct : Prop :=
  ∀ (ι : Type*) (X : ι → Type*) [Countable ι]
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)],
    CompactSpace (∀ i, X i) ∧ MetrizableSpace (∀ i, X i) ∧
      BorelSpace (∀ i, X i) ∧ MeasurableSpace.CountablyGenerated (∀ i, X i)

def separableTests : Prop :=
  ∀ (X E : Type*) [MetricSpace X] [CompactSpace X]
    [MetricSpace E] [SeparableSpace E] [Nonempty E],
    ∃ f : ℕ → C(X, E), DenseRange f

def finiteCoordinateApproximation : Prop :=
  ∀ (ι : Type*) (X : ι → Type*) (E : Type*)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [MetricSpace E],
    ∀ (f : C((∀ i, X i), E)) (ε : ℝ), 0 < ε →
      ∃ s : Finset ι,
        (∀ x y, (∀ i ∈ s, x i = y i) → dist (f x) (f y) < ε) ∧
        ∀ _a : ∀ i, X i, ∃ g : C((∀ i : s, X i), E),
          ∀ x, dist (f x) (g fun i => x i) < ε

def finiteProductApproximation : Prop :=
  ∀ (ι : Type*) (X : ι → Type*) (𝕜 : Type*)
    [Fintype ι] [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [RCLike 𝕜],
    ∀ (f : C((∀ i, X i), 𝕜)) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (c : Fin m → 𝕜) (g : Fin m → ∀ i, C(X i, 𝕜)),
        ∀ x, ‖f x - ∑ j, c j * ∏ i, g j i (x i)‖ < ε

def continuousL2 : Prop :=
  ∀ (X E : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ],
    DenseRange (ContinuousMap.toLp 2 μ ℝ : C(X, E) →L[ℝ] Lp E 2 μ)

def restrictedContinuousL2 : Prop :=
  ∀ (X E : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set X) (μ : Measure s) [IsFiniteMeasure μ],
    MeasurableSet s → ∀ f : Lp E 2 μ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ g : C(X, E), eLpNorm (fun x : s => f x - g x) 2 μ < ε

def continuousDetermines : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X],
    ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν

def restrictedContinuousDetermines : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X],
    ∀ (s : Set X), MeasurableSet s →
      ∀ (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f : C(X, ℝ), ∫ x : s, f x ∂μ = ∫ x : s, f x ∂ν) → μ = ν

def countableDeterminingTests : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X],
    ∃ f : ℕ → C(X, ℝ), DenseRange f ∧
      ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        (∀ n, ∫ x, f n x ∂μ = ∫ x, f n x ∂ν) → μ = ν

def closedIndicatorApproximation : Prop :=
  ∀ (X : Type*) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X],
    ∀ s : Set X, IsClosed s →
      ∃ f : ℕ → X →ᵇ ℝ≥0,
        (∀ n x, f n x ≤ 1) ∧
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (s.indicator (fun _ => 1) x))) ∧
        ∀ (μ : Measure X) [IsFiniteMeasure μ],
          Tendsto (fun n => eLpNorm (fun x => (f n x : ℝ) - s.indicator (fun _ => 1) x) 2 μ)
            atTop (𝓝 0)

def refiningBorelPartitions : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X],
    ∃ (k : ℕ → ℕ) (cell : ∀ n, X → Fin (k n)),
      (∀ n, Measurable (cell n)) ∧
      (∀ n x y, cell (n + 1) x = cell (n + 1) y → cell n x = cell n y) ∧
      (∀ n x y, cell n x = cell n y → dist x y < 1 / ((n : ℝ) + 1))

end ComplexShiftLimits.CompactTestsSpec
