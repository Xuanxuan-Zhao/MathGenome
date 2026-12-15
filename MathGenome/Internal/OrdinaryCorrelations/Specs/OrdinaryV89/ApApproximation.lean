import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Appendix A, “Approximation” (paper.tex 5422–5429). -/

namespace Specs.OrdinaryV89.ApApproximation

open Filter Set MeasureTheory
open scoped ENNReal symmDiff Topology

/-- The continuous distance cutoffs converge pointwise to the closed-set indicator. -/
def closedIndicatorApproximation : Prop :=
  ∀ {X : Type*} [MetricSpace X] (F : Set X), IsClosed F → F.Nonempty →
    (∀ m : ℕ, Continuous fun x : X ↦ max 0 (1 - (m : ℝ) * Metric.infDist x F)) ∧
    ∀ x : X, Tendsto (fun m : ℕ ↦ max 0 (1 - (m : ℝ) * Metric.infDist x F)) atTop
      (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) x))

/-- Continuous functions are dense for either real or complex scalars, expressed by `RCLike`. -/
def continuousLpDensity : Prop :=
  ∀ {X 𝕜 : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    DenseRange (ContinuousMap.toLp p μ ℝ : C(X, 𝕜) →L[ℝ] Lp 𝕜 p μ)

/-- Measurable rectangles on finitely many coordinates generate the Borel σ-field. -/
def cylindersGenerateBorel : Prop :=
  ∀ {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)],
    MeasurableSpace.generateFrom (squareCylinders fun i ↦ {s : Set (X i) | MeasurableSet s}) =
      borel (∀ i, X i)

/-- Every Borel set can be approximated in measure by finite Boolean combinations of
measurable rectangles on finite coordinate sets. -/
def cylinderSetApproximation : Prop :=
  ∀ {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (A : Set (∀ i, X i)), MeasurableSet A →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B ∈ BooleanSubalgebra.closure
        (squareCylinders fun i ↦ {s : Set (X i) | MeasurableSet s}), μ (B ∆ A) < ε

/-- Continuous functions pulled back from finite coordinate subproducts are dense in `Lp`. -/
def cylinderLpDensity : Prop :=
  ∀ {ι 𝕜 : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [RCLike 𝕜] (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {u : Lp 𝕜 p μ | ∃ (s : Finset ι) (g : C((∀ i : s, X i), 𝕜)),
      ContinuousMap.toLp p μ ℝ
        (g.comp (⟨s.restrict, continuous_pi fun i ↦ continuous_apply (i : ι)⟩ :
          C((∀ i, X i), (∀ i : s, X i)))) = u}

end Specs.OrdinaryV89.ApApproximation
