import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaussianEntropy
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.ChartEntropy
open Gaussian
variable {n : ℕ}
abbrev MetricOp (n : ℕ) := Space n →L[ℝ] Space n

def logRoot (A : MetricOp n) : ℝ :=
  log (Matrix.det (Matrix.of fun i j : Fin n =>
    ⟪EuclideanSpace.single i (1 : ℝ), A (EuclideanSpace.single j 1)⟫_ℝ)) / 4

/-- Coordinate H¹ with compact support, in the graph completion definition.
Choose rapidly converging representatives (summable squared H¹ errors).
The compact K lies inside the open coordinate ball. -/
def CompactH1 (K : Set (Space n)) (z : Space n → ℝ)
    (p : Space n → Space n →L[ℝ] ℝ) : Prop :=
  MemLp z 2 volume ∧ MemLp p 2 volume ∧
  (∀ᵐ x, x ∉ K → z x = 0 ∧ p x = 0) ∧
  ∃ u : ℕ → Space n → ℝ,
    (∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ K) ∧
    Summable (fun i => ∫ x in K, (u i x - z x)^2 + ‖fderiv ℝ (u i) x - p x‖^2)

def chartW (K : Set (Space n)) (g : Space n → MetricOp n)
    (R z : Space n → ℝ) (v : Space n → Space n) (τ : ℝ) :=
  (∫ x in K, exp (logRoot (g x)) ^ 2 *
    (4 * τ * ⟪g x (v x), v x⟫_ℝ + τ * R x * z x ^ 2 - z x ^ 2 * log (z x ^ 2))) -
      logFactor n τ - n

/-- g is the coordinate metric matrix, v the weak metric gradient.
Allow any continuous potential R satisfying the scalar lower bound.
All real H¹ functions are included, in particular the nonnegative Sobolev cutoffs. -/
def lowerBound : Prop :=
  ∀ n : ℕ, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
  ∀ η : ℝ, 0 ≤ η → η ≤ ε →
  ∀ (a : Space n) (r : ℝ) (K : Set (Space n)), IsCompact K → K ⊆ Metric.ball a r →
  ∀ (g : Space n → MetricOp n) (R : Space n → ℝ),
  ContDiffOn ℝ ∞ g (Metric.ball a r) → ContinuousOn R (Metric.ball a r) →
  (∀ x ∈ Metric.ball a r, ‖g x - ContinuousLinearMap.id ℝ (Space n)‖ ≤ η ∧
    ‖fderiv ℝ g x‖ ≤ η ∧ -η ≤ R x) →
  ∀ (z : Space n → ℝ) (p : Space n → Space n →L[ℝ] ℝ) (v : Space n → Space n),
  CompactH1 K z p → MemLp v 2 volume →
  (∀ᵐ x ∂volume.restrict K, p x = innerSL ℝ (g x (v x))) →
  (∫ x in K, (exp (logRoot (g x)) * z x)^2) = 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 → -C * η ≤ chartW K g R z v τ


/-- Weak derivative of the zero extension in chart coordinates.
Both representatives vanish almost everywhere off the compact support. -/
def WeakH1 (K : Set (Space n)) (z : Space n → ℝ)
    (p : Space n → Space n →L[ℝ] ℝ) : Prop :=
  MemLp z 2 volume ∧ MemLp p 2 volume ∧
  (∀ᵐ x, x ∉ K → z x = 0 ∧ p x = 0) ∧
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ d : Space n,
    (∫ x, p x d * φ x) = -(∫ x, fderiv ℝ φ x d * z x)

/-- Raise the weak differential with the inverse metric on the chart. -/
def metricGrad (g : Space n → MetricOp n) (p : Space n → Space n →L[ℝ] ℝ)
    (x : Space n) : Space n :=
  Ring.inverse (g x) ((InnerProductSpace.toDual ℝ (Space n)).symm (p x))

def weakLowerBound : Prop :=
  ∀ n : ℕ, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
  ∀ η : ℝ, 0 ≤ η → η ≤ ε →
  ∀ (a : Space n) (r : ℝ) (K : Set (Space n)), IsCompact K → K ⊆ Metric.ball a r →
  ∀ (g : Space n → MetricOp n) (R : Space n → ℝ),
  ContDiffOn ℝ ∞ g (Metric.ball a r) → ContinuousOn R (Metric.ball a r) →
  (∀ x ∈ Metric.ball a r, ‖g x - ContinuousLinearMap.id ℝ (Space n)‖ ≤ η ∧
    ‖fderiv ℝ g x‖ ≤ η ∧ -η ≤ R x) →
  ∀ (z : Space n → ℝ) (p : Space n → Space n →L[ℝ] ℝ),
  WeakH1 K z p →
  (∫ x in K, (exp (logRoot (g x)) * z x)^2) = 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 → -C * η ≤ chartW K g R z (metricGrad g p) τ

/-- The previous bound specializes with the a.e. classical derivative. -/
def cutoffWeak : Prop :=
  ∀ (n : ℕ) (a : Space n) (r : ℝ) (K : Set (Space n)), IsCompact K →
  K ⊆ Metric.ball a r → ∀ (f u : Space n → ℝ), tsupport f ⊆ K →
  (∃ L, LipschitzOnWith L f (Metric.ball a r)) →
  ContDiffOn ℝ ∞ u (Metric.ball a r) →
  WeakH1 K (f * u) (fderiv ℝ (f * u))

end IndexGeometry.GEO12.ChartEntropy
