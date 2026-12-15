import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApBoxOuter
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed

open scoped ContDiff ENNReal Manifold ComplexOrder Matrix Matrix.Norms.Elementwise
open Set MeasureTheory
open Specs.OrdinaryV89.ApBoxOuter

namespace Specs.OrdinaryV89.ApSmoothDensity

/-- In chart coordinates, the measure with density `ρ` relative to Lebesgue measure. -/
noncomputable def chartVolume {d : ℕ} (U : Set (Coordinates d)) (ρ : Coordinates d → ℝ) :
    Measure U :=
  ((borelVolume d).comap (Subtype.val : U → Coordinates d)).withDensity
    (fun x => ENNReal.ofReal (ρ x))

/-- Positive continuous densities have uniform positive lower and finite upper bounds on any
compact subset of their chart, hence in particular on compact subboxes. -/
def DensityBounds : Prop :=
  ∀ {d : ℕ} {U K : Set (Coordinates d)} {ρ : Coordinates d → ℝ},
    ContinuousOn ρ U → (∀ x ∈ U, 0 < ρ x) → IsCompact K → K ⊆ U →
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ ρ x ∧ ρ x ≤ b

def WeightedChartDensity : Prop :=
  ∀ {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Coordinates d)} (_hU : IsOpen U) {ρ : Coordinates d → ℝ},
    ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {f : U → F}, MemLp f p (chartVolume U ρ).completion →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : Coordinates d → F,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
        MemLp (fun x : U => g x) p (chartVolume U ρ).completion ∧
        eLpNorm (f - fun x : U => g x) p (chartVolume U ρ).completion < ε

/-- A smooth chart cover for the measure, specified by pushforward on each chart domain.
The domains can be taken relatively compact as in the source. -/
def HasSmoothChartDensity {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∃ e : ℕ → OpenPartialHomeomorph M (Coordinates d),
    (⋃ i, (e i).source) = univ ∧
    ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coordinates d) ∞ M ∧
      IsCompact (closure (e i).source) ∧
      ∃ ρ : Coordinates d → ℝ, ContDiffOn ℝ ∞ ρ (e i).target ∧
        (∀ x ∈ (e i).target, 0 < ρ x) ∧
        Measure.map (e i).toHomeomorphSourceTarget
          (μ.comap (Subtype.val : (e i).source → M)) = chartVolume (e i).target ρ

def ManifoldDensity : Prop :=
  ∀ {d : ℕ} {M F : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) M] [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure M), HasSmoothChartDensity (d := d) μ →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {f : M → F}, MemLp f p μ.completion →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : M → F,
      ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, F) ∞ g ∧ HasCompactSupport g ∧
        MemLp g p μ.completion ∧ eLpNorm (f - g) p μ.completion < ε


/-- Squared length of a finite-component vector for the metric with matrix `G`. -/
noncomputable def metricSquare {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (G : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  RCLike.re (star (WithLp.ofLp v) ⬝ᵥ (G *ᵥ WithLp.ofLp v))

/-- A positive definite matrix field is uniformly comparable to the Euclidean metric
on compact subsets. -/
def MetricBounds : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] {K : Set (Coordinates d)}
    {G : Coordinates d → Matrix (Fin n) (Fin n) 𝕜},
    IsCompact K → ContinuousOn G K → (∀ x ∈ K, (G x).PosDef) →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, ∀ v : EuclideanSpace 𝕜 (Fin n),
      a * ‖v‖ ^ 2 ≤ metricSquare (G x) v ∧ metricSquare (G x) v ≤ b * ‖v‖ ^ 2

/-- The underlying coordinate vector of a point of a completed chart. -/
abbrev chartPoint {d : ℕ} {Q : Set (Coordinates d)} {ρ : Coordinates d → ℝ}
    (x : NullMeasurableSpace Q (chartVolume Q ρ)) : Coordinates d :=
  Subtype.val (show Q from x)

/-- The metric squared integral of a finite-component field. -/
noncomputable def metricSquareIntegral {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {Q : Set (Coordinates d)} {ρ : Coordinates d → ℝ}
    (G : Coordinates d → Matrix (Fin n) (Fin n) 𝕜)
    (f : NullMeasurableSpace Q (chartVolume Q ρ) → EuclideanSpace 𝕜 (Fin n)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (metricSquare (G (chartPoint x)) (f x)) ∂(chartVolume Q ρ).completion

/-- Local density in the metric squared integral, for real or complex components. -/
def MetricTestDensity : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] {Q U : Set (Coordinates d)} {ρ : Coordinates d → ℝ}
    {G : Coordinates d → Matrix (Fin n) (Fin n) 𝕜},
    IsOpen Q → IsOpen U → IsCompact (closure Q) → closure Q ⊆ U →
    ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
    ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
    ∀ {f : NullMeasurableSpace Q (chartVolume Q ρ) → EuclideanSpace 𝕜 (Fin n)},
    AEStronglyMeasurable f (chartVolume Q ρ).completion → metricSquareIntegral G f < ⊤ →
    ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ g : Coordinates d → EuclideanSpace 𝕜 (Fin n),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Q ∧
        metricSquareIntegral G (f - fun x => g (chartPoint x)) < ε

/-- The corresponding result for a real Riemannian metric acting on either real or
complex components. -/
def RiemannianTestDensity : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] {Q U : Set (Coordinates d)} {ρ : Coordinates d → ℝ}
    {G : Coordinates d → Matrix (Fin n) (Fin n) ℝ},
    IsOpen Q → IsOpen U → IsCompact (closure Q) → closure Q ⊆ U →
    ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
    ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
    ∀ {f : NullMeasurableSpace Q (chartVolume Q ρ) → EuclideanSpace 𝕜 (Fin n)},
    AEStronglyMeasurable f (chartVolume Q ρ).completion →
    metricSquareIntegral (fun x => (G x).map (RCLike.ofReal : ℝ → 𝕜)) f < ⊤ →
    ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ g : Coordinates d → EuclideanSpace 𝕜 (Fin n),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Q ∧
        metricSquareIntegral (fun x => (G x).map (RCLike.ofReal : ℝ → 𝕜))
          (f - fun x => g (chartPoint x)) < ε

end Specs.OrdinaryV89.ApSmoothDensity
