import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Branchdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Metric

open Set Filter
open scoped Topology Laplacian

namespace YeChenII.LossCurvatureSpec

open DiskSpec (S)
open BranchdefsSpec CoverdefsSpec DegreeDefsSpec GermSpec MetricSpec

def analyticBordered_hyperbolic_type : Prop :=
  ∀ {U : Set S}, IsAnalyticBorderedDomain U → IsHyperbolic U

def loss_nonneg_type : Prop :=
  ∀ {V W : Set S} {p : S → S}, IsProperAnalyticBoundaryMap V W p →
    ∀ x ∈ V, 0 ≤ hyperbolicDerivativeLoss V W p x

def loss_boundary_type : Prop :=
  ∀ {V W : Set S} {p : S → S}, IsProperAnalyticBoundaryMap V W p →
    ∀ a ∈ frontier V, Tendsto (hyperbolicDerivativeLoss V W p) (𝓝[V] a) (𝓝 0)

def loss_unbranched_type : Prop :=
  ∀ {V W : Set S} {p : S → S}, IsProperAnalyticBoundaryMap V W p →
    criticalSet V p = ∅ → ∀ x ∈ V, hyperbolicDerivativeLoss V W p x = 0

/-- The Euclidean Laplacian in any standard sphere coordinate containing a regular point. -/
def loss_curvature_type : Prop :=
  ∀ {V W : Set S} {p : S → S}, IsProperAnalyticBoundaryMap V W p →
    ∀ (c : D12Complex.SphereCoordinate) (z : ℂ),
      z ∈ chartRegion (M := .sphere) V c →
      (chart (M := .sphere) c).symm z ∉ criticalSet V p →
      let H : ℂ → ℝ := fun w =>
        (hyperbolicDerivativeLoss V W p ((chart (M := .sphere) c).symm w)).toReal
      Δ H z = (chartDensity (M := .sphere) V c z) ^ 2 * (1 - Real.exp (-2 * H z))

end YeChenII.LossCurvatureSpec
