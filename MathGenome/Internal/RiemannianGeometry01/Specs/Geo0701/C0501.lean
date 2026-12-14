import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers

set_option autoImplicit false

namespace Specs.Geo0701.C0501

open Set TopologicalSpace MeasureTheory
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.PolarComparisonData Geo0701.WeakLaplacianSpec

universe u

/-- The comparison ball, with extended radius (so an infinite radius gives all of M). -/
def comparisonBall {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (p : M)
    (k : ℝ) : Opens M :=
  ⟨{x | ENNReal.ofReal (lengthDistance g p x) < ModelFunctions.bValue k},
    isOpen_lt (ENNReal.continuous_ofReal.comp
      ((P202.Geometry.CompleteExponentialMinimizers.lengthDistance_continuous g).comp
        (continuous_const.prodMk continuous_id))) continuous_const⟩

/-- Distributional radial Laplacian comparison, including local integrability at the pole
and the full-volume integral inequality for compactly supported nonnegative tests. -/
def distributional_comparisonType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ k : ℝ, RicciLowerBound g R k → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let U := comparisonBall g p k
    let r := lengthDistance g p
    let c := ModelFunctions.comparisonCotangentValue k ∘ r
    LocallyIntegrableOn c U μ ∧
    weakLaplacianLE g U r (fun x => ((n - 1 : ℕ) : ℝ) * c x) ∧
    ∃ G : (x : M) → TangentSpace S x,
      isWeakGradient g ⊤ r G ∧
      ∀ φ : GlobalSmooth S, isTest U φ → (∀ x, 0 ≤ φ.val x) →
        Integrable (testPairing g G φ) μ ∧
        Integrable (fun x => c x * φ.val x) μ ∧
        -(∫ x, testPairing g G φ x ∂μ) ≤
          ((n - 1 : ℕ) : ℝ) * ∫ x, c x * φ.val x ∂μ

end Specs.Geo0701.C0501
