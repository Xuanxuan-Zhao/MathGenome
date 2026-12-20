import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric

set_option autoImplicit false

namespace Specs.Geo0702.Curvature.ScalarBochner

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.RicciData P202.ScalarData

universe u

/-- Scalar part of C05.14. The musical identification expresses the cotangent
pairings as pairings of gradients. For the Levi-Civita Hessian the squared
tensor norm is the trace of the square of its metric-raised endomorphism,
equivalently the sum of the squared entries in any orthonormal basis. -/
def Identity : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}, intrinsicBoundary S = ∅ →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ b : GlobalSmooth S,
      let X := gradient g b
      ∃ f L : GlobalSmooth S,
        (∀ p, f.val p = pairing g p (X.val p) (X.val p)) ∧
        (∀ p, L.val p = laplacian g C b p) ∧
        ∀ p : M,
          let A := pointDerivative C X.val p
          let normSq := LinearMap.trace ℝ (TangentSpace S p) (A.comp A)
          (laplacian g C f p / 2 =
            normSq + pairing g p (X.val p) ((gradient g L).val p) +
              ricci R p (X.val p) (X.val p)) ∧
          ∀ e : Module.Basis (Fin n) ℝ (TangentSpace S p), IsOrthonormalBasis g p e →
            normSq = ∑ i, ∑ j, (hessian g C b p (e i) (e j)) ^ 2

end Specs.Geo0702.Curvature.ScalarBochner
