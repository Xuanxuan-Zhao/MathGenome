import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BochnerTrace

/-! The scalar Bochner identity and its consequence in the splitting argument. -/

set_option autoImplicit false

namespace Specs.Geo0701.ParallelGradient

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BoundaryData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.RicciData P202.ScalarData

universe u

/-- The squared norm of the differential is smooth and satisfies Bochner's
identity. The Hessian norm is evaluated in any orthonormal basis of the fiber. -/
def bochner_identityType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}, intrinsicBoundary S = ∅ →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ b : GlobalSmooth S,
      let X := gradient g b
      ∃ f : GlobalSmooth S, (∀ p, f.val p = pairing g p (X.val p) (X.val p)) ∧
        ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
          IsOrthonormalBasis g p e →
          laplacian g C f p / 2 =
            (∑ i, ∑ j, (hessian g C b p (e i) (e j)) ^ 2) +
              scalarDerivative S (laplacian g C b) p (X.val p) +
              ricci R p (X.val p) (X.val p)

/-- A harmonic function with unit gradient on a manifold of nonnegative
Ricci curvature has zero Hessian and parallel gradient. -/
def harmonic_unit_gradient_parallelType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}, intrinsicBoundary S = ∅ →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    (∀ (p : M) (v : TangentSpace S p), 0 ≤ ricci R p v v) →
    ∀ b : GlobalSmooth S, (∀ p, laplacian g C b p = 0) →
      (∀ p, pairing g p ((gradient g b).val p) ((gradient g b).val p) = 1) →
      (∀ p, hessian g C b p = 0) ∧ (∀ Y : Field S, C.cov Y (gradient g b) = 0)

end Specs.Geo0701.ParallelGradient
