import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus

/-! The weak harmonic regularity assertion of GEO-07, C05.04. -/

namespace Geo0701.WeakHarmonicSpec

open TopologicalSpace
open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0701.WeakLaplacianSpec
open Specs.Geo0701.LocalScalarCalculus Specs.Geo0701.LocalScalar

universe u

/-- A locally Lipschitz distributionally harmonic function is smooth and
has classical Laplacian zero at every point of the open set. -/
def regularityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}, 2 ≤ n →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (U : Opens M) (f : M → ℝ),
      locallyLipschitz g U f → weakLaplacianEq g U f 0 →
      ∀ p ∈ U, SmoothAt (S := S) f p ∧ laplacianValue g C f p = 0

end Geo0701.WeakHarmonicSpec
