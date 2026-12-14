import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondVariation

set_option autoImplicit false

namespace Geo0701Specs.C0207

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.FirstVariationData P202.SecondVariationData

universe u

/-- The second derivative of the energy of a smooth variation, including
the endpoint acceleration for moving endpoints. -/
def smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : ℝ × ℝ → M) (ε a b : ℝ), 0 < ε → a ≤ b →
    SmoothVariationOn S F ε a b →
    IsAffineGeodesicSegment C (fun t => F (0,t)) a b →
    HasDerivAt (deriv (variedEnergy g F a b))
      (indexForm g C R (fun t => F (0,t)) a b (variationField S F) (variationField S F) +
        accelerationBoundary g C F a b) 0

/-- Fixed endpoint traces annihilate the boundary contribution. -/
def fixedEndpointsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : ℝ × ℝ → M) (ε a b : ℝ),
    0 < ε → FixedEndpoints F ε a b → accelerationBoundary g C F a b = 0

/-- A finite partition into nondegenerate closed pieces with a common
variation map gives matching s-traces at the internal nodes. -/
def piecewiseType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : ℝ × ℝ → M) (ε : ℝ), 0 < ε →
    ∀ {k : ℕ} (node : Fin (k+2) → ℝ), StrictMono node →
    PiecewiseSmoothVariationOn S F ε node →
    IsAffineGeodesicSegment C (fun t => F (0,t))
      (node 0) (node (Fin.last (k+1))) →
    HasDerivAt (deriv (variedEnergy g F (node 0) (node (Fin.last (k+1)))))
      (indexForm g C R (fun t => F (0,t)) (node 0) (node (Fin.last (k+1)))
        (variationField S F) (variationField S F) +
      accelerationBoundary g C F (node 0) (node (Fin.last (k+1)))) 0

/-- On a singleton the second derivative, index integral and endpoint
difference all vanish, irrespective of the velocity choices there. -/
def collapsedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (F : ℝ × ℝ → M) (a : ℝ),
    HasDerivAt (deriv (variedEnergy g F a a)) 0 0 ∧
    indexForm g C R (fun t => F (0,t)) a a (variationField S F) (variationField S F) = 0 ∧
    accelerationBoundary g C F a a = 0

end Geo0701Specs.C0207
