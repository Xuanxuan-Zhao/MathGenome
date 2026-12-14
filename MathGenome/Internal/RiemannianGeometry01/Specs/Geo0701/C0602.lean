import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GaussCodazziRicci

set_option autoImplicit false

namespace Geo0701.Specs.C0602

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleMetricData P202.ConnectionData P202.MetricData
  P202.LeviCivitaData P202.CurvatureData P202.GaussWeingartenData
  P202.CurvatureEquationsData

universe u

/-- Gauss, Codazzi and Ricci on the pullback and normal bundles of
an isometric immersion, with arbitrary representatives of the intrinsic
and ambient Levi–Civita connections and curvature tensors. -/
def curvatureEquations : Prop :=
  P202Specs.Geometry.GaussCodazziRicci.curvature_equationsType.{u}

/-- The same identities computed with the curvature of the pullback connection. -/
def pullbackEquations : Prop :=
  P202Specs.Geometry.GaussCodazziRicci.equationsType.{u}

/-- C06.02 for an isometric immersion with its induced geometry on the
canonical pullback bundle. The connections and curvature representatives
are constructed from the two Riemannian metrics. -/
def isometricImmersion : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (F : M → N) (i : SmoothImmersion S T F),
    IsMetricPreserving g h F i.differential →
    let P := P202.PullbackData.bundle (tangentBundle T) S F i.smooth
    letI := P.space.topology
    ∃ (C : Connection (tangentBundle S)) (K : Connection (tangentBundle T))
      (R₀ : CurvatureTensor S) (R : CurvatureTensor T),
      IsLeviCivita g C ∧ IsLeviCivita h K ∧
      RepresentsCurvature C R₀ ∧ RepresentsCurvature K R ∧
      ∃ (hP : SmoothFiberMetric P.space.bundle)
        (D : Connection P.space.bundle) (W : AdaptedSplitting i P hP)
        (G : Geometry i P hP W g C D),
        (∀ p, hP.form p = h.form (F p)) ∧
        P202.PullbackData.IsPullback (tangentBundle T) K F i.smooth P D ∧
        AmbientEquations G R₀ R

end Geo0701.Specs.C0602
