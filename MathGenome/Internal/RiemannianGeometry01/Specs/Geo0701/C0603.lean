import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.TheoremaEgregium
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SurfaceConnectionForm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0701.C0603

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.CurvatureData P202.GaussWeingartenData P202.CurvatureEquationsData P202.EgregiumData
open P202Specs.SurfaceConnectionForm (coordinateBasis gaussianCurvature)
universe u

/-- Ordinary Euclidean space expressed in the raw coordinate type, with its
usual smooth structure and the inner product of `EuclideanSpace`. -/
def OrdinaryEuclideanMetric {n : ℕ} {T : SmoothManifold n .euclidean (Euclidean n)}
    (h : RiemannianMetric T) : Prop :=
  ∃ (c : TangentIndex T) (hc : c.val.source = Set.univ),
    (∀ q, (c.val q).val = q) ∧
    ∀ q v w,
      let L := (tangentStructure T).fiberCoordinates.equiv c.val c.property q
        (hc.symm ▸ Set.mem_univ q)
      pairing h q v w = inner ℝ (WithLp.toLp 2 (L v)) (WithLp.toLp 2 (L w))

/-- Pointwise Gauss curvature for an immersion with its induced metric. The
chart quantifies over the inverse charts of all regular local parametrizations.
The normal is chosen in the actual normal fiber at the point. -/
def euclidean_surface_curvatureType : Prop :=
  ∀ {M : Type} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    {T : SmoothManifold 3 .euclidean (Euclidean 3)}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    OrdinaryEuclideanMetric h →
    ∀ (F : M → Euclidean 3) (i : SmoothImmersion S T F),
    IsMetricPreserving g h F i.differential →
    ∀ (C : Connection (tangentBundle S)) (K : Connection (tangentBundle T)),
    IsLeviCivita g C → IsLeviCivita h K →
    ∀ (R₀ : CurvatureTensor S) (R : CurvatureTensor T),
    RepresentsCurvature C R₀ → RepresentsCurvature K R →
    ∀ P : PullbackBundle (tangentBundle T) S F,
    letI := P.space.topology
    ∃ (hP : SmoothFiberMetric P.space.bundle) (D : Connection P.space.bundle)
      (W : AdaptedSplitting i P hP) (G : Geometry i P hP W g C D),
      (∀ p, hP.form p = h.form (F p)) ∧
      P202.PullbackData.IsPullback (tangentBundle T) K F i.smooth P D ∧
      SurfaceFormula i P hP W G R₀ ∧
      ∀ (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
        (p : c.source) (ν : NormalFiber i P hP p.val),
        ambientForm P hP p.val ν.val ν.val = 1 →
        let e := coordinateBasis c hc p
        0 < (firstFormMatrix g p.val e).det ∧
        gaussianCurvature g R₀ p.val =
          LinearMap.det (A := ℝ) (M := TangentSpace S p.val) (shapeOperator i P hP W G p.val ν) ∧
        gaussianCurvature g R₀ p.val =
          (secondFormMatrix i P hP W G p.val ν e).det / (firstFormMatrix g p.val e).det

/-- Sectional curvature is transported under the actual differential, in
arbitrary dimensions. The independent pair determines the plane. -/
def localIsometry_curvatureType : Prop :=
  P202Specs.Geometry.TheoremaEgregium.localIsometry_curvatureType.{u}

/-- In dimension two, sectional naturality gives equality of the Gaussian
scalars of the two metrics, in particular of induced metrics of immersions. -/
def localIsometry_gaussianCurvatureType : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold 2 .euclidean M} {T : SmoothManifold 2 .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (C : Connection (tangentBundle S)) (K : Connection (tangentBundle T)),
    IsLeviCivita g C → IsLeviCivita h K →
    ∀ (R₀ : CurvatureTensor S) (R : CurvatureTensor T),
    RepresentsCurvature C R₀ → RepresentsCurvature K R →
    ∀ (f : M → N), IsLocalIsometry g h f →
    ∀ p, gaussianCurvature g R₀ p = gaussianCurvature h R (f p)

end Specs.Geo0701.C0603
