import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData

set_option autoImplicit false

namespace Geo0701Specs.NormalJacobiSystem

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData P202.GeodesicData
  P202.LeviCivitaData P202.MetricData P202.CutTimeData P202.PolarVolumeData
open Geo0701Specs.RadialData

universe u

/-- A normal Jacobi system exists on the full maximal interval of a unit radial geodesic. -/
def normal_frame_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p),
      ∃ D : NormalJacobiSystem C R F p v, IsOrthonormalNormalFrame g D

/-- Any orthonormal basis of the initial normal space can be used at the base point. -/
def exists_with_initial_frameType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
      (p : M) (v : UnitDirection g p) (e : Euclidean (n - 1) →ₗ[ℝ] TangentSpace S p),
      (∀ x y, pairing g p (e x) (e y) = ∑ i, x i * y i) →
      e.range = angularSpace g p v →
      ∃ D : NormalJacobiSystem C R F p v,
        IsOrthonormalNormalFrame g D ∧ initialFrame hF D = e

/-- A given parallel orthonormal normal frame on the actual interval also
carries a Jacobi system with the prescribed zero and identity initial data. -/
def exists_in_frameType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p),
      let q := F.curve ⟨p, v.val⟩
      let I := timeDomain F p v
      ∀ e : (t : ℝ) → Euclidean (n - 1) →ₗ[ℝ] TangentSpace S (q t).1,
        (∀ x, ∀ t ∈ I, HasCovariantDerivativeAt C (fun s => (q s).1)
          (fun s => e s x) t 0) →
        (∀ t ∈ I, ∀ x y, pairing g (q t).1 (e t x) (e t y) = ∑ i, x i * y i) →
        (∀ t ∈ I, ∀ w, (∃ x, e t x = w) ↔ pairing g (q t).1 w (q t).2 = 0) →
        ∃ D : NormalJacobiSystem C R F p v,
          IsOrthonormalNormalFrame g D ∧ ∀ t ∈ I, D.frame t = e t

/-- A constant orthogonal change of frame conjugates the Jacobi operator and
preserves its determinant. The assertion applies to any open time interval
of an affine geodesic containing zero, including the actual maximal interval. -/
def frame_compatibilityType : Prop :=
  P202Specs.Geometry.PolarVolumeDensity.frame_compatibilityType.{u}

/-- Prescribing the initial frame determines the Jacobi operator throughout
the maximal interval. -/
def operator_uniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
      (p : M) (v : UnitDirection g p) (D E : NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D → IsOrthonormalNormalFrame g E →
      initialFrame hF D = initialFrame hF E →
      Set.EqOn D.A E.A (timeDomain F p v)

end Geo0701Specs.NormalJacobiSystem
