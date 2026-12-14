import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.DivergenceGreen

/-! Scalar intrinsic differential and integral formulas (GEO-07, C01.09). -/

set_option autoImplicit false

namespace Specs.Geo0701.C0109

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentBundleData SmoothManifolds.OrientationData
  SmoothManifolds.MetricVolumeData
open P202.MetricData P202.ScalarData P202.GreenData
open P202Specs.Geometry

universe u

/-- The density coefficient uses the same chart function as the divergence
and Laplacian formulas. -/
def densityCoordinatesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (K : FiberCoordinates S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (p : c.source),
    densityCoefficient K c hc p (P202.VolumeData.density g p.val) =
      rho g ⟨c, hc⟩ p.val ∧ 0 < rho g ⟨c, hc⟩ p.val

def densityOverlapJacobianType : Prop :=
  RiemannianVolume.density_overlap_jacobianType.{u}

/-- In a positively oriented chart the sign is +1. The signed
expression also gives the coefficient in a negatively oriented chart. -/
def volumeFormCoordinatesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (o : Orientation S)
    (s : SignedCharts S), RepresentsSignedCharts o.val s →
    ∀ (K : FiberCoordinates S) (c : ModelChart n a M)
      (hc : c ∈ S.smoothStructure.val) (p : c.source),
      (P202.VolumeData.volumeForm g o).field p.val =
        (signValue (s.sign c hc p) * rho g ⟨c, hc⟩ p.val) • coordinateTopForm K c hc p

/-- The boundary carries the induced metric and the outward unit normal.
Its hypersurface density is the metric density of this same induced metric. -/
def boundaryGeometryType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S),
    ∃ b : BoundaryGeometry g,
      IsSmoothDensity (P202.VolumeData.density b.metric) ∧
      IsPositiveDensity (P202.VolumeData.density b.metric)

/-- Includes gradient duality, the covariant Hessian, and the trace and
coordinate formulas for divergence and the Laplacian. -/
def scalarCalculusType : Prop := DivergenceGreen.scalar_calculusType.{u}

/-- The general divergence theorem for compactly supported smooth fields. -/
def divergenceTheoremType : Prop := DivergenceGreen.divergence_theoremType.{u}

def divergenceCompactType : Prop := DivergenceGreen.divergence_compactType.{u}

def greenFirstType : Prop := DivergenceGreen.green_firstType.{u}

def greenSecondType : Prop := DivergenceGreen.green_secondType.{u}

def divergenceBoundarylessType : Prop := DivergenceGreen.divergence_boundarylessType.{u}

def greenFirstBoundarylessType : Prop := DivergenceGreen.green_first_boundarylessType.{u}

end Specs.Geo0701.C0109
