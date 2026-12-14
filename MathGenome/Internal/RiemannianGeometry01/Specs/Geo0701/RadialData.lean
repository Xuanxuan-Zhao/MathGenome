import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConstantCurvaturePolar
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarVolumeDensity
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! Radial data for C02.10, C04.01 and C05.02. Incomplete rays use the
actual maximal geodesic interval. The algebraic representatives used for
differentiation carry geometric meaning on their respective domains. -/

open scoped ENNReal BigOperators
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.ExponentialData P202.ExponentialJacobiData P202.CutTimeData P202.CompleteExponentialData

namespace Geo0701Specs.RadialData

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

noncomputable section

def timeDomain {g : RiemannianMetric S} (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) : Set ℝ :=
  (F.interval ⟨p, v.val⟩).carrier

def minimizingTimes (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) : Set ℝ :=
  {t | 0 ≤ t ∧ t ∈ timeDomain F p v ∧
    lengthDistance g p (F.curve ⟨p, v.val⟩ t).1 = t}

def cutTime (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' minimizingTimes g F p v)

def precutDomain (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) : Set (ℝ × UnitDirection g p) :=
  {tv | 0 < tv.1 ∧ tv.1 ∈ timeDomain F p tv.2 ∧
    ENNReal.ofReal tv.1 < cutTime g F p tv.2}

/-- The angular tangent space at the direction v in the unit tangent sphere. -/
def angularSpace (g : RiemannianMetric S) (p : M) (v : UnitDirection g p) :
    Submodule ℝ (TangentSpace S p) :=
  ((pairing g p).flip v.val).ker

/-- The linear map underlying the angular part of the polar differential.
The real parameter makes the resulting pairing available as a function of t. -/
def angularDifferential (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) (t : ℝ) :
    angularSpace g p v →ₗ[ℝ] TangentSpace S (fiberExponential F p (t • v.val)) :=
  (fiberDifferential S F p (t • v.val)).comp (t • (angularSpace g p v).subtype)

def angularMetric (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) (t : ℝ) :
    LinearMap.BilinForm ℝ (angularSpace g p v) :=
  let L := angularDifferential g F p v t
  (pairing g (fiberExponential F p (t • v.val))).comp L L

abbrev NormalJacobiSystem {g : RiemannianMetric S}
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (F : CurveFamily (Phase S)) (p : M) (v : UnitDirection g p) :=
  P202.JacobiMatrixData.JacobiSystem S C R (F.interval ⟨p, v.val⟩)
    (F.curve ⟨p, v.val⟩) (n - 1)

def shapeOperator {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {R : CurvatureTensor S}
    {F : CurveFamily (Phase S)} {p : M} {v : UnitDirection g p}
    (D : NormalJacobiSystem C R F p v) (t : ℝ) :
    P202.JacobiMatrixData.Operator (n - 1) :=
  P202.JacobiMatrixData.riccati D t

def radialDensity (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) (t : ℝ) : ℝ :=
  P202.PolarVolumeData.radialDensity g F p (t, v)

def sphereMeasure (g : RiemannianMetric S) (p : M) :
    MeasureTheory.Measure (UnitDirection g p) :=
  P202.PolarVolumeData.sphereMeasure g p

def initialFrame {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {R : CurvatureTensor S}
    {F : CurveFamily (Phase S)} {p : M} {v : UnitDirection g p}
    (hF : IsMaximalFamily S C F) (D : NormalJacobiSystem C R F p v) :
    Euclidean (n - 1) →ₗ[ℝ] TangentSpace S p :=
  (initialIdentification S C F hF p v.val).symm.toLinearMap.comp (D.frame 0)

def radialIdentityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)}, IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (t : ℝ), t ∈ timeDomain F p v →
      (⟨p, t • v.val⟩ : Phase S) ∈ exponentialDomain F ∧
        fiberExponential F p (t • v.val) = (F.curve ⟨p, v.val⟩ t).1

/-- Transport the differential to the fiber of the geodesic using the
equality supplied by the radial identity on the actual time domain. -/
def angularDifferentialAlong
    (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) (t : ℝ)
    (h : fiberExponential F p (t • v.val) = (F.curve ⟨p, v.val⟩ t).1) :
    angularSpace g p v →ₗ[ℝ] TangentSpace S (F.curve ⟨p, v.val⟩ t).1 :=
  (castTangent S h).toLinearMap.comp (angularDifferential g F p v t)

def angularMetric_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) (t : ℝ), t ∈ timeDomain F p v →
    ∀ X Y : angularSpace g p v,
      angularMetric g F p v t X Y =
        pairing g (fiberExponential F p (t • v.val))
          (P202.ConstantCurvaturePolarData.polarDifferential F p t v.val 0 X.val)
          (P202.ConstantCurvaturePolarData.polarDifferential F p t v.val 0 Y.val)

def angularMetric_alongType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)}, IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (t : ℝ), t ∈ timeDomain F p v →
    ∀ (h : fiberExponential F p (t • v.val) = (F.curve ⟨p, v.val⟩ t).1)
      (X Y : angularSpace g p v),
      angularMetric g F p v t X Y = pairing g (F.curve ⟨p, v.val⟩ t).1
        (angularDifferentialAlong g F p v t h X) (angularDifferentialAlong g F p v t h Y)

def initialFrame_orthonormalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {F : CurveFamily (Phase S)} {p : M} {v : UnitDirection g p}
    (hF : IsMaximalFamily S C F) (D : NormalJacobiSystem C R F p v),
    P202.PolarVolumeData.IsOrthonormalNormalFrame g D →
      (∀ x y, pairing g p (initialFrame hF D x) (initialFrame hF D y) =
        ∑ i, x i * y i) ∧ (initialFrame hF D).range = angularSpace g p v

def timeDomainType := type_of% (@timeDomain.{u})
def minimizingTimesType := type_of% (@minimizingTimes.{u})
def cutTimeType := type_of% (@cutTime.{u})
def precutDomainType := type_of% (@precutDomain.{u})
def angularSpaceType := type_of% (@angularSpace.{u})
def angularDifferentialType := type_of% (@angularDifferential.{u})
def angularMetricType := type_of% (@angularMetric.{u})
def NormalJacobiSystemType := type_of% (@NormalJacobiSystem.{u})
def shapeOperatorType := type_of% (@shapeOperator.{u})
def radialDensityType := type_of% (@radialDensity.{u})
def sphereMeasureType := type_of% (@sphereMeasure.{u})
def initialFrameType := type_of% (@initialFrame.{u})
def angularDifferentialAlongType := type_of% (@angularDifferentialAlong.{u})

end

end Geo0701Specs.RadialData
