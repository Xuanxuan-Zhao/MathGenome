import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace Specs.Geo0702.Focal.FocalData

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ExponentialData
open Set

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}

local notation "Geometry" => Specs.Geo0702.Immersion.ImmersionData.Geometry
local notation "NormalFiber" => Specs.Geo0702.Immersion.ImmersionData.NormalFiber
local notation "Segment" => Specs.Geo0702.Core.Geodesics.Segment

/-- An embedded submanifold, written as an embedding into the ambient manifold.
The source metric is induced, as required by the immersion geometry. -/
structure EmbeddedSubmanifold (S : SmoothManifold n .euclidean M)
    (T : SmoothManifold m .euclidean N) (f : M → N)
    (g : RiemannianMetric S) (h : RiemannianMetric T) where
  positiveCodimension : n < m
  immersion : SmoothImmersion S T f
  embedding : Topology.IsEmbedding f
  geometry : Geometry immersion g h

variable (D : EmbeddedSubmanifold S T f g h)

abbrev normalBundle :=
  Specs.Geo0702.Immersion.ImmersionData.normalSpace D.immersion
    D.geometry.ambientMetric D.geometry.splitting

abbrev normalConnection :=
  letI := (normalBundle D).topology
  D.geometry.normalConnection

abbrev NormalVector :=
  Bundle.TotalSpace (Euclidean (m - n)) (fun p => NormalFiber D.immersion D.geometry.ambientMetric p)

def normalPhase (z : NormalVector D) : Phase T :=
  ⟨f z.proj, z.snd.val⟩

/-- The domain is the whole preimage of the ambient time-one exponential domain. -/
def normalExponentialDomain : Set (NormalVector D) :=
  normalPhase D ⁻¹'
    exponentialDomain (Specs.Geo0702.Core.Geodesics.maximalGeodesicFamilyValue
      D.geometry.ambientLeviCivita)

def normalExponential (z : normalExponentialDomain D) : N :=
  Specs.Geo0702.Core.Geodesics.exponentialAtValue
    (Specs.Geo0702.Core.Geodesics.maximalGeodesicFamilyValue D.geometry.ambientLeviCivita)
    (f z.val.proj) ⟨z.val.snd.val, z.property⟩

/-- The image of the intrinsic tangent space in the ambient tangent space. -/
abbrev initialTangent (p : M) : Submodule ℝ (TangentSpace T (f p)) :=
  P202.GaussWeingartenData.tangentImage D.immersion p

/-- The part of the initial normal space perpendicular to the chosen normal. -/
def transverseNormal (p : M) (ν : NormalFiber D.immersion D.geometry.ambientMetric p) :
    Submodule ℝ (TangentSpace T (f p)) :=
  NormalFiber D.immersion D.geometry.ambientMetric p ⊓
    LinearMap.ker (pairing h (f p) ν.val)

/-- A unit-speed segment starting at the chosen unit normal. -/
structure NormalSegment (D : EmbeddedSubmanifold S T f g h) (b : ℝ) where
  point : M
  normal : NormalFiber D.immersion D.geometry.ambientMetric point
  segment : Segment D.geometry.ambientLeviCivita 0 b
  starts : segment.phase segment.left = normalPhase D ⟨point, normal⟩
  unitSpeed : ∀ t, pairing h (segment.phase t).1 (segment.phase t).2 (segment.phase t).2 = 1

/-- The ambient curvature with the same connection as the segment. -/
abbrev ambientCurvature :=
  P202.Geometry.CurvatureAlgebra.curvatureTensor D.geometry.ambientLeviCivita

namespace NormalSegment

variable {D} {b : ℝ} (c : NormalSegment D b)

/-- Transport from the geodesic's initial tangent fiber to the ambient
tangent fiber at the image of the marked submanifold point. -/
def initialFiber : TangentSpace T (c.segment.phase c.segment.left).1 ≃ₗ[ℝ]
    TangentSpace T (f c.point) :=
  let e : (c.segment.phase c.segment.left).1 = f c.point :=
    congrArg (fun z : Phase T => z.1) c.starts
  Eq.rec (motive := fun q _ =>
    TangentSpace T (c.segment.phase c.segment.left).1 ≃ₗ[ℝ] TangentSpace T q)
    (LinearEquiv.refl ℝ _) e

def initialValue : c.segment.Field →ₗ[ℝ] TangentSpace T (f c.point) :=
  c.initialFiber.toLinearMap.comp (LinearMap.proj c.segment.left)

def initialProjection : c.segment.Field →ₗ[ℝ] TangentSpace S c.point :=
  (Specs.Geo0702.Immersion.ImmersionData.tangentProjection D.immersion
    D.geometry.ambientMetric D.geometry.splitting c.point).comp c.initialValue

def radialPerpendicular (t : Icc (0 : ℝ) b) :
    Submodule ℝ (TangentSpace T (c.segment.phase t).1) :=
  LinearMap.ker (pairing h (c.segment.phase t).1 (c.segment.phase t).2)

/-- The common value constraints for admissible fields and normal Jacobi fields. -/
def normalFields : Submodule ℝ c.segment.Field :=
  (⨅ t, (c.radialPerpendicular t).comap (LinearMap.proj t)) ⊓
    (initialTangent D c.point).comap c.initialValue

/-- The field V is the covariant derivative of J, including its initial one-sided value.
The tangential projection is expressed in the source tangent space via df. -/
def IsNormalJacobiJet (J V : c.segment.Field) : Prop :=
  c.segment.IsJacobiJet (ambientCurvature D) J V ∧
    J ∈ c.normalFields ∧
    c.initialProjection V = -D.geometry.shape c.point c.normal (c.initialProjection J)

def IsNormalJacobi (J : c.segment.Field) : Prop :=
  ∃ V : c.segment.Field, c.IsNormalJacobiJet J V

/-- A strictly positive time at which a nonzero normal Jacobi field vanishes. -/
def IsFocalAt (t : Icc (0 : ℝ) b) : Prop :=
  0 < t.val ∧ ∃ J : c.segment.Field, c.IsNormalJacobi J ∧ J ≠ 0 ∧ J t = 0

/-- Continuous piecewise C¹ normal fields with initial value tangent to the
submanifold, with the final value free. -/
def admissibleFields : Submodule ℝ (Specs.Geo0702.Index.IndexData.piecewiseC1Fields c.segment) :=
  c.normalFields.comap (Specs.Geo0702.Index.IndexData.piecewiseC1Fields c.segment).subtype

/-- The bilinear index form with the initial shape term. -/
def focalIndexForm : LinearMap.BilinForm ℝ c.admissibleFields :=
  let initial := c.initialProjection.comp
    ((Specs.Geo0702.Index.IndexData.piecewiseC1Fields c.segment).subtype.comp
      c.admissibleFields.subtype)
  (Specs.Geo0702.Index.IndexData.indexForm h (ambientCurvature D)
    c.segment 1 le_rfl).domRestrict₁₂ c.admissibleFields c.admissibleFields -
  (pairing g c.point).compl₁₂ ((D.geometry.shape c.point c.normal).comp initial) initial

end NormalSegment

abbrev embeddedSubmanifoldValue := @EmbeddedSubmanifold
abbrev EmbeddedSubmanifoldType := type_of% (@EmbeddedSubmanifold.{u})
abbrev normalBundleType := type_of% (@normalBundle.{u})
abbrev normalConnectionType := type_of% (@normalConnection.{u})
abbrev NormalVectorType := type_of% (@NormalVector.{u})
abbrev normalPhaseType := type_of% (@normalPhase.{u})
abbrev normalExponentialDomainType := type_of% (@normalExponentialDomain.{u})
abbrev normalExponentialType := type_of% (@normalExponential.{u})
abbrev initialTangentType := type_of% (@initialTangent.{u})
abbrev transverseNormalType := type_of% (@transverseNormal.{u})
abbrev normalSegmentValue := @NormalSegment
abbrev NormalSegmentType := type_of% (@NormalSegment.{u})
abbrev ambientCurvatureType := type_of% (@ambientCurvature.{u})
abbrev NormalSegment_initialFiberType := type_of% (@NormalSegment.initialFiber.{u})
abbrev NormalSegment_initialValueType := type_of% (@NormalSegment.initialValue.{u})
abbrev NormalSegment_initialProjectionType := type_of% (@NormalSegment.initialProjection.{u})
abbrev NormalSegment_radialPerpendicularType := type_of% (@NormalSegment.radialPerpendicular.{u})
abbrev NormalSegment_normalFieldsType := type_of% (@NormalSegment.normalFields.{u})
abbrev NormalSegment_IsNormalJacobiJetType := type_of% (@NormalSegment.IsNormalJacobiJet.{u})
abbrev NormalSegment_IsNormalJacobiType := type_of% (@NormalSegment.IsNormalJacobi.{u})
abbrev NormalSegment_IsFocalAtType := type_of% (@NormalSegment.IsFocalAt.{u})
abbrev NormalSegment_admissibleFieldsType := type_of% (@NormalSegment.admissibleFields.{u})
abbrev NormalSegment_focalIndexFormType := type_of% (@NormalSegment.focalIndexForm.{u})

end Specs.Geo0702.Focal.FocalData
