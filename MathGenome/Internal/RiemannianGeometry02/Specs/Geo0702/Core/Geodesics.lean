import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialNormalCoordinates
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.JacobiIVP

set_option autoImplicit false

namespace Specs.Geo0702.Core.Geodesics

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.CurveConnectionData
  P202.CurvatureData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

abbrev phaseValue := @Phase
abbrev isAffineGeodesicOnValue := @IsGeodesicOn
abbrev affineGeodesicReparamValue := @affineCurve
abbrev isMaximalGeodesicFamilyValue := @P202.GeodesicData.IsMaximalFamily

noncomputable def leviCivitaConnectionValue (g : RiemannianMetric S) :
    Connection (tangentBundle S) :=
  Classical.choose (Geo0701.C0103.exists_unique g).exists

noncomputable def maximalGeodesicFamilyValue (C : Connection (tangentBundle S)) :
    CurveFamily (Phase S) :=
  Classical.choose (Geo0701.C0105.family_exists S C)

/-- The metric's affine geodesic family. Only the actual open intervals of its curves
have geometric meaning. -/
noncomputable def riemannianGeodesicFamilyValue (g : RiemannianMetric S) :
    CurveFamily (Phase S) :=
  maximalGeodesicFamilyValue (leviCivitaConnectionValue g)

abbrev exponentialDomainValue := @exponentialDomain

/-- The exponential at p is defined only at the velocities surviving to time one. -/
def exponentialAtValue (F : CurveFamily (Phase S)) (p : M)
    (v : {v : TangentSpace S p // (⟨p, v⟩ : Phase S) ∈ exponentialDomain F}) : M :=
  fiberExponential F p v.val

/-- The chart's inverse on its whole target is the fiber exponential on the
open metric ball, expressed in orthonormal coordinates. -/
def isNormalBallValue (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (r : ℝ) (U : Set M) : Prop :=
  ∃ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (c : ModelChart n .euclidean M),
    IsOrthonormalCoordinates g p E ∧ IsNormalChart g F p E r c ∧ c.source = U

/-- A compact restriction of an open affine geodesic. The data are only
the phases on the segment. The extension is a property, so two such segments
with the same restricted phases coincide. -/
structure Segment (C : Connection (tangentBundle S)) (a b : ℝ) where
  ordered : a < b
  phase : Icc a b → Phase S
  extends_geodesic : ∃ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
    Icc a b ⊆ I.carrier ∧ IsGeodesicOn S C I.carrier q ∧
      ∀ t : Icc a b, q t.val = phase t

def restrictSegmentValue (C : Connection (tangentBundle S))
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ I.carrier) : Segment C a b :=
  ⟨hab, fun t => q t.val, ⟨I, q, hsub, hq, fun _ => rfl⟩⟩

namespace Segment

variable {C : Connection (tangentBundle S)} {a b : ℝ}

def left (γ : Segment C a b) : Icc a b := ⟨a, left_mem_Icc.mpr γ.ordered.le⟩
def right (γ : Segment C a b) : Icc a b := ⟨b, right_mem_Icc.mpr γ.ordered.le⟩

/-- The representative obtained by clamping time to the segment. -/
noncomputable def phaseRepresentative (γ : Segment C a b) : ℝ → Phase S :=
  γ.phase ∘ projIcc a b γ.ordered.le

abbrev Field (γ : Segment C a b) := (t : Icc a b) → TangentSpace S (γ.phase t).1

noncomputable def fieldRepresentative (γ : Segment C a b) (J : γ.Field) (t : ℝ) :
    TangentSpace S (γ.phaseRepresentative t).1 :=
  J (projIcc a b γ.ordered.le t)

/-- V is the covariant first derivative of J, with the derivative taken
within the closed interval. In particular V records both one-sided jets. -/
def IsJacobiJet (γ : Segment C a b) (R : CurvatureTensor S)
    (J V : γ.Field) : Prop :=
  let q := γ.phaseRepresentative
  let J' := γ.fieldRepresentative J
  let V' := γ.fieldRepresentative V
  ∀ t ∈ Icc a b,
    HasCovariantDerivativeWithinAt C (fun s => (q s).1) J' (Icc a b) t (V' t) ∧
    HasCovariantDerivativeWithinAt C (fun s => (q s).1) V' (Icc a b) t
      (-(R.val (q t).1 (J' t) (q t).2 (q t).2))

def IsJacobi (γ : Segment C a b) (R : CurvatureTensor S) (J : γ.Field) : Prop :=
  ∃ V : γ.Field, γ.IsJacobiJet R J V

noncomputable def energy (g : RiemannianMetric S) (γ : Segment C a b) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in a..b,
    (tangentNorm g (γ.phaseRepresentative t).1 (γ.phaseRepresentative t).2) ^ 2

end Segment

abbrev isJacobiFieldValue := @P202.JacobiData.IsJacobiField
noncomputable abbrev curveEnergyValue := @P202.CurveData.energy

/-- All subdivisions are allowed. Each piece has its own affine velocity,
so the matching condition at a break compares positions only. With zero
pieces there is exactly one node and one marked point. -/
structure Broken (C : Connection (tangentBundle S)) where
  pieces : ℕ
  node : Fin (pieces + 1) → ℝ
  increasing : StrictMono node
  point : Fin (pieces + 1) → M
  segment : ∀ i : Fin pieces, Segment C (node i.castSucc) (node i.succ)
  starts : ∀ i, ((segment i).phase (segment i).left).1 = point i.castSucc
  finishes : ∀ i, ((segment i).phase (segment i).right).1 = point i.succ

def emptyBrokenGeodesicValue (C : Connection (tangentBundle S)) (a : ℝ) (p : M) :
    Broken C where
  pieces := 0
  node := fun _ => a
  increasing := by
    intro i j hij
    change i.val < j.val at hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  point := fun _ => p
  segment := Fin.elim0
  starts := fun i => i.elim0
  finishes := fun i => i.elim0

def LeviCivitaConnectionSpec : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), IsLeviCivita g (leviCivitaConnectionValue g)

def MaximalGeodesicFamilySpec : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)),
      P202.GeodesicData.IsMaximalFamily S C (maximalGeodesicFamilyValue C)

def MaximalGeodesicFamilyUnique : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (F G : CurveFamily (Phase S)),
    P202.GeodesicData.IsMaximalFamily S C F → P202.GeodesicData.IsMaximalFamily S C G →
    ∀ w, (F.interval w).carrier = (G.interval w).carrier ∧
      EqOn (F.curve w) (G.curve w) (F.interval w).carrier

/-- A compact time interval survives for all sufficiently nearby initial phases.
The full phase and its base point depend smoothly on time and phase, including
at both endpoints of the chosen interval. -/
def SmoothGeodesicSegmentDependence : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    P202.GeodesicData.IsMaximalFamily S C F →
    ∀ (w : Phase S) (a b : ℝ), Icc a b ⊆ (F.interval w).carrier →
    ∃ (V : Set ℝ) (U : Set (Phase S)), IsOpen V ∧ IsOpen U ∧
      Icc a b ⊆ V ∧ w ∈ U ∧ V ×ˢ U ⊆ flowDomain F ∧
      ∀ z ∈ V ×ˢ U, FlowSmoothAt (phaseManifold S) F z ∧
        PositionSmoothAt S F z

def ExponentialDomainOpen : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    P202.GeodesicData.IsMaximalFamily S C F → IsOpen (exponentialDomain F)

def ExponentialRadialIdentity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    P202.GeodesicData.IsMaximalFamily S C F →
    ∀ (p : M) (v : TangentSpace S p) (t : ℝ),
    (t ∈ (F.interval ⟨p, v⟩).carrier ↔
      (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F) ∧
    ∀ ht : (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F,
      exponentialAtValue F p ⟨t • v, ht⟩ = (F.curve ⟨p, v⟩ t).1

def GeodesicPhaseType := type_of% (@phaseValue.{u})
def IsAffineGeodesicOnType := type_of% (@isAffineGeodesicOnValue.{u})
def affineGeodesicReparamType := type_of% (@affineGeodesicReparamValue.{u})
def IsMaximalGeodesicFamilyType := type_of% (@isMaximalGeodesicFamilyValue.{u})
def leviCivitaConnectionType := type_of% (@leviCivitaConnectionValue.{u})
def maximalGeodesicFamilyType := type_of% (@maximalGeodesicFamilyValue.{u})
def riemannianGeodesicFamilyType := type_of% (@riemannianGeodesicFamilyValue.{u})
def exponentialDomainType := type_of% (@exponentialDomainValue.{u})
def exponentialAtType := type_of% (@exponentialAtValue.{u})
def IsNormalBallType := type_of% (@isNormalBallValue.{u})
abbrev geodesicSegmentValue := @Segment
def GeodesicSegmentType := type_of% (@geodesicSegmentValue.{u})
def GeodesicSegment_restrictType := type_of% (@restrictSegmentValue.{u})
def GeodesicSegment_leftType := type_of% (@Segment.left.{u})
def GeodesicSegment_rightType := type_of% (@Segment.right.{u})
def GeodesicSegment_phaseRepresentativeType := type_of% (@Segment.phaseRepresentative.{u})
def GeodesicSegment_FieldType := type_of% (@Segment.Field.{u})
def GeodesicSegment_fieldRepresentativeType := type_of% (@Segment.fieldRepresentative.{u})
def GeodesicSegment_IsJacobiJetType := type_of% (@Segment.IsJacobiJet.{u})
def GeodesicSegment_IsJacobiType := type_of% (@Segment.IsJacobi.{u})
def GeodesicSegment_energyType := type_of% (@Segment.energy.{u})
def IsJacobiFieldType := type_of% (@isJacobiFieldValue.{u})
def curveEnergyType := type_of% (@curveEnergyValue.{u})
abbrev brokenGeodesicValue := @Broken
def BrokenGeodesicType := type_of% (@brokenGeodesicValue.{u})
def emptyBrokenGeodesicType := type_of% (@emptyBrokenGeodesicValue.{u})

end Specs.Geo0702.Core.Geodesics
