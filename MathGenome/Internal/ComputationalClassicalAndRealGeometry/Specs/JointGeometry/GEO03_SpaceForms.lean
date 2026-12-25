import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ModelPolarDomains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringExamples

/-! Shared definitions for the curvature +1 and −1 models of GEO-03, Chapter 5. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.SpaceFormSpecs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData P202.LeviCivitaData P202.MetricData
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.HyperboloidData (Ambient)
open Set
open scoped RealInnerProductSpace

universe u

/-- The unit sphere in Euclidean (n+1)-space. -/
abbrev Sphere : ℕ → Type :=
  fun n => P202.SpaceFormData.Sphere n 1

/-- The upper unit hyperboloid, with the time coordinate stored last. -/
abbrev Hyperboloid : ℕ → Type :=
  fun n => P202.HyperboloidData.Hyperboloid n 1

def sphereDot : {n : ℕ} → E (n + 1) → E (n + 1) → ℝ :=
  fun x y => inner ℝ x y

/-- The sum of spatial products minus the time product. -/
def lorentz : {n : ℕ} → Ambient n → Ambient n → ℝ :=
  @P202.HyperboloidData.lorentz

def sphereTangentPlane : {n : ℕ} → Sphere n → Set (E (n + 1)) :=
  fun p => {v | sphereDot p.val v = 0}

def hyperboloidTangentPlane : {n : ℕ} → Hyperboloid n → Set (Ambient n) :=
  fun p => P202.HyperboloidData.tangentPlane p.val

/-- The angle between two nonzero spherical tangent vectors. -/
def sphereAngle : {n : ℕ} → (p : Sphere n) →
    (v w : ↥(sphereTangentPlane p)) → v.val ≠ 0 → w.val ≠ 0 → ℝ :=
  fun _ v w _ _ => Real.arccos (sphereDot v.val w.val / (‖v.val‖ * ‖w.val‖))

/-- The angle computed using the positive restriction of the Lorentz pairing. -/
def hyperboloidAngle : {n : ℕ} → (p : Hyperboloid n) →
    (v w : ↥(hyperboloidTangentPlane p)) → v.val ≠ 0 → w.val ≠ 0 → ℝ :=
  fun _ v w _ _ => Real.arccos (lorentz v.val w.val /
    (Real.sqrt (lorentz v.val v.val) * Real.sqrt (lorentz w.val w.val)))

/-- The metric induced by the smooth inclusion in the standard Euclidean model. -/
def sphereMetric : {n : ℕ} → {A : EuclideanModel (n + 1)} →
    (B : SphericalModel n 1 A) → RiemannianMetric B.manifold :=
  fun B => B.metric

/-- The intrinsic metric pairs tangent vectors by the Lorentz form on their ambient differentials. -/
def IsInducedHyperboloidMetric : {n : ℕ} →
    {S : SmoothManifold n .euclidean (Hyperboloid n)} → RiemannianMetric S → Prop :=
  fun {n} => @P202.HyperboloidData.IsInduced n 1

/-- The infimum over the intrinsic piecewise C¹ path lengths. -/
def lengthDistance : {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S → M → M → ℝ :=
  @P202.ModelPolarData.modelDistance

/-- A genuine Levi-Civita geodesic with actual velocity of squared norm one. -/
def IsUnitSpeedGeodesicOn : {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) →
    Set ℝ → (ℝ → Phase S) → Prop :=
  fun g C I q => IsLeviCivita g C ∧ IsGeodesicOn _ C I q ∧
    ∀ t ∈ I, pairing g (q t).1 (q t).2 (q t).2 = 1

/-- A unit-speed geodesic defined at every real time. -/
def IsCompleteUnitSpeedGeodesic : {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → (ℝ → Phase S) → Prop :=
  fun g C q => IsUnitSpeedGeodesicOn g C univ q

/-- The image of a complete unit-speed geodesic. -/
def IsGeodesicLine : {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → Set M → Prop :=
  fun g C L => ∃ q, IsCompleteUnitSpeedGeodesic g C q ∧
    L = range (fun t => (q t).1)

/-- A segment on [0,L] whose unit-speed duration realizes the intrinsic distance. -/
def IsUnitSpeedMinimizingSegment : {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → M → M → ℝ → (ℝ → Phase S) → Prop :=
  fun g C p q L γ => 0 ≤ L ∧ (γ 0).1 = p ∧ (γ L).1 = q ∧
    IsUnitSpeedGeodesicOn g C (Icc 0 L) γ ∧ L = lengthDistance g p q

/-- A minimizing segment up to continuous increasing reparametrization, allowing stationary portions. -/
def IsMinimizingArc : {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → M → M → ℝ → ℝ → (ℝ → M) → Prop :=
  fun g C p q a b c => a ≤ b ∧ ∃ L γ, IsUnitSpeedMinimizingSegment g C p q L γ ∧
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ MonotoneOn φ (Icc a b) ∧
      MapsTo φ (Icc a b) (Icc 0 L) ∧ SurjOn φ (Icc a b) (Icc 0 L) ∧
      EqOn c (fun t => (γ (φ t)).1) (Icc a b)

/-- The sign relation p ~ q exactly when p = q or p = −q. -/
def sphereSignSetoid : (n : ℕ) → Setoid (Sphere n) :=
  P202Specs.Topology.CoveringExamples.antipodalSetoid

/-- The antipodal quotient of the unit sphere with its quotient topology. -/
abbrev SphereSignQuotient : ℕ → Type :=
  P202Specs.Topology.CoveringExamples.RealProjective

def sphereSignProjection : {n : ℕ} → Sphere n → SphereSignQuotient n :=
  fun {n} p => P202Specs.Topology.CoveringExamples.antipodalProjection n p

namespace Expected

def SphereType := ℕ → Type
def SphereValue : SphereType := @JointGeometry.SpaceFormSpecs.Sphere

def HyperboloidType := ℕ → Type
def HyperboloidValue : HyperboloidType := @JointGeometry.SpaceFormSpecs.Hyperboloid

def sphereDotType := {n : ℕ} → E (n + 1) → E (n + 1) → ℝ
def sphereDotValue : sphereDotType := @JointGeometry.SpaceFormSpecs.sphereDot

def lorentzType := {n : ℕ} → Ambient n → Ambient n → ℝ
def lorentzValue : lorentzType := @JointGeometry.SpaceFormSpecs.lorentz

def sphereTangentPlaneType := {n : ℕ} → Sphere n → Set (E (n + 1))
def sphereTangentPlaneValue : sphereTangentPlaneType := @JointGeometry.SpaceFormSpecs.sphereTangentPlane

def hyperboloidTangentPlaneType := {n : ℕ} → Hyperboloid n → Set (Ambient n)
def hyperboloidTangentPlaneValue : hyperboloidTangentPlaneType := @JointGeometry.SpaceFormSpecs.hyperboloidTangentPlane

def sphereAngleType := {n : ℕ} → (p : Sphere n) →
    (v w : ↥(sphereTangentPlane p)) → v.val ≠ 0 → w.val ≠ 0 → ℝ
def sphereAngleValue : sphereAngleType := @JointGeometry.SpaceFormSpecs.sphereAngle

def hyperboloidAngleType := {n : ℕ} → (p : Hyperboloid n) →
    (v w : ↥(hyperboloidTangentPlane p)) → v.val ≠ 0 → w.val ≠ 0 → ℝ
def hyperboloidAngleValue : hyperboloidAngleType := @JointGeometry.SpaceFormSpecs.hyperboloidAngle

def sphereMetricType := {n : ℕ} → {A : EuclideanModel (n + 1)} →
    (B : SphericalModel n 1 A) → RiemannianMetric B.manifold
def sphereMetricValue : sphereMetricType := @JointGeometry.SpaceFormSpecs.sphereMetric

def IsInducedHyperboloidMetricType := {n : ℕ} →
    {S : SmoothManifold n .euclidean (Hyperboloid n)} → RiemannianMetric S → Prop
def IsInducedHyperboloidMetricValue : IsInducedHyperboloidMetricType := @JointGeometry.SpaceFormSpecs.IsInducedHyperboloidMetric

def lengthDistanceType := {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S → M → M → ℝ
def lengthDistanceValue : lengthDistanceType := @JointGeometry.SpaceFormSpecs.lengthDistance

def IsUnitSpeedGeodesicOnType := {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) →
    Set ℝ → (ℝ → Phase S) → Prop
def IsUnitSpeedGeodesicOnValue : IsUnitSpeedGeodesicOnType := @JointGeometry.SpaceFormSpecs.IsUnitSpeedGeodesicOn

def IsCompleteUnitSpeedGeodesicType := {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → (ℝ → Phase S) → Prop
def IsCompleteUnitSpeedGeodesicValue : IsCompleteUnitSpeedGeodesicType := @JointGeometry.SpaceFormSpecs.IsCompleteUnitSpeedGeodesic

def IsGeodesicLineType := {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → Set M → Prop
def IsGeodesicLineValue : IsGeodesicLineType := @JointGeometry.SpaceFormSpecs.IsGeodesicLine

def IsUnitSpeedMinimizingSegmentType := {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → M → M → ℝ → (ℝ → Phase S) → Prop
def IsUnitSpeedMinimizingSegmentValue : IsUnitSpeedMinimizingSegmentType := @JointGeometry.SpaceFormSpecs.IsUnitSpeedMinimizingSegment

def IsMinimizingArcType := {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → RiemannianMetric S →
    Connection (tangentBundle S) → M → M → ℝ → ℝ → (ℝ → M) → Prop
def IsMinimizingArcValue : IsMinimizingArcType := @JointGeometry.SpaceFormSpecs.IsMinimizingArc

def sphereSignSetoidType := (n : ℕ) → Setoid (Sphere n)
def sphereSignSetoidValue : sphereSignSetoidType := @JointGeometry.SpaceFormSpecs.sphereSignSetoid

def SphereSignQuotientType := ℕ → Type
def SphereSignQuotientValue : SphereSignQuotientType := @JointGeometry.SpaceFormSpecs.SphereSignQuotient

def sphereSignProjectionType := {n : ℕ} → Sphere n → SphereSignQuotient n
def sphereSignProjectionValue : sphereSignProjectionType := @JointGeometry.SpaceFormSpecs.sphereSignProjection

def sphereSignProjection_eq_iffType : Prop :=
  ∀ {n : ℕ} (p q : Sphere n),
    sphereSignProjection p = sphereSignProjection q ↔ p = q ∨ p = -q

def sphereMetric_pairingType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} (B : SphericalModel n 1 A)
    (p : Sphere n) (v w : TangentSpace B.manifold p),
    pairing (sphereMetric B) p v w =
      sphereDot (B.ambientVector p v) (B.ambientVector p w)

end Expected

end JointGeometry.SpaceFormSpecs
