import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.ModelGeometry
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.QuadricDevelopment
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.QuadricDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Immersion.C0610CoordinateRealization

open _root_.SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.TangentData SmoothManifolds.FrameData
  SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.KillingHopfData
open P202.SpaceFormData P202.HyperboloidData
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData (shapeValue)
open Specs.Geo0702.Immersion.QuadricDevelopment (ambientValue)
open Specs.Geo0702.Core.Models

universe u v w z

variable {d l : ℕ} {Q : Type u} [TopologicalSpace Q]
  {T : SmoothManifold d .euclidean Q} (h : RiemannianMetric T)
  (K : Connection (tangentBundle T)) (c : ℝ)
  (a : LinearMap.BilinForm ℝ (Euclidean l))

/-- Tangent coordinates in a fixed ambient linear space. The scalar derivative
identity separates the Levi-Civita derivative from the radial contribution. -/
structure ConnectionCoordinates where
  linear : ∀ p, TangentSpace T p →ₗ[ℝ] Euclidean l
  injective : ∀ p, Function.Injective (linear p)
  position : Q → Euclidean l
  preserves : ∀ p x y, a (linear p x) (linear p y) = pairing h p x y
  radial : ∀ p x, (c * a (position p) (linear p x)) • position p = 0
  position_norm : ∀ p, c ≠ 0 → a (position p) (position p) = 1 / c
  smooth : ∀ (Y : Field T) (j : Fin l),
    ∃ b : GlobalSmooth T, ∀ p, b.val p = linear p (Y.val p) j
  derivative : ∀ (X Y : Field T) (p : Q) (j : Fin l),
    scalarDerivative T (fun q => linear q (Y.val q) j) p (X.val p) =
      linear p ((K.cov X Y).val p) j +
        (-c * pairing h p (X.val p) (Y.val p)) * position p j

abbrev ConnectionCoordinatesType := type_of% (@ConnectionCoordinates)
def connectionCoordinatesValue : ConnectionCoordinatesType := @ConnectionCoordinates

variable {h K c a}

def ConnectionCoordinates.project (J : ConnectionCoordinates h K c a) (p : Q) :
    Euclidean l →ₗ[ℝ] Euclidean l :=
  LinearMap.id - (a (J.position p)).smulRight (c • J.position p)

def Transport : Prop :=
  ∀ {d l : ℕ} {Q : Type u} {Y : Type z} [TopologicalSpace Q] [TopologicalSpace Y]
    {T : SmoothManifold d .euclidean Q} {R : SmoothManifold d .euclidean Y}
    {h : RiemannianMetric T} {g : RiemannianMetric R}
    {K : Connection (tangentBundle T)} {C : Connection (tangentBundle R)}
    (e : CrossIsometry R T g h) (hK : IsLeviCivita h K) (hC : IsLeviCivita g C)
    {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)} (J : ConnectionCoordinates h K c a),
    ∃ J' : ConnectionCoordinates g C c a,
      (∀ p, J'.linear p = (J.linear (e.homeomorph p)).comp (e.linear p)) ∧
      (∀ p, J'.position p = J.position (e.homeomorph p))

def AlongMap : Prop :=
  ∀ {n d l : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean Q}
    {h : RiemannianMetric T} {K : Connection (tangentBundle T)}
    {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}
    (J : ConnectionCoordinates h K c a)
    (f : M → Q) (hf : IsSmoothMap S T f) (P : PullbackBundle (tangentBundle T) S f),
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback (tangentBundle T) K f hf P D →
      ∀ (X : Field S) (s : Section P.space.bundle) (p : M),
        J.project (f p) (fun j => scalarDerivative S
          (fun q => J.linear (f q) (s.val q) j) p (X.val p)) =
            J.linear (f p) ((D.cov X s).val p)

/-- The common assembly uses a developed frame with exactly the adapted
pairing, the solder differential and the projected derivative identity. The
section tests are on original fields, so the formulas also apply to the
moving frames supplied on an open subset. -/
def Assemble : Prop :=
  ∀ {n k l : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold (n + k) .euclidean Q}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (N : NormalData B)
    {h : RiemannianMetric T} {K : Connection (tangentBundle T)}
    {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}
    (J : ConnectionCoordinates h K c a) (hK : IsLeviCivita h K)
    {U : Set M} (hU : IsOpen U) (R : SmoothManifold n .euclidean U)
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val U hU))
    (hi : IsSmoothMap R S Subtype.val)
    (gU : RiemannianMetric R)
    (f : U → Q) (hf : IsSmoothMap R T f)
    (F : ∀ q : U, (TangentSpace S q.val × E q.val) →ₗ[ℝ] Euclidean l),
    let I := differential R S Subtype.val hi
    (∀ q, Function.Bijective (I q)) →
    IsMetricPreserving gU g Subtype.val I →
    (∀ q, Function.Injective (F q)) →
    (∀ q, Set.range (F q) = Set.range (J.linear (f q))) →
    (∀ q x y, a (F q x) (F q y) = pairing g q.val x.1 y.1 +
      N.metric.form q.val x.2 y.2) →
    (∀ q x, J.linear (f q) (differential R T f hf q x) = F q (I q x, 0)) →
    (∀ (Y : Field S) (ξ : Section B) j,
      SmoothOnBase S (totalize (fun q : U => F q (Y.val q.val, ξ.val q.val) j)) U) →
    (∀ (X Y : Field S) (ξ : Section B) (q : U),
      J.project (f q) (fun j => scalarDerivative S
        (totalize (fun z : U => F z (Y.val z.val, ξ.val z.val) j)) q.val (X.val q.val)) =
        F q ((C.cov X Y).val q.val - shapeValue g N q.val (ξ.val q.val) (X.val q.val),
          (N.connection.cov X ξ).val q.val + N.form q.val (X.val q.val) (Y.val q.val))) →
    let P := P202.PullbackData.bundle B R Subtype.val hi
    letI := P.space.topology
    ∃ NU : NormalData P.space.bundle,
      (∀ q, NU.metric.form q = N.metric.form q.val) ∧
      P202.PullbackData.IsPullback B N.connection Subtype.val hi P NU.connection ∧
      (∀ q x y, NU.form q x y = N.form q.val (I q x) (I q y)) ∧
      ∃ r : Realization gU h NU, r.map = f

open P202.Geometry.EuclideanSphericalModels

def flatPairing (d : ℕ) : LinearMap.BilinForm ℝ (Euclidean d) :=
  ∑ i : Fin d, (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

def FlatCoordinatesType :=
  ∀ d, ConnectionCoordinates (euclideanModel d).metric (euclideanModel d).connection 0
    (flatPairing d)

def SphericalCoordinatesType :=
  ∀ {d : ℕ} {c : ℝ}, 0 < c → ∀ {A : EuclideanModel (d + 1)}
    (B : SphericalModel d (radiusValue c) A),
    ConnectionCoordinates B.metric B.connection c (ambientValue d c)

def HyperbolicCoordinatesType :=
  ∀ {d : ℕ} {c : ℝ}, c < 0 → ∀ (B : HyperboloidModel d (radiusValue c))
    (C : Connection (tangentBundle B.manifold)), IsLeviCivita B.metric C →
    ConnectionCoordinates B.metric C c (ambientValue d c)

/-- The coordinate witnesses are those of the literal models, with the
canonical position vector and the full tangent range. -/
def LiteralCoordinateModels : Prop :=
  (∀ d, ∃ J : ConnectionCoordinates (euclideanModel d).metric
      (euclideanModel d).connection 0 (flatPairing d),
    (∀ p x, J.linear p x = WithLp.ofLp (euclideanCoordinates d p x)) ∧
    (∀ p, J.position p = WithLp.ofLp p) ∧
    (∀ p, Set.range (J.linear p) = Set.univ)) ∧
  (∀ {d : ℕ} {c : ℝ}, 0 < c → ∀ {A : EuclideanModel (d + 1)}
    (B : SphericalModel d (radiusValue c) A),
    ∃ J : ConnectionCoordinates B.metric B.connection c (ambientValue d c),
      (∀ p x, J.linear p x = WithLp.ofLp (sphericalDifferentialValue B p x)) ∧
      (∀ p, J.position p = WithLp.ofLp p.val) ∧
      (∀ p, Set.range (J.linear p) = {x | ambientValue d c (J.position p) x = 0})) ∧
  (∀ {d : ℕ} {c : ℝ}, c < 0 → ∀ (B : HyperboloidModel d (radiusValue c))
    (C : Connection (tangentBundle B.manifold)), IsLeviCivita B.metric C →
    ∃ J : ConnectionCoordinates B.metric C c (ambientValue d c),
      (∀ p x, J.linear p x = Fin.cons (hyperboloidDifferentialValue B.manifold p x).2
        (hyperboloidDifferentialValue B.manifold p x).1) ∧
      (∀ p, J.position p = Fin.cons p.val.2 p.val.1) ∧
      (∀ p, Set.range (J.linear p) = {x | ambientValue d c (J.position p) x = 0}))

end Specs.Geo0702.Immersion.C0610CoordinateRealization
