import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.HyperbolicHalfSpace

set_option autoImplicit false

noncomputable section

namespace JointGeometry.UpperHalfSpaceSpecs

open P202.HyperboloidData (Ambient spatialDot)
open P202.HalfSpaceData (Coordinates HalfSpace HalfSpaceModel domain)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.MetricData
open SpaceFormSpecs (Hyperboloid lorentz IsInducedHyperboloidMetric lengthDistance)

/-- In ambient storage the spatial vector comes first and time comes last.
The last spatial entry is the paper's (X_n). -/
def forward {m : ℕ} (q : Coordinates m) : Ambient (m + 1) :=
  (Fin.snoc (fun i => q.1 i / q.2)
    ((1 - spatialDot q.1 q.1 - q.2 ^ 2) / (2 * q.2)),
    (1 + spatialDot q.1 q.1 + q.2 ^ 2) / (2 * q.2))

def inverse {m : ℕ} (p : Ambient (m + 1)) : Coordinates m :=
  ((fun i => (p.2 + p.1 (Fin.last m))⁻¹ * p.1 i.castSucc),
    (p.2 + p.1 (Fin.last m))⁻¹)

def metric {m : ℕ} (q v w : Coordinates m) : ℝ :=
  (spatialDot v.1 w.1 + v.2 * w.2) / q.2 ^ 2

/-- The global projection chart specifies the standard upper-sheet atlas. -/
def HasProjectionChart {m : ℕ}
    (S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1))) : Prop :=
  ∃ c ∈ S.smoothStructure.val, c.source = Set.univ ∧ c.target = Set.univ ∧
    ∀ p, (c p).val = p.val.1

def RealizesIsometry {m : ℕ}
    {S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1))}
    (g : RiemannianMetric S) : Prop :=
  ∃ H : HalfSpaceModel m 1,
    ∃ d : Diffeomorph H.manifold.smoothStructure.val S.smoothStructure.val,
      (∀ q, (d.toEquiv q).val = forward q.val) ∧
      (∀ p, (d.toEquiv.symm p).val = inverse p.val) ∧
      (∀ q v w, pairing H.metric q v w = metric q.val (H.coordinates q v) (H.coordinates q w)) ∧
      (∃ L : (q : HalfSpace m) → TangentSpace H.manifold q →ₗ[ℝ] TangentSpace S (d.toEquiv q),
        (∀ q, IsDifferential H.manifold S d.toEquiv q (L q)) ∧
        IsMetricPreserving H.metric g d.toEquiv L) ∧
      (∀ q r, lengthDistance g (d.toEquiv q) (d.toEquiv r) = lengthDistance H.metric q r)

namespace Expected

def forwardType := {m : ℕ} → Coordinates m → Ambient (m + 1)
def forwardValue : forwardType := @forward

def inverseType := {m : ℕ} → Ambient (m + 1) → Coordinates m
def inverseValue : inverseType := @inverse

def metricType := {m : ℕ} → Coordinates m → Coordinates m → Coordinates m → ℝ
def metricValue : metricType := @metric

def coordinateIsometryType : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∃ e : HalfSpace m ≃ Hyperboloid (m + 1),
      (∀ q, (e q).val = forward q.val) ∧
      (∀ p, (e.symm p).val = inverse p.val) ∧
      (∀ p : Hyperboloid (m + 1), 0 < p.val.2 + p.val.1 (Fin.last m)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) forward (domain m) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) inverse {p : Ambient (m + 1) | 0 < p.2 + p.1 (Fin.last m)} ∧
      ∀ (q : HalfSpace m) (v w : Coordinates m),
        lorentz (fderiv ℝ forward q.val v) (fderiv ℝ forward q.val w) = metric q.val v w

def intrinsicIsometryType : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1)))
      (g : RiemannianMetric S), HasProjectionChart S → IsInducedHyperboloidMetric g →
      RealizesIsometry g

def modelIsometryType : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∃ (S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1)))
      (g : RiemannianMetric S), HasProjectionChart S ∧ IsInducedHyperboloidMetric g ∧
      RealizesIsometry g

end Expected
end JointGeometry.UpperHalfSpaceSpecs
