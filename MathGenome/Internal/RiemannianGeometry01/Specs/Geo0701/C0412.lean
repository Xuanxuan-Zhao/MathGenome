import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MyersDiameterCompact
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.FundamentalGroupoid

set_option autoImplicit false

namespace Specs.Geo0701.C0412

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.RicciData P202.MyersData P202.CompleteExponentialData P202.CompletenessData
open P202Specs.Topology Set

universe u

/-- Bonnet–Myers for the length metric of a connected boundaryless manifold.
The connection and tensor represent the Levi-Civita connection and its curvature. -/
def bonnet_myersType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R → 2 ≤ n →
    ∀ k : ℝ, 0 < k → RicciLowerBound g R k → LengthMetricComplete g →
      (∀ p q : M, lengthDistance g p q ≤ Real.pi / Real.sqrt k) ∧
      lengthDiameter g ≤ Real.pi / Real.sqrt k ∧
      IsCompact (univ : Set M) ∧
      ∀ b : M, Finite (Pi1 M b)

/-- The Euclidean line satisfies the normalized Ricci bound for every positive
parameter in dimension one, and its length distances are unbounded. -/
def euclidean_lineType : Prop :=
  ∃ (S : SmoothManifold 1 .euclidean ℝ) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S),
    (∃ c ∈ S.smoothStructure.val,
      c.source = univ ∧ c.target = univ ∧ ∀ x : ℝ, (c x).val 0 = x) ∧
    (∀ (x : ℝ) (v w : TangentSpace S x), pairing g x v w =
      scalarDerivative S (fun y : ℝ => y) x v *
      scalarDerivative S (fun y : ℝ => y) x w) ∧
    ConnectedSpace ℝ ∧ LengthMetricComplete g ∧
    IsLeviCivita g C ∧ RepresentsCurvature C R ∧ (∀ x : ℝ, ricci R x = 0) ∧
    (∀ k : ℝ, 0 < k → RicciLowerBound g R k) ∧
    (∀ x y : ℝ, lengthDistance g x y = |x - y|) ∧
    ∀ A : ℝ, 0 < A → ∃ x y : ℝ, A < lengthDistance g x y

end Specs.Geo0701.C0412
