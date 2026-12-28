import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.BoundaryStable
open SmoothManifolds ModelData TangentData TangentBundleData BoundaryOrientationData
  OrientationData DifferentialData FrameData BundleOperationsData
universe u

/-- The direct sum and pullback are expressed in their induced local frames.
The operator and its inverse must both be smooth throughout each overlap. -/
def stableType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold (n+1) a M),
    (∃ B : Manifold n .euclidean (boundary S), IsNaturalBoundary S B) ∧
    ∀ B : Manifold n .euclidean (boundary S), IsNaturalBoundary S B →
    ∀ (U : TangentBundleStructure B) (V : TangentBundleStructure S),
    ∃ L : ∀ p : boundary S, TangentSpace B p →ₗ[ℝ] TangentSpace S p.val,
    ∃ N : ∀ p : boundary S, TangentSpace S p.val,
    ∃ e : ∀ p : boundary S, (TangentSpace B p × ℝ) ≃ₗ[ℝ] TangentSpace S p.val,
      (∀ p, IsDifferential B S Subtype.val p (L p)) ∧
      (∀ p, IsOutward S p (N p)) ∧
      (∀ p v t, e p (v,t) = L p v + t • N p) ∧
      (∀ (i : TangentIndex B) (j : TangentIndex S),
        ∃ A : boundary S → (Euclidean n × ℝ) →L[ℝ] Euclidean (n+1),
        ∀ p (hi : p ∈ i.val.source) (hj : p.val ∈ j.val.source),
          VectorSmoothAt B.smoothStructure.val A p ∧
          VectorSmoothAt B.smoothStructure.val (fun q => (A q).inverse) p ∧
          ∀ v t, A p (U.fiberCoordinates.equiv i.val i.property p hi v, t) =
            V.fiberCoordinates.equiv j.val j.property p.val hj (e p (v,t))) ∧
      ∀ o : Orientation S, ∃ b : Orientation B, IsInducedOrientation o b ∧
        ∀ p η, IsPositive (b.val p) η ↔
          IsPositive (o.val p.val) (normalWedge (L p) (e p (0,1)) η)

end JointTopology.BoundaryStable
