import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureTensorCommutators

set_option autoImplicit false

namespace Specs.Geo0701.C0201

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.InducedConnectionData P202.TensorCommutatorData
open P202Specs.Geometry

universe u v w

/-- Curvature of a smooth tangent connection, its Levi–Civita identities, and
the commutators of the induced connections on duals and arbitrary mixed tensors. -/
def curvatureAndCommutatorsType : Prop :=
  CurvatureAlgebra.tensorialType.{u} ∧
  CurvatureAlgebra.tensor_exists_uniqueType.{u} ∧
  CurvatureAlgebra.tensor_coordinates_smoothType.{u} ∧
  CurvatureAlgebra.symmetriesType.{u} ∧
  CurvatureAlgebra.first_bianchiType.{u} ∧
  SecondBianchi.derivative_ruleType.{u} ∧
  SecondBianchi.second_bianchiType.{u} ∧
  CurvatureTensorCommutators.dual_commutatorType.{u} ∧
  CurvatureTensorCommutators.mixed_commutatorType.{u} ∧
  CurvatureTensorCommutators.induced_calculusType.{u}

/-- The negative transpose rule under evaluation for an arbitrary smooth bundle
connection and its induced dual connection. -/
def dualCommutatorEvaluationType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B) (D : DualBundle B),
    letI := D.space.topology
    ∀ (K : Connection D.space.bundle), DualRule C D K →
    ∀ (X Y : Field S) (lam : Section D.space.bundle) (s : Section B) (p : M),
      ((commutator K X Y lam).val p) (s.val p) =
        -lam.val p ((commutator C X Y s).val p)

/-- The radial operator on the orthogonal complement of a unit tangent vector,
with the pairing induced by the Riemannian metric. -/
def radialCurvatureSelfAdjointType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (p : M) (T : TangentSpace S p), tangentNorm g p T = 1 →
      let N := LinearMap.ker ((pairing g p).flip T)
      ∃ A : N →ₗ[ℝ] N,
        (∀ V : N, (A V : TangentSpace S p) = R.val p V T T) ∧
        ∀ V W : N, pairing g p (A V) W = pairing g p V (A W)

end Specs.Geo0701.C0201
