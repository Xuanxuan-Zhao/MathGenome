import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PoincareBall
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_UpperGeodesics

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
noncomputable section

namespace JointGeometry.C05_04Specs

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open P202.ConstantCurvaturePolarData (ConstantSectional)
open P202.HalfSpaceData (HalfSpace HalfSpaceModel)
open P202.HyperboloidData (Ambient Spatial spatialDot)
open P202.ModelPolarData (HasProjectionChart)
open SpaceFormSpecs (Hyperboloid lorentz hyperboloidTangentPlane IsInducedHyperboloidMetric
  IsGeodesicLine lengthDistance)
open PoincareBallSpecs (Ball ballMetric domain toHyperboloid fromHyperboloid)
open Set

/-- The direct change of coordinates from the upper half-space to the ball. -/
def halfToBall {m : ℕ} (q : HalfSpace m) : Spatial (m + 1) :=
  (spatialDot q.val.1 q.val.1 + (q.val.2 + 1)^2)⁻¹ •
    (Fin.snoc (fun i => 2 * q.val.1 i) (1 - spatialDot q.val.1 q.val.1 - q.val.2^2) : Spatial (m + 1))

/-- The classification on the intrinsic upper half-plane, using its own metric
and Levi-Civita connection. -/
def HalfPlaneGeodesics (H : HalfSpaceModel 1 1) : Prop :=
  ∃ K : Connection (tangentBundle H.manifold), IsLeviCivita H.metric K ∧
    ∀ L : Set (HalfSpace 1), IsGeodesicLine H.metric K L ↔
      (∃ a : ℝ, L = UpperGeodesicsSpecs.vertical a) ∨
      (∃ a r : ℝ, 0 < r ∧ L = UpperGeodesicsSpecs.semicircle a r)

/-- The three curvature −1 models for n = m + 1. Ambient pairs store
((X₁, …, Xₙ), X₀), so the paper's first coordinate is the second component
and its Xₙ is the last entry of the spatial tuple. -/
def modelsType : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ (S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1)))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S ∧ IsInducedHyperboloidMetric g ∧ IsLeviCivita g C ∧
      (∀ (p : Hyperboloid (m + 1)) (v : Ambient (m + 1)),
        v ∈ hyperboloidTangentPlane p → v ≠ 0 → 0 < lorentz v v) ∧
      (∃ R : CurvatureTensor S, RepresentsCurvature C R ∧ ConstantSectional g R (-1)) ∧
      (∀ L : Set (Hyperboloid (m + 1)), IsGeodesicLine g C L ↔
        ∃ W : Submodule ℝ (Ambient (m + 1)), LorentzDistanceSpecs.IsLorentzPlane W ∧
          L = {p | p.val ∈ W}) ∧
      (∀ p q : Hyperboloid (m + 1), lengthDistance g p q = Real.arcosh (-lorentz p.val q.val)) ∧
      ∃ (B : SmoothManifold (m + 1) .euclidean (Ball (m + 1))) (b : RiemannianMetric B),
      ∃ c ∈ B.smoothStructure.val, c.source = univ ∧
        c.target = {x | x.val ∈ domain (m + 1)} ∧ (∀ p, (c p).val = p.val) ∧
      ∃ A : (p : Ball (m + 1)) → TangentSpace B p ≃ₗ[ℝ] Spatial (m + 1),
        (∀ p v i, A p v i = scalarDerivative B (fun q => q.val i) p v) ∧
        (∀ p v w, pairing b p v w = ballMetric p.val (A p v) (A p w)) ∧
      ∃ db : Diffeomorph B.smoothStructure.val S.smoothStructure.val,
        (∀ p, (db.toEquiv p).val = toHyperboloid p.val) ∧
        (∀ p, (db.toEquiv.symm p).val = fromHyperboloid p.val) ∧
        (∃ J : (p : Ball (m + 1)) → TangentSpace B p →ₗ[ℝ] TangentSpace S (db.toEquiv p),
          (∀ p, IsDifferential B S db.toEquiv p (J p)) ∧ IsMetricPreserving b g db.toEquiv J) ∧
        (∀ p q, lengthDistance g (db.toEquiv p) (db.toEquiv q) = lengthDistance b p q) ∧
      ∃ (H : HalfSpaceModel m 1)
        (dh : Diffeomorph H.manifold.smoothStructure.val S.smoothStructure.val),
        (∀ q, (dh.toEquiv q).val = UpperHalfSpaceSpecs.forward q.val) ∧
        (∀ p, (dh.toEquiv.symm p).val = UpperHalfSpaceSpecs.inverse p.val) ∧
        (∀ q v w, pairing H.metric q v w =
          UpperHalfSpaceSpecs.metric q.val (H.coordinates q v) (H.coordinates q w)) ∧
        (∃ J : (q : HalfSpace m) → TangentSpace H.manifold q →ₗ[ℝ] TangentSpace S (dh.toEquiv q),
          (∀ q, IsDifferential H.manifold S dh.toEquiv q (J q)) ∧
            IsMetricPreserving H.metric g dh.toEquiv J) ∧
        (∀ q r, lengthDistance g (dh.toEquiv q) (dh.toEquiv r) = lengthDistance H.metric q r) ∧
        (∀ q, (db.toEquiv.symm (dh.toEquiv q)).val = halfToBall q) ∧
        ∀ hm : m = 1, HalfPlaneGeodesics (hm ▸ H)

end JointGeometry.C05_04Specs
