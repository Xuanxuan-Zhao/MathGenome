import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMorseFinite

noncomputable section
open CategoryTheory SmoothManifolds ModelData AtlasData TangentData
  TangentBundleData BundleOperationsData OrientationData
  P202Specs.SingularChains P202Specs.CompactOrientation P202Specs.EulerPoincare
namespace JointTopology.TangentEulerSpec
open BDiagonalSpec BOrientationSpec BundleOrientationSpec LocalSystems OrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A presentation of the tangent bundle with the prescribed local generators. -/
def tangent {d : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold d .euclidean M}
    (s : SignedCharts S) (V : VBundle ℝ M) (g : ∀ x, H V x) : Prop :=
  ∃ (B : TangentBundleStructure S) (R : TangentRealization B)
    (e : ∀ x, TangentData.TangentSpace S x ≃ₗ[ℝ] V.E x),
    (letI := R.space.topology
     Comparison.Identifies R.space.bundle V e) ∧
    ∀ (c : P202Specs.LocalOrientation.Chart d M) (hc : c ∈ S.smoothStructure.val) (x : c.source),
      ∃ b : DiskSpec.E d ≃L[ℝ] V.E x.val,
        (∀ v, b v = e x.val ((B.fiberCoordinates.equiv c hc x.val x.property).symm
          (OrientationSpec.frame d v))) ∧
        ∃ a, LinearSignSpec.Oriented ℤ b (unitSign (s.sign c hc x)) a ∧ HEq a (g x.val)

/-- TOP06-4.6, with the integer pairing computed on singular representatives. -/
def tangentEulerType : Prop :=
  ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S), 0 < d →
    ∃ (fin : HomologyFiniteType ℚ M) (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℤ (P202Specs.LocalOrientation.forgetSmooth S))
      (V : VBundle ℝ M) (O : BOrientationSpec.Orientation V) (g : ∀ x, H V x)
      (t : constLine ℤ M ≅ O.system) (hp : 0 < V.rank),
      V.rank = d ∧ RepresentsSignedCharts o.val s ∧ Matches ℤ s q.val ∧
      tangent s V g ∧ LocalChoice V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) ∧
      ∃ (a : coc ℤ M d) (z : Chains ℤ (TopCat.of M) d)
        (u : P202Specs.LocalOrientation.SupportedGroup ℤ M Set.univ d),
        HEq (Submodule.Quotient.mk a : EulerSpec.ordinary ℤ M d)
          (EulerSpec.orientedEuler V O ℤ hp t) ∧
        DiskSpec.Represents ℤ (P202Specs.LocalOrientation.supportedPair M Set.univ) z u ∧
        HasLocalValues ℤ q.val Set.univ u ∧
        ev (R := ℤ) a.val.val z = topologicalEuler M fin

end JointTopology.TangentEulerSpec
