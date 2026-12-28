import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCircle

noncomputable section
namespace JointTopology.Differential.DSphereOne.Spec
open JointTopology.Bundles.BCircle.Spec
open P202Specs.Topology.BasicFundamentalGroups

/-- The complex plane has its standard orientation. Circle is its unit sphere. -/
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

def boundaryPoint (z : Circle) : Disk :=
  ⟨z, Metric.sphere_subset_closedBall z.property⟩

/-- Degree zero kills the fundamental class. It suffices to kill any nonzero
integral one-class, so either orientation and any marked point work. -/
def extensionType : Prop :=
  ∀ (f : C(Circle, Circle)) (c : H.obj X), c ≠ 0 →
    H.map (TopCat.ofHom f) c = 0 →
    (∃ L : C(Circle, ℝ), ∀ z, circleCover (L z) = f z) ∧
    (∀ a : Circle, ∃ h : ContinuousMap.Homotopy f (ContinuousMap.const Circle (f a)),
      ∀ t, h (t, a) = f a) ∧
    ∃ F : C(Disk, Circle), ∀ z, F (boundaryPoint z) = f z

end JointTopology.Differential.DSphereOne.Spec
