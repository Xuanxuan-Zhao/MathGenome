import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_6

namespace JointTopology.Differential.C5_6_A1.Spec
open JointTopology.Homotopy.C1_1.Spec JointTopology.Homotopy.HDiskClass.Spec

abbrev Ball (d : ℕ) := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) 1)

def inclusion {d : ℕ} (z : Sphere d) : Ball d :=
  ⟨z.val, Metric.sphere_subset_closedBall z.property⟩

/-- A continuous version. The killed nonzero integral class may in particular
be the fundamental class for either orientation. -/
def extensionType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (g : C(Sphere d, Sphere d))
    (c : (H d).obj (TopCat.of (Sphere d))), c ≠ 0 →
    (H d).map (TopCat.ofHom g) c = 0 →
    ∃ F : C(Ball d, Sphere d), ∀ z, F (inclusion z) = g z

end JointTopology.Differential.C5_6_A1.Spec
