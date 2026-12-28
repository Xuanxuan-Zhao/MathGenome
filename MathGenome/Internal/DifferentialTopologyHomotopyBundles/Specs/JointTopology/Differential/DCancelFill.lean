import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_6_A1
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace JointTopology.Differential.DCancelFill
open JointTopology.Homotopy.C1_1.Spec JointTopology.Homotopy.HDiskClass.Spec
open scoped ContDiff

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def fillType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (g : V d → V d) (ρ : ℝ), 0 < ρ → ρ < 1 →
    (∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ ∞ g x) →
    (∀ x, ρ ≤ ‖x‖ → ‖x‖ ≤ 1 → g x ≠ 0) →
    ∀ (f : C(Sphere d, Sphere d)),
    (∀ z, (f z).val = ‖g (ρ • z.val)‖⁻¹ • g (ρ • z.val)) →
    ∀ (c : (H d).obj (TopCat.of (Sphere d))), c ≠ 0 →
    (H d).map (TopCat.ofHom f) c = 0 →
    ∃ (G : V d → V d) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ x, ‖x‖ < 1 → ContDiffAt ℝ ∞ G x ∧ G x ≠ 0) ∧
      ∀ x, r < ‖x‖ → ‖x‖ < 1 → G x = g x

end JointTopology.Differential.DCancelFill
