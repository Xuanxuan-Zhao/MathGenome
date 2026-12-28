import Mathlib.Basic.Real.Sign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_2

namespace JointTopology.CancelDegree
open Homotopy.C1_1.Spec Homotopy.HDiskClass.Spec DiskSpec
open scoped ContDiff

def degreeType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (g : E (d+1) → E (d+1)),
    (∀ x ∈ Metric.closedBall (0 : E (d+1)) 1, ContDiffAt ℝ ∞ g x) →
    ∀ a b : E (d+1), a ≠ b →
    (∀ x ∈ Metric.closedBall (0 : E (d+1)) 1, g x = 0 ↔ x = a ∨ x = b) →
    ∀ A B : E (d+1) ≃L[ℝ] E (d+1),
    HasFDerivAt g A.toContinuousLinearMap a →
    HasFDerivAt g B.toContinuousLinearMap b →
    Real.sign (LinearEquiv.det A.toLinearEquiv).val =
      -Real.sign (LinearEquiv.det B.toLinearEquiv).val →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ‖a‖ < ρ → ‖b‖ < ρ →
    ∃ f : C(Sphere d, Sphere d),
      (∀ z, (f z).val = ‖g (ρ • z.val)‖⁻¹ • g (ρ • z.val)) ∧
      ∃ c : (H d).obj (TopCat.of (Sphere d)), c ≠ 0 ∧
        (H d).map (TopCat.ofHom f) c = 0

end JointTopology.CancelDegree
