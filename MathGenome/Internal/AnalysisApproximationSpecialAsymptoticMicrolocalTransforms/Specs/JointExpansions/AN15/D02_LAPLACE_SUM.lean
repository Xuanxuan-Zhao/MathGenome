import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RayLaplace

open Set JointExpansions.AN15.SectorSpec JointExpansions.AN15.GevreySpec
namespace Specs.JointExpansions.AN15

def directionalBorelLaplace : Prop :=
  ∀ (a : ℕ → ℂ) (C D : ℝ), (∀ n : ℕ, ‖a n‖ ≤ C * D ^ n * (n.factorial : ℝ)) →
  HasBorelGerm a (borelGerm a) ∧
  ∀ (B : ℂ → ℂ) (θ C₀ K : ℝ), HasBorelGerm a B → 0 ≤ K →
    (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℂ B (polarPoint t θ)) →
    (∀ t : ℝ, 0 ≤ t → ‖B (polarPoint t θ)‖ ≤ C₀ * Real.exp (K * t)) →
    (∀ z : ℂ, z ≠ 0 → K < (Complex.exp (Complex.I * θ) / z).re →
      DirectionalSumConverges B θ z ∧ DifferentiableAt ℂ (directionalSum B θ) z) ∧
    ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 →
      UniformGevreyOne (closedSector univ θ (Real.pi / 2 - δ)) (directionalSum B θ) a

end Specs.JointExpansions.AN15
