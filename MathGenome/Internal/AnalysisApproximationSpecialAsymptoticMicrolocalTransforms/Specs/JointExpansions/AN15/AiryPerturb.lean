import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryGreen
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LinearIVP

open Set
namespace JointExpansions.AN15.Airy.Green.Expected

def perturb : Prop :=
  ∀ (L U : ℝ) (R : ℝ → ℝ), L < 0 → 0 < U → ContinuousOn R (Icc L U) →
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
    let l := L * h ^ (-(2/3) : ℝ)
    let r := U * h ^ (-(2/3) : ℝ)
    let F := fun s (z : ℝ × ℝ) =>
      (z.2, (s + h ^ (4/3 : ℝ) * R (h ^ (2/3 : ℝ) * s)) * z.1)
    ∃ x y : ℝ → ℝ × ℝ,
      ODE.SolvesIVP l r r F (AiReal r, deriv AiReal r) x ∧
      ODE.SolvesIVP l r l F (BiReal l, deriv BiReal l) y ∧
      (∀ s ∈ Icc l r,
        |(x s).1 - AiReal s| ≤ C*h*(m s/E s) ∧
        |(x s).2 - deriv AiReal s| ≤ C*h*(n s/E s) ∧
        |(y s).1 - BiReal s| ≤ C*h*(m s*E s) ∧
        |(y s).2 - deriv BiReal s| ≤ C*h*(n s*E s)) ∧
      (x 0).1 * (y 0).2 - (x 0).2 * (y 0).1 ≠ 0

end JointExpansions.AN15.Airy.Green.Expected
