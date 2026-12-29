import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.InvisibleDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData

open JointExpansions.AN19 Metric
open scoped ContDiff
namespace JointExpansions.AN16.Expected

def unstable : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {ι : Type} [Fintype ι] (P : AngularPartition n ι)
    (a : Direction n → ℂ), (∀ c, ContDiff ℝ ∞ (a ∘ angularParam c)) →
    ∀ ν : Direction n, ν ∉ tsupport a → -ν ∉ tsupport a →
    ∀ (x : E n) (r : ℝ), 0 < r → ∀ (s : ℝ) (M : ℕ),
    let test := fun f : E n → ℂ =>
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball x r
    let H := fun f : E n → ℂ => sobolevFourierNorm s (fourier f)
    let data := fun f : E n → ℂ => mixedDataNorm P M (fun w p => a w * R f w p)
    (¬ ∃ C : ℝ, ∀ f, test f → H f ≤ C * data f) ∧
    ∃ F : ℝ → E n → ℂ, (∀ t : ℝ, 1 ≤ t → test (F t) ∧ H (F t) = 1) ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → data (F t) ≤ C / t ^ N

end JointExpansions.AN16.Expected
