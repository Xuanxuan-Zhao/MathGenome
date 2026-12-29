import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData

open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN16
open JointExpansions.AN19

def Expected.modulatedNorm : Prop :=
  ∀ {n : ℕ} (φ : E n → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → φ ≠ 0 →
  ∀ s : ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ ν : E n, ‖ν‖ = 1 → ∀ t : ℝ, 1 ≤ t →
      let f := fun x => Complex.exp (Complex.I * (dot x (t • ν) : ℂ)) * φ x
      MemLp (sobolevWeight s (fourier f)) 2 (euclideanVolume n) ∧
      c * t ^ s ≤ sobolevFourierNorm s (fourier f) ∧
      sobolevFourierNorm s (fourier f) ≤ C * t ^ s

end JointExpansions.AN16
