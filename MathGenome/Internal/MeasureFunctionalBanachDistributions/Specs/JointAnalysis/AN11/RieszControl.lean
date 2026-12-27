import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import Mathlib.Data.Fintype.Vector

noncomputable section
open P102.U4 MeasureTheory
open scoped ContDiff
namespace JointAnalysis.AN11

def orderSum {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (m : ℕ) (v : Space d → 𝕜)
    (y : Space d) : ℝ :=
  ∑ α : Sym (Fin d) m, ‖multiPartial v α.toMultiset y‖

def Expected.rieszControl : Prop :=
  ∀ (d m : ℕ), 1 ≤ m → m < d → ∃ C : ℝ, 0 < C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (v : Space d → 𝕜), ContDiff ℝ ∞ v →
      HasCompactSupport v → ∀ x : Space d,
        ‖v x‖ ≤ C * ∫ y, ‖x - y‖ ^ ((m : ℝ) - d) * orderSum m v y

end JointAnalysis.AN11
