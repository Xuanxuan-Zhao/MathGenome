import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData

open MeasureTheory TopologicalSpace
namespace JointExpansions.AN19.SobolevEmbedding.Expected

def embedding : Prop := ∀ (n k : ℕ) (s : ℝ), (k : ℝ) + n / 2 < s →
  ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace n s, ∃ f : E n → ℂ,
    ContDiff ℝ k f ∧
    (∀ φ : SchwartzTests n, Integrable (fun x => f x * φ x) ∧
      u.val φ = testPairing f φ) ∧
    ∀ j : ℕ, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C * sobolevNorm u

def localSmooth : Prop := ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω),
  (∀ k : ℕ, memLocalSobolev k u) → ∃ f : E n → ℂ,
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (Ω : Set (E n)) ∧
    ∀ φ : TestSpace Ω, Integrable (fun x => f x * φ x) ∧ u φ = testPairing f φ

end JointExpansions.AN19.SobolevEmbedding.Expected
