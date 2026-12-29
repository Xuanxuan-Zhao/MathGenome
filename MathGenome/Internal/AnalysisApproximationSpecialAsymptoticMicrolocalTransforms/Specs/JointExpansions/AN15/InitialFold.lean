import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter Metric
open scoped Topology ComplexConjugate
namespace Specs.JointExpansions.AN15

def initialFoldType : Prop :=
  ∀ (φ : ℂ × ℂ → ℂ) (c : ℂ), foldInput φ c →
    ∃ z X : ℂ → ℂ, z 0 = 0 ∧ X 0 = 0 ∧ HasDerivAt z c 0 ∧
      AnalyticAt ℂ z 0 ∧ AnalyticAt ℂ X 0 ∧
      (∀ᶠ x in 𝓝 0, X (z x) = x ∧ φ (x, 0) = φ (0, 0) + z x ^ 3 / 3) ∧
      ((conj c = c ∧ ∀ᶠ x in 𝓝 (0 : ℂ), conj x = x → conj (φ (x, 0)) = φ (x, 0)) →
        ∀ᶠ x in 𝓝 (0 : ℂ), conj x = x → conj (z x) = z x ∧ conj (X x) = X x) ∧
      ((∀ᶠ x in 𝓝 (0 : ℂ), φ (-x, 0) = -φ (x, 0)) →
        ∀ᶠ x in 𝓝 (0 : ℂ), z (-x) = -z x) ∧
      ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ X (closedBall 0 r) ∧
        (∀ u ∈ closedBall 0 r, z (X u) = u ∧ φ (X u, 0) = φ (0, 0) + u ^ 3 / 3) ∧
        TendstoUniformlyOn (fun s u => φ (X u, s) - φ (0, 0) - u ^ 3 / 3)
          (fun _ => 0) (𝓝 0) (closedBall 0 r)

end Specs.JointExpansions.AN15
