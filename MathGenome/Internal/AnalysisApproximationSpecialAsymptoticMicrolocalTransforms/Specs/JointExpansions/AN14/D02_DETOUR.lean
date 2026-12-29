import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.DetourSelection

open Filter Metric Set Topology JointExpansions.AN14
namespace Specs.JointExpansions.AN14

/-- A segment in arclength coordinates after a plane isometry. The replacement
starts with the original germ at b. Every endpoint representative transfers. -/
def detourType : Prop :=
  ∀ {A B C : ℂ × ℂ → ℂ} {κ : ℂ} {L : ℝ} {T : ℂ → ℂ} {Y : ℝ → ℂ → ℂ},
    let γ : ℝ → ℂ := fun t => T t
    0 < L → Isometry T → MerChain (Ico 0 L) γ Y →
    AnalyticAt ℂ A (γ L,κ) → AnalyticAt ℂ B (γ L,κ) → AnalyticAt ℂ C (γ L,κ) →
    (∃ W ∈ 𝓝 (γ L,κ), ∀ t ∈ Ico 0 L, ∀ y : ℂ → ℂ,
      AnalyticAt ℂ y (γ t) → Y t =ᶠ[𝓝[≠] (γ t)] y → (γ t,y (γ t)) ∈ W →
      ∀ᶠ x in 𝓝 (γ t), HasDerivAt (deriv y)
        (A (x,y x) * (deriv y x)^2 + B (x,y x) * deriv y x + C (x,y x)) x) →
    ExtendsAcross MeromorphicAt (Ico 0 L) γ Y L (γ L) ∨
      ∃ b ∈ Ioo 0 L, ∃ δ : ℝ → ℂ, ∃ F : ℝ → ℂ → ℂ,
        ContinuousOn δ (Icc b L) ∧ δ b = γ b ∧ δ L = γ L ∧
        (∃ M : ℝ, ∀ (n : ℕ) (x : ℕ → ℝ), Monotone x → b ≤ x 0 → x n ≤ L →
          ∑ k ∈ Finset.range n, dist (δ (x (k+1))) (δ (x k)) ≤ M) ∧
        MerChain (Ico b L) δ F ∧ F b =ᶠ[𝓝[≠] (γ b)] Y b ∧
        (∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico b L, ∀ v,
          sphericalValue (F t) (δ t) = some v → d ≤ ‖v - κ‖) ∧
        ∀ (R : ℝ), 0 < R → ∀ f : ℂ → ℂ, MeromorphicOn f (ball (γ L) R) →
          (∀ᶠ t in 𝓝[<] L, f =ᶠ[𝓝[≠] (δ t)] F t) →
          ∀ᶠ t in 𝓝[<] L, f =ᶠ[𝓝[≠] (γ t)] Y t

end Specs.JointExpansions.AN14
