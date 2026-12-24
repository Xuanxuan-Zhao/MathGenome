import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVanishingData

open Filter Metric Set
open scoped Topology

namespace Specs.YeChenExp.MPreGermMarkedInverse

open CPuzzleDef CWidthDef

/-- A common inverse disk at the rescaled terminal mark in §15.4. -/
def vanishing_width_marked_inverse_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ (T : ℕ → ℕ) (w ρ : ℝ) (J : ℕ → ℂ → ℂ), 0 < w ∧ 0 < ρ ∧
      let l := Specs.YeChenExp.Limits.freeFilter U
      let y := fun n => lagPoint c (x n) (q n)
      let a := fun n => y n 0 / (r n : ℂ)
      let b := fun n => y n (T n) / (r n : ℂ)
      let F := Specs.YeChenExp.Scales.rescaledIterate c r T
      (∀ᶠ n in l, 1 ≤ T n ∧ T n < q n ∧ w ≤ relativeWidth c Γ (x n) (q n) m (T n)) ∧
      Tendsto a l (𝓝 ζ) ∧ Tendsto b l (𝓝 ζ) ∧
      Tendsto (fun n => deriv (F n) (b n)) l (𝓝 1) ∧
      ∀ᶠ n in l, Differentiable ℂ (F n) ∧
        Specs.YeChenExp.Base.UnivalentOn (ball (a n) ρ) (J n) ∧
        RightInvOn (J n) (F n) (ball (a n) ρ) ∧ J n (a n) = b n

end Specs.YeChenExp.MPreGermMarkedInverse
