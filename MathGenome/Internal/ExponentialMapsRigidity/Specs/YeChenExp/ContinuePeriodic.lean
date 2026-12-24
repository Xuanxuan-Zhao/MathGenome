import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PeriodicRoots
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch19.GermsContinuation

open Filter Metric Set D12Complex
open scoped Topology

namespace Specs.YeChenExp.ContinuePeriodic

open Exp PeriodicRoots

/-- Every positive-period root on the parameter disk determines an initial
holomorphic germ that continues as a root germ along every continuous path. -/
def continuePeriodicRoot_type : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r →
    closure (ball a r) ⊆ ({0} : Set ℂ)ᶜ →
    (∀ c ∈ ball a r, ∀ (n : ℕ) (z : ℂ), PeriodicPoint c n z → Repelling c n z) →
    ∀ (c₀ z₀ : ℂ) (n : ℕ), c₀ ∈ ball a r → 0 < n →
      periodicEquation c₀ n z₀ = 0 →
    ∃ φ : HolomorphicGerm c₀, φ.value = z₀ ∧
      ∀ (γ : unitInterval → ℂ) (hγ₀ : γ 0 = c₀), Continuous γ →
        (∀ t, γ t ∈ ball a r) →
        ∃ Φ : GermFamily γ,
          IsContinuation (ball a r) γ (hγ₀.symm ▸ φ) Φ ∧
          ∀ t, ∃ g : ℂ → ℂ, (Φ t).val = (g : Germ (𝓝 (γ t)) ℂ) ∧
            ∀ᶠ c in 𝓝 (γ t), periodicEquation c n (g c) = 0

end Specs.YeChenExp.ContinuePeriodic
