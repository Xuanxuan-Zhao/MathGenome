import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open D12Complex Filter Set
open scoped Topology

namespace Specs.YeChenExp.MChartShrink

/-- Shrinkage of the derivatives at moving marks, as in the first conclusion
of the pullback lemma. A nontrivial index filter handles ordinary sequential
limits and limits along a fixed free ultrafilter. The domains may all equal
the limiting domain, or eventually contain each of its compact subsets. -/
def chart_deriv_tendsto_zero_type : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] {c v : ℂ} {V : Set ℂ}
    (Vn : ℕ → Set ℂ) (J : ℕ → ℂ → ℂ) (vn : ℕ → ℂ) (m : ℕ → ℕ),
    c ≠ 0 → IsDomain V → v ∈ V →
    (∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in l, K ⊆ Vn n) →
    (∀ᶠ n in l, Base.UnivalentOn (Vn n) (J n)) →
    Tendsto vn l (𝓝 v) →
    (∀ᶠ n in l, J n (vn n) ∈ Julia.J c) →
    (∃ R : ℝ, ∀ᶠ n in l, ‖J n (vn n)‖ ≤ R) →
    (∃ W : Set ℂ, IsOpen W ∧ v ∈ W ∧
      (TendstoLocallyUniformlyOn (fun n => (Exp.f c)^[m n] ∘ J n)
        (fun _ => (0 : ℂ)) l W ∨
       (Tendsto m l atTop ∧
         ∀ᶠ n in l, Base.UnivalentOn W ((Exp.f c)^[m n] ∘ J n)))) →
    Tendsto (fun n => deriv (J n) (vn n)) l (𝓝 0)

end Specs.YeChenExp.MChartShrink
