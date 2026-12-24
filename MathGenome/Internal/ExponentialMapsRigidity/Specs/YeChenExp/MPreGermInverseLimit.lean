import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

open Filter Metric Set
open scoped Topology

namespace Specs.YeChenExp.MPreGermInverseLimit

open Base (UnivalentOn)
open Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)

/-- A fixed-radius inverse disk with converging marks and multiplier gives
a forward limit on a common disk along the original free ultrafilter. -/
def germ_of_uniform_inverse_type : Prop :=
  ∀ (U : FreeUltrafilter) (F J : ℕ → ℂ → ℂ) (a b : ℕ → ℂ) (ζ : ℂ) (R : ℝ),
    0 < R →
    Tendsto a (freeFilter U) (𝓝 ζ) →
    Tendsto b (freeFilter U) (𝓝 ζ) →
    Tendsto (fun n => deriv (F n) (b n)) (freeFilter U) (𝓝 1) →
    (∀ᶠ n in freeFilter U,
      Differentiable ℂ (F n) ∧ UnivalentOn (ball (a n) R) (J n) ∧
      RightInvOn (J n) (F n) (ball (a n) R) ∧ J n (a n) = b n) →
    ∃ (η : ℝ) (G : ℂ → ℂ), 0 < η ∧
      (∀ᶠ n in freeFilter U, UnivalentOn (ball ζ η) (F n)) ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => ball ζ η) (ball ζ η) F G ∧
      UnivalentOn (ball ζ η) G ∧ G ζ = ζ ∧ deriv G ζ = 1

end Specs.YeChenExp.MPreGermInverseLimit
