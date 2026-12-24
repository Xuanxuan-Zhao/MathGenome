import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing

open Metric Set

namespace Specs.YeChenExp.ParameterDisk

/-- Every parameter in a relatively compact disk in the punctured plane
without hyperbolic parameters satisfies the joint hypotheses of (6.1). -/
def standing_on_relatively_compact_disk_type : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r →
    closedBall a r ⊆ ({0} : Set ℂ)ᶜ →
    (∀ c : Exp.Parameter, (c : ℂ) ∈ ball a r → ¬ Exp.Hyperbolic c) →
    ∀ c ∈ ball a r, ∃ μ : ℂ → ℂ, Standing.Standing_value c μ

/-- The same conclusion on any open disk contained in the punctured plane. -/
def standing_on_disk_type : Prop :=
  ∀ (a : ℂ) (r : ℝ), ball a r ⊆ ({0} : Set ℂ)ᶜ →
    (∀ c : Exp.Parameter, (c : ℂ) ∈ ball a r → ¬ Exp.Hyperbolic c) →
    ∀ c ∈ ball a r, ∃ μ : ℂ → ℂ, Standing.Standing_value c μ

end Specs.YeChenExp.ParameterDisk
