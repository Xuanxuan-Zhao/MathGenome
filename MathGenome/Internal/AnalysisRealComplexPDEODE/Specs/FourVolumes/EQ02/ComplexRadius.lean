import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

open Metric Set
namespace FourVolumes.EQ02.Expected

/-- The field is restricted to the fixed parameter slice. The state space
carries the given complex norm throughout. -/
def complexRadius : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {s : ℂ} {x : E} {a b M : ℝ} {f : ℂ × E → E},
    0 < a → 0 < b →
    AnalyticOnNhd ℂ f (ball s a ×ˢ ball x b) →
    (∀ q ∈ ball s a ×ˢ ball x b, ‖f q‖ ≤ M) →
    let R := if M = 0 then a else min a (b / M)
    ∃ w : ℂ → E, w s = x ∧ AnalyticOnNhd ℂ w (ball s R) ∧
      (∀ z ∈ ball s R, dist (w z) x ≤ M * dist z s ∧ w z ∈ ball x b ∧
        HasDerivAt w (f (z, w z)) z) ∧
      ∀ (r : ℝ), r ≤ R → ∀ v : ℂ → E, v s = x →
        (∀ z ∈ ball s r, HasDerivAt v (f (z, v z)) z) →
        EqOn v w (ball s r)

end FourVolumes.EQ02.Expected
