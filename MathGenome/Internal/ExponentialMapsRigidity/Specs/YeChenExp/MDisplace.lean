import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import Mathlib.Analysis.Asymptotics.Defs

open Filter Function
open scoped Topology Asymptotics

namespace Specs.YeChenExp.MDisplace

/-- A start and positive return both negligible relative to the closest singular
return force the time bound to diverge and the start eventually to be nonzero. -/
def small_return_limits_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ}, MRegime.MRegime c μ →
    ∀ {F : Filter ℕ} {j N : ℕ → ℕ} {z : ℕ → ℂ},
      (∀ᶠ i in F, 1 ≤ j i ∧ j i ≤ N i) →
      (fun i => max ‖z i‖ ‖(Exp.f c)^[j i] (z i)‖) =o[F] (fun i => (Exp.b c (N i)).toReal) →
      Tendsto N F atTop ∧ Tendsto (fun i => (Exp.b c (N i)).toReal) F (𝓝 0) ∧
        (∀ᶠ i in F, z i ≠ 0)

/-- The initial-radius approximation and the intermediate lower bound hold
with a common error for every admissible radius at a given scale. -/
def displace_small_return_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ}, MRegime.MRegime c μ →
    ∀ {F : Filter ℕ} {j N : ℕ → ℕ} {z : ℕ → ℂ} {s L : ℕ → ℝ},
      (∀ᶠ i in F, 1 ≤ j i ∧ j i ≤ N i) →
      let M := fun i => (Exp.b c (N i)).toReal
      let A := fun i => max ‖z i‖ ‖(Exp.f c)^[j i] (z i)‖
      A =o[F] M → (∀ᶠ i in F, 0 < s i) → A =o[F] s → s =o[F] M →
      Tendsto L F atTop → L =o[F] (fun i => Real.log (M i / s i)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
        ∀ τ : ℝ, ‖z i‖ < τ → τ < s i →
          ∃ v : ℂ, ∃ k : ℕ, 2 ≤ k ∧ k ≤ j i ∧
            |‖v‖ / τ - 1| < ε ∧
            (∀ l : ℕ, 1 ≤ l → l < k → (1 - ε) * s i ≤ ‖(Exp.f c)^[l] v‖) ∧
            ‖(Exp.f c)^[k] v‖ ≤ s i * Real.exp (-L i)

end Specs.YeChenExp.MDisplace
