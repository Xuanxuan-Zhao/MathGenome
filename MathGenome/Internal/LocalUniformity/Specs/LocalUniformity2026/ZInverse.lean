import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.Basic

open Filter Set
open scoped Topology

namespace LocalUniformity.ZInverseSpec

universe u

/-- Approximation in the operator norm by operators with finite-dimensional range. -/
def Approximable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : H →L[ℂ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K₀ : H →L[ℂ] H,
    FiniteDimensional ℂ (LinearMap.range K₀.toLinearMap) ∧ ‖K - K₀‖ < ε

/-- The inverse pencil is meromorphic in the operator norm. Its exact
noninvertibility set has no accumulation point in the finite plane. The
totalized ring inverse gives the two-sided inverse at each regular point. -/
def meromorphicInverseStatement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H), Approximable K →
    Meromorphic (fun w : ℂ => Ring.inverse (1 - w • K)) ∧
    (∀ w : ℂ, ∀ᶠ z in 𝓝[≠] w, IsUnit (1 - z • K)) ∧
    (∀ w : ℂ, IsUnit (1 - w • K) →
      AnalyticAt ℂ (fun z : ℂ => Ring.inverse (1 - z • K)) w ∧
      Ring.inverse (1 - w • K) * (1 - w • K) = 1 ∧
      (1 - w • K) * Ring.inverse (1 - w • K) = 1)

end LocalUniformity.ZInverseSpec
