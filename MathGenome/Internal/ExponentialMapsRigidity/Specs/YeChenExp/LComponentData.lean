import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LComponentData

abbrev LComponentData_type :=
  ℂ → (ℂ → ℂ) → Limits.FreeUltrafilter → (ℕ → ℝ) → (ℕ → ℕ) → ℂ → Prop

/-- The data of Proposition 18.1 for the return time `d` and the mark `a`. -/
def LComponentData : LComponentData_type := fun c μ U r d a =>
  let A := LReturns.returnComponent c U r d a
  let G := LReturns.returnGroup c U r A
  MRegime.MRegime c μ ∧
  Scales.IsScale U r ∧
  a ≠ 0 ∧
  LReturns.PositiveTime U d ∧
  a ∈ LReturns.identityConvergenceSet c U r d ∧
  Tendsto (fun n => Exp.b c (d n) / ENNReal.ofReal (r n)) (Limits.freeFilter U) (𝓝 0) ∧
  A = connectedComponentIn (MSingularSet.closedSingularSet c U r)ᶜ a ∧
  SimplyConnectedSpace A ∧
  (0 : ℂ) ∉ A ∧
  (∀ K : Set ℂ, IsCompact K → K.Nonempty → K ⊆ A →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Limits.freeFilter U,
      ∀ z ∈ K, ∀ j : ℕ, j ≤ d n →
        ε ≤ ‖Scales.rescaledIterate c r (fun _ => j) n z‖) ∧
  (¬ DiscreteTopology G) ∧
  (∀ H J : G, H * J = J * H) ∧
  (∀ H : G, H ≠ 1 → ∃ t : LReturns.SignedTime U,
    LReturns.PositiveReturnLimit c U r A t (H : LAut.Aut A) ∨
      LReturns.PositiveReturnLimit c U r A t (H : LAut.Aut A)⁻¹) ∧
  (∀ t : LReturns.SignedTime U, ¬ LReturns.PositiveReturnLimit c U r A t 1)

end Specs.YeChenExp.LComponentData
