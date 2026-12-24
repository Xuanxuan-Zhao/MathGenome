import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LComponentData

open Filter Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.L181

open Limits Scales LReturns

/-- Proposition 18.1, in the standing recurrent exponential setting with its
fixed puzzle boundary. Positivity of each liminf is expressed by an eventually
uniform positive lower bound. -/
def returnDomain_component_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {D : ℕ → ℕ} {a : ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    a ≠ 0 → PositiveTime U D → a ∈ identityConvergenceSet c U r D →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ D n,
      ε ≤ ‖rescaledIterate c r (fun _ => j) n a‖) →
    ∃ d : ℕ → ℕ,
      let A := returnComponent c U r d a
      let G := returnGroup c U r A
      PositiveTime U d ∧ (∀ᶠ n in freeFilter U, d n ≤ D n) ∧
      a ∈ identityConvergenceSet c U r d ∧
      Tendsto (fun n => Exp.b c (d n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) ∧
      A = connectedComponentIn (MSingularSet.closedSingularSet c U r)ᶜ a ∧
      SimplyConnectedSpace A ∧ (0 : ℂ) ∉ A ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ A →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ d n, ∀ z ∈ K,
          ε ≤ ‖rescaledIterate c r (fun _ => j) n z‖) ∧
      (¬ DiscreteTopology G) ∧
      (∀ H J : G, H * J = J * H) ∧
      (∀ H : LAut.Aut A, H ∈ G → H ≠ 1 →
        ∃ t : SignedTime U, PositiveReturnLimit c U r A t H ∨
          PositiveReturnLimit c U r A t H⁻¹) ∧
      (∀ t : SignedTime U, ¬ PositiveReturnLimit c U r A t 1) ∧
      LComponentData.LComponentData c μ U r d a

end Specs.YeChenExp.L181
