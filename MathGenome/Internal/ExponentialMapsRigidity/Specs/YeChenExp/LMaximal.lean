import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LMaximal

open Limits Scales LReturns

/-- A positive return through the original time that converges on its original component. -/
def ReturnCandidate (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (D : ℕ → ℕ)
    (a : ℂ) (s : ℕ → ℕ) : Prop :=
  PositiveTime U s ∧ (∀ᶠ n in freeFilter U, s n ≤ D n) ∧
    TendstoLocallyUniformlyOn (rescaledIterate c r s) id (freeFilter U)
      (returnComponent c U r D a)

def returnCandidate_nesting_type : Prop :=
  ∀ {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {D s t : ℕ → ℕ} {a : ℂ},
    c ≠ 0 → IsScale U r → a ∈ identityConvergenceSet c U r D →
    ReturnCandidate c U r D a s → ReturnCandidate c U r D a t →
    (∀ᶠ n in freeFilter U, s n ≤ t n) →
    returnComponent c U r t a ⊆ returnComponent c U r s a

/-- The uniform-eventual lower bound expresses strict positivity of the liminf
over the initial iterates, uniformly on the indicated compact set. -/
def maximalReturn_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {D : ℕ → ℕ} {a : ℂ},
    MRegime.MRegime c μ → IsScale U r → a ≠ 0 → PositiveTime U D →
    a ∈ identityConvergenceSet c U r D →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ D n,
      ε ≤ ‖rescaledIterate c r (fun _ => j) n a‖) →
    ∃ d : ℕ → ℕ, ReturnCandidate c U r D a d ∧
      let A := returnComponent c U r d a
      (∀ s, ReturnCandidate c U r D a s → returnComponent c U r s a ⊆ A) ∧
      (∀ s : ℕ → ℕ, PositiveTime U s → (∀ᶠ n in freeFilter U, s n ≤ d n) →
        a ∈ identityConvergenceSet c U r s → returnComponent c U r s a = A) ∧
      Tendsto (fun n => Exp.b c (d n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ A →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ d n, ∀ z ∈ K,
          ε ≤ ‖rescaledIterate c r (fun _ => j) n z‖) ∧
      Disjoint A (MSingularSet.closedSingularSet c U r)

end Specs.YeChenExp.LMaximal
