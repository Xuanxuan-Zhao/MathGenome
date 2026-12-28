import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse
import Mathlib.Topology.Order.LocalExtr

namespace JointTopology.Contracts
open SmoothManifolds ModelData MorseData Set
universe u

/-- Exhaustion in the proof of whitney:erase, before choosing the ascending field. -/
def noMaxExhaustionType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∃ h : M → ℝ, IsMorse S h ∧ BddBelow (range h) ∧ IsProper h ∧
      (∀ r, IsCompact (sublevel h r)) ∧ ∀ x, ¬ IsLocalMax h x

end JointTopology.Contracts
