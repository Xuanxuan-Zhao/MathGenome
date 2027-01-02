import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.List.Chain

namespace PC2D1.TOP01

def finiteChainsSpec : Prop :=
  ∀ {X : Type*} [MetricSpace X] {U : Set X}, IsConnected U →
    ∀ {δ : ℝ}, 0 < δ → ∀ a b : U, ∃ l : List U,
      l.head? = some a ∧ l.getLast? = some b ∧
      l.IsChain (fun x y => dist x y < δ)

end PC2D1.TOP01
