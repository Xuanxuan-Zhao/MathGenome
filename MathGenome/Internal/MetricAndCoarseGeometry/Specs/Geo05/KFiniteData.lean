import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Order.Filter.AtTopBot.Defs

namespace Specs.Geo05

universe u v

set_option linter.checkUnivs false in
def FiniteDistanceApproximationType :=
  ∀ (XSeq : ℕ → Type u) (X : Type v) [∀ i, MetricSpace (XSeq i)]
    [MetricSpace X], Prop

/-- Each finite tuple in the limit space admits tuples in the sequence of spaces
whose pairwise distances converge to the corresponding limit distances. -/
def FiniteDistanceApproximation (XSeq : ℕ → Type u) (X : Type v)
    [∀ i, MetricSpace (XSeq i)] [MetricSpace X] : Prop :=
  ∀ (n : ℕ) (x : Fin n → X),
    ∃ y : (i : ℕ) → Fin n → XSeq i,
      ∀ j k : Fin n,
        Filter.Tendsto (fun i => dist (y i j) (y i k)) Filter.atTop
          (nhds (dist (x j) (x k)))

end Specs.Geo05
