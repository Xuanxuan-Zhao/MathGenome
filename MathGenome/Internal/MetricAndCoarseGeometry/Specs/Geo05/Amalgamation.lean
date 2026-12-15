import Mathlib.Topology.MetricSpace.Isometry

universe u

namespace Specs.Geo05

/-- A countable family of metric spaces with a prescribed isometric copy of a
nonempty metric space admits a common isometric realization over that copy. -/
def Amalgamation : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X]
    {Z : ℕ → Type u} [∀ n, MetricSpace (Z n)]
    (e : ∀ n, X → Z n), (∀ n, Isometry (e n)) →
    ∃ (W : Type u) (mW : MetricSpace W),
      letI := mW
      ∃ (i : X → W) (j : ∀ n, Z n → W),
        Isometry i ∧ (∀ n, Isometry (j n)) ∧ ∀ n, j n ∘ e n = i

end Specs.Geo05
