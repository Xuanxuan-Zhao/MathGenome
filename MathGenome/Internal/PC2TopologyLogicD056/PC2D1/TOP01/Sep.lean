import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Sep

namespace PC2D1.TOP01

/-- Implementation of the separation set from Lemma 2.14. -/
abbrev sepSet (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (e : ℝ) (he : 0 < e) :
    Set C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  Sep X n e he

theorem mem_sep_iff {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {n : ℕ} {e : ℝ} {he : 0 < e} {g : C(X, EuclideanSpace ℝ (Fin (2 * n + 1)))} :
    g ∈ Sep X n e he ↔ ∀ x y : X, e ≤ dist x y → g x ≠ g y :=
  Iff.rfl

theorem sep_dist_eq_iSup {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} (f g : C(X, EuclideanSpace ℝ (Fin (2 * n + 1)))) :
    dist f g = ⨆ x, dist (f x) (g x) :=
  ContinuousMap.dist_eq_iSup

end PC2D1.TOP01
