import Mathlib.Topology.MetricSpace.Basic

universe v w

/-- The parameterized contraction assertion of EQ02-C02-09, with its comparison bound. -/
def Specs.FourVolumes.EQ02.movingFixedPoint : Prop :=
  ∀ {P : Type v} [TopologicalSpace P] {X : Type w} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (K : P → X → X) (q : ℝ),
    0 ≤ q → q < 1 →
    (∀ p x y, dist (K p x) (K p y) ≤ q * dist x y) →
    (∀ x, Continuous (fun p => K p x)) →
    ∃ u : P → X, Continuous u ∧
      (∀ p, K p (u p) = u p) ∧
      (∀ p x, K p x = x → x = u p) ∧
      ∀ p r, dist (u p) (u r) ≤ dist (K p (u r)) (K r (u r)) / (1 - q)
