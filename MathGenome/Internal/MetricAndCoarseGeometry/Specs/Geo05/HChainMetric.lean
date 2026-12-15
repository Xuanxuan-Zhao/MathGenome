import Mathlib.Topology.MetricSpace.Defs

namespace Geo05

universe u

/-- A finite chain of links with specified initial and terminal vertices. -/
inductive Chain (X : Type u) : X → X → Type u where
  | nil (x : X) : Chain X x x
  | cons (x : X) {y z : X} (tail : Chain X y z) : Chain X x z

/-- The sum of the charges on the successive links of a chain. -/
def Chain.cost {X : Type u} (ρ : X → X → ℝ) {x y : X} : Chain X x y → ℝ
  | .nil _ => 0
  | .cons x (y := y) tail => ρ x y + tail.cost ρ

namespace HChainMetricSpec

def chainDistanceType := ∀ {X : Type u}, (X → X → ℝ) → X → X → ℝ

/-- The infimum of all finite chain costs between the given endpoints. -/
noncomputable def chainDistance {X : Type u} (ρ : X → X → ℝ) (x y : X) : ℝ :=
  sInf (Set.range (Chain.cost ρ (x := x) (y := y)))

def chainMetricTheorem : Prop :=
  ∀ {X : Type u} (ρ : X → X → ℝ) (K : ℝ),
    (∀ x y, 0 ≤ ρ x y) →
    (∀ x y, ρ x y = ρ y x) →
    (∀ x y, ρ x y = 0 ↔ x = y) →
    1 ≤ K →
    K ^ 2 ≤ 2 →
    (∀ x y z, ρ x z ≤ K * max (ρ x y) (ρ y z)) →
    ∃ m : MetricSpace X, ∀ x y,
      m.toDist.dist x y = chainDistance ρ x y ∧
      ρ x y / 2 ≤ m.toDist.dist x y ∧ m.toDist.dist x y ≤ ρ x y

end HChainMetricSpec
end Geo05
