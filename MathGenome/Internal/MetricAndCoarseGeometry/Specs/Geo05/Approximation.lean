import Mathlib.Topology.MetricSpace.CoveringNumbers

open scoped ENNReal NNReal

namespace Specs.Geo05

universe u v

-- The type aliases retain both universes for source and target types.
set_option linter.checkUnivs false

/-- Closed radius density in a specified region, with centers in the ambient space. -/
abbrev IsDenseWithinType :=
  ∀ {X : Type u} [MetricSpace X], (ε : ℝ≥0) → (U N : Set X) → Prop

def IsDenseWithin : IsDenseWithinType.{u} :=
  fun ε U N => Metric.IsCover ε U N

/-- A net of a region uses centers in that region. -/
abbrev IsNetType :=
  ∀ {X : Type u} [MetricSpace X], (ε : ℝ≥0) → (U N : Set X) → Prop

def IsNet : IsNetType.{u} :=
  fun ε U N => N ⊆ U ∧ IsDenseWithin ε U N

/-- The bound by a natural number in extended cardinality forces the net to be finite. -/
abbrev HasNetType :=
  ∀ {X : Type u} [MetricSpace X], (ε : ℝ≥0) → (U : Set X) → (k : ℕ) → Prop

def HasNet : HasNetType.{u} :=
  fun ε U k => ∃ N, IsNet ε U N ∧ N.encard ≤ k

/-- The domain can be a whole space or a subtype with its induced metric. -/
abbrev distortionType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (f : X → Y) → ℝ≥0∞

noncomputable def distortion : distortionType.{u, v} :=
  fun f => ⨆ x, ⨆ x', ENNReal.ofReal |dist (f x) (f x') - dist x x'|

abbrev IsApproximationType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (ε : ℝ≥0) → (f : X → Y) → Prop

def IsApproximation : IsApproximationType.{u, v} :=
  fun ε f => distortion f ≤ (ε : ℝ≥0∞) ∧ IsDenseWithin ε Set.univ (Set.range f)

abbrev CompactApproxConvergesType :=
  ∀ (X : ℕ → Type u) (Y : Type v) [∀ i, MetricSpace (X i)] [MetricSpace Y], Prop

/-- Whole-space approximation convergence as used for compact spaces. -/
def CompactApproxConverges : CompactApproxConvergesType.{u, v} :=
  fun X Y => ∀ ε : ℝ≥0, 0 < ε →
    ∀ᶠ i in Filter.atTop, ∃ f : X i → Y, IsApproximation ε f

def isDenseWithin_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {ε : ℝ≥0} {U N : Set X},
    IsDenseWithin ε U N ↔ ∀ x ∈ U, ∃ y ∈ N, dist x y ≤ (ε : ℝ)

def isDenseWithin_range_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace Y] {ε : ℝ≥0} {U : Set Y} {f : X → Y},
    IsDenseWithin ε U (Set.range f) ↔ ∀ y ∈ U, ∃ x, dist (f x) y ≤ (ε : ℝ)

def distortion_le_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {ε : ℝ≥0} {f : X → Y},
    distortion f ≤ (ε : ℝ≥0∞) ↔ ∀ x x', |dist (f x) (f x') - dist x x'| ≤ (ε : ℝ)

def hasNet_iff_coveringNumber_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] {ε : ℝ≥0} {U : Set X} {k : ℕ},
    HasNet ε U k ↔ Metric.coveringNumber ε U ≤ k

end Specs.Geo05
