import Mathlib.Order.Minimal
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation

namespace Specs.Geo05

universe u

abbrev IsSeparatedType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → Set X → Prop

/-- Distinct points of the set are at distance at least the given radius. -/
def IsSeparated : IsSeparatedType.{u} :=
  fun r V => V.Pairwise (fun x y => r ≤ dist x y)

abbrev IsMaximalSeparatedType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → Set X → Prop

/-- Inclusion maximality among the separated subsets of the ambient space. -/
def IsMaximalSeparated : IsMaximalSeparatedType.{u} :=
  fun r V => Maximal (IsSeparated r) V

def exists_maximalSeparated : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ}, 0 < r →
    ∃ V : Set X, IsMaximalSeparated r V

def maximalSeparated_exists_dist_lt : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ} {V : Set X},
    0 < r → IsMaximalSeparated r V →
    ∀ ⦃x⦄, x ∉ V → ∃ v ∈ V, dist x v < r

def maximalSeparated_isNet : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ} {V : Set X},
    ∀ hr : 0 < r, IsMaximalSeparated r V → IsNet ⟨r, hr.le⟩ Set.univ V

end Specs.Geo05
