import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_03
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact

namespace JointFoundations.FND03.Sorted
open Filter
universe i w

/-- Coordinate truth condition for d*(ξ,x*) < ε* for every standard ε > 0.
The two diagonal parameters are represented by constant families. -/
def NearStandardAt {I : Type i} (U : Ultrafilter I) {X : Type w} [MetricSpace X]
    (ξ : Star U X) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U.toFilter, dist (rep U.toFilter ξ j) x < ε

end JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted
namespace Specs.JointFoundations.FND03.Sorted
universe i w

def nearStandardAt_unique_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I) {X : Type w} [MetricSpace X]
    (ξ : Star U X) (x y : X), NearStandardAt U ξ x → NearStandardAt U ξ y → x = y

def compact_iff_nearStandard_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ∀ {X : Type w} [MetricSpace X] [Nonempty X],
      IsCompact (Set.univ : Set X) ↔ ∀ ξ : Star U X, ∃ x : X, NearStandardAt U ξ x

end Specs.JointFoundations.FND03.Sorted
