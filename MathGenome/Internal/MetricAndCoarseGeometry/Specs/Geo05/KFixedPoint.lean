import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! The fixed-point clauses of C04.03. -/

set_option autoImplicit false

namespace Geo05.FixedPointSpec

universe u v

/-- An isometric group action with a bounded orbit on a complete CAT(0) space
has a common fixed point. -/
def exists_fixedPoint_of_boundedOrbit : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X]
    {G : Type v} [Group G] [MulAction G X] [IsIsometricSMul G X],
    ComparisonSpec.cat 0 X →
      (∃ x : X, Bornology.IsBounded (MulAction.orbit G x)) →
        ∃ p : X, ∀ g : G, g • p = p

/-- Every isometric action of a finite group on a nonempty complete CAT(0) space
has a common fixed point. -/
def exists_fixedPoint_of_finiteGroup : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X]
    {G : Type v} [Group G] [MulAction G X] [IsIsometricSMul G X] [Nonempty X] [Finite G],
    ComparisonSpec.cat 0 X → ∃ p : X, ∀ g : G, g • p = p

end Geo05.FixedPointSpec
