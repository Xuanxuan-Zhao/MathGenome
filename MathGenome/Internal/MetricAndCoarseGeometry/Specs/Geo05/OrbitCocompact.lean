import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Actions

open scoped NNReal

namespace Specs.Geo05

universe u v

/-- For each basepoint, compactness of the orbit quotient is equivalent to its orbit
being a net for some finite radius. -/
def isCocompactAction_iff_exists_orbitNet : Prop :=
  ∀ (G : Type u) {X : Type v} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] [IsIsometricSMul G X] (o : X),
    IsCocompactAction G X ↔ ∃ R : ℝ≥0, IsOrbitNet G o R

/-- The orbit quotient is compact exactly when the translates of a compact set cover
the space, as in MathGenome's formulation. -/
def isCocompactAction_iff_compact_translates : Prop :=
  ∀ (G : Type u) (X : Type v) [Group G] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction G X] [IsIsometricSMul G X],
    IsCocompactAction G X ↔ LinearAlgebraicGroups.Geometry.IsCocompactAction G X

end Specs.Geo05
