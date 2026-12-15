import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed

namespace Specs.Geo05

universe u v

/-- The converse direction of C02.02, for a convergent sequence of pointed proper spaces. -/
def uniformLocalCovering_of_pointedApproxConverges : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y),
    PointedApproxConverges X Y o p → UniformLocalCovering X o

end Specs.Geo05
