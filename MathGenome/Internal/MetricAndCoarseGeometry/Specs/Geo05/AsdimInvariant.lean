import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Asdim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

namespace Specs.Geo05

universe u v

/-- Coarse equivalences preserve the extended asymptotic dimension. -/
def AsdimEqOfCoarseEquivalence : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y}, IsCoarseEquivalence f → asdim X = asdim Y

end Specs.Geo05
