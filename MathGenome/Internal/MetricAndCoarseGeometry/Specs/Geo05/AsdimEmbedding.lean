import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Asdim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

namespace Specs.Geo05

universe u v

/-- Asymptotic dimension bounds pass from the target of a coarse embedding to its source. -/
def AsdimLEOfCoarseEmbedding : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y} {n : ℕ}, IsCoarseEmbedding f → AsdimLE Y n → AsdimLE X n

end Specs.Geo05
