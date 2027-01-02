import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.LocallyFinite

namespace PC2D1.TOP01.G1_9.Expected
open PC2D1.TOP01.Covers
universe u v

def metric_refinement : Prop :=
  ∀ {X : Type u} {ι : Type v} [MetricSpace X] (U : ι → Set X), OpenCover U →
    ∃ V : X → Set X, OpenCover V ∧ LocallyFinite V ∧ Refines V U ∧
      Refines (fun x => closure (V x)) U

end PC2D1.TOP01.G1_9.Expected
