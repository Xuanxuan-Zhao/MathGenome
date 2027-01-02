import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b2

namespace PC2D1.FND06.D01_09b4
open Iteration PadCompression
universe u

def expected : Prop :=
  ∀ (t : OmegaTree.{u+1}), t.Nice → t.Marked → t.M 0 = D01_09b1.V.{u} →
    ∃ (p : Branch t) (h : Laws p), WellFounded (diagram p h).edge

end PC2D1.FND06.D01_09b4
