import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PadCompression

namespace PC2D1.FND06.D01_09b2
open Iteration PadCompression
universe u

open JointFoundations.FND02

/-- External form for a well-founded root which contains all its small sets.
The well-foundedness and closure of subsequent stages are consequences. -/
def generalExpected : Prop :=
  ∀ (t : OmegaTree.{u}), t.Nice → t.Marked →
    SetTheory.models (t.M 0).r Core.ZFC → WellFounded (t.M 0).r →
    D01_09b1.SmallSets (t.M 0) → ¬ ∃ ξ, Descends t ξ

/-- Descent is tested on every nonempty route, including those ending
at nodes outside all cofinal branches. Identity pads are allowed. -/
def expected : Prop :=
  ∀ (t : OmegaTree.{u+1}), t.Nice → t.Marked → t.M 0 = D01_09b1.V.{u} →
    ¬ ∃ ξ, Descends t ξ

end PC2D1.FND06.D01_09b2
