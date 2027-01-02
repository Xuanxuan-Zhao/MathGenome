import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakLimits

namespace PC2D1.FND06.C06_06
open JointFoundations.FND02 FirstOrder.Language WeakTheory WeakCodes
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

/-- Pull a set of paths back to plays by taking the trace of the play on T. -/
def winsTest {α : Type} (t A x : α) : Form α :=
  Core.bex A (traceOf (some t) (some x) v0)

/-- B is the body in node-trace coding. Include existence as well as
determinacy for every Borel subset of that body. -/
def sentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ ((settings v2 v1 v0).imp
    (Core.exist (body v3 v2 v1 v0) ⊓
      Core.univ ((body v3 v2 v1 v0).imp
        (Core.univ ((borel v4 v2 v1 v0).imp
          (determined v4 v3 v2 (winsTest (some v2) v1 v0)))))))))

namespace Expected
def result : Prop := provable sentence
end Expected
end PC2D1.FND06.C06_06
