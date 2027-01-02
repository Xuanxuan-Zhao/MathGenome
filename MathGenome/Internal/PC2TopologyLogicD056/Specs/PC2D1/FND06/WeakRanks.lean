import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakTheory

namespace PC2D1.FND06.WeakRanks
open JointFoundations.FND02 WeakTheory FirstOrder.Language
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

def productSentence : L.Sentence :=
  Core.univ (Core.univ (Core.exist (Core.exactSet (Core.productEntry v3 v2 v0) v0)))

/-- All parameters remain free until closeInput. The first set can itself
be a product of index sets. The relation is stored as a set of pairs. -/
def relationSentence {n : ℕ} (p : BinaryForm (Fin n)) : L.Sentence :=
  Core.closeInput (Core.univ (Core.exist (Core.exactSet
    (Core.bex v3 (Core.bex v3 (Core.pair v1 v0 v2 ⊓
      Core.applyReplacement p v1 v0 (fun j => some (some (some (some (some (some j)))))))) )
    v0)))

/-- Select on precisely the nonempty rows of R in A × B. -/
def choiceSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.exist (
    Core.exactSet (Core.mem v0 v4 ⊓ Core.bex v3 (Core.eval v3 v1 v0)) v0 ⊓
    Core.exist (Core.functionGraph v0 v1 ⊓ Core.ball v1
      (Core.bex v4 (Core.eval v2 v1 v0 ⊓ Core.eval v4 v1 v0)))))))

def stringsSentence : L.Sentence :=
  Core.univ (Core.univ ((omega v1).imp (Core.exist
    (Core.exactSet (Core.bex v3 (sequence v3 v0 v1)) v0))))

def labelling {α : Type} (T f : α) : Form α :=
  Core.functionGraph f T ⊓
  Core.ball T (Core.exist (Core.eval (some (some f)) v1 v0 ⊓ Core.ordinal v0 ⊓
    Core.ball (some (some T)) ((step v2 v0).imp
      (Core.bex v1 (Core.eval (some (some (some (some f)))) v1 v0)))))

def ranksSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ ((omega v2 ⊓ tree v2 v1 v0 ⊓
    (Core.exist (play v3 v2 v1 v0)).not).imp (Core.exist (labelling v1 v0)))))

namespace Expected
def products : Prop := provable productSentence
def relations : Prop := ∀ {n : ℕ} (p : BinaryForm (Fin n)), provable (relationSentence p)
def choice : Prop := provable choiceSentence
def strings : Prop := provable stringsSentence
def ranks : Prop := provable ranksSentence
end Expected
end PC2D1.FND06.WeakRanks
