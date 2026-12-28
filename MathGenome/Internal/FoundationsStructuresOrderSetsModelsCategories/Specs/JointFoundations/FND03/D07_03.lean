import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BinaryCoding

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace Specs.JointFoundations.FND03.Trakhtenbrot
universe u v
variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}

def finiteModelOf (T : L.Theory) : Prop :=
  ∃ (M : Type) (_ : Finite M) (_ : Nonempty M) (_ : L.Structure M), M ⊨ T

def noncompact_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational], ∃ T : L.Theory,
    (∀ S : L.Theory, S ⊆ T → S.Finite → finiteModelOf S) ∧ ¬ finiteModelOf T

def sat (s : Listing L d) (w : Word) : Prop :=
  ∃ p : L.Sentence, sentenceCode_value s p = w ∧ HasFiniteModel p

def valid (s : Listing L d) (w : Word) : Prop :=
  ∃ p : L.Sentence, sentenceCode_value s p = w ∧
    ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M], M ⊨ p

def conclusions (s : Listing L d) : Prop :=
  recursivelyEnumerable_value (sat s) ∧ ¬ machineDecidable_value (sat s) ∧
    ¬ recursivelyEnumerable_value (valid s)

def general_type : Prop :=
  ∀ {L : Language.{u,v}} [L.IsRelational] {d : ℕ} (s : Listing L d),
    L.Relations 2 → conclusions s

def binary_type : Prop :=
  ∀ {L : Language.{u,v}} [L.IsRelational] (s : Listing L 1),
    L.Relations 2 → conclusions s

end Specs.JointFoundations.FND03.Trakhtenbrot
