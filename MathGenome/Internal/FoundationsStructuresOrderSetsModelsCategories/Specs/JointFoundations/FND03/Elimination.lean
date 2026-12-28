import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w

namespace Specs.JointFoundations.FND03

def EliminatesQuantifiers_type := ∀ {L : Language.{u,v}}, L.Theory → Prop

def EliminatesQuantifiers_value : EliminatesQuantifiers_type.{u,v} :=
  fun {L} T => ∀ (n : ℕ) (p : TupleFormula L n),
    ∃ q : TupleFormula L n, q.IsQF ∧ (p ⇔[T] q)

def atomicDiagram_type := ∀ {L : Language.{u,v}}, (M : Type w) → [L.Structure M] → [Nonempty M] → L[[M]].Theory

def atomicDiagram_value : atomicDiagram_type.{u,v,w} :=
  fun {L} M _ _ => {p | p ∈ L.elementaryDiagram M ∧
    (p.IsAtomic ∨ ∃ q : L[[M]].Sentence, q.IsAtomic ∧ p = q.not)}

def ModelComplete_type := ∀ {L : Language.{u,v}}, L.Theory → Prop

def ModelComplete_value : ModelComplete_type.{u,v} :=
  fun {L} T => ∀ (M N : Theory.ModelType.{u,v,max u v w} T) (f : M ↪[L] N)
    (n : ℕ) (p : TupleFormula L n) (x : Fin n → M),
      p.Realize (f ∘ x) ↔ p.Realize x

universe a b

def ModelComplete_realize_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, ModelComplete_value.{u,v,w} T →
    ∀ (M : Theory.ModelType.{u,v,a} T) (N : Theory.ModelType.{u,v,b} T)
      (f : M ↪[L] N) (n : ℕ) (p : TupleFormula L n) (x : Fin n → M),
        p.Realize (f ∘ x) ↔ p.Realize x

def ModelCompanion_type := ∀ {L : Language.{u,v}}, L.Theory → L.Theory → Prop

def ModelCompanion_value : ModelCompanion_type.{u,v} :=
  fun {L} T S => ModelComplete_value.{u,v,max u v w} S ∧
    (∀ M : Theory.ModelType.{u,v,max u v w} T,
      ∃ N : Theory.ModelType.{u,v,max u v w} S, Nonempty (M ↪[L] N)) ∧
    (∀ N : Theory.ModelType.{u,v,max u v w} S,
      ∃ M : Theory.ModelType.{u,v,max u v w} T, Nonempty (N ↪[L] M))

def ModelCompletion_type := ∀ {L : Language.{u,v}}, L.Theory → L.Theory → Prop

def ModelCompletion_value : ModelCompletion_type.{u,v} :=
  fun {L} T S => T ⊆ S ∧ ModelComplete_value.{u,v,max u v w} S ∧
    (∀ M : Theory.ModelType.{u,v,max u v w} T,
      ∃ N : Theory.ModelType.{u,v,max u v w} S, Nonempty (M ↪[L] N)) ∧
    ∀ M : Theory.ModelType.{u,v,max u v w} T,
      Complete ((lhomWithConstants L M).onTheory S ∪ atomicDiagram_value (L := L) M)

def modelCompanion_of_completion_type : Prop :=
  ∀ {L : Language.{u,v}} {T S : L.Theory},
    ModelCompletion_value.{u,v,w} T S → ModelCompanion_value.{u,v,w} T S

end Specs.JointFoundations.FND03
