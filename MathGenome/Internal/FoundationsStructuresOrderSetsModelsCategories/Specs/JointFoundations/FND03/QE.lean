import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Elimination

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure JointFoundations.FND03
universe u v w a b

namespace JointFoundations.FND03

def SameQF {L : Language.{u,v}} {n : ℕ} {M : Type a} {N : Type b}
    [L.Structure M] [L.Structure N] (x : Fin n → M) (y : Fin n → N) : Prop :=
  ∀ p : TupleFormula L n, p.IsQF → (p.Realize x ↔ p.Realize y)

def IsLiteral {L : Language.{u,v}} {n : ℕ} (p : TupleFormula L n) : Prop :=
  p.IsAtomic ∨ ∃ q : TupleFormula L n, q.IsAtomic ∧ p = q.not

end JointFoundations.FND03

namespace Specs.JointFoundations.FND03
variable {L : Language.{u,v}}

def qeOfTypes_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory},
    (∀ (M N : Theory.ModelType.{u,v,max u v} T) (n : ℕ)
      (x : Fin n → M) (y : Fin n → N), SameQF (L := L) x y →
      ∀ p : TupleFormula L n, p.Realize x ↔ p.Realize y) →
    EliminatesQuantifiers_value T

def qeOfLiterals_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory},
    (∀ (M N : Theory.ModelType.{u,v,max u v} T) (n : ℕ)
      (x : Fin n → M) (y : Fin n → N), SameQF (L := L) x y →
      ∀ s : List (TupleFormula L (n+1)), (∀ p ∈ s, IsLiteral p) →
      ((∃ z : M, ∀ p ∈ s, p.Realize (Fin.snoc x z)) ↔
       (∃ z : N, ∀ p ∈ s, p.Realize (Fin.snoc y z)))) →
    EliminatesQuantifiers_value T

def generatedIso_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type a} {N : Type b} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] {n : ℕ} (x : Fin n → M) (y : Fin n → N),
    SameQF (L := L) x y →
    let A := Substructure.closure L (Set.range x)
    let B := Substructure.closure L (Set.range y)
    (Nonempty (L.Term (Fin n)) → Nonempty A ∧ Nonempty B ∧
      ∃ e : A ≃[L] B, ∀ i, (e ⟨x i, Substructure.subset_closure (Set.mem_range_self i)⟩ : N) = y i) ∧
    (IsEmpty (L.Term (Fin n)) → n = 0 ∧ IsEmpty A ∧ IsEmpty B ∧
      ∀ R : L.Relations 0, RelMap R (Fin.elim0 : Fin 0 → M) ↔ RelMap R (Fin.elim0 : Fin 0 → N))

def modelCompleteOfQE_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, EliminatesQuantifiers_value T →
    ModelComplete_value.{u,v,w} T
end Specs.JointFoundations.FND03
