import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AclLaws

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def uniformFiniteSides_type : Prop := ∀ {L : Language.{u,v}} {M : Type w}
    [L.Structure M] [Nonempty M] {n k : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → M},
    StronglyMinimal_value δ c → ∀ ψ : TupleFormula L (k+1), ∃ m : ℕ, ∀ d : Fin k → M,
    let D := unarySolutions δ c
    let S := unarySolutions ψ d
    ((D ∩ S).Finite → ∃ t : Fin m → M, D ∩ S ⊆ Set.range t) ∧
    ((D \ S).Finite → ∃ t : Fin m → M, D \ S ⊆ Set.range t)

def definableCofinite_type : Prop := ∀ {L : Language.{u,v}} {M : Type w}
    [L.Structure M] [Nonempty M] {n k : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → M},
    StronglyMinimal_value δ c → ∀ ψ : TupleFormula L (k+1),
    ∃ χ : L.Formula (Fin n ⊕ Fin k), ∀ d : Fin k → M,
      χ.Realize (Sum.elim c d) ↔ (unarySolutions δ c \ unarySolutions ψ d).Finite

def aclPregeometry_type : Prop := ∀ {L : Language.{u,v}} {M : Type w}
    [L.Structure M] [Nonempty M] {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → M},
    StronglyMinimal_value δ c → ∀ C : Set M, Set.range c ⊆ C →
    let D := unarySolutions δ c
    let cl := fun X : Set M => acl_value L (X ∪ C) ∩ D
    (∀ X, cl X ⊆ D) ∧ (∀ X, X ⊆ D → X ⊆ cl X) ∧ Monotone cl ∧
    (∀ X, cl (cl X) = cl X) ∧
    (∀ X x, x ∈ cl X ↔ ∃ Y : Set M, Y.Finite ∧ Y ⊆ X ∧ x ∈ cl Y) ∧
    (∀ X a b, b ∈ D → a ∈ cl (insert b X) → a ∉ cl X → b ∈ cl (insert a X))

end Specs.JointFoundations.FND03
