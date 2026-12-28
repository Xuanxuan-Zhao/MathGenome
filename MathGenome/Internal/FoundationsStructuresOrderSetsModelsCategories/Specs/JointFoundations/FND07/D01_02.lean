import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FinitaryClosure

open scoped JointFoundations.FND07
namespace Specs.JointFoundations.FND07

universe u
open Order.Ideal

def ordinaryIdealCompletionType : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    IsAlgebraicDcpo (OrderIdeal P) ∧
    (∀ D : Set (OrderIdeal P), Dir D →
      ∃ I : OrderIdeal P, IsJoin D I ∧ ∀ x : P, x ∈ I ↔ ∃ J ∈ D, x ∈ J) ∧
    (∀ I : OrderIdeal P, OrderCompact I ↔ ∃ p : P, I = principal p) ∧
    (∃ e : P ↪o OrderIdeal P, ∀ p, e p = principal p)

def algebraicDcpoRepresentationType : Prop :=
  ∀ {A : Type u} [PartialOrder A] (_h : IsAlgebraicDcpo A),
    IsContinuousDcpo A ∧
    ∃ e : A ≃o OrderIdeal {k : A // OrderCompact k},
      (∀ x k, k ∈ e x ↔ k.val ≤ x) ∧
      ∀ I : OrderIdeal {k : A // OrderCompact k},
        IsJoin (Subtype.val '' (I : Set {k : A // OrderCompact k})) (e.symm I)

def algebraicClosedSetsType : Prop :=
  ∀ {X : Type u} (c : ClosureOperator (Set X))
    (_hp : ∀ D : Set (Set X), Dir D → c (⋃₀ D) = ⋃₀ (c '' D)),
    (∀ S : Set c.Closeds, IsJoin S (sSup S) ∧ IsMeet S (sInf S)) ∧
    IsAlgebraicDcpo c.Closeds ∧
    (∀ C : c.Closeds, OrderCompact C ↔ ∃ F : Set X, F.Finite ∧ c F = C.val)

end Specs.JointFoundations.FND07
