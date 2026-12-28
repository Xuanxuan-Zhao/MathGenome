import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.AlgebraicRecovery
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FinitaryClosure

namespace JointFoundations.FND07

universe u
open Order.Ideal

theorem ordinaryIdealCompletion (P : Type u) [PartialOrder P] :
    IsAlgebraicDcpo (OrderIdeal P) ∧
    (∀ D : Set (OrderIdeal P), Dir D →
      ∃ I : OrderIdeal P, IsJoin D I ∧ ∀ x : P, x ∈ I ↔ ∃ J ∈ D, x ∈ J) ∧
    (∀ I : OrderIdeal P, OrderCompact I ↔ ∃ p : P, I = principal p) ∧
    (∃ e : P ↪o OrderIdeal P, ∀ p, e p = principal p) :=
  ⟨idealAlgebraic P, idealDirectedUnion, idealCompactIffPrincipal, principalIdealEmbedding P⟩

theorem algebraicDcpoRepresentation {A : Type u} [PartialOrder A] (h : IsAlgebraicDcpo A) :
    IsContinuousDcpo A ∧
    ∃ e : A ≃o OrderIdeal {k : A // OrderCompact k},
      (∀ x k, k ∈ e x ↔ k.val ≤ x) ∧
      ∀ I : OrderIdeal {k : A // OrderCompact k},
        IsJoin (Subtype.val '' (I : Set {k : A // OrderCompact k})) (e.symm I) :=
  ⟨continuousOfAlgebraic h, algebraicIdealIso h⟩

theorem algebraicClosedSets {X : Type u} (c : ClosureOperator (Set X))
    (hp : ∀ D : Set (Set X), Dir D → c (⋃₀ D) = ⋃₀ (c '' D)) :
    (∀ S : Set c.Closeds, IsJoin S (sSup S) ∧ IsMeet S (sInf S)) ∧
    IsAlgebraicDcpo c.Closeds ∧
    (∀ C : c.Closeds, OrderCompact C ↔ ∃ F : Set X, F.Finite ∧ c F = C.val) :=
  by
    obtain ⟨_, compact, alg⟩ := finitaryClosure c hp
    exact ⟨fun S => ⟨isLUB_sSup S, isGLB_sInf S⟩, alg, compact⟩

end JointFoundations.FND07
