import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Extraction
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language Cardinal
universe u v w z i j
namespace Specs.JointFoundations.FND03

/-- The original structure and the target reduct need not inhabit the same universe.
Increasing types are compared by realization of every parameter-free formula. -/
def stretchSkeleton_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsComplete →
    ∀ (P : Type z) [L.Structure P] [P ⊨ T] [Infinite P]
      {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
      {I : Type i} [LinearOrder I] [Infinite I] (s : I → M),
    IsIndiscernibleOver_value L ∅ (fun i (_ : Unit) => s i) →
    ∀ (J : Type j) [LinearOrder J] [Infinite J],
    Countable (L.sum L.skolem₁).Symbols ∧
    ∃ (N : Type (max u v w j)) (_ : (L.sum L.skolem₁).Structure N) (_ : Nonempty N)
      (r : J → N),
      IsIndiscernibleOver_value (L.sum L.skolem₁) ∅ (fun j (_ : Unit) => r j) ∧
      (Function.Injective s → Function.Injective r) ∧
      ((∀ a b, s a = s b) → ∀ a b, r a = r b) ∧
      let ι : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
      letI := ι.reduct N
      let H := Substructure.closure (L.sum L.skolem₁) (Set.range r)
      N ⊨ T ∧
      (∀ (n : ℕ) (x : Fin n → I) (y : Fin n → J), StrictMono x → StrictMono y →
        ∀ φ : L.Formula (Fin n), φ.Realize (r ∘ y) ↔ φ.Realize (s ∘ x)) ∧
      (∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → N),
        φ.ex.Realize default x →
        φ.Realize default (Fin.snoc x (Structure.funMap
          ((LHom.sumInr : L.skolem₁ →ᴸ L.sum L.skolem₁).onFunction φ) x))) ∧
      (ι.substructureReduct H).IsElementary ∧
      #H = max ℵ₀ #(Set.range r) ∧
      (Function.Injective r → #H = lift.{max u v w} #J) ∧
      ((∀ a b, r a = r b) → #H = ℵ₀)

end Specs.JointFoundations.FND03
