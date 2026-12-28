import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteLogic

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def ballStructure (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] (x : M) (r : ℕ) :
    L.Substructure M where
  carrier := gaifmanBall_value L x r
  fun_mem := fun {_} f => isEmptyElim f

def basicLocalSentence_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (r k : ℕ) (ψ : TupleFormula L 1), ∃ σ : L.Sentence,
    ∀ (M : Type w) [L.Structure M] [Finite M] [Nonempty M],
      M ⊨ σ ↔ ∃ a : Fin k → M,
        (∀ i j, i < j → a j ∉ gaifmanBall_value L (a i) (2*r)) ∧
        ∀ i, ∃ x : ballStructure L (a i) r, x.val = a i ∧ ψ.Realize (fun _ => x)

end Specs.JointFoundations.FND03
