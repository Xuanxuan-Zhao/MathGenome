import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Models
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Complexes
import Mathlib.Algebra.Category.ModuleCat.Abelian

open CategoryTheory HomotopicalAlgebra DerivedFormalization

namespace Specs.JointFoundations.FND08

universe u

/-- D03-02. The two functorial weak factorization systems in Axioms
and the fibrancy assertion use the same three classes. -/
def projectiveModelType : Prop :=
  ∀ (S : Type u) [Ring S],
    let C := CochainComplex (ModuleCat.{u} S) ℤ
    let W : MorphismProperty C := fun _ _ f => IsQuasiIsomorphism f
    let P : MorphismProperty C := fun _ _ f => ∀ n : ℤ, Function.Surjective (f.f n)
    let L := (P ⊓ W).llp
    Models.Axioms.{u,u,u+1} C W L P ∧
    ∃ m : FunctorialModelCategory C,
      letI := m
      weakEquivalences C = W ∧ fibrations C = P ∧ cofibrations C = L ∧
      ∀ X : C, IsFibrant X

end Specs.JointFoundations.FND08
