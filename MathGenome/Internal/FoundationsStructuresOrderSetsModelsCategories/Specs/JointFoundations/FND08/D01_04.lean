import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EdgeCategory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe v u

/-- The constant simplices give the degreewise bijections from the discrete
hom set. The object and arrow bijections below identify the categories strictly. -/
def NerveMappingSpaces : Prop :=
  ∀ (A : Type u) [Category.{v} A],
    (∀ (x y : (nerve A) _⦋0⦌) (n : ℕ),
      Function.Bijective (fun a : (MapR x y) _⦋0⦌ =>
        (MapR x y).map (toPoint ⦋n⦌).op a)) ∧
    Function.Bijective (fun x : A => vertex (X := nerve A) (nerveEquiv.symm x)) ∧
    (∀ x y : A, Function.Bijective (fun f : x ⟶ y => edgeClass (nerve.edgeMk f))) ∧
    (∀ x : A, edgeClass (nerve.edgeMk (𝟙 x)) = 𝟙 _) ∧
    (∀ {x y z : A} (f : x ⟶ y) (g : y ⟶ z),
      edgeClass (nerve.edgeMk (f ≫ g)) =
        edgeClass (nerve.edgeMk f) ≫ edgeClass (nerve.edgeMk g))

def HomotopyCategories : Prop :=
  (∀ {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌), KanComplex (MapR x y)) ∧
  EdgeResult.{u} ∧ NerveMappingSpaces.{v,u}

end Specs.JointFoundations.FND08
