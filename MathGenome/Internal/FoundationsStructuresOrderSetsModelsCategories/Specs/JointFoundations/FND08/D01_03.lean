import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.NerveRecovery
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe v u

def OrdinaryNerves : Prop :=
  (∀ (A : Type u) [Category.{v} A] (n : ℕ) (i : Fin (n+1)),
    0 < i → i < Fin.last n → ∀ f : (Λ[n,i] : SSet) ⟶ Nerve A,
      ∃! g : Δ[n] ⟶ Nerve A, Λ[n,i].ι ≫ g = f) ∧
  NerveRecovery.{u} ∧
  (∀ (A B : Type u) [Category.{v} A] [Category.{v} B],
    Function.Bijective (NerveMap (A := A) (B := B))) ∧
  (∀ (A : Type u) [Category.{v} A],
    KanComplex (Nerve A) ↔ ∀ ⦃x y : A⦄ (f : x ⟶ y), IsIso f)

end Specs.JointFoundations.FND08
