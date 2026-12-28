import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

structure EdgeComposition (X : SSet.{u}) where
  mul : ∀ {a b c : X _⦋0⦌}, Edge a b → Edge b c → Edge a c
  triangle : ∀ {a b c : X _⦋0⦌} (f : Edge a b) (g : Edge b c),
    Nonempty (Edge.CompStruct f g (mul f g))
  left : ∀ {a b : X _⦋0⦌} (f : Edge a b), mul (Edge.id a) f = f
  right : ∀ {a b : X _⦋0⦌} (f : Edge a b), mul f (Edge.id b) = f
  assoc : ∀ {a b c d : X _⦋0⦌} (f : Edge a b) (g : Edge b c) (h : Edge c d),
    mul (mul f g) h = mul f (mul g h)

def EdgeComposition.cat {X : SSet.{u}} (m : EdgeComposition X) : SmallCategory (X _⦋0⦌) where
  Hom := Edge
  id := Edge.id
  comp := m.mul
  id_comp := m.left
  comp_id := m.right
  assoc := m.assoc

def NerveRecovery : Prop :=
  ∀ X : SSet.{u}, (∀ (n : ℕ) (i : Fin (n+1)), 0 < i → i < Fin.last n →
    ∀ f : (Λ[n,i] : SSet) ⟶ X, ∃! g : Δ[n] ⟶ X, Λ[n,i].ι ≫ g = f) →
  ∃ m : EdgeComposition X, letI := m.cat
  ∃ e : X ≅ Nerve (X _⦋0⦌),
    (∀ a : X _⦋0⦌, e.hom.app _ a = ComposableArrows.mk₀ a) ∧
    (∀ {a b : X _⦋0⦌} (f : Edge a b), e.hom.app _ f.edge =
      ComposableArrows.mk₁ (C := X _⦋0⦌) (X₀ := a) (X₁ := b) f)

end Specs.JointFoundations.FND08
