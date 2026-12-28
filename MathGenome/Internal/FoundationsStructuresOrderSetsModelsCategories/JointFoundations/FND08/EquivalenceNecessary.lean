import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EquivalenceNecessary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EquivalenceSpan
import Batteries.Tactic.OpenPrivate

open CategoryTheory SSet
open scoped Simplicial
open Specs.JointFoundations.FND08 Span
open P202Specs.Topology P202.Topology Function
noncomputable section
universe u
namespace JointFoundations.FND08
namespace Necessary
open private cancel_bij from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy

lemma topCancel {A B C D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : TopologicalWeakEquivalence (f ≫ g))
    (b : TopologicalWeakEquivalence (g ≫ h)) : TopologicalWeakEquivalence f := by
  rw [weak_iff] at a b ⊢
  constructor
  · have c {U V W : TopCat.{u}} (p : U ⟶ V) (q : V ⟶ W) :
        componentMap (p ≫ q).hom = componentMap q.hom ∘ componentMap p.hom :=
      funext fun z => Quotient.inductionOn z fun _ => rfl
    rw [c] at a b
    exact cancel_bij a.1 b.1
  · intro n x
    have ha := a.2 n x
    have hb := b.2 n (f x)
    rw [pi_comp] at ha hb
    exact cancel_bij ha hb

lemma cancel {A B C D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : WeakHomotopyEquivalence (f ≫ g))
    (b : WeakHomotopyEquivalence (g ≫ h)) : WeakHomotopyEquivalence f := by
  apply topCancel (Realization.map f) (Realization.map g) (Realization.map h)
  · rw [← Functor.map_comp]; exact a
  · rw [← Functor.map_comp]; exact b

variable {X Y Z : SSet.{u}}
open EdgeProof SpanProof
set_option backward.isDefEq.respectTransparency false

lemma postComp (x y : X _⦋0⦌) (f : X ⟶ Y) (g : Y ⟶ Z) :
    MapRPost x y f ≫ MapRPost _ _ g = MapRPost x y (f ≫ g) :=
  eq_of_heq (compHEq x y f g _ rfl)

lemma postId (x y : X _⦋0⦌) : WeakHomotopyEquivalence (MapRPost x y (𝟙 X)) := by
  have e : MapRPost x y (𝟙 X) = 𝟙 (MapR x y) := by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨⟨n⟩⟩ := t
    apply raw_inj
    rw [rawPost,Category.comp_id]
    rfl
  rw [e]
  change TopologicalWeakEquivalence (Realization.map (𝟙 (MapR x y)))
  rw [Realization.map_id]
  exact weak_of_homotopic_id _ (TopCat.Homotopy.refl _)

lemma transfer [Quasicategory X] [Quasicategory Y] (f g : X ⟶ Y)
    (e : NaturalEquivalence f g) (x y : X _⦋0⦌) :
    WeakHomotopyEquivalence (MapRPost x y f) ↔ WeakHomotopyEquivalence (MapRPost x y g) := by
  obtain ⟨H,h⟩ := e
  obtain ⟨h₀,h₁,s,_⟩ := spanSimultaneous f g H h
  have w (b : Bool) :
      WeakHomotopyEquivalence (MapRPost x y (Span.transpose H ≫ ev Y b)) ↔
      WeakHomotopyEquivalence (MapRPost x y (Span.transpose H)) := by
    rw [← postComp]
    have v := (spanEvaluations (Y := Y)).2 _ _ (s x) (s y) b
    have t := weakTwoOfThree (MapRPost x y (Span.transpose H)) (MapRPost _ _ (ev Y b))
    exact ⟨t.2.2 v.2,fun a => t.1 a v.2⟩
  rw [← h₀,← h₁]
  exact (w false).trans (w true).symm

end Necessary
open Necessary

theorem equivalenceNecessary : EquivalenceNecessary.{u} := by
  rintro X Y _ _ F ⟨G,h,k⟩
  constructor
  · intro y
    obtain ⟨H,t⟩ := k
    obtain ⟨e,_,i⟩ := t.2.2 y
    let _ : IsIso (edgeClass e) := i
    exact ⟨G.app _ y,⟨asIso (edgeClass e)⟩⟩
  · intro x y
    apply Necessary.cancel (MapRPost x y F) (MapRPost _ _ G) (MapRPost _ _ F)
    · rw [postComp]
      exact (transfer _ _ h x y).mp (postId x y)
    · rw [postComp]
      exact (transfer _ _ k _ _).mpr (postId _ _)

end JointFoundations.FND08
