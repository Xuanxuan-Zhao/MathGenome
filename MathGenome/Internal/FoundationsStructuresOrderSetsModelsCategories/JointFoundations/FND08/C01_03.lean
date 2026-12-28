import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_03
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

open CategoryTheory
namespace JointFoundations.FND08

universe v u v' u'

theorem hasQuasiInverse_iff :
    ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (F : A ⥤ B),
      HasQuasiInverse F ↔ IsFull F ∧ IsFaithful F ∧ IsEssSurj F := by
  intro A _ B _ F
  constructor
  · rintro ⟨⟨G, η, ε⟩⟩
    -- Transfer faithfulness from each identity along its natural isomorphism.
    have : G.Faithful := Functor.Faithful.of_comp_iso ε
    exact ⟨Functor.Full.of_comp_faithful_iso η.symm,
      Functor.Faithful.of_comp_iso η.symm, ⟨fun Y => ⟨G.obj Y, ⟨ε.app Y⟩⟩⟩⟩
  · rintro ⟨full, faithful, ess⟩
    have : F.IsEquivalence := ⟨faithful, full, ess⟩
    -- The inverse uses objPreimage and objObjPreimageIso at each target object.
    exact ⟨⟨F.asEquivalence.inverse, F.asEquivalence.unitIso, F.asEquivalence.counitIso⟩⟩

theorem fullyFaithful_reflects_iso :
    ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (F : A ⥤ B),
      IsFull F → IsFaithful F → ∀ {X Y : A} (f : X ⟶ Y), IsIso (F.map f) → IsIso f := by
  intro A _ B _ F full faithful X Y f hf
  exact isIso_of_reflects_iso f F

end JointFoundations.FND08
