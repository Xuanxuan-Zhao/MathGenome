import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_02
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.CategoryTheory.Sites.Point.Conservative

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf

namespace Specs.JointFoundations.FND08
universe u v w

def stalkGerms : Prop :=
  ∀ {X : TopCat.{u}} (F : X.Presheaf (Type u)) (x : X),
    IsFiltered (OpenNhds x)ᵒᵖ ∧
    F.stalk x = colimit ((OpenNhds.inclusion x).op ⋙ F) ∧
    (∀ t : F.stalk x, ∃ (U : Opens X) (h : x ∈ U) (s : F.obj (op U)),
      F.germ U x h s = t) ∧
    ∀ (U V : Opens X) (h : x ∈ U) (k : x ∈ V) (s : F.obj (op U)) (t : F.obj (op V)),
      F.germ U x h s = F.germ V x k t ↔
        ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V), F.map i.op s = F.map j.op t

def stalkFiniteLimits : Prop :=
  ∀ {X : TopCat.{u}} (x : X),
    PreservesFiniteLimits (stalkFunctor (Type u) x) ∧
    PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X) (Type u) ⋙
      stalkFunctor (Type u) x)

def stalkPlusBijective : Prop :=
  ∀ {X : TopCat.{u}} (F : X.Presheaf (Type u)) (x : X),
    Function.Bijective ((stalkFunctor (Type u) x).map
      ((Opens.grothendieckTopology X).toPlus F))

def stalkSheafificationBijective : Prop :=
  ∀ {X : TopCat.{u}} (F : X.Presheaf (Type u)) (x : X),
    let J := Opens.grothendieckTopology X
    Function.Bijective ((stalkFunctor (Type u) x).map
      (J.toPlus F ≫ J.toPlus (J.plusObj F)))

def stalkDetection : Prop :=
  ∀ {X : TopCat.{u}} {F G : X.Sheaf (Type u)} (f : F ⟶ G),
    (∀ x : X, Function.Bijective ((stalkFunctor (Type u) x).map f.hom)) →
    (∀ U : Opens X, Function.Bijective (f.hom.app (op U))) ∧ IsIso f

def conservativeDetection : Prop :=
  ∀ {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (P : ObjectProperty (GrothendieckTopology.Point.{w} J)),
    P.IsConservativeFamilyOfPoints ↔
    ∀ {F G : SetSheaves.{w} J} (f : F ⟶ G),
      (∀ p : P.FullSubcategory, Function.Bijective (p.obj.sheafFiber.map f)) → IsIso f

end Specs.JointFoundations.FND08
