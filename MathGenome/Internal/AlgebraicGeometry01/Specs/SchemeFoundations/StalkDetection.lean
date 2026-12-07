import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Limits

/-! Independent statements for GEO-01, Lemma 2.3. -/

universe u w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace SchemeFoundations.StalkDetection.Specs

section Concrete

variable {C : Type w} [Category.{u} C] [HasColimits.{u} C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
  {X : TopCat.{u}}

/-- The germ map from sections on neighborhoods in `B` is surjective, and its
fibers are exactly the equivalence classes of agreement after restriction
to a common neighborhood in `B`. -/
def GermPresentation (F : X.Presheaf C) (x : X) (B : Set (Opens X)) : Prop :=
  (∀ a : ToType (F.stalk x), ∃ (U : Opens X) (hx : x ∈ U) (_ : U ∈ B)
    (s : ToType (F.obj (op U))), F.germ U x hx s = a) ∧
  (∀ (U V : Opens X) (hxU : x ∈ U) (hxV : x ∈ V)
    (s : ToType (F.obj (op U))) (t : ToType (F.obj (op V))),
    F.germ U x hxU s = F.germ V x hxV t ↔
      ∃ (W : Opens X) (_ : x ∈ W) (_ : W ∈ B) (i : W ⟶ U) (j : W ⟶ V),
        F.map i.op s = F.map j.op t)

/-- All open neighborhoods, or just the members of any given basis, compute the stalk. -/
def StalksByGerms (F : X.Presheaf C) : Prop :=
  ∀ x : X, GermPresentation F x Set.univ ∧
    ∀ B : Set (Opens X), Opens.IsBasis B → GermPresentation F x B

/-- Agreement at every point of the domain of two sections implies their equality. -/
def SectionsDeterminedByGerms (F : X.Sheaf C) : Prop :=
  ∀ (U : Opens X) (s t : ToType (F.presheaf.obj (op U))),
    (∀ (x : X) (hx : x ∈ U), F.presheaf.germ U x hx s = F.presheaf.germ U x hx t) → s = t

end Concrete

section FixedCoefficients

def CommRingStalksByGerms : Prop :=
  ∀ {X : TopCat.{u}} (F : X.Presheaf CommRingCat.{u}), StalksByGerms F

def CommRingSectionsDeterminedByGerms : Prop :=
  ∀ {X : TopCat.{u}} (F : X.Sheaf CommRingCat.{u}), SectionsDeterminedByGerms F

def CommRingIsoDetectedOnStalks : Prop :=
  ∀ {X : TopCat.{u}} {F G : X.Sheaf CommRingCat.{u}} (f : F ⟶ G),
    IsIso f ↔ ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.hom)

def ModuleStalksByGerms : Prop :=
  ∀ {X : TopCat.{u}} (A : Type u) [CommRing A] (F : X.Presheaf (ModuleCat.{u} A)),
    StalksByGerms F

def ModuleSectionsDeterminedByGerms : Prop :=
  ∀ {X : TopCat.{u}} (A : Type u) [CommRing A] (F : X.Sheaf (ModuleCat.{u} A)),
    SectionsDeterminedByGerms F

def ModuleIsoDetectedOnStalks : Prop :=
  ∀ {X : TopCat.{u}} (A : Type u) [CommRing A] {F G : X.Sheaf (ModuleCat.{u} A)} (f : F ⟶ G),
    IsIso f ↔ ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat A) x).map f.hom)

end FixedCoefficients

section RingedSpace

variable {X : TopCat.{u}}

/-- Mathlib models modules over a commutative ring sheaf by forgetting commutativity
in the coefficient sheaf. The scalar ring of each stalk is still the commutative stalk. -/
abbrev asRingSheaf (O : X.Sheaf CommRingCat.{u}) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  ⟨O.presheaf ⋙ forget₂ CommRingCat RingCat,
    GrothendieckTopology.HasSheafCompose.isSheaf _ O.property⟩

variable (O : X.Sheaf CommRingCat.{u})

noncomputable abbrev moduleStalk (M : PresheafOfModules.{u} (O.presheaf ⋙ forget₂ CommRingCat RingCat))
    (x : X) : AddCommGrpCat.{u} :=
  TopCat.Presheaf.stalk (X := X) M.presheaf x

private noncomputable abbrev stalkModule (M : PresheafOfModules.{u} (O.presheaf ⋙ forget₂ CommRingCat RingCat))
    (x : X) : Module (O.presheaf.stalk x) (moduleStalk O M x) :=
  inferInstanceAs (Module (O.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (X := X) M.presheaf x))

def RingedStalksByGerms : Prop :=
  ∀ {X : TopCat.{u}} (O : X.Sheaf CommRingCat.{u})
    (M : PresheafOfModules.{u} (O.presheaf ⋙ forget₂ CommRingCat RingCat)),
    StalksByGerms M.presheaf

def RingedSectionsDeterminedByGerms : Prop :=
  ∀ {X : TopCat.{u}} (O : X.Sheaf CommRingCat.{u})
    (M : SheafOfModules.{u} (asRingSheaf O)),
    SectionsDeterminedByGerms ((SheafOfModules.toSheaf (asRingSheaf O)).obj M)

def RingedGermSmul : Prop :=
  ∀ {X : TopCat.{u}} (O : X.Sheaf CommRingCat.{u})
    (M : PresheafOfModules.{u} (O.presheaf ⋙ forget₂ CommRingCat RingCat))
    (x : X) (U : Opens X) (hx : x ∈ U) (a : O.presheaf.obj (op U)) (m : M.obj (op U)),
    TopCat.Presheaf.germ M.presheaf U x hx (a • m) =
      O.presheaf.germ U x hx a • TopCat.Presheaf.germ M.presheaf U x hx m

def RingedStalkMapLinear : Prop :=
  ∀ {X : TopCat.{u}} (O : X.Sheaf CommRingCat.{u})
    {M N : SheafOfModules.{u} (asRingSheaf O)} (f : M ⟶ N)
    (x : X) (a : O.presheaf.stalk x) (m : moduleStalk O M.val x),
    let fₓ : moduleStalk O M.val x ⟶
        moduleStalk O N.val x := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      (((SheafOfModules.toSheaf (asRingSheaf O)).map f).hom)
    letI := stalkModule O M.val x
    letI := stalkModule O N.val x
    fₓ (a • m) = a • fₓ m

/-- The linear equivalence on each stalk must induce the stalk map of the given morphism. -/
def RingedIsoDetectedOnStalks : Prop :=
  ∀ {X : TopCat.{u}} (O : X.Sheaf CommRingCat.{u})
    {M N : SheafOfModules.{u} (asRingSheaf O)} (f : M ⟶ N),
    IsIso f ↔ ∀ x : X,
      letI := stalkModule O M.val x
      letI := stalkModule O N.val x
      ∃ e : moduleStalk O M.val x ≃ₗ[O.presheaf.stalk x] moduleStalk O N.val x,
        ∀ m, e m = (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (((SheafOfModules.toSheaf (asRingSheaf O)).map f).hom) m

end RingedSpace

end SchemeFoundations.StalkDetection.Specs
