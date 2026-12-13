import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic

open AlgebraicGeometry CategoryTheory
universe v u
noncomputable section
namespace GeoVolumeTwo.Etale

abbrev Site (X : Scheme.{u}) : Type (u+1) :=
  X.Etale

abbrev topology (X : Scheme.{u}) : GrothendieckTopology (Site X) :=
  X.smallEtaleTopology

/-- Absolute geometric points for arbitrary schemes. -/
abbrev Point (X : Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω] : Type u :=
  Spec (.of Ω) ⟶ X

/-- The base scheme fixes the universe of the coefficients. -/
abbrev integerCoefficients (_X : Scheme.{u}) : Type u :=
  ULift.{u} ℤ

abbrev cyclicCoefficients (_X : Scheme.{u}) (n : ℕ) : Type u :=
  ULift.{u} (ZMod n)

abbrev SetSheaf (X : Scheme.{u}) : Type (u+1) :=
  Sheaf X.smallEtaleTopology (Type u)

abbrev constantSet (X : Scheme.{u}) : (Type u) ⥤ SetSheaf X :=
  constantSheaf X.smallEtaleTopology (Type u)

/-- Filtered colimit on the opposite of the category of pointed neighbourhoods. -/
abbrev stalkSet {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω) : SetSheaf X ⥤ Type u :=
  (Scheme.pointSmallEtale s).sheafFiber

/-- On a jointly surjective family the restrictions to the slice sites are constant with finite values. -/
def finiteLocallyConstantSet {X : Scheme.{u}} (F : SetSheaf X) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
    ∃ A : Type u, Finite A ∧
      Nonempty (((Over.forget U).op ⋙ F.obj) ≅
        ((Over.forget U).op ⋙ ((constantSet X).obj A).obj))

abbrev AbSheaf (X : Scheme.{u}) : Type (u+1) :=
  Sheaf X.smallEtaleTopology (AddCommGrpCat.{u})

abbrev constantAb (X : Scheme.{u}) : (AddCommGrpCat.{u}) ⥤ AbSheaf X :=
  constantSheaf X.smallEtaleTopology (AddCommGrpCat.{u})

/-- Filtered colimit on the opposite of the category of pointed neighbourhoods. -/
abbrev stalkAb {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  (Scheme.pointSmallEtale s).sheafFiber

def torsionAb {X : Scheme.{u}} (F : AbSheaf X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
    ∀ a : (stalkAb s).obj F, ∃ n : ℕ, 0 < n ∧ n • a = 0

/-- On a jointly surjective family the restrictions to the slice sites are constant with finite values. -/
def finiteLocallyConstantAb {X : Scheme.{u}} (F : AbSheaf X) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
    ∃ A : AddCommGrpCat.{u}, Finite A ∧
      Nonempty (((Over.forget U).op ⋙ F.obj) ≅
        ((Over.forget U).op ⋙ ((constantAb X).obj A).obj))

abbrev ModSheaf (X : Scheme.{u}) (R : Type u) [CommRing R] : Type (u+1) :=
  Sheaf X.smallEtaleTopology (ModuleCat.{u} R)

abbrev constantMod (X : Scheme.{u}) (R : Type u) [CommRing R] : (ModuleCat.{u} R) ⥤ ModSheaf X R :=
  constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)

/-- Filtered colimit on the opposite of the category of pointed neighbourhoods. -/
abbrev stalkMod {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω) (R : Type u) [CommRing R] : ModSheaf X R ⥤ ModuleCat.{u} R :=
  (Scheme.pointSmallEtale s).sheafFiber

def torsionMod {X : Scheme.{u}} {R : Type u} [CommRing R] (F : ModSheaf X R) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
    ∀ a : (stalkMod s R).obj F, ∃ n : ℕ, 0 < n ∧ n • a = 0

/-- On a jointly surjective family the restrictions to the slice sites are constant with finite values. -/
def finiteLocallyConstantMod {X : Scheme.{u}} {R : Type u} [CommRing R] (F : ModSheaf X R) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
    ∃ A : ModuleCat.{u} R, Finite A ∧
      Nonempty (((Over.forget U).op ⋙ F.obj) ≅
        ((Over.forget U).op ⋙ ((constantMod X R).obj A).obj))

/-- Sheafify the objectwise free module on the representable presheaf. -/
def free {X : Scheme.{u}} (R : Type u) [CommRing R] (U : X.Etale) : ModSheaf X R :=
  (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
    (yoneda.obj U ⋙ ModuleCat.free R)

end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaSite
open _root_.GeoVolumeTwo.Etale

def SiteType := ∀ (_X : Scheme.{u}), Type (u+1)

def topologyType := ∀ (X : Scheme.{u}), GrothendieckTopology (Site X)

def PointType := ∀ (_X : Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω], Type u

def integerCoefficientsType := ∀ (_X : Scheme.{u}), Type u

def cyclicCoefficientsType := ∀ (_X : Scheme.{u}) (_n : ℕ), Type u

def SetSheafType := ∀ (_X : Scheme.{u}), Type (u+1)

def constantSetType := ∀ (X : Scheme.{u}), (Type u) ⥤ SetSheaf X

def stalkSetType := ∀ {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (_s : Point X Ω), SetSheaf X ⥤ Type u

def finiteLocallyConstantSetType := ∀ {X : Scheme.{u}} (_F : SetSheaf X), Prop

def AbSheafType := ∀ (_X : Scheme.{u}), Type (u+1)

def constantAbType := ∀ (X : Scheme.{u}), (AddCommGrpCat.{u}) ⥤ AbSheaf X

def stalkAbType := ∀ {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (_s : Point X Ω), AbSheaf X ⥤ AddCommGrpCat.{u}

def torsionAbType := ∀ {X : Scheme.{u}} (_F : AbSheaf X), Prop

def finiteLocallyConstantAbType := ∀ {X : Scheme.{u}} (_F : AbSheaf X), Prop

def ModSheafType := ∀ (_X : Scheme.{u}) (R : Type u) [CommRing R], Type (u+1)

def constantModType := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R], (ModuleCat.{u} R) ⥤ ModSheaf X R

def stalkModType := ∀ {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (_s : Point X Ω) (R : Type u) [CommRing R], ModSheaf X R ⥤ ModuleCat.{u} R

def torsionModType := ∀ {X : Scheme.{u}} {R : Type u} [CommRing R] (_F : ModSheaf X R), Prop

def finiteLocallyConstantModType := ∀ {X : Scheme.{u}} {R : Type u} [CommRing R] (_F : ModSheaf X R), Prop

def freeType := ∀ {X : Scheme.{u}} (R : Type u) [CommRing R] (_U : X.Etale), ModSheaf X R

def coverIff : Prop :=
  ∀ {X : Scheme.{u}} {W : X.Etale} {ι : Type v} {Z : ι → X.Etale}
    (f : ∀ i, Z i ⟶ W), Sieve.ofArrows Z f ∈ topology X W ↔
      ⋃ i, Set.range (f i).left = .univ

end Specs.GeoVolumeTwo.EtaSite
