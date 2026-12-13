import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.RingTheory.Derivation.Basic

open AlgebraicGeometry CategoryTheory Opposite
universe u
noncomputable section

namespace GeoVolumeTwo.Deformations

variable {k : Type u} [Field k]

/-- The augmentation splits the structure map, hence is onto the field k.
Its kernel is therefore the unique maximal ideal. -/
structure ArtinBase (k : Type u) [Field k] where
  ring : Type u
  [comm : CommRing ring]
  [alg : Algebra k ring]
  [localRing : IsLocalRing ring]
  [artin : IsArtinianRing ring]
  residue : ring →ₐ[k] k

attribute [instance] ArtinBase.comm ArtinBase.alg ArtinBase.localRing ArtinBase.artin

def closedPoint (B : ArtinBase k) :=
  Spec.map (CommRingCat.ofHom B.residue.toRingHom)

structure SmallExtension (A B : ArtinBase k) where
  π : A.ring →ₐ[k] B.ring
  onto : Function.Surjective π
  compatible : B.residue.comp π = A.residue
  killed : ∀ a ∈ IsLocalRing.maximalIdeal A.ring, ∀ i ∈ RingHom.ker π.toRingHom, a * i = 0

variable {A B : ArtinBase k}

def inclusion (e : SmallExtension A B) :=
  Spec.map (CommRingCat.ofHom e.π.toRingHom)

def specialComparison (e : SmallExtension A B) :
    baseChange (closedPoint A) ≅ baseChange (inclusion e) ⋙ baseChange (closedPoint B) :=
  eqToIso (congrArg baseChange (show closedPoint A = closedPoint B ≫ inclusion e from by
    unfold closedPoint inclusion
    rw [← e.compatible]
    exact Spec.map_comp (CommRingCat.ofHom e.π.toRingHom) (CommRingCat.ofHom B.residue.toRingHom))) ≪≫ baseChangeComp _ _

structure Deformation (X : SchemeOverRing k) [Smooth X.hom] [IsProper X.hom]
    (B : ArtinBase k) where
  space : SchemeOverRing B.ring
  smooth : Smooth space.hom
  marking : (baseChange (closedPoint B)).obj space ≅ X

variable {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom]

structure Lift (e : SmallExtension A B) (D : Deformation X B) where
  family : Deformation X A
  reduction : (baseChange (inclusion e)).obj family.space ≅ D.space
  agrees : (specialComparison e).app family.space ≪≫
    (baseChange (closedPoint B)).mapIso reduction ≪≫ D.marking = family.marking

/-- Isomorphisms commuting with the chosen identification after applying F. -/
abbrev markedGroupoid {C E : Type (u+1)} [Category.{u} C] [Category.{u} E]
    {L : Type (u+1)} (P : L → C) (F : C ⥤ E) (Z : E)
    (m : ∀ l, F.obj (P l) ≅ Z) : Groupoid.{u} L where
  Hom l r := {f : P l ≅ P r // F.map f.hom ≫ (m r).hom = (m l).hom}
  id l := ⟨Iso.refl _, by simp⟩
  comp f g := ⟨f.val ≪≫ g.val, by simp [g.property, f.property]⟩
  inv f := ⟨f.val.symm, by
    dsimp
    obtain ⟨g, hg⟩ := f
    dsimp at *
    rw [← hg, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id,
      Category.id_comp]⟩
  id_comp f := by apply Subtype.ext; apply Iso.ext; simp
  comp_id f := by apply Subtype.ext; apply Iso.ext; simp
  assoc f g h := by apply Subtype.ext; apply Iso.ext; simp
  inv_comp f := by apply Subtype.ext; apply Iso.ext; simp
  comp_inv f := by apply Subtype.ext; apply Iso.ext; simp

instance liftGroupoid (e : SmallExtension A B) (D : Deformation X B) :
    Groupoid.{u} (Lift e D) :=
  markedGroupoid (fun l : Lift e D => l.family.space) (baseChange (inclusion e))
    D.space Lift.reduction

variable (Y : SchemeOverRing k)

def scalars (U : Y.left.Opens) : k →+* Γ(Y.left, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫
    Y.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

local instance sectionAlgebra (U : Y.left.Opens) : Algebra k Γ(Y.left, U) :=
  (scalars Y U).toAlgebra

abbrev restrictSection {V W : Y.left.Opens} (h : W ≤ V) :
    Γ(Y.left, V) →+* Γ(Y.left, W) :=
  (Y.left.presheaf.map (homOfLE h).op).hom

lemma restrict_smul {V W : Y.left.Opens} (h : W ≤ V) (a : k) (s : Γ(Y.left, V)) :
    restrictSection Y h (a • s) = a • restrictSection Y h s := by
  change restrictSection Y h (scalars Y V a * s) = scalars Y W a * _
  rw [map_mul]
  congr 1
  unfold scalars restrictSection
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫
    Y.left.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫
    Y.left.presheaf.map (homOfLE h).op).hom a = _
  rw [← Functor.map_comp]
  rfl

/-- A derivation on U acts on every subopen and commutes with restriction. -/
def tangentSections (U : Y.left.Opens) :
    Submodule k (∀ V : Set.Iic U, Derivation k Γ(Y.left, V.val) Γ(Y.left, V.val)) where
  carrier := {d | ∀ V W (h : V ≤ U) (i : W ≤ V) (s : Γ(Y.left, V)),
    restrictSection Y i (d ⟨V,h⟩ s) = d ⟨W,i.trans h⟩ (restrictSection Y i s)}
  zero_mem' := by intro V W h i s; exact map_zero _
  add_mem' := by
    intro d e hd he V W h i s
    change restrictSection Y i (d ⟨V,h⟩ s + e ⟨V,h⟩ s) = _ + _
    rw [map_add, hd V W h i s, he V W h i s]
    rfl
  smul_mem' := by
    intro a d hd V W h i s
    change restrictSection Y i (a • d ⟨V,h⟩ s) = a • _
    rw [restrict_smul, hd V W h i s]
    rfl

def restrictTangent {U V : Y.left.Opens} (h : V ≤ U) :
    tangentSections Y U →ₗ[k] tangentSections Y V where
  toFun d := ⟨fun W => d.val ⟨W.val,W.property.trans h⟩,
    fun W Z i j s => d.property W Z (i.trans h) j s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tangentPresheaf : TopCat.Presheaf (ModuleCat.{u} k) Y.left where
  obj U := ModuleCat.of k (tangentSections Y U.unop)
  map f := ModuleCat.ofHom (restrictTangent Y f.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def tangentSheaf : TopCat.Sheaf (ModuleCat.{u} k) Y.left :=
  (presheafToSheaf (Opens.grothendieckTopology Y.left) (ModuleCat.{u} k)).obj
    (tangentPresheaf Y)

end GeoVolumeTwo.Deformations

namespace Specs.GeoVolumeTwo.MarkedDeformation
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Deformations

abbrev ArtinBaseValue := @GeoVolumeTwo.Deformations.ArtinBase.{u}
abbrev SmallExtensionValue := @GeoVolumeTwo.Deformations.SmallExtension.{u}
abbrev DeformationValue := @GeoVolumeTwo.Deformations.Deformation.{u}
abbrev LiftValue := @GeoVolumeTwo.Deformations.Lift.{u}

def ArtinBaseType := ∀ (k : Type u) [Field k], Type (u+1)
def SmallExtensionType := ∀ {k : Type u} [Field k], ArtinBase k → ArtinBase k → Type u
def DeformationType := ∀ {k : Type u} [Field k] (X : SchemeOverRing k)
    [Smooth X.hom] [IsProper X.hom], ArtinBase k → Type (u+1)
def LiftType := ∀ {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
    [Smooth X.hom] [IsProper X.hom], SmallExtension A B → Deformation X B → Type (u+1)
def liftGroupoidType := ∀ {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
    [Smooth X.hom] [IsProper X.hom] (e : SmallExtension A B) (D : Deformation X B),
    Groupoid.{u} (Lift e D)
def tangentSheafType := ∀ {k : Type u} [Field k] (Y : SchemeOverRing k),
    TopCat.Sheaf (ModuleCat.{u} k) Y.left

end Specs.GeoVolumeTwo.MarkedDeformation
