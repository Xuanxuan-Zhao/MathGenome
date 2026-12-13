import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.CategoryTheory.Sites.Grothendieck

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v
noncomputable section
namespace GeoVolumeTwo.MotSite
variable (k : Type u) [Field k]

def smProperty : ObjectProperty (SchemeOverRing k) := fun X =>
  Smooth X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace (Spec (CommRingCat.of k)) n), IsImmersion i.left

abbrev Sm := (smProperty k).FullSubcategory
abbrev Site := Skeleton (Sm k)
abbrev forgetSite : Site k ⥤ SchemeOverRing k :=
  fromSkeleton _ ⋙ (smProperty k).ι

variable {k}
abbrev obj (X : Site k) := (forgetSite k).obj X
abbrev arrow {Y X : Site k} (f : Y ⟶ X) := ((forgetSite k).map f).left

def Cover {ι : Type*} {X : Scheme.{u}} {Y : ι → Scheme.{u}} (p : ∀ i, Y i ⟶ X) : Prop :=
  (∀ i, Etale (p i)) ∧ ∀ x : X, ∃ (i : ι) (a : Spec (X.residueField x) ⟶ Y i),
    a ≫ p i = X.fromSpecResidueField x

def CoversSieve (X : Site k) (R : Sieve X) : Prop :=
  ∀ x : (obj X).left, ∃ (Y : Site k) (f : Y ⟶ X), R f ∧ Etale (arrow f) ∧
    ∃ a : Spec ((obj X).left.residueField x) ⟶ (obj Y).left,
      a ≫ arrow f = (obj X).left.fromSpecResidueField x

/-- Test the isomorphism over the reduced complement on all reduced schemes
mapping into the complement, including the reduced complement itself. -/
def Elementary {X U V : Scheme.{u}} (j : U ⟶ X) (p : V ⟶ X) : Prop :=
  IsOpenImmersion j ∧ Etale p ∧
  ∀ (T : Scheme.{u}) [IsReduced T] (t : T ⟶ X), (∀ z, t z ∉ Set.range j) →
    IsIso (pullback.snd p t)

abbrev change {X Y T : SchemeOverRing k} (p : Y ⟶ X) (f : T ⟶ X) : SchemeOverRing k :=
  Over.mk (pullback.snd p.left f.left ≫ T.hom)

abbrev changedMap {X Y T : SchemeOverRing k} (p : Y ⟶ X) (f : T ⟶ X) :
    change p f ⟶ T := Over.homMk (pullback.snd p.left f.left) rfl
end GeoVolumeTwo.MotSite

namespace Specs.GeoVolumeTwo.MotSite
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.MotSite

def smallSite : Prop := ∀ (k : Type u) [Field k],
  EssentiallySmall.{u} (Sm k) ∧ Small.{u} (Site k) ∧ IsSkeletonOf (Sm k) (Site k) (fromSkeleton _)

def topology : Prop := ∀ (k : Type u) [Field k], ∃ J : GrothendieckTopology (Site k),
  ∀ X (R : Sieve X), R ∈ J X ↔ CoversSieve X R

def stable : Prop := ∀ {k : Type u} [Field k] {X Y T : SchemeOverRing k}
  (p : Y ⟶ X) (f : T ⟶ X), smProperty k X → smProperty k Y → smProperty k T →
    Etale p.left → smProperty k (change p f)

def covers : Prop := ∀ {ι : Type v} {X T : Scheme.{u}} {Y : ι → Scheme.{u}}
  (p : ∀ i, Y i ⟶ X) (f : T ⟶ X), Cover p → Cover (fun i => pullback.snd (p i) f)

def squares : Prop := ∀ {k : Type u} [Field k] {X U V T : SchemeOverRing k}
  (j : U ⟶ X) (p : V ⟶ X) (f : T ⟶ X),
  smProperty k X → smProperty k U → smProperty k V → smProperty k T →
  Elementary j.left p.left →
    smProperty k (change j p) ∧ smProperty k (change j f) ∧ smProperty k (change p f) ∧
    Elementary (changedMap j f).left (changedMap p f).left ∧
    smProperty k (change (changedMap j f) (changedMap p f))
def complement : Prop := ∀ {X U V Z : Scheme.{u}} [IsReduced Z] (j : U ⟶ X) (p : V ⟶ X)
  (i : Z ⟶ X), (∀ z, i z ∉ Set.range j) →
  (∀ (T : Scheme.{u}) [IsReduced T] (t : T ⟶ X), (∀ z, t z ∉ Set.range j) →
    ∃ a : T ⟶ Z, a ≫ i = t) →
  (Elementary j p ↔ IsOpenImmersion j ∧ Etale p ∧ IsIso (pullback.snd p i))

def squareCover : Prop := ∀ {X U V : Scheme.{u}} (j : U ⟶ X) (p : V ⟶ X),
  Elementary j p → ∀ x : X, (∃ a, a ≫ j = X.fromSpecResidueField x) ∨
    (∃ a, a ≫ p = X.fromSpecResidueField x)

end Specs.GeoVolumeTwo.MotSite
