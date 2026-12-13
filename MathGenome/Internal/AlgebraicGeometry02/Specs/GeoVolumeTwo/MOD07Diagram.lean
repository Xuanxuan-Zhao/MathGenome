import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ArtinLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MOD07Descent
open Deformations

variable {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
  {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom]

structure CoverDiagram (D : Deformation X B) (I : Type u) [Preorder I] where
  Z : I ⥤ Scheme.{u}
  j : Z ⟶ (Functor.const I).obj D.space.left
  immersions : ∀ i, IsOpenImmersion (j.app i)
  covers : ∀ x : D.space.left, ∃ i, ∃ y : Z.obj i, j.app i y = x
  refine : ∀ {i j' : I} (x : Z.obj i) (y : Z.obj j'), j.app i x = j.app j' y →
    ∃ (l : I) (f : l ⟶ i) (g : l ⟶ j') (z : Z.obj l), Z.map f z = x ∧ Z.map g z = y

variable {D : Deformation X B}

structure LocalDiagram (e : SmallExtension A B) (C : CoverDiagram D I) where
  Y : I ⥤ Scheme.{u}
  immersions : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (Y.map f)
  a : Y ⟶ (Functor.const I).obj (Spec (.of A.ring))
  smooth : ∀ i, Smooth (a.app i)
  r : C.Z ⟶ Y
  cartesian : ∀ i, IsPullback (r.app i) (C.j.app i ≫ D.space.hom) (a.app i) (inclusion e)

variable {e : SmallExtension A B} {C : CoverDiagram D I}

structure Realization (P : LocalDiagram e C) (L : Lift e D) where
  u : P.Y ⟶ (Functor.const I).obj L.family.space.left
  immersions : ∀ i, IsOpenImmersion (u.app i)
  covers : ∀ x : L.family.space.left, ∃ i, ∃ y : P.Y.obj i, u.app i y = x
  over : ∀ i, u.app i ≫ L.family.space.hom = P.a.app i
  marked : ∀ i, P.r.app i ≫ u.app i =
    C.j.app i ≫ L.reduction.inv.left ≫ projection L.family.space (inclusion e)

end GeoVolumeTwo.MOD07Descent

namespace Specs.GeoVolumeTwo.MOD07Diagram
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Deformations _root_.GeoVolumeTwo.MOD07Descent

def reductionHomeomorph : Prop :=
  ∀ {k : Type u} [Field k] {A B : ArtinBase k} (e : SmallExtension A B)
    {Z Y : Scheme.{u}} (r : Z ⟶ Y) (b : Z ⟶ Spec (.of B.ring)) (a : Y ⟶ Spec (.of A.ring)),
    IsPullback r b a (inclusion e) → IsHomeomorph r.base

def coverColimit : Prop :=
  ∀ {I : Type u} [Preorder I] {k : Type u} [Field k] {B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
    (C : CoverDiagram D I), Nonempty (IsColimit (Cocone.mk D.space.left C.j))

def localColimit : Prop :=
  ∀ {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
    {e : SmallExtension A B} {C : CoverDiagram D I} (P : LocalDiagram e C),
    ∃ t : Cocone P.Y, (∀ i, IsOpenImmersion (t.ι.app i)) ∧
      (∀ x : t.pt, ∃ i, ∃ y : P.Y.obj i, t.ι.app i y = x) ∧ Nonempty (IsColimit t)

def compatibleColimit : Prop :=
  ∀ {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
    {e : SmallExtension A B} {C : CoverDiagram D I} (P : LocalDiagram e C)
    (t : Cocone P.Y), (∀ i, IsOpenImmersion (t.ι.app i)) →
    (∀ x : t.pt, ∃ i, ∃ y : P.Y.obj i, t.ι.app i y = x) →
    ∀ h : D.space.left ⟶ t.pt, IsHomeomorph h.base →
    (∀ i, P.r.app i ≫ t.ι.app i = C.j.app i ≫ h) → Nonempty (IsColimit t)

def realizationColimit : Prop :=
  ∀ {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
    {e : SmallExtension A B} {C : CoverDiagram D I} (P : LocalDiagram e C)
    (L : Lift e D) (R : Realization P L),
    Nonempty (IsColimit (Cocone.mk L.family.space.left R.u))

end Specs.GeoVolumeTwo.MOD07Diagram
