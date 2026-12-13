import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StackData
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.Stacks
variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]
  {A B V W : Over S} (x : Object G X A) (y : Object G X B)

/-- An isomorphism of the underlying bundles over a pair of base maps.
The equivariant map on generalized points is bijective on each fibre. -/
structure BundleIso (V : Over S) where
  l : V ⟶ A
  r : V ⟶ B
  app : ∀ {U : Over S} (k : U ⟶ V) (p : U ⟶ x.data.P),
    p ≫ x.data.π = k ≫ l ≫ x.along → (U ⟶ y.data.P)
  over : ∀ {U} (k : U ⟶ V) p e, app k p e ≫ y.data.π = k ≫ r ≫ y.along
  natural : ∀ {U W} (h : W ⟶ U) (k : U ⟶ V) p e,
    h ≫ app k p e = app (h ≫ k) (h ≫ p) (by simp [e])
  action : ∀ {U} (k : U ⟶ V) p e g,
    app k (x.data.act p g) ((x.data.over p g).trans e) = y.data.act (app k p e) g
  bij : ∀ {U} (k : U ⟶ V) (q : U ⟶ y.data.P), q ≫ y.data.π = k ≫ r ≫ y.along →
    ∃! p : U ⟶ x.data.P, ∃ e, app k p e = q

variable {x y}
def BundleIso.pre (a : BundleIso x y V) (f : W ⟶ V) : BundleIso x y W where
  l := f ≫ a.l
  r := f ≫ a.r
  app k p e := a.app (k ≫ f) p (by simpa using e)
  over k p e := by rw [a.over]; simp
  natural h k p e := by rw [a.natural]; congr 1
  action _ _ _ _ := a.action _ _ _ _
  bij k q e := a.bij (k ≫ f) q (by simpa using e)

def BundleIso.Preserves (a : BundleIso x y V) : Prop :=
  ∀ {U} (k : U ⟶ V) p e, a.app k p e ≫ y.data.uMap = p ≫ x.data.uMap

abbrev DiagPoint (x : Object G X A) (y : Object G X B) (V : Over S) :=
  (quotientSystem G X).Point x y V

def forgetPoint (d : DiagPoint x y V) : BundleIso x y V where
  l := d.l
  r := d.r
  app := d.iso.hom.app
  over := d.iso.hom.over
  natural := d.iso.hom.natural
  action := d.iso.hom.action
  bij := by
    intro U k q e
    refine ⟨d.iso.inv.app k q e, ⟨d.iso.inv.over k q e, ?_⟩, ?_⟩
    · exact congrArg (fun a => a.app k q e) d.iso.right
    · rintro p ⟨ep,rfl⟩
      exact (congrArg (fun a => a.app k p ep) d.iso.left).symm

end GeoVolumeTwo.Stacks

namespace Specs.GeoVolumeTwo.DesDiagonal
open _root_.GeoVolumeTwo.Stacks

/-- The two varying base maps describe the test over A ×[S] B.
Fixing them to the same map when A = B gives the relative Isom functor. -/
def diagonal : Prop :=
  ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] [IsSeparated X.hom]
    (A B : Over S) (x : Object G X A) (y : Object G X B),
    ∃ (R : Over S) (a : BundleIso x y R),
      IsAffineHom (pullback.lift a.l.left a.r.left ((Over.w a.l).trans (Over.w a.r).symm)) ∧
      (∀ V : Over S, Function.Bijective (fun f : V ⟶ R => a.pre f)) ∧
      ∃ (C : Over S) (i : C ⟶ R) (d : DiagPoint x y C),
        IsClosedImmersion i.left ∧ forgetPoint d = a.pre i ∧
        (∀ (V : Over S) (f : V ⟶ R), (a.pre f).Preserves ↔ ∃ k : V ⟶ C, k ≫ i = f) ∧
        ∀ V : Over S, Function.Bijective (fun f : V ⟶ C => d.pre f)
end Specs.GeoVolumeTwo.DesDiagonal
