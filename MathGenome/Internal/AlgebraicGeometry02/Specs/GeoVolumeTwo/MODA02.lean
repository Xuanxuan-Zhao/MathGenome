import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SchemeFoundations.LineBundleSpecs (unit)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.MODA02
open _root_.GeoVolumeTwo

variable {k : Type u} [CommRing k] (X : SchemeOverRing k)
  (R : Type u) [CommRing R] [Algebra k R]

abbrev baseMap := Spec.map (CommRingCat.ofHom (algebraMap k R))
abbrev family := pullback X.hom (baseMap (k := k) R)

variable {R} (A : Subalgebra k R)

abbrev inclusion := Spec.map (CommRingCat.ofHom A.val.toRingHom)

def change : family X R ⟶ family X A :=
  pullback.map _ _ _ _ (𝟙 _) (inclusion A) (𝟙 _) (by simp)
    (by rw [Category.comp_id, inclusion, baseMap, baseMap, ← Spec.map_comp]; rfl)

def point (p : Spec (CommRingCat.of k) ⟶ X.left) (hp : p ≫ X.hom = 𝟙 _)
    (B : Type u) [CommRing B] [Algebra k B] :
    Spec (CommRingCat.of B) ⟶ family X B :=
  pullback.lift (baseMap B ≫ p) (𝟙 _) (by simp [hp])

lemma square (p : Spec (CommRingCat.of k) ⟶ X.left) (hp : p ≫ X.hom = 𝟙 _) :
    point X p hp R ≫ change X A = inclusion A ≫ point X p hp A := by
  have h : inclusion A ≫ baseMap (k := k) A = baseMap (k := k) R := by
    rw [inclusion, baseMap, baseMap, ← Spec.map_comp]; rfl
  apply pullback.hom_ext <;> simp [point, change, reassoc_of% h]

def compare (p : Spec (CommRingCat.of k) ⟶ X.left) (hp : p ≫ X.hom = 𝟙 _)
    (M : (family X A).Modules) :
    (modulePullback (point X p hp R)).obj ((modulePullback (change X A)).obj M) ≅
    (modulePullback (inclusion A)).obj ((modulePullback (point X p hp A)).obj M) :=
  (Scheme.Modules.pullbackComp _ _).app M ≪≫
    (Scheme.Modules.pullbackCongr (square X A p hp)).app M ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app M

def unitMap {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
    (modulePullback f).obj (unit Z) ⟶ unit Y := by
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  exact SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom

def descent : Prop :=
  ∀ (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    (X : SchemeOverRing k) [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (L : LineBundle (family X R)),
    ∃ A : Subalgebra k R, A.FG ∧ ∃ M : LineBundle (family X A),
      Nonempty ((modulePullback (change X A)).obj M.val ≅ L.val)

def pointedDescent : Prop :=
  ∀ (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    (X : SchemeOverRing k) [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (p : Spec (CommRingCat.of k) ⟶ X.left)
    (hp : p ≫ X.hom = 𝟙 _) (L : LineBundle (family X R))
    (t : (modulePullback (point X p hp R)).obj L.val ≅ unit _),
    ∃ A : Subalgebra k R, A.FG ∧ ∃ (M : LineBundle (family X A))
      (e : (modulePullback (change X A)).obj M.val ≅ L.val)
      (s : (modulePullback (point X p hp A)).obj M.val ≅ unit _),
      (modulePullback (point X p hp R)).map e.hom ≫ t.hom =
        (compare X A p hp M.val).hom ≫ (modulePullback (inclusion A)).map s.hom ≫
          unitMap (inclusion A)
end Specs.GeoVolumeTwo.MODA02
