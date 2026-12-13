import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData

universe u
noncomputable section
namespace GeoVolumeTwo.EllipticData

abbrev BaseRing := @GeoVolumeTwo.Elliptic.BaseRing.{u}
abbrev base := @GeoVolumeTwo.Elliptic.base.{u}
abbrev Family := @GeoVolumeTwo.Elliptic.Family.{u}
abbrev Object := @GeoVolumeTwo.Elliptic.Object.{u}
abbrev Arrow := @GeoVolumeTwo.Elliptic.Object.Arrow.{u}
abbrev scheme := @GeoVolumeTwo.Elliptic.Object.scheme.{u}
abbrev zero := @GeoVolumeTwo.Elliptic.Object.zero.{u}
abbrev moduli := @GeoVolumeTwo.Elliptic.moduli.{u}
abbrev disc := @GeoVolumeTwo.Elliptic.disc.{u}
abbrev Coord := @GeoVolumeTwo.Elliptic.Coord.{u}
abbrev U := @GeoVolumeTwo.Elliptic.U.{u}
abbrev params := @GeoVolumeTwo.Elliptic.params.{u}
abbrev act := @GeoVolumeTwo.Elliptic.act.{u}
abbrev action := @GeoVolumeTwo.Elliptic.action.{u}
abbrev equation := @GeoVolumeTwo.Elliptic.equation.{u}
abbrev OnCubic := @GeoVolumeTwo.Elliptic.OnCubic.{u}
abbrev IsInfinity := @GeoVolumeTwo.Elliptic.IsInfinity.{u}
abbrev PointedCubic := @GeoVolumeTwo.Elliptic.PointedCubic.{u}

end GeoVolumeTwo.EllipticData

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open scoped CategoryTheory.Obj
open MonObj GrpObj ModObj
namespace GeoVolumeTwo.Elliptic
variable {T : Over base.{u}}

theorem action_weights (r : T ⟶ G) (p : T ⟶ U) (i : Bool) :
    params (r • p) (coeff i) = (gmEquiv T r).val ^ weight i * params p (coeff i) := by
  change params (lift r p ≫ act (fst G U) (snd G U)) _ = _
  rw [act_natural, lift_fst, lift_snd, act_coeff]

namespace Object
open CategoryTheory.Limits
variable {x y z : Object T}

abbrev proj (x : Object T) : x.scheme.left ⟶ x.family.E :=
  pullback.fst x.family.π x.along.left

lemma condition (x : Object T) : x.proj ≫ x.family.π = x.scheme.hom ≫ x.along.left :=
  pullback.condition

abbrev pair {W : Scheme.{u}} (x : Object T) (h : W ⟶ T.left) (p : W ⟶ x.family.E)
    (e : p ≫ x.family.π = h ≫ x.along.left) : W ⟶ x.scheme.left :=
  pullback.lift p h e

@[reassoc (attr := simp)] lemma pair_proj {W : Scheme.{u}} (x : Object T)
    (h : W ⟶ T.left) p e : x.pair h p e ≫ x.proj = p := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma pair_base {W : Scheme.{u}} (x : Object T)
    (h : W ⟶ T.left) p e : x.pair h p e ≫ x.scheme.hom = h := pullback.lift_snd _ _ _

lemma point_ext {W : Scheme.{u}} (x : Object T) {a b : W ⟶ x.scheme.left}
    (h : a ≫ x.proj = b ≫ x.proj) (k : a ≫ x.scheme.hom = b ≫ x.scheme.hom) :
    a = b := pullback.hom_ext h k

def Map.realize (a : Map x y) : x.scheme ⟶ y.scheme :=
  Over.homMk (y.pair x.scheme.hom (a.app _ _ x.condition) (a.above _ _ _))
    (pair_base _ _ _ _)

lemma Map.evaluate (a : Map x y) {W : Scheme.{u}} (h : W ⟶ T.left) p e :
    x.pair h p e ≫ a.realize.left ≫ y.proj = a.app h p e := by
  change x.pair h p e ≫ y.pair _ _ _ ≫ _ = _
  rw [pair_proj, a.natural]
  congr 1 <;> simp

lemma Map.marked (a : Map x y) : x.zero ≫ a.realize.left = y.zero := by
  apply point_ext
  · rw [Category.assoc]
    change x.pair (𝟙 _) _ _ ≫ _ ≫ _ = y.pair (𝟙 _) _ _ ≫ _
    rw [a.evaluate, pair_proj]
    simpa using a.pointed (𝟙 T.left)
  · rw [Category.assoc, Over.w]
    exact (pair_base x _ _ _).trans (pair_base y _ _ _).symm

lemma Map.realize_injective : Function.Injective (@Map.realize _ x y) := by
  intro a b e
  apply Map.ext
  intro W h p k
  rw [← a.evaluate, ← b.evaluate, e]

lemma Map.realize_refl (x : Object T) : (Map.refl x).realize = 𝟙 x.scheme := by
  apply Over.OverMorphism.ext
  apply point_ext
  · exact (pair_proj x _ _ _).trans (Category.id_comp _).symm
  · exact (Over.w _).trans (Over.w _).symm

lemma Map.realize_then (a : Map x y) (b : Map y z) :
    (a.thenMap b).realize = a.realize ≫ b.realize := by
  apply Over.OverMorphism.ext
  apply point_ext
  · rw [Over.comp_left, Category.assoc]
    exact (pair_proj z _ _ _).trans (b.evaluate _ _ _).symm
  · exact (Over.w _).trans (Over.w _).symm

lemma pair_origin {W : Scheme.{u}} (x : Object T) (h : W ⟶ T.left) :
    x.pair h ((h ≫ x.along.left) ≫ x.family.origin) (by simp [x.family.section_eq]) =
      h ≫ x.zero := by
  change _ = h ≫ x.pair (𝟙 _) _ _
  apply point_ext <;> simp

def Map.ofHom (f : x.scheme ⟶ y.scheme) (hf : x.zero ≫ f.left = y.zero) : Map x y where
  app h p e := x.pair h p e ≫ f.left ≫ y.proj
  above h p e := by simp [y.condition, Over.w_assoc]
  natural k h p e := by
    rw [← Category.assoc]
    congr 1
    apply point_ext <;> simp
  pointed h := by
    rw [pair_origin, Category.assoc, ← Category.assoc x.zero, hf]
    change h ≫ y.pair (𝟙 _) _ _ ≫ _ = _
    rw [pair_proj, Category.assoc]

lemma Map.realize_ofHom (f : x.scheme ⟶ y.scheme) (hf : x.zero ≫ f.left = y.zero) :
    (ofHom f hf).realize = f := by
  apply Over.OverMorphism.ext
  apply point_ext
  · have e : x.pair x.scheme.hom x.proj x.condition = 𝟙 x.scheme.left := by
      apply point_ext <;> simp
    have h := (ofHom f hf).evaluate _ _ x.condition
    change _ = x.pair _ _ _ ≫ f.left ≫ y.proj at h
    simpa only [e, Category.id_comp] using h
  · exact (Over.w _).trans (Over.w _).symm

def Arrow.realize (a : Arrow x y) : x.scheme ≅ y.scheme where
  hom := a.hom.realize
  inv := a.inv.realize
  hom_inv_id := by rw [← Map.realize_then, a.left, Map.realize_refl]
  inv_hom_id := by rw [← Map.realize_then, a.right, Map.realize_refl]

def Arrow.ofIso (f : x.scheme ≅ y.scheme) (hf : x.zero ≫ f.hom.left = y.zero) : Arrow x y where
  hom := Map.ofHom f.hom hf
  inv := Map.ofHom f.inv (by rw [← hf, Category.assoc, ← Over.comp_left, f.hom_inv_id]; simp)
  left := by
    apply Map.realize_injective
    rw [Map.realize_then, Map.realize_ofHom, Map.realize_ofHom, f.hom_inv_id, Map.realize_refl]
  right := by
    apply Map.realize_injective
    rw [Map.realize_then, Map.realize_ofHom, Map.realize_ofHom, f.inv_hom_id, Map.realize_refl]

/-- The split model has exactly the pointed scheme isomorphisms. -/
def pointedIsoEquiv (x y : Object T) :
    Arrow x y ≃ {f : x.scheme ≅ y.scheme // x.zero ≫ f.hom.left = y.zero} where
  toFun a := ⟨a.realize, a.hom.marked⟩
  invFun f := Arrow.ofIso f.val f.property
  left_inv a := by
    apply Arrow.ext <;> apply Map.realize_injective
    · exact Map.realize_ofHom a.realize.hom a.hom.marked
    · exact Map.realize_ofHom a.realize.inv a.inv.marked
  right_inv f := by
    apply Subtype.ext
    apply Iso.ext
    exact Map.realize_ofHom f.val.hom f.property

end Object
end GeoVolumeTwo.Elliptic
