import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaHomParam

variable {S : Scheme.{u}}
abbrev line (S : Scheme.{u}) := projectiveSpace S 1
variable (E F : (line S).left.Modules)

abbrev Maps (T : Over S) :=
  (moduleBaseChange (line S) T.hom).obj E ⟶ (moduleBaseChange (line S) T.hom).obj F

variable {E F} {T Y : Over S}

def onLine (f : T ⟶ Y) :=
  pullback.lift (projection (line S) T.hom) (structureMap (line S) T.hom ≫ f.left)
    (show projection (line S) T.hom ≫ (line S).hom =
      (structureMap (line S) T.hom ≫ f.left) ≫ Y.hom by
        rw [Category.assoc, Over.w]; exact pullback.condition)

def comparison (f : T ⟶ Y) :
    moduleBaseChange (line S) Y.hom ⋙ modulePullback (onLine f) ≅
      moduleBaseChange (line S) T.hom :=
  Scheme.Modules.pullbackComp _ _ ≪≫ Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)

def specialize (f : T ⟶ Y) (a : Maps E F Y) : Maps E F T :=
  (comparison f).inv.app E ≫ (modulePullback (onLine f)).map a ≫ (comparison f).hom.app F

variable (E F)

/-- The two free terms on an affine neighbourhood have ranks m and n.
Solutions are taken in global sections even on nonaffine tests. -/
structure Equations {U : Scheme.{u}} (i : U ⟶ S) where
  m : ℕ
  n : ℕ
  d : Fin n → Fin m → Γ(U, ⊤)
  coords : ∀ T : Over U, Maps E F ((Over.map i).obj T) ≃
    {x : Fin m → Γ(T.left, ⊤) // ∀ j, ∑ k, T.hom.appTop (d j k) * x k = 0}
  natural : ∀ {A B : Over U} (f : A ⟶ B) (a : Maps E F ((Over.map i).obj B)) k,
    (coords A (specialize ((Over.map i).map f) a)).val k =
      f.left.appTop ((coords B a).val k)
  add : ∀ (T : Over U) (a b : Maps E F ((Over.map i).obj T)),
    (coords T (a + b)).val = (coords T a).val + (coords T b).val
  scale : ∀ (T : Over U) (r : Γ(T.left, ⊤)) (a : Maps E F ((Over.map i).obj T)),
    ∃ b : Maps E F ((Over.map i).obj T),
      (∀ k, (coords T b).val k = r * (coords T a).val k) ∧
      let p := structureMap (line S) ((Over.map i).obj T).hom
      ∀ (V : ((baseChange ((Over.map i).obj T).hom).obj (line S)).left.Opens) x,
        b.app V x = (((baseChange ((Over.map i).obj T).hom).obj (line S)).left.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
          (p.appTop r)) • a.app V x

def localEquations : Prop :=
  ∀ s : S, ∃ U : S.affineOpens, s ∈ U.1 ∧ Nonempty (Equations E F U.1.ι)

structure Representation where
  H : Over S
  affine : IsAffineHom H.hom
  classify : ∀ T : Over S, (T ⟶ H) ≃ Maps E F T
  natural : ∀ {A B : Over S} (f : A ⟶ B) (g : B ⟶ H),
    classify A (f ≫ g) = specialize f (classify B g)

def closedEquality : Prop :=
  ∀ (Y : Over S) (a b : Maps E F Y), ∃ (Z : Scheme.{u}) (j : Z ⟶ Y.left),
    IsClosedImmersion j ∧ ∀ {T : Over S} (f : T ⟶ Y),
      specialize f a = specialize f b ↔ ∃ l : T.left ⟶ Z, l ≫ j = f.left

def statement : Prop :=
  ∀ {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] (E F : (line S).left.Modules),
    IsFiniteLocallyFree E → IsFiniteLocallyFree F →
    localEquations E F ∧ (∃ R : Representation E F, ∃ a : Maps E F R.H,
      ∀ (T : Over S) (g : T ⟶ R.H), R.classify T g = specialize g a) ∧ closedEquality E F

end Specs.GeoVolumeTwo.EtaHomParam
