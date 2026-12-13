import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicOpen
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RigidPic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen
open SchemeFoundations.LineBundles (pullbackLineBundle)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.PicCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {T : SchemeOverRing k}

def translate (a : PicRigid e T) (L : LineBundle X.left) : PicRigid e T :=
  product a (lineClass e T (pullbackLineBundle (pullback.fst X.hom T.hom) L))

def OfDegree (a : PicRigid e T) (d : ℤ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : FieldPoint T K)
    (A : Pair e (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
    classOfPair A = pull f a →
    lineBundleDegree (k := K) (proj X _) A.line = d

def fieldTwist : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X) (K : Type u) [Field K] [Algebra k K]
      (M : LineBundle (space X (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))))),
      ∃ L : LineBundle X.left, Good (translate (lineClass e
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) M) L)

def cover : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X) (T : SchemeOverRing k) (a : PicRigid e T),
    ∃ W : LineBundle X.left → T.left.Opens, (⨆ L, W L) = ⊤ ∧
      ∀ L {U : SchemeOverRing k} (f : U ⟶ T),
        Good (translate (pull f a) L) ↔ Set.range f.left ⊆ (W L : Set T.left)

def Strata {P : SchemeOverRing k} (R : Representation e P) : Prop :=
  ∀ d : ℤ, ∃ (D : SchemeOverRing k) (i : D ⟶ P),
    IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
    SmoothOfRelativeDimension (genus X.hom) D.hom ∧ schemeDimension D.left = genus X.hom ∧
    ∀ (T : SchemeOverRing k) (f : T ⟶ P),
      OfDegree (R.classify T f) d ↔ ∃ g : T ⟶ D, g ≫ i = f

def represents : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X),
    ∃ (P : SchemeOverRing k) (_ : GrpObj P) (R : Representation e P),
      (∀ (T : SchemeOverRing k) (f g : T ⟶ P),
        R.classify T (f * g) = product (R.classify T f) (R.classify T g)) ∧
      IsClosedImmersion (groupUnit P).left ∧ IsSeparated P.hom ∧
      SmoothOfRelativeDimension (genus X.hom) P.hom ∧ Strata R
end Specs.GeoVolumeTwo.PicCurve
