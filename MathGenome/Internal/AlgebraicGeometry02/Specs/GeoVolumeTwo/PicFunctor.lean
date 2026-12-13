import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SchemeFoundations.LineBundles

universe u
noncomputable section

namespace GeoVolumeTwo.Rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {X : Over S} (e : Over.mk (𝟙 S) ⟶ X)
  (T : Over S)

abbrev space (X T : Over S) := pullback X.hom T.hom

abbrev proj (X T : Over S) : space X T ⟶ T.left := pullback.snd _ _

def mark : T.left ⟶ space X T :=
  pullback.lift (T.hom ≫ e.left) (𝟙 _) (by simp [Over.w e])

theorem mark_proj : mark e T ≫ proj X T = 𝟙 _ := pullback.lift_snd _ _ _

structure Pair where
  line : LineBundle (space X T)
  frame : (Scheme.Modules.pullback (mark e T)).obj line.val ≅ unit T.left

variable {e T} {U V : Over S}

def EquivPair (A B : Pair e T) : Prop :=
  ∃ i : A.line.val ≅ B.line.val,
    (Scheme.Modules.pullback (mark e T)).map i.hom ≫ B.frame.hom = A.frame.hom

def relation (e : Over.mk (𝟙 S) ⟶ X) (T : Over S) : Setoid (Pair e T) where
  r := EquivPair
  iseqv := by
    constructor
    · intro A
      exact ⟨Iso.refl _, by simp⟩
    · rintro A B ⟨i,h⟩
      exact ⟨i.symm, by rw [← h, Iso.symm_hom, ← Category.assoc, ← Functor.map_comp,
        i.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
    · rintro A B C ⟨i,h⟩ ⟨j,k⟩
      exact ⟨i ≪≫ j, by rw [Iso.trans_hom, Functor.map_comp, Category.assoc, k, h]⟩

def PicRigid (e : Over.mk (𝟙 S) ⟶ X) (T : Over S) := Quotient (relation e T)

def classOfPair (A : Pair e T) : PicRigid e T := Quotient.mk _ A

def testMap (X : Over S) (f : U ⟶ T) : space X U ⟶ space X T :=
  pullback.lift (pullback.fst _ _) (proj X U ≫ f.left)
    (by rw [Category.assoc, Over.w f]; exact pullback.condition)

theorem mark_testMap (e : Over.mk (𝟙 S) ⟶ X) (f : U ⟶ T) :
    mark e U ≫ testMap X f = f.left ≫ mark e T := by
  apply pullback.hom_ext <;> simp [mark, testMap, proj,
    Category.assoc]

def pullPair (f : U ⟶ T) (A : Pair e T) : Pair e U where
  line := pullbackLineBundle (testMap X f) A.line
  frame :=
    (Scheme.Modules.pullbackComp (mark e U) (testMap X f)).app A.line.val ≪≫
    (Scheme.Modules.pullbackCongr (mark_testMap e f)).app A.line.val ≪≫
    (Scheme.Modules.pullbackComp f.left (mark e T)).symm.app A.line.val ≪≫
    (Scheme.Modules.pullback f.left).mapIso A.frame ≪≫ pullbackUnitIso f.left

def tensorComparison {Y Z : Scheme.{u}} (g : Y ⟶ Z) (L M : LineBundle Z) :
    (Scheme.Modules.pullback g).obj (tensor L.val M.val) ≅
      tensor ((Scheme.Modules.pullback g).obj L.val) ((Scheme.Modules.pullback g).obj M.val) :=
  letI := isIso_pullbackTensorHom g L.property M.property
  asIso (pullbackTensorHom g L.val M.val)

def tensorPair (A B : Pair e T) : Pair e T where
  line := tensorLineBundle A.line B.line
  frame := tensorComparison (mark e T) A.line B.line ≪≫
    tensorIso A.frame B.frame ≪≫ tensorUnitLeft _

def evaluationIso {Y : Scheme.{u}} (M : LineBundle Y) :
    tensor M.val (dual M.val) ≅ unit Y :=
  let h := dualEvaluation Y M.val M.property
  letI := h.choose_spec.2
  tensorSymmetry _ _ ≪≫ asIso h.choose

def normalize (e : Over.mk (𝟙 S) ⟶ X) (T : Over S)
    (L : LineBundle (space X T)) : Pair e T :=
  let M := pullbackLineBundle (mark e T) L
  let N := dualLineBundle M
  let D := pullbackLineBundle (proj X T) N
  let cancel : (Scheme.Modules.pullback (mark e T)).obj D.val ≅ N.val :=
    (Scheme.Modules.pullbackComp (mark e T) (proj X T)).app N.val ≪≫
    (Scheme.Modules.pullbackCongr (mark_proj e T)).app N.val ≪≫
    (Scheme.Modules.pullbackId T.left).app N.val
  ⟨tensorLineBundle L D, tensorComparison (mark e T) L D ≪≫
    tensorIso (Iso.refl M.val) cancel ≪≫ evaluationIso M⟩

def lineClass (e : Over.mk (𝟙 S) ⟶ X) (T : Over S)
    (L : LineBundle (space X T)) : PicRigid e T := classOfPair (normalize e T L)

def pull (f : U ⟶ T) (a : PicRigid e T) : PicRigid e U :=
  classOfPair (pullPair f (Quotient.out (s := relation e T) a))

def product (a b : PicRigid e T) : PicRigid e T :=
  classOfPair (tensorPair (Quotient.out (s := relation e T) a)
    (Quotient.out (s := relation e T) b))

structure Representation (e : Over.mk (𝟙 S) ⟶ X) (P : Over S) where
  universal : Pair e P
  classify : ∀ T : Over S, (T ⟶ P) ≃ PicRigid e T
  natural : ∀ {U T : Over S} (f : U ⟶ T) (g : T ⟶ P),
    classify U (f ≫ g) = pull f (classify T g)
  identity : classify P (𝟙 P) = classOfPair universal

end GeoVolumeTwo.Rigid

namespace Specs.GeoVolumeTwo.PicFunctor
open _root_.GeoVolumeTwo.Rigid

variable {S : Scheme.{u}} {X : Over S}

def PairType := ∀ {S : Scheme.{u}} {X : Over S}, (Over.mk (𝟙 S) ⟶ X) → Over S → Type (u+1)
def PicRigidType := PairType.{u}
def classOfPairType := ∀ {S : Scheme.{u}} {X : Over S} {e : Over.mk (𝟙 S) ⟶ X}
  {T : Over S}, Pair e T → PicRigid e T
def productType := ∀ {S : Scheme.{u}} {X : Over S} {e : Over.mk (𝟙 S) ⟶ X}
  {T : Over S}, PicRigid e T → PicRigid e T → PicRigid e T
def pullType := ∀ {S : Scheme.{u}} {X : Over S} {e : Over.mk (𝟙 S) ⟶ X}
  {T U : Over S}, (U ⟶ T) → PicRigid e T → PicRigid e U
def lineClassType := ∀ {S : Scheme.{u}} {X : Over S} (e : Over.mk (𝟙 S) ⟶ X)
  (T : Over S), LineBundle (space X T) → PicRigid e T
def RepresentationType := PairType.{u}
def PairValue := @Pair.{u}
def RepresentationValue := @Representation.{u}

def onPairs : Prop :=
  ∀ {S : Scheme.{u}} {X : Over S} {e : Over.mk (𝟙 S) ⟶ X} {T U : Over S}
    (f : U ⟶ T) (A B : Pair e T),
    pull f (classOfPair A) = classOfPair (pullPair f A) ∧
    product (classOfPair A) (classOfPair B) = classOfPair (tensorPair A B)

def functorial : Prop :=
  ∀ {S : Scheme.{u}} {X : Over S} {e : Over.mk (𝟙 S) ⟶ X} {T U V : Over S}
    (f : U ⟶ T) (g : V ⟶ U) (a : PicRigid e T),
    pull (𝟙 T) a = a ∧ pull (g ≫ f) a = pull g (pull f a)

end Specs.GeoVolumeTwo.PicFunctor
