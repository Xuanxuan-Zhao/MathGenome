import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Ring.Constructions

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj ModObj Opposite
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo

variable {S B : Scheme.{u}} (G : Over S) [GrpObj G] (X : Over S)

abbrev groupUnit : 𝟙_ (Over S) ⟶ G := η[G]
abbrev groupMul : G ⊗ G ⟶ G := μ[G]
abbrev groupInv : G ⟶ G := ι[G]
abbrev groupPoints := yonedaGrpObj G
abbrev leftAction := ModObj G X
/-- A right action is stored as the left action (g,x) ↦ x·g⁻¹. -/
abbrev rightAction := ModObj G X
abbrev leftMap [ModObj G X] : G ⊗ X ⟶ X := γ[G,X]
def rightMap [ModObj G X] : X ⊗ G ⟶ X :=
  lift (snd X G ≫ ι[G]) (fst X G) ≫ γ[G,X]

variable {X} {Y : Over S} [ModObj G X] [ModObj G Y]
/-- For two left or two right actions, or from a right to a left action
with the inverse convention of DES03. -/
abbrev equivariant (f : X ⟶ Y) := IsModHom G f

abbrev changeGroup (b : B ⟶ S) : GrpObj ((baseChange b).obj G) :=
  Functor.grpObjObj

open Functor.LaxMonoidal in
@[instance_reducible] def changeAction (X : Over S) [ModObj G X] (b : B ⟶ S) :
    ModObj ((baseChange b).obj G) ((baseChange b).obj X) where
  smul := Functor.LaxMonoidal.μ (baseChange b) G X ≫ (baseChange b).map γ[G,X]
  one_smul := by
    change η[(baseChange b).obj G] ▷ _ ≫ _ = (λ_ _).hom
    simp [← Functor.map_comp]
  mul_smul := by
    change (MonObj.mul (X := (baseChange b).obj G) ▷ _) ≫ _ =
      (α_ _ _ _).hom ≫ _ ◁ _ ≫ _
    simp_rw [Functor.obj.μ_def, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
    slice_lhs 3 4 => rw [← Functor.map_comp, ModObj.mul_smul_self]
    simp

abbrev laurentRing := CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ))

def gm (S : Scheme.{u}) : Over S := (Over.star S).obj (Spec laurentRing)

def unitGroups (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  (Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

open LaurentPolynomial in
def laurentEquiv (R : CommRingCat.{u}) : (laurentRing ⟶ R) ≃ Rˣ where
  toFun f := Units.map f.hom.toMonoidHom (isUnit_T 1).unit
  invFun x := CommRingCat.ofHom (eval₂ (CommRingCat.isInitial.to R).hom x)
  right_inv x := by
    apply Units.ext
    change eval₂ _ x (T 1) = x.val
    simp
  left_inv f := by
    let x := Units.map f.hom.toMonoidHom (isUnit_T 1).unit
    let e := eval₂ (CommRingCat.isInitial.to R).hom x
    have h : e (T 1) = f.hom (T 1) := by
      rw [show e (T 1) = x.val by simp [e]]
      rfl
    have hc : (CommRingCat.isInitial.to R) = CommRingCat.ofHom C ≫ f :=
      CommRingCat.isInitial.hom_ext _ _
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (ULift.{u} ℤ)))
    apply Polynomial.ringHom_ext
    · intro a
      change e (Polynomial.toLaurent (Polynomial.C a)) = f.hom (Polynomial.toLaurent (Polynomial.C a))
      rw [Polynomial.toLaurent_C, show e (C a) = _ from eval₂_C _ x a, hc]
      rfl
    · change e (Polynomial.toLaurent Polynomial.X) = f.hom (Polynomial.toLaurent Polynomial.X)
      rw [Polynomial.toLaurent_X, h]

def gmEquiv (X : Over S) : (X ⟶ gm S) ≃ Γ(X.left, ⊤)ˣ :=
  ((Over.forgetAdjStar S).homEquiv X (Spec laurentRing)).symm.trans <|
    ((ΓSpec.adjunction.homEquiv X.left (op laurentRing)).symm.trans
      (opEquiv _ _)).trans (laurentEquiv _)

def gmRep (S : Scheme.{u}) : (unitGroups S ⋙ forget _).RepresentableBy (gm S) where
  homEquiv := gmEquiv _
  homEquiv_comp := by
    intro X Y f g
    change gmEquiv X (f ≫ g) = _
    unfold gmEquiv
    rfl

instance gmGroup (S : Scheme.{u}) : GrpObj (gm S) :=
  GrpObj.ofRepresentableBy _ (unitGroups S) (gmRep S)

def gmIso (S : Scheme.{u}) : yonedaGrpObj (gm S) ≅ unitGroups S :=
  yonedaGrpObjIsoOfRepresentableBy _ _ (gmRep S)

end GeoVolumeTwo
namespace Specs.GeoVolumeTwo.GroupData
open _root_.GeoVolumeTwo

def groupUnitType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], 𝟙_ (Over S) ⟶ G

def groupMulType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], G ⊗ G ⟶ G

def groupInvType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], G ⟶ G

def groupPointsType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], (Over S)ᵒᵖ ⥤ GrpCat.{u}

def leftActionType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (_X : Over S), Type u

def rightActionType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (_X : Over S), Type u

def leftMapType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (X : Over S) [ModObj G X], G ⊗ X ⟶ X

def rightMapType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (X : Over S) [ModObj G X], X ⊗ G ⟶ X

def equivariantType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S} [ModObj G X] [ModObj G Y], (X ⟶ Y) → Prop

def changeGroupType := ∀ {S B : Scheme.{u}} (G : Over S) [GrpObj G] (b : B ⟶ S), GrpObj ((baseChange b).obj G)

def changeActionType := ∀ {S B : Scheme.{u}} (G : Over S) [GrpObj G] (X : Over S) [ModObj G X] (b : B ⟶ S), ModObj ((baseChange b).obj G) ((baseChange b).obj X)

def gmType := ∀ S : Scheme.{u}, Over S

def gmGroupType := ∀ S : Scheme.{u}, GrpObj (gm S)

def gmEquivType := ∀ {S : Scheme.{u}} (X : Over S), (X ⟶ gm S) ≃ Γ(X.left, ⊤)ˣ

def gmIsoType := ∀ S : Scheme.{u}, yonedaGrpObj (gm S) ≅ unitGroups S

def testEquality : Prop := ∀ {S : Scheme.{u}} {X Y : Over S} (f g : X ⟶ Y),
    f = g ↔ ∀ (T : Over S) (x : T ⟶ X), x ≫ f = x ≫ g

def groupLaws : Prop := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (T : Over S) (g h k : T ⟶ G),
    (1 : T ⟶ G) = toUnit T ≫ groupUnit G ∧
    g * h = lift g h ≫ groupMul G ∧ g⁻¹ = g ≫ groupInv G ∧
    1 * g = g ∧ g * 1 = g ∧ (g * h) * k = g * (h * k) ∧ g⁻¹ * g = 1 ∧ g * g⁻¹ = 1

def actionLaws : Prop := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (X : Over S) [ModObj G X]
    (T : Over S) (x : T ⟶ X) (g h : T ⟶ G),
    let l := fun a y => lift a y ≫ leftMap G X
    let r := fun y a => lift y a ≫ rightMap G X
    l 1 x = x ∧ l (g * h) x = l g (l h x) ∧
    r x g = l g⁻¹ x ∧ r x 1 = x ∧ r (r x g) h = r x (g * h)

def equivariantIff : Prop := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S}
    [ModObj G X] [ModObj G Y] (f : X ⟶ Y),
    equivariant G f ↔ ∀ (T : Over S) (x : T ⟶ X) (g : T ⟶ G),
      lift x g ≫ rightMap G X ≫ f = lift g⁻¹ (x ≫ f) ≫ leftMap G Y

def changeEquivariant : Prop := ∀ {S B : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S}
    [ModObj G X] [ModObj G Y] (f : X ⟶ Y) (b : B ⟶ S), equivariant G f →
    letI := changeAction G X b
    letI := changeAction G Y b
    equivariant ((baseChange b).obj G) ((baseChange b).map f)

end Specs.GeoVolumeTwo.GroupData
