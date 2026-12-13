import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StackData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.Elliptic

abbrev BaseRing := Localization.Away (6 : ULift.{u} ℤ)
abbrev base := Spec (CommRingCat.of BaseRing.{u})

/-- The genus is measured after every geometric specialization. -/
structure Family (B : Scheme.{u}) where
  E : Scheme.{u}
  π : E ⟶ B
  smooth : IsSmoothRelativeCurve π
  proper : IsProper π
  geometric : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B),
    ConnectedSpace ((baseChange b).obj (Over.mk π)).left ∧
    genus (structureMap (Over.mk π) b) = 1
  origin : B ⟶ E
  section_eq : origin ≫ π = 𝟙 B

/-- A split model using formal base changes. Every family occurs along the identity. -/
structure Object (T : Over base.{u}) where
  B : Over base.{u}
  family : Family B.left
  along : T ⟶ B

namespace Object
variable {T U V : Over base.{u}}
abbrev pull (f : U ⟶ T) (x : Object T) : Object U :=
  ⟨x.B, x.family, f ≫ x.along⟩

def scheme (x : Object T) : Over T.left :=
  (baseChange x.along.left).obj (Over.mk x.family.π)

def zero (x : Object T) : T.left ⟶ x.scheme.left :=
  Limits.pullback.lift (x.along.left ≫ x.family.origin) (𝟙 _) (by simp [x.family.section_eq])

/-- Natural maps on generalized points of the pullbacks, over the test base.
Only compatibility with the distinguished section is imposed. -/
structure Map (x y : Object T) where
  app : ∀ {W : Scheme.{u}} (h : W ⟶ T.left) (p : W ⟶ x.family.E),
    p ≫ x.family.π = h ≫ x.along.left → (W ⟶ y.family.E)
  above : ∀ {W} (h : W ⟶ T.left) p e, app h p e ≫ y.family.π = h ≫ y.along.left
  natural : ∀ {W Z} (k : Z ⟶ W) (h : W ⟶ T.left) p e,
    k ≫ app h p e = app (k ≫ h) (k ≫ p) (by rw [Category.assoc, e, Category.assoc])
  pointed : ∀ {W} (h : W ⟶ T.left),
    app h ((h ≫ x.along.left) ≫ x.family.origin) (by simp [x.family.section_eq]) =
      (h ≫ y.along.left) ≫ y.family.origin

variable {x y z : Object T}
def Map.refl (x : Object T) : Map x x where
  app _ p _ := p
  above _ _ e := e
  natural _ _ _ _ := rfl
  pointed _ := rfl

def Map.thenMap (a : Map x y) (b : Map y z) : Map x z where
  app h p e := b.app h (a.app h p e) (a.above h p e)
  above _ _ _ := b.above _ _ _
  natural k h p e := by rw [b.natural]; congr 1; exact a.natural k h p e
  pointed h := by rw [← b.pointed h]; congr 1; exact a.pointed h

def Map.pre (f : U ⟶ T) (a : Map x y) : Map (pull f x) (pull f y) where
  app h p e := a.app (h ≫ f.left) p (e.trans (Category.assoc _ _ _).symm)
  above h p e := (a.above _ _ _).trans (Category.assoc _ _ _)
  natural k h p e := by rw [a.natural]; congr 1
  pointed h := by
    simp only [pull, Over.comp_left, ← Category.assoc]
    exact a.pointed _

@[ext] lemma Map.ext {a b : Map x y}
    (h : ∀ {W} (i : W ⟶ T.left) p e, a.app i p e = b.app i p e) : a = b := by
  cases a; cases b; congr 1; funext W i p e; exact h i p e

@[ext] structure Arrow (x y : Object T) where
  hom : Map x y
  inv : Map y x
  left : hom.thenMap inv = .refl x
  right : inv.thenMap hom = .refl y

def Arrow.refl (x : Object T) : Arrow x x := ⟨.refl x, .refl x, rfl, rfl⟩
def Arrow.symm (a : Arrow x y) : Arrow y x := ⟨a.inv, a.hom, a.right, a.left⟩
def Arrow.trans (a : Arrow x y) (b : Arrow y z) : Arrow x z where
  hom := a.hom.thenMap b.hom
  inv := b.inv.thenMap a.inv
  left := by
    change (a.hom.thenMap (b.hom.thenMap b.inv)).thenMap a.inv = _
    rw [b.left]; exact a.left
  right := by
    change (b.inv.thenMap (a.inv.thenMap a.hom)).thenMap b.hom = _
    rw [a.right]; exact b.right

def Arrow.pre (f : U ⟶ T) (a : Arrow x y) : Arrow (pull f x) (pull f y) :=
  ⟨a.hom.pre f, a.inv.pre f, congrArg (Map.pre f) a.left, congrArg (Map.pre f) a.right⟩

lemma Arrow.hext {x' y' : Object T} (hx : x = x') (hy : y = y')
    {a : Arrow x y} {b : Arrow x' y'}
    (h : ∀ {W} (i : W ⟶ T.left) p p' e e', HEq p p' →
      HEq (a.hom.app i p e) (b.hom.app i p' e'))
    (k : ∀ {W} (i : W ⟶ T.left) p p' e e', HEq p p' →
      HEq (a.inv.app i p e) (b.inv.app i p' e')) : HEq a b := by
  subst x' y'
  exact heq_of_eq (Arrow.ext (Map.ext fun i p e => eq_of_heq (h i p p e e HEq.rfl))
    (Map.ext fun i p e => eq_of_heq (k i p p e e HEq.rfl)))

lemma Map.app_eq (a : Map x y) {W : Scheme.{u}} {i j : W ⟶ T.left} {p q : W ⟶ x.family.E}
    {e e'} (h : i = j) (k : HEq p q) : HEq (a.app i p e) (a.app j q e') := by
  subst j; cases k; rfl

lemma pullId (x : Object T) : pull (𝟙 _) x = x := by simp [pull]
lemma pullComp (g : V ⟶ U) (f : U ⟶ T) (x : Object T) :
    pull g (pull f x) = pull (g ≫ f) x := by simp [pull]
end Object

open Object in
def moduli : Stacks.System base.{u} where
  Obj := Object
  Hom := Arrow
  id := Arrow.refl
  comp := Arrow.trans
  inv := Arrow.symm
  unitL _ := rfl
  unitR _ := rfl
  assoc _ _ _ := rfl
  cancelL a := Arrow.ext a.right a.right
  cancelR a := Arrow.ext a.left a.left
  pull := pull
  pull_id := pullId
  pull_comp := pullComp
  res f := fun {_ _} a => Arrow.pre f a
  res_id a := Arrow.hext (pullId _) (pullId _)
    (fun i _ _ _ _ h => a.hom.app_eq (Category.comp_id i) h)
    (fun i _ _ _ _ h => a.inv.app_eq (Category.comp_id i) h)
  res_comp g f := fun {_ _} a => Arrow.hext (pullComp g f _) (pullComp g f _)
    (fun i _ _ _ _ h => a.hom.app_eq (Category.assoc i g.left f.left) h)
    (fun i _ _ _ _ h => a.inv.app_eq (Category.assoc i g.left f.left) h)
  map_id _ _ := rfl
  map_comp _ := fun {_ _ _} _ _ => rfl

abbrev Poly := MvPolynomial Bool BaseRing.{u}
def disc : Poly.{u} := 4 * MvPolynomial.X false ^ 3 + 27 * MvPolynomial.X true ^ 2
abbrev Coord := Localization.Away disc.{u}
def coeff (i : Bool) : Coord.{u} := algebraMap Poly Coord (MvPolynomial.X i)

def U : Over base.{u} :=
  Over.mk (Spec.map (CommRingCat.ofHom
    ((algebraMap Poly Coord).comp (MvPolynomial.C : BaseRing →+* Poly))))

def functions (X : Scheme.{u}) (A : CommRingCat.{u}) :
    (X ⟶ Spec A) ≃ (A ⟶ Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (op A)).symm.trans (opEquiv _ _)

lemma base_unique {X : Scheme.{u}} (f g : X ⟶ base) : f = g := by
  apply (functions X (CommRingCat.of BaseRing)).injective
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (6 : ULift ℤ))
  exact congrArg CommRingCat.Hom.hom (CommRingCat.isInitial.hom_ext
    (CommRingCat.ofHom _) (CommRingCat.ofHom _))

variable {T V : Over base.{u}}
def params (p : T ⟶ U) : Coord →+* Γ(T.left, ⊤) :=
  (functions T.left (CommRingCat.of Coord) p.left).hom

lemma params_comp (k : V ⟶ T) (p : T ⟶ U) (c : Coord) :
    params (k ≫ p) c = k.left.appTop.hom (params p c) := rfl

def weight (i : Bool) : ℕ := if i then 6 else 4

def scaledPoly {R : Type u} [CommRing R] (r : Rˣ) (p : Coord.{u} →+* R) :
    Poly.{u} →+* R :=
  MvPolynomial.eval₂Hom ((p.comp (algebraMap Poly Coord)).comp MvPolynomial.C)
    (fun i => (r : R) ^ weight i * p (coeff i))

lemma scaled_unit {R : Type u} [CommRing R] (r : Rˣ) (p : Coord.{u} →+* R) :
    IsUnit (scaledPoly r p disc) := by
  have h : scaledPoly r p disc = (r : R)^12 * p (algebraMap Poly Coord disc) := by
    simp [disc, scaledPoly, weight, coeff, map_ofNat]
    ring
  rw [h]
  exact (r.isUnit.pow 12).mul ((IsLocalization.Away.algebraMap_isUnit disc).map p)

def scale {R : Type u} [CommRing R] (r : Rˣ) (p : Coord.{u} →+* R) :
    Coord.{u} →+* R := IsLocalization.Away.lift disc (scaled_unit r p)

lemma scale_coeff {R : Type u} [CommRing R] (r : Rˣ) (p : Coord.{u} →+* R) (i : Bool) :
    scale r p (coeff i) = (r : R) ^ weight i * p (coeff i) := by
  unfold scale coeff
  rw [IsLocalization.Away.lift_eq]
  simp [scaledPoly, coeff]

lemma params_ext (p q : T ⟶ U) (h : ∀ i, params p (coeff i) = params q (coeff i)) :
    p = q := by
  apply Over.OverMorphism.ext
  apply (functions T.left (CommRingCat.of Coord)).injective
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers disc)
  apply MvPolynomial.ringHom_ext _ h
  let f := (params p |>.comp (algebraMap Poly Coord)).comp (MvPolynomial.C : BaseRing →+* Poly)
  let g := (params q |>.comp (algebraMap Poly Coord)).comp (MvPolynomial.C : BaseRing →+* Poly)
  have e : f = g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (6 : ULift ℤ))
    exact congrArg CommRingCat.Hom.hom (CommRingCat.isInitial.hom_ext
      (CommRingCat.ofHom _) (CommRingCat.ofHom _))
  exact fun a => DFunLike.congr_fun e a

abbrev G := gm base.{u}

def act (r : T ⟶ G) (p : T ⟶ U) : T ⟶ U :=
  Over.homMk ((functions T.left (CommRingCat.of Coord)).symm
    (CommRingCat.ofHom (scale (gmEquiv T r) (params p)))) (base_unique _ _)

lemma act_coeff (r : T ⟶ G) (p : T ⟶ U) (i : Bool) :
    params (act r p) (coeff i) = (gmEquiv T r).val ^ weight i * params p (coeff i) := by
  have e : params (act r p) = scale (gmEquiv T r) (params p) :=
    congrArg CommRingCat.Hom.hom ((functions T.left (CommRingCat.of Coord)).apply_symm_apply _)
  rw [e, scale_coeff]

lemma act_natural (k : V ⟶ T) (r : T ⟶ G) (p : T ⟶ U) :
    k ≫ act r p = act (k ≫ r) (k ≫ p) := by
  apply params_ext
  intro i
  rw [params_comp, act_coeff, act_coeff, params_comp, map_mul, map_pow]
  rfl

open MonObj GrpObj ModObj
lemma act_one (p : T ⟶ U) : act 1 p = p := by
  have e : gmEquiv T 1 = 1 := ((gmIso base).hom.app (op T)).hom.map_one
  apply params_ext
  intro i
  rw [act_coeff, e, Units.val_one, one_pow, _root_.one_mul]

lemma act_mul (r s : T ⟶ G) (p : T ⟶ U) :
    act (r * s) p = act r (act s p) := by
  have e : gmEquiv T (r * s) = gmEquiv T r * gmEquiv T s :=
    ((gmIso base).hom.app (op T)).hom.map_mul r s
  apply params_ext
  intro i
  rw [act_coeff, act_coeff, act_coeff, e, Units.val_mul, mul_pow, _root_.mul_assoc]

open MonObj in
instance action : ModObj G.{u} U where
  smul := act (fst G U) (snd G U)
  one_smul := by
    change η[G] ▷ U ≫ act _ _ = (λ_ U).hom
    rw [act_natural]
    rw [whiskerRight_fst, whiskerRight_snd, leftUnitor_hom]
    refine Eq.trans ?_ (act_one _)
    congr 1
  mul_smul := by
    change μ[G] ▷ U ≫ act _ _ = (α_ G G U).hom ≫ G ◁ act _ _ ≫ act _ _
    rw [act_natural, ← Category.assoc, act_natural]
    rw [whiskerRight_fst, whiskerRight_snd]
    have e : fst (G ⊗ G) U ≫ μ[G] = (fst (G ⊗ G) U ≫ fst G G) * (fst (G ⊗ G) U ≫ snd G G) := by
      rw [Hom.mul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    rw [e, act_mul]
    simp [act_natural]

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

/-- The homogeneous equation on coordinates in any trivialization. -/
def equation {R : Type u} [CommRing R] (a b x y z : R) : Prop :=
  y^2 * z = x^3 + a * x * z^2 + b * z^3

/-- Scheme-theoretic functor of points of the plane cubic over a parameter p.
Test the equation in the coordinate rings on all three standard charts. -/
def OnCubic (p : T ⟶ U) (C : StandardCharts T.left 2)
    {W : Over T.left} (q : W ⟶ projectiveSpace T.left 2) : Prop :=
  ∀ i : Fin 3,
    let D := q.left ⁻¹ᵁ C.opens i
    let c := fun j => q.left.app (C.opens i) (C.coord i j)
    let a := fun j => W.hom.appLE ⊤ D (by simp) (params p (coeff j))
    equation (a false) (a true) (c 0) (c 1) (c 2)

/-- The distinguished point in the y-chart, in which y/y = 1. -/
def IsInfinity {B : Scheme.{u}} (C : StandardCharts B 2)
    {W : Over B} (q : W ⟶ projectiveSpace B 2) : Prop :=
  (q.left ⁻¹ᵁ C.opens 1) = ⊤ ∧
    q.left.app (C.opens 1) (C.coord 1 0) = 0 ∧
    q.left.app (C.opens 1) (C.coord 1 2) = 0

/-- A realization of the pointed equation. Factorization is tested on arbitrary
schemes, including nonreduced tests. -/
structure PointedCubic (p : T ⟶ U) (C : StandardCharts T.left 2) where
  curve : Over T.left
  inclusion : curve ⟶ projectiveSpace T.left 2
  closed : IsClosedImmersion inclusion.left
  represents : ∀ {W : Over T.left} (q : W ⟶ projectiveSpace T.left 2),
    OnCubic p C q ↔ ∃! f : W ⟶ curve, f ≫ inclusion = q
  origin : Over.mk (𝟙 T.left) ⟶ curve
  marked : IsInfinity C (origin ≫ inclusion)

end GeoVolumeTwo.Elliptic

namespace Specs.GeoVolumeTwo.EllipticData
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

def BaseRingType := Type u
abbrev BaseRingValue := @GeoVolumeTwo.Elliptic.BaseRing.{u}
def baseType := Scheme.{u}
abbrev baseValue := @GeoVolumeTwo.Elliptic.base.{u}
def FamilyType := Scheme.{u} → Type (u+1)
abbrev FamilyValue := @GeoVolumeTwo.Elliptic.Family.{u}
def ObjectType := Over base.{u} → Type (u+1)
abbrev ObjectValue := @GeoVolumeTwo.Elliptic.Object.{u}
def ArrowType := ∀ {T : Over base.{u}}, Object T → Object T → Type (u+1)
abbrev ArrowValue := @GeoVolumeTwo.Elliptic.Object.Arrow.{u}
def schemeType := ∀ {T : Over base.{u}}, Object T → Over T.left
abbrev schemeValue := @GeoVolumeTwo.Elliptic.Object.scheme.{u}
def zeroType := ∀ {T : Over base.{u}} (x : Object T), T.left ⟶ x.scheme.left
abbrev zeroValue := @GeoVolumeTwo.Elliptic.Object.zero.{u}
def moduliType := Stacks.System.{u,u+1,u+1} base
abbrev moduliValue := @GeoVolumeTwo.Elliptic.moduli.{u}
def discType := Poly.{u}
abbrev discValue := @GeoVolumeTwo.Elliptic.disc.{u}
def CoordType := Type u
abbrev CoordValue := @GeoVolumeTwo.Elliptic.Coord.{u}
def UType := Over base.{u}
abbrev UValue := @GeoVolumeTwo.Elliptic.U.{u}
def paramsType := ∀ {T : Over base.{u}}, (T ⟶ U) → Coord.{u} →+* Γ(T.left, ⊤)
abbrev paramsValue := @GeoVolumeTwo.Elliptic.params.{u}
def actType := ∀ {T : Over base.{u}}, (T ⟶ G) → (T ⟶ U) → (T ⟶ U)
abbrev actValue := @GeoVolumeTwo.Elliptic.act.{u}
def actionType := ModObj G.{u} U
abbrev actionValue := @GeoVolumeTwo.Elliptic.action.{u}
def equationType := ∀ {R : Type u} [CommRing R], R → R → R → R → R → Prop
abbrev equationValue := @GeoVolumeTwo.Elliptic.equation.{u}
def OnCubicType := ∀ {T : Over base.{u}}, (T ⟶ U) → StandardCharts T.left 2 →
  ∀ {W : Over T.left}, (W ⟶ projectiveSpace T.left 2) → Prop
abbrev OnCubicValue := @GeoVolumeTwo.Elliptic.OnCubic.{u}
def IsInfinityType := ∀ {B : Scheme.{u}}, StandardCharts B 2 →
  ∀ {W : Over B}, (W ⟶ projectiveSpace B 2) → Prop
abbrev IsInfinityValue := @GeoVolumeTwo.Elliptic.IsInfinity.{u}
def PointedCubicType := ∀ {T : Over base.{u}}, (T ⟶ U) → StandardCharts T.left 2 → Type (u+1)
abbrev PointedCubicValue := @GeoVolumeTwo.Elliptic.PointedCubic.{u}

end Specs.GeoVolumeTwo.EllipticData
