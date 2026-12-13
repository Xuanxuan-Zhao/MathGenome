import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHensel
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.CategoryTheory.Filtered.Final

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
universe u
noncomputable section

namespace GeoVolumeTwo.EtaStrict
variable {X : Scheme.{u}} {K : Type u} [Field K] (s : Spec (.of K) ⟶ X)

abbrev fiber := Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk s))
abbrev affineFiber := Scheme.AffineEtale.Spec X ⋙ fiber s
abbrev N := (affineFiber s).Elements
abbrev inclusion := Functor.Elements.precomp (Scheme.AffineEtale.Spec X) (fiber s)
abbrev diagram : N s ⥤ Scheme.{u} :=
  inclusion s ⋙ Functor.Elements.π (fiber s) ⋙ Scheme.Etale.forget X ⋙ Over.forget X

def Indexing : Prop :=
  EssentiallySmall.{u} (N s) ∧ IsCofiltered (N s) ∧ (inclusion s).Initial

abbrev liftPoint (i : N s) : Spec (.of K) ⟶ (diagram s).obj i := i.val.left
abbrev base (i : N s) : (diagram s).obj i ⟶ X := i.obj.hom
abbrev y (i : N s) := liftPoint s i (closedPoint K)
abbrev stalk (i : N s) := ((diagram s).obj i).presheaf.stalk (y s i)

lemma pointed {i j : N s} (a : i ⟶ j) :
    liftPoint s i ≫ (diagram s).map a = liftPoint s j :=
  congrArg (fun f => f.left) a.map_val

def transition {i j : N s} (a : i ⟶ j) : stalk s j ⟶ stalk s i :=
  eqToHom (congrArg ((diagram s).obj j).presheaf.stalk
    (congrArg (fun f : Spec (.of K) ⟶ (diagram s).obj j => f (closedPoint K))
      (pointed s a).symm)) ≫ ((diagram s).map a).stalkMap (y s i)

def compatible {T : CommRingCat.{u}} (g : ∀ i, stalk s i ⟶ T) : Prop :=
  ∀ {i j : N s} (a : i ⟶ j), transition s a ≫ g i = g j

def localColimit (H : CommRingCat.{u}) [IsLocalRing H]
    (p : ∀ i, Spec H ⟶ (diagram s).obj i) : Prop :=
  ∃ g : ∀ i, stalk s i ⟶ H, compatible s g ∧
    (∀ i, IsLocalHom (g i).hom ∧
      Spec.map (g i) ≫ ((diagram s).obj i).fromSpecStalk (y s i) = p i) ∧
    ∀ (T : CommRingCat.{u}) (h : ∀ i, stalk s i ⟶ T), compatible s h →
      ∃! f : H ⟶ T, ∀ i, g i ≫ f = h i

variable {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [IsLocalRing H]

def Universal (f : R →+* H) [IsLocalHom f] : Prop :=
  ∀ (B : Type u) [CommRing B] [HenselianLocalRing B] (b : R →+* B) [IsLocalHom b]
    (e : ResidueField H →+* ResidueField B),
    e.comp (ResidueField.map f) = ResidueField.map b →
    ∃! g : H →+* B, g.comp f = b ∧ (residue B).comp g = e.comp (residue H)

def DVR (f : R →+* H) : Prop :=
  ∀ [IsDomain R] [IsDiscreteValuationRing R], ∃ _ : IsDomain H,
    IsDiscreteValuationRing H ∧
    (∀ π : R, Irreducible π → Irreducible (f π)) ∧
    ∃ l : FractionRing R →+* FractionRing H,
      l.comp (algebraMap R (FractionRing R)) = (algebraMap H (FractionRing H)).comp f ∧
      letI := l.toAlgebra
      Algebra.IsAlgebraic (FractionRing R) (FractionRing H)

def Construction (x : X) (strict : Bool) : Prop :=
  ∃ (A : CommRingCat.{u}) (_ : HenselianLocalRing A)
    (f : X.presheaf.stalk x →+* A) (_ : IsLocalHom f)
    (e : ResidueField A →+* K)
    (p : (Functor.const (N s)).obj (Spec A) ⟶ diagram s),
    Nonempty (IsLimit (Cone.mk _ p)) ∧
    (∀ i, p.app i ≫ base s i = Spec.map (CommRingCat.ofHom f) ≫ X.fromSpecStalk x) ∧
    (∀ i, Spec.map (CommRingCat.ofHom (e.comp (residue A))) ≫ p.app i = liftPoint s i) ∧
    localColimit s A p.app ∧
    (letI := f.toAlgebra
     Module.FaithfullyFlat (X.presheaf.stalk x) A) ∧
    Universal f ∧
    (if strict then
      (letI := (ResidueField.map f).toAlgebra
       Algebra.IsSeparable (ResidueField (X.presheaf.stalk x)) (ResidueField A)) ∧
      IsSepClosed (ResidueField A) ∧ DVR f
    else Function.Bijective (ResidueField.map f))

end GeoVolumeTwo.EtaStrict

namespace Specs.GeoVolumeTwo.EtaStrict
open _root_.GeoVolumeTwo.EtaStrict

def indexing : Prop :=
  ∀ {X : Scheme.{u}} {K : Type u} [Field K] (s : Spec (.of K) ⟶ X), Indexing s

def affineLimit : Prop :=
  ∀ {X : Scheme.{u}} {K : Type u} [Field K] (s : Spec (.of K) ⟶ X),
    ∃ (A : CommRingCat.{u}) (p : (Functor.const (N s)).obj (Spec A) ⟶ diagram s)
      (q : Spec (.of K) ⟶ Spec A), Nonempty (IsLimit (Cone.mk _ p)) ∧
      ∀ i, q ≫ p.app i = liftPoint s i

def ordinary : Prop :=
  ∀ (X : Scheme.{u}) (x : X), Construction (K := X.residueField x) (X.fromSpecResidueField x) x false

def strict : Prop :=
  ∀ {X : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (s : _root_.GeoVolumeTwo.Etale.Point X K), Construction s (s (closedPoint K)) true

end Specs.GeoVolumeTwo.EtaStrict
