import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Ideal.Cotangent

/-! Tangent lifts, the cotangent fibre, and the rational cotangent space. -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace Specs.SchemeFoundations.FibreTangentVectors

noncomputable section

abbrev DualNumbers (K : Type u) := TrivSqZeroExt K K

abbrev constant {K : CommRingCat.{u}} : K ⟶ CommRingCat.of (DualNumbers K) :=
  CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)

abbrev reduction {K : CommRingCat.{u}} : CommRingCat.of (DualNumbers K) ⟶ K :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom

/-- Lifts of the specified field-valued point, with the constant base map. -/
abbrev SchemeLifts {K A : CommRingCat.{u}} (Y : Scheme.{u}) (p : Spec K ⟶ Y)
    (g : Y ⟶ Spec A) (a : A ⟶ K) :=
  { t : Spec (CommRingCat.of (DualNumbers K)) ⟶ Y //
    Spec.map reduction ≫ t = p ∧ t ≫ g = Spec.map (a ≫ constant) }

/-- The actual fibre point and its structural map over the residue field of the base. -/
abbrev TangentLifts {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  SchemeLifts _ (f.asFiberHom x) (f.fiberToSpecResidueField (f x)) (f.residueFieldMap x)

/-- Ring lifts of the residue homomorphism, with zero epsilon coefficient on the base. -/
abbrev RingLifts {A B K : CommRingCat.{u}} (a : A ⟶ B) (r : B ⟶ K) :=
  { j : B ⟶ CommRingCat.of (DualNumbers K) //
    j ≫ reduction = r ∧ a ≫ j = a ≫ r ≫ constant }

abbrev StalkRingLifts {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  RingLifts (f.stalkMap x) (X.residue x)

private abbrev differentialAdditivePresheaf {X S : Scheme.{u}} (f : X ⟶ S) :
    X.carrier.Presheaf Ab.{u} :=
  (RelativeDifferentialSheaf.relativeDifferentials f).val.presheaf

abbrev DifferentialStalk {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  ((differentialAdditivePresheaf f).stalk x : Type u)

set_option backward.isDefEq.respectTransparency false in
instance differentialStalkModule {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Module (X.presheaf.stalk x) (DifferentialStalk f x) := by
  change Module (X.presheaf.stalk x) ((differentialAdditivePresheaf f).stalk x)
  infer_instance

/-- The cotangent fibre of the shared relative differential sheaf. -/
abbrev CotangentFibre {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  letI : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  (X.residueField x) ⊗[(X.presheaf.stalk x)] DifferentialStalk f x

abbrev DifferentialDual {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  CotangentFibre f x →ₗ[X.residueField x] X.residueField x

/-- The scalar base map into the local ring of the fibre. -/
abbrev fibreLocalBase {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    S.residueField (f x) ⟶ (f.fiber (f x)).presheaf.stalk (f.asFiber x) :=
  (Scheme.ΓSpecIso _).inv ≫ (f.fiberToSpecResidueField (f x)).appTop ≫
    (f.fiber (f x)).presheaf.germ ⊤ (f.asFiber x) trivial

/-- The map on the fibre local ring induced by the specified point. -/
abbrev fibreLocalResidue {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    (f.fiber (f x)).presheaf.stalk (f.asFiber x) ⟶ X.residueField x :=
  ((f.fiber (f x)).presheaf.stalkCongr
    (Inseparable.of_eq (f.asFiberHom_apply x (IsLocalRing.closedPoint (X.residueField x))).symm)).hom ≫
      Scheme.stalkClosedPointTo (f.asFiberHom x)

/-- At a rational point the inverse of the residue extension makes the fibre
local ring a κ(x)-algebra via its structural homomorphism. -/
abbrev rationalSection {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [IsIso (f.residueFieldMap x)] :=
  inv (f.residueFieldMap x) ≫ fibreLocalBase f x

abbrev FibreCotangent {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  (IsLocalRing.maximalIdeal ((f.fiber (f x)).presheaf.stalk (f.asFiber x))).Cotangent

abbrev RationalDual {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [IsIso (f.residueFieldMap x)] :=
  letI := (rationalSection f x).hom.toAlgebra
  FibreCotangent f x →ₗ[X.residueField x] X.residueField x

structure TangentIdentification {X S : Scheme.{u}} (f : X ⟶ S) (x : X) where
  localLifts : TangentLifts f x ≃ StalkRingLifts f x
  projected_lift (t : TangentLifts f x) :
    t.val ≫ f.fiberι (f x) = Spec.map (localLifts t).val ≫ X.fromSpecStalk x
  group : AddCommGroup (TangentLifts f x)
  module :
    letI := group
    Module (X.residueField x) (TangentLifts f x)
  dual :
    letI := group
    letI := module
    TangentLifts f x ≃ₗ[X.residueField x] DifferentialDual f x
  dual_apply (t : TangentLifts f x) (U : X.Opens) (hx : x ∈ U) (b : Γ(X, U)) :
    letI : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
    letI := group
    letI := module
    dual t (1 ⊗ₜ[(X.presheaf.stalk x)]
      (RelativeDifferentialSheaf.relativeDifferentials f).presheaf.germ U x hx
        ((RelativeDifferentialSheaf.relativeDifferential f).d b)) =
      ((localLifts t).val (X.presheaf.germ U x hx b)).snd
  operations :
    letI := group
    letI := module
    (∀ b, ((localLifts 0).val b).snd = 0) ∧
    (∀ (t t' : TangentLifts f x) b, ((localLifts (t + t')).val b).snd =
      ((localLifts t).val b).snd + ((localLifts t').val b).snd) ∧
    (∀ (c : X.residueField x) (t : TangentLifts f x) b, ((localLifts (c • t)).val b).snd =
      c * ((localLifts t).val b).snd)
  zero_lift :
    letI := group
    (0 : TangentLifts f x).val = Spec.map constant ≫ f.asFiberHom x

def tangent_dual : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X), Nonempty (TangentIdentification f x)

def rational_tangent_dual : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X) [IsIso (f.residueFieldMap x)],
  ∃ t : TangentIdentification f x,
    letI := t.group
    letI := t.module
    ∃ e : TangentLifts f x ≃ₗ[X.residueField x] RationalDual f x,
      ∀ l : TangentLifts f x,
        ∃ j : (f.fiber (f x)).presheaf.stalk (f.asFiber x) ⟶
              CommRingCat.of (DualNumbers (X.residueField x)),
          j ≫ reduction = fibreLocalResidue f x ∧
          fibreLocalBase f x ≫ j = fibreLocalBase f x ≫ fibreLocalResidue f x ≫ constant ∧
          l.val = Spec.map j ≫ (f.fiber (f x)).fromSpecStalk (f.asFiber x) ∧
          ∀ b : IsLocalRing.maximalIdeal ((f.fiber (f x)).presheaf.stalk (f.asFiber x)),
            e l ((IsLocalRing.maximalIdeal _).toCotangent b) = (j b.val).snd

end

end Specs.SchemeFoundations.FibreTangentVectors
