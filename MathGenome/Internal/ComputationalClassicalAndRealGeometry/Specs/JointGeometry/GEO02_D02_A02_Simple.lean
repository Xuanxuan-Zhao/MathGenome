import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Regular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Degree
import Mathlib.Algebra.TrivSqZeroExt.Basic

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WeierstrassCurve.Affine

universe u
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Specs.JointGeometry.ShortWeierstrass.Differential

open Regular
open Specs.JointGeometry.ShortWeierstrass.Cubic
open SchemeFoundations.Specs.IntegralCurves
open TrivSqZeroExt

attribute [local instance] Classical.decEq

variable {k : Type u} [Field k]

/-- The first-order test algebra with square-zero part `M`. -/
abbrev FirstOrder (k : Type u) (M : Type u) := TrivSqZeroExt k M

instance firstOrderLocal (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    IsLocalRing (FirstOrder k M) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, fst_sub, fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst

abbrev Test (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :=
  Spec (CommRingCat.of (FirstOrder k M))

abbrev reduction (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Spec (.of k) ⟶ Test k M :=
  Spec.map (CommRingCat.ofHom ((fstHom k k M).toRingHom))

abbrev testBase (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Test k M ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (FirstOrder k M)))

/-- A first-order point of the cubic based at the origin. -/
def AtOrigin {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] {E : Data k}
    (a : Test k M ⟶ scheme E) : Prop :=
  reduction k M ≫ a = origin E ∧ a ≫ structureMap E = testBase k M

/-- The first-order coefficient of `X/Y` at infinity. -/
def originCoordinate {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] {E : Data k}
    (a : Test k M ⟶ scheme E) : M := by
  classical
  let x := a (IsLocalRing.closedPoint (FirstOrder k M))
  let U := PlaneCurve.standardOpen (planeCurve E) 1
  exact if h : x ∈ U then
    (Scheme.stalkClosedPointTo a ((scheme E).presheaf.germ U x h
      (chartRatio E 1 0))).snd
  else 0

/-- The tangent line at infinity is identified with the ground field by `X/Y`. -/
def OriginTangentCoordinates : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) (c : k),
    ∃! a : Test k k ⟶ scheme E, AtOrigin a ∧ originCoordinate a = c

/-- In the coordinates on the two tangent lines the differential of addition
is vector addition. -/
def AdditionDifferential : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (s : Square E ⟶ scheme E),
      Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) s →
      ∀ (a : Test k k ⟶ Square E),
        AtOrigin (a ≫ pullback.fst _ _) → AtOrigin (a ≫ pullback.snd _ _) →
        AtOrigin (a ≫ s) ∧
          originCoordinate (a ≫ s) =
            originCoordinate (a ≫ pullback.fst _ _) + originCoordinate (a ≫ pullback.snd _ _)

/-- Nonvanishing of the tangent map, expressed by the map on maximal ideals
modulo their squares in the reverse direction. -/
def NonzeroDifferentialAt {E : Data k} (f : scheme E ⟶ scheme E) (x : scheme E) : Prop :=
  ∃ t ∈ IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk (f x)),
    f.stalkMap x t ∉ (IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk x)) ^ 2

/-- A nonzero derivative at the identity is detected by a first-order point. -/
def OriginDifferentialCriterion : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) (f : Endomorphism E),
    NonzeroDifferentialAt f.hom (originValue E) ↔
      ∃ a : Test k k ⟶ scheme E, AtOrigin a ∧ originCoordinate (a ≫ f.hom) ≠ 0

/-- Every geometric fibre of a group endomorphism with nonzero derivative at
the origin is simple. Pullback carries any local parameter to a local parameter. -/
def SimpleFibres : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (f : Endomorphism E),
      NonzeroDifferentialAt f.hom (originValue E) →
      nonconstant f.hom ∧
      ∀ x : scheme E, IsClosed ({f.hom x} : Set (scheme E)) →
        ∀ t : (scheme E).presheaf.stalk (f.hom x),
          Ideal.span {t} = IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk (f.hom x)) →
          Ideal.span {f.hom.stalkMap x t} =
            IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk x)

def KernelCard : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) [IsIntegral (scheme E)] (f : Endomorphism E),
      NonzeroDifferentialAt f.hom (originValue E) →
      Finite {P : Point E k // f.mapPoint k P = 0} ∧
        Nat.card {P : Point E k // f.mapPoint k P = 0} = degree f

/-- The differential of multiplication by an integer acts by that integer on
the tangent space at the identity, including negative integers and zero. -/
def IntegerDifferential : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (n : ℤ) (f : Endomorphism E),
      (∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L), f.mapPoint L P = n • P) →
      ∀ (a : Test k k ⟶ scheme E), AtOrigin a →
        originCoordinate (a ≫ f.hom) = n • originCoordinate a

end Specs.JointGeometry.ShortWeierstrass.Differential
