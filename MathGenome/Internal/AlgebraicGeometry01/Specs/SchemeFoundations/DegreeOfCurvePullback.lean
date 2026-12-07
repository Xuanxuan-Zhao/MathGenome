import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteMapsOfNormalCurves

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralCurves
open SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.CurveDivisorDegree

universe u

namespace Specs.SchemeFoundations.DegreeOfCurvePullback

noncomputable section

def ramificationIndexType :=
  ∀ {X Y : Scheme.{u}} (_f : X ⟶ Y), X → ℕ

/-- The length of the local quotient by the pullback of the target maximal ideal.
For the maps of curves in CUR03 this is the order of any target uniformizer. -/
def ramificationIndexValue {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x)
    ((X.presheaf.stalk x) ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)).toNat

def uniformizerOrderType : Prop :=
  ∀ {k : Type u} [Field k] (X Y : NormalProperCurve k)
    (f : X.scheme ⟶ Y.scheme), f ≫ Y.structureMap = X.structureMap →
    nonconstant f → ∀ (x : X.scheme), IsClosed ({f x} : Set Y.scheme) →
    ∀ (t : Y.scheme.presheaf.stalk (f x)),
      Ideal.span {t} = IsLocalRing.maximalIdeal (Y.scheme.presheaf.stalk (f x)) →
      Scheme.ord (algebraMap (X.scheme.presheaf.stalk x) X.scheme.functionField
        (f.stalkMap x t)) x = (ramificationIndexValue f x : ℤ)

/-- The sum is indexed by the points of the actual fibre using the induced
field map at each source point. -/
def fibreDegreeType : Prop :=
  ∀ {k : Type u} [Field k] (X Y : NormalProperCurve k)
    (f : X.scheme ⟶ Y.scheme), f ≫ Y.structureMap = X.structureMap →
    nonconstant f → ∃ h : IsDominant f,
      letI : IsDominant f := h
      letI := (genericStalkMap f).hom.toAlgebra
      ∀ (y : Y.scheme), IsClosed ({y} : Set Y.scheme) →
        ({x : X.scheme | f x = y} : Set X.scheme).Finite ∧
        (∑ᶠ x : {x : X.scheme // f x = y}, ramificationIndexValue f x.val * f.residueDegree x.val) =
          Module.finrank Y.scheme.functionField X.scheme.functionField

/-- A divisor pullback is specified on the shared Cartier divisors by its local
equations. Its Weil coefficients and degree are computed on all divisors. -/
def divisorPullbackType : Prop :=
  ∀ {k : Type u} [Field k] (X Y : NormalProperCurve k)
    (f : X.scheme ⟶ Y.scheme), f ≫ Y.structureMap = X.structureMap →
    nonconstant f → ∃ h : IsDominant f,
      letI : IsDominant f := h
      letI := (genericStalkMap f).hom.toAlgebra
      ∃ p : CartierDiv Y.scheme →+ CartierDiv X.scheme,
        (∀ (C : CartierDiv Y.scheme) (U : Y.scheme.Opens) (a : Y.scheme.functionFieldˣ),
          HasEquation C U a →
          HasEquation (p C) (f ⁻¹ᵁ U) (Units.map (functionFieldPullback f).toMonoidHom a)) ∧
        ∀ (C : CartierDiv Y.scheme) (D : WeilDiv Y.scheme), IsWeilImage Y C D →
          (∃ E : WeilDiv X.scheme, IsWeilImage X (p C) E) ∧
          ∀ E : WeilDiv X.scheme, IsWeilImage X (p C) E →
            (∀ x : X.scheme,
              weilCoefficient E x = (ramificationIndexValue f x : ℤ) *
                weilCoefficient D (f x)) ∧
            degreeValue X E =
              (Module.finrank Y.scheme.functionField X.scheme.functionField : ℤ) * degreeValue Y D

def weightedSumType : Prop := CurveDivisorDegree.weightedSumType.{u}

def eulerFormulaType : Prop := CurveDivisorDegree.eulerFormulaType.{u}

def principalDegreeZeroType : Prop := CurveDivisorDegree.principalDegreeZeroType.{u}

def finiteLocallyFreeDegreeType : Prop :=
  SchemeFoundations.Specs.FiniteMapsOfNormalCurves.finiteLocallyFreeDegreeType.{u}

end

end Specs.SchemeFoundations.DegreeOfCurvePullback
