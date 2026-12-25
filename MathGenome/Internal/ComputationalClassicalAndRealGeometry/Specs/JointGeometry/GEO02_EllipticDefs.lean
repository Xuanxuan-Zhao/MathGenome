import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PlaneCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! The short Weierstrass objects of GEO02-D02-A01 and GEO02-D02-A02. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass

open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientPiece)

attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq

variable {k : Type u} [Field k]

/-- The affine equation is `y² = x³ + A*x + B`. -/
def weierstrass (A B : k) : WeierstrassCurve k := ⟨0, 0, 0, A, B⟩

/-- The discriminant condition expresses nonsingularity of the projective cubic. -/
structure Data (k : Type u) [Field k] where
  A : k
  B : k
  nonsingular : (weierstrass A B).Δ ≠ 0

def polynomial (A B : k) : MvPolynomial (Fin 3) k :=
  X 1 ^ 2 * X 2 - (X 0 ^ 3 + C A * X 0 * X 2 ^ 2 + C B * X 2 ^ 3)

theorem polynomial_homogeneous (A B : k) : IsHomogeneous (polynomial A B) 3 := by
  have hx := isHomogeneous_X k (0 : Fin 3)
  have hy := isHomogeneous_X k (1 : Fin 3)
  have hz := isHomogeneous_X k (2 : Fin 3)
  exact ((hy.pow 2).mul hz).sub
    (((hx.pow 3).add (((isHomogeneous_C _ A).mul hx).mul (hz.pow 2))).add
      ((isHomogeneous_C _ B).mul (hz.pow 3)))

theorem polynomial_nonzero (A B : k) : polynomial A B ≠ 0 := by
  intro h
  have he := congrArg (eval (fun i : Fin 3 => if i = 0 then 1 else 0)) h
  simp [polynomial] at he

def planeCurve (E : Data k) : Specs.JointGeometry.PlaneCurve.Data k where
  degree := 3
  positive := by decide
  equation := ⟨polynomial E.A E.B, polynomial_homogeneous _ _⟩
  nonzero := polynomial_nonzero _ _

abbrev scheme (E : Data k) : Scheme.{u} := PlaneCurve.scheme (planeCurve E)
abbrev structureMap (E : Data k) : scheme E ⟶ Spec (.of k) :=
  PlaneCurve.structureMap (planeCurve E)

/-- In the affine model the point at infinity is the zero constructor. -/
abbrev Point (E : Data k) (L : Type u) [Field L] [Algebra k L] :=
  ((weierstrass E.A E.B).toAffine⁄L).Point

/-- Normalized homogeneous coordinates for a field-valued point. -/
def coordinates {E : Data k} {L : Type u} [Field L] [Algebra k L] :
    Point E L → Fin 3 → L
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

def chartIndex {E : Data k} {L : Type u} [Field L] [Algebra k L] :
    Point E L → Fin 3
  | .zero => 1
  | .some .. => 2

theorem coordinates_chartIndex {E : Data k} {L : Type u} [Field L] [Algebra k L]
    (P : Point E L) : coordinates P (chartIndex P) = 1 := by
  cases P <;> rfl

theorem eval_polynomial {E : Data k} {L : Type u} [Field L] [Algebra k L]
    (P : Point E L) : eval₂ (algebraMap k L) (coordinates P) (polynomial E.A E.B) = 0 := by
  cases P with
  | zero => simp [coordinates, polynomial]
  | some x y h =>
    have he := (((weierstrass E.A E.B).toAffine⁄L).equation_iff x y).mp h.1
    simp [WeierstrassCurve.Affine.baseChange, weierstrass] at he
    simp [coordinates, polynomial, he]

private abbrev curveIdeal (E : Data k) := PlaneCurve.ideal (planeCurve E)

private abbrev coordinateRing (E : Data k) :=
  MvPolynomial (Fin 3) k ⧸ (curveIdeal E).toIdeal

private abbrev variableClass (E : Data k) (i : Fin 3) : coordinateRing E :=
  Ideal.Quotient.mk (curveIdeal E).toIdeal (X i)

private def evalPoint {E : Data k} {L : Type u} [Field L] [Algebra k L]
    (P : Point E L) : coordinateRing E →+* L :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap k L) (coordinates P)) (by
    change Ideal.span {polynomial E.A E.B} ≤ RingHom.ker _
    apply Ideal.span_le.mpr
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    change f = polynomial E.A E.B at hf
    simpa [hf] using eval_polynomial P)

private theorem evalPoint_variable {E : Data k} {L : Type u} [Field L] [Algebra k L]
    (P : Point E L) (i : Fin 3) : evalPoint P (variableClass E i) = coordinates P i := by
  simp [evalPoint]

/-- The scheme point obtained by evaluating the degree-zero localization on its normalized chart. -/
def specPoint {E : Data k} {L : Type u} [Field L] [Algebra k L]
    (P : Point E L) : Spec (.of L) ⟶ scheme E :=
  let i := chartIndex P
  let z := variableClass E i
  let g := quotientPiece (curveIdeal E)
  let ev : HomogeneousLocalization.Away g z →+* L :=
    (IsLocalization.Away.lift (g := evalPoint P) z
      (by rw [evalPoint_variable, coordinates_chartIndex]; exact isUnit_one)).comp
        (algebraMap _ (Localization.Away z))
  Spec.map (CommRingCat.ofHom ev) ≫ Proj.awayι g z
    (show z ∈ g 1 from ⟨X i, isHomogeneous_X k i, rfl⟩) (by decide)

/-- The point `[0:1:0]` as a morphism from the base. -/
def origin (E : Data k) : Spec (.of k) ⟶ scheme E :=
  specPoint (0 : Point E k)

/-- A morphism over the base with its additive action on Weierstrass points over
every field extension. The action agrees with composition on the actual scheme points. -/
structure Endomorphism (E : Data k) where
  hom : scheme E ⟶ scheme E
  over_base : hom ≫ structureMap E = structureMap E
  mapPoint : ∀ (L : Type u) [Field L] [Algebra k L], Point E L →+ Point E L
  realizes : ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
    specPoint P ≫ hom = specPoint (mapPoint L P)

/-- The underlying scheme morphism of the zero endomorphism. -/
def zeroMorphism (E : Data k) : scheme E ⟶ scheme E :=
  structureMap E ≫ origin E

/-- The pullback of rational functions by an endomorphism taking generic point to generic point. -/
def pullbackFunctionField {E : Data k} [IsIntegral (scheme E)] (f : Endomorphism E)
    (h : f.hom (genericPoint (scheme E)) = genericPoint (scheme E)) :
    (scheme E).functionField →+* (scheme E).functionField :=
  (f.hom.stalkMap (genericPoint (scheme E))).hom.comp
    (eqToHom (congrArg (scheme E).presheaf.stalk h.symm)).hom

/-- Degree as the dimension for the embedding induced by the curve map. -/
def degree {E : Data k} [IsIntegral (scheme E)] (f : Endomorphism E) : ℕ := by
  classical
  exact if f.hom = zeroMorphism E then 0
  else if h : f.hom (genericPoint (scheme E)) = genericPoint (scheme E) then
    letI a := (pullbackFunctionField f h).toAlgebra
    @Module.finrank (scheme E).functionField (scheme E).functionField _ _ a.toModule
  else 0

/-- The geometric `ℓ`-torsion is the kernel of multiplication by `ℓ`. -/
def torsion (E : Data k) (ℓ : ℕ) : AddSubgroup (Point E (AlgebraicClosure k)) where
  carrier := {P | ℓ • P = 0}
  zero_mem' := nsmul_zero _
  add_mem' := by
    intro P Q hP hQ
    change ℓ • P = 0 at hP
    change ℓ • Q = 0 at hQ
    change ℓ • (P + Q) = 0
    rw [nsmul_add, hP, hQ, add_zero]
  neg_mem' := by intro P hP; simpa [nsmul_neg, hP]

/-- The `q`-power action on points over a field extension of the finite base. -/
def frobenius [Fintype k] (E : Data k) (L : Type u) [Field L] [Algebra k L] :
    Point E L →+ Point E L := by
  classical
  exact WeierstrassCurve.Affine.Point.map (W' := (weierstrass E.A E.B).toAffine)
    (FiniteField.frobeniusAlgHom k L)


/-- Every normalized Weierstrass point is a point over the prescribed base. -/
def SpecPointOverBase : Prop :=
  ∀ {k : Type u} [Field k] {E : Data k} {L : Type u} [Field L] [Algebra k L]
    (P : Point E L),
    specPoint P ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L))

/-- The projective cubic is integral, so its generic stalk is a field. -/
def SchemeIntegral : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k), IsIntegral (scheme E)

abbrev declarationType {α : Sort v} (_ : α) := α

abbrev weierstrassType := declarationType (@weierstrass.{u})
abbrev DataType := declarationType (@Data.{u})
abbrev dataValue : DataType.{u} := @Data.{u}
abbrev polynomialType := declarationType (@polynomial.{u})
abbrev planeCurveType := declarationType (@planeCurve.{u})
abbrev schemeType := declarationType (@scheme.{u})
abbrev structureMapType := declarationType (@structureMap.{u})
abbrev PointType := declarationType (@Point.{u})
abbrev coordinatesType := declarationType (@coordinates.{u})
abbrev specPointType := declarationType (@specPoint.{u})
abbrev originType := declarationType (@origin.{u})
abbrev EndomorphismType := declarationType (@Endomorphism.{u})
abbrev endomorphismValue : EndomorphismType.{u} := @Endomorphism.{u}
abbrev zeroMorphismType := declarationType (@zeroMorphism.{u})
abbrev pullbackFunctionFieldType := declarationType (@pullbackFunctionField.{u})
abbrev degreeType := declarationType (@degree.{u})
abbrev torsionType := declarationType (@torsion.{u})
abbrev frobeniusType := declarationType (@frobenius.{u})

end Specs.JointGeometry.ShortWeierstrass
