import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_EllipticDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Charts
import Mathlib.AlgebraicGeometry.FunctionField

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Cubic

open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate)
open PlaneCurveCharts (chartPolynomials)

variable {k : Type u} [Field k]
attribute [local instance] Classical.decEq

abbrev AffineOver (E : Data k) (L : Type u) [Field L] [Algebra k L] :=
  (weierstrass E.A E.B).toAffine⁄L

def Smooth : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k), PlaneCurve.IsSmooth (planeCurve E)

def GeometricallyIntegral : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k), PlaneCurve.IsGeometricallyIntegral (planeCurve E)

/-- The actual field-valued points of the projective cubic over the given base. -/
def FieldPoints : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) (L : Type u) [Field L] [Algebra k L],
    Function.Injective (specPoint (E := E) (L := L)) ∧
      ∀ f : Spec (.of L) ⟶ scheme E,
        f ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L)) ↔
          ∃ P : Point E L, specPoint P = f

/-- The short equation's chord and tangent formulas, with reflection and
the cases of the identity and a vertical line. -/
def ChordTangent : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) (L : Type u) [Field L] [Algebra k L],
    (∀ P : Point E L, (0 : Point E L) + P = P ∧ P + (0 : Point E L) = P) ∧
    coordinates (-(0 : Point E L)) = ![0, 1, 0] ∧
    (∀ (x y : L) (h : (AffineOver E L).Nonsingular x y),
        coordinates (-WeierstrassCurve.Affine.Point.some x y h : Point E L) = ![x, -y, 1]) ∧
    ∀ (x₁ y₁ x₂ y₂ : L)
      (h₁ : (AffineOver E L).Nonsingular x₁ y₁) (h₂ : (AffineOver E L).Nonsingular x₂ y₂),
      let P : Point E L := .some x₁ y₁ h₁
      let Q : Point E L := .some x₂ y₂ h₂
      let result (s : L) : Fin 3 → L :=
        let x₃ := s ^ 2 - x₁ - x₂
        ![x₃, s * (x₁ - x₃) - y₁, 1]
      (x₁ = x₂ → y₁ = -y₂ → P + Q = 0) ∧
      (x₁ ≠ x₂ → coordinates (P + Q) = result ((y₂ - y₁) / (x₂ - x₁))) ∧
      (x₁ = x₂ → y₁ ≠ -y₂ → y₁ = y₂ ∧ 2 * y₁ ≠ 0 ∧
        coordinates (P + Q) = result ((3 * x₁ ^ 2 + algebraMap k L E.A) / (2 * y₁)))

def originValue (E : Data k) : scheme E := origin E (IsLocalRing.closedPoint k)

abbrev chartRatio (E : Data k) (i j : Fin 3) :
    Γ(scheme E, PlaneCurve.standardOpen (planeCurve E) i) :=
  chartPolynomials (planeCurve E) i (coordinate k i j)

/-- The origin lies on the Y-chart. The actual X/Y germ generates its
maximal ideal, and the Z/Y germ is its cube times a unit. -/
def OriginParameter : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k),
    IsClosed ({originValue E} : Set (scheme E)) ∧
    (let R := (scheme E).presheaf.stalk (originValue E)
     ∃ hD : IsDomain R, @IsDiscreteValuationRing R _ hD) ∧
    ∃ h : originValue E ∈ PlaneCurve.standardOpen (planeCurve E) 1,
      let R := (scheme E).presheaf.stalk (originValue E)
      let germ := (scheme E).presheaf.germ _ _ h
      let u : R := germ (chartRatio E 1 0)
      let v : R := germ (chartRatio E 1 2)
      u ≠ 0 ∧ IsLocalRing.maximalIdeal R = Ideal.span {u} ∧
        ∃ w : Rˣ, v = u ^ 3 * (w : R)

/-- The rational function defined by X/Z on the Z-chart. Its product with
the square of the origin parameter is a local unit, and at all other points
the function belongs to the local ring. -/
def XPole : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) [IsIntegral (scheme E)],
    ∃ (h : originValue E ∈ PlaneCurve.standardOpen (planeCurve E) 1)
      (hη : genericPoint (scheme E) ∈ PlaneCurve.standardOpen (planeCurve E) 2),
      let F := (scheme E).functionField
      let x : F := (scheme E).presheaf.germ _ _ hη (chartRatio E 2 0)
      let R := (scheme E).presheaf.stalk (originValue E)
      let u : R := (scheme E).presheaf.germ _ _ h (chartRatio E 1 0)
      (∃ w : Rˣ, x * (algebraMap R F u) ^ 2 = algebraMap R F (w : R)) ∧
      x ∉ Set.range (algebraMap R F) ∧
      ∀ z : scheme E, z ≠ originValue E →
        x ∈ Set.range (algebraMap ((scheme E).presheaf.stalk z) F)

end Specs.JointGeometry.ShortWeierstrass.Cubic
