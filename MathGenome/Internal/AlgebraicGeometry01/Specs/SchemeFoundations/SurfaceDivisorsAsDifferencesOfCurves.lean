import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves

open ClassicalProjectiveMorphisms (ClassicallyProjective)
open _root_.SchemeFoundations.DivisorSpecs
  (CartierDiv HasEquation IsEffectiveCartier principalCartierHom)

/-- The divisor and the closed curve have the same local equations. -/
def IsSmoothIntegralCartierCurve {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (C : CartierDiv X) : Prop :=
  IsEffectiveCartier I ∧ IsIntegral I.subscheme ∧ Smooth (I.subschemeι ≫ f) ∧
    topologicalKrullDim I.subscheme = (1 : WithBot ℕ∞) ∧
    ∀ x : X, ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)),
      letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
      I.ideal U = Ideal.span {a} ∧
        ∃ ha : X.germToFunctionField U.1 a ≠ 0,
          HasEquation C U.1 (Units.mk0 (X.germToFunctionField U.1 a) ha)

/-- Every Cartier divisor class on a smooth projective integral surface over an
algebraically closed field is a difference of two smooth integral Cartier curves. -/
def SurfaceDivisorsAsDifferences : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f],
    ClassicallyProjective f → topologicalKrullDim X = (2 : WithBot ℕ∞) →
    ∀ D : CartierDiv X,
      ∃ (I₁ I₂ : X.IdealSheafData) (C₁ C₂ : CartierDiv X),
        IsSmoothIntegralCartierCurve f I₁ C₁ ∧ IsSmoothIntegralCartierCurve f I₂ C₂ ∧
        ∃ g : X.functionFieldˣ, principalCartierHom X (Additive.ofMul g) = D - C₁ + C₂

end Specs.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves
