import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace Specs.SchemeFoundations.FiniteNormalizationTheorem

open Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open Specs.SchemeFoundations.NormalSchemes (isNormal normalLocus)

universe u

/-- LOC11, for the canonical normalization in the function field of an integral
scheme of finite type over a field. -/
def FiniteNormalization : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] [QuasiCompact s],
    let ν := fromNormalization X
    isNormal (normalization X) ∧ IsIntegral (normalization X) ∧
      IsFinite ν ∧ Function.Surjective ν ∧ Scheme.BirationalOver ν (𝟙 X) ∧
      (∀ (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U),
        ∃ e : (ν ⁻¹ᵁ U).toScheme ≅
            Spec (CommRingCat.of (integralClosure Γ(X, U) X.functionField)),
          e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
              (integralClosure Γ(X, U) X.functionField))) =
            (ν ∣_ U) ≫ hU.isoSpec.hom) ∧
      (∀ (Y : Scheme.{u}) [IsIntegral Y], isNormal Y →
        ∀ (f : Y ⟶ X) [IsDominant f],
          ∃! g : Y ⟶ normalization X, g ≫ ν = f) ∧
      IsOpen (normalLocus X) ∧
      (∀ (U : X.Opens), (U : Set X) = normalLocus X → IsIso (ν ∣_ U))

end Specs.SchemeFoundations.FiniteNormalizationTheorem
