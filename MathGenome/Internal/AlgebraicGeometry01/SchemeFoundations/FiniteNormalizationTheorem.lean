import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationAffineComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace SchemeFoundations.FiniteNormalizationTheorem

open IntegralSchemeNormalization (normalization fromNormalization)
open NormalizationAffineComparison NormalizationDominantFactorization NormalizationOnNormalLocus

universe u

/-- The canonical normalization of an integral scheme of finite type over a field
is finite, surjective and birational, with the affine and universal properties of
normalization and with an isomorphism over the normal locus. -/
theorem finiteNormalization (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] [QuasiCompact s] :
    let ν := fromNormalization X
    (normalization X).IsNormal ∧ IsIntegral (normalization X) ∧
      IsFinite ν ∧ Function.Surjective ν ∧ Scheme.BirationalOver ν (𝟙 X) ∧
      (∀ (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U),
        ∃ e : (ν ⁻¹ᵁ U).toScheme ≅
            Spec (CommRingCat.of (integralClosure Γ(X, U) X.functionField)),
          e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
              (integralClosure Γ(X, U) X.functionField))) =
            (ν ∣_ U) ≫ hU.isoSpec.hom) ∧
      (∀ (Y : Scheme.{u}) [IsIntegral Y], Y.IsNormal →
        ∀ (f : Y ⟶ X) [IsDominant f],
          ∃! g : Y ⟶ normalization X, g ≫ ν = f) ∧
      IsOpen X.normalLocus ∧
      (∀ (U : X.Opens), (U : Set X) = X.normalLocus → IsIso (ν ∣_ U)) := by
  exact ⟨normal_normalization X, integral_normalization X, finite_fromNormalization k X s,
    surjective_fromNormalization X, birational_fromNormalization k X s, affineRestriction X,
    fun Y _ hY f _ ↦ existsUnique_factorization k X s Y hY f,
    isOpen_normalLocus k X s, isIso_restrict_normalLocus k X s⟩

end SchemeFoundations.FiniteNormalizationTheorem
