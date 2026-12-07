import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedTriangles
import Batteries.Tactic.OpenPrivate

noncomputable section

open Specs.SchemeFoundations.DerivedSheafHomCochains
  (InternalMaps SignedModel ShiftComparisons ConeComparisons)
open Specs.SchemeFoundations.DerivedSheafHomLocalization

universe u

namespace SchemeFoundations.DerivedSheafHom.Localization

export SchemeFoundations.DerivedSheafHom.LocalizedModels
  (restrictedIsKInjective shiftedHomEquiv shiftedHomEquiv_onCocycle ordinaryMap_onCocycle
    shiftedHomEquiv_naturality ordinaryMapQuasiIso mapQuasiIsoOfSections injectiveQ_isLocalization
    derivedHomUnbounded derivedHomUnboundedFactors derivedHomBounded derivedHomBoundedFactors
    localizedModel realize_hom derivedOpenComparison derivedUnitComparison
    derivedFirstShift derivedSecondShift injectiveModelCone)

theorem shiftedMorphisms : shiftedMorphismsType.{u} :=
  LocalizedModels.shiftedMorphisms

theorem quasiIsoOfSections : quasiIsoOfSectionsType.{u} :=
  LocalizedModels.quasiIsoOfSections

theorem sourceComparison : sourceComparisonType.{u} :=
  LocalizedModels.sourceComparison

theorem localization : localizationType.{u} :=
  LocalizedModels.localization

/-- The localized partial functors are triangulated with the shifts determined by the
signed cochain reindexings. -/
def triangulatedComparisons {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (cone : ConeComparisons S) :
    TriangulatedComparisons (localizedModel S) sh where
  firstShift := derivedFirstShift sh
  firstTriangles := LocalizedTriangles.derivedFirstTriangles sh cone
  secondShift := derivedSecondShift sh
  secondTriangles := LocalizedTriangles.derivedSecondTriangles sh cone
  firstOnRepresentatives A I a := LocalizedModels.firstOnRepresentatives sh A I a
  secondOnRepresentatives A I a := LocalizedModels.secondOnRepresentatives sh A I a

open private coneMapLaws from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedTriangles in
/-- Assemble the comparisons on the same localized bifunctor and its representative
identification. -/
theorem construction : constructionType.{u} := by
  intro H S sh cone ev
  exact ⟨⟨localizedModel S, derivedOpenComparison S, triangulatedComparisons sh cone,
    CochainConeTriangles.coneTriangles (coneMapLaws H) sh cone, derivedUnitComparison ev⟩⟩

end SchemeFoundations.DerivedSheafHom.Localization
