import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedDerivedPullback
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocallyFreeDualTensorHom

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPower)
open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
open SchemeFoundations.LineBundleSpecs (unit dual IsLineBundle)
universe u
namespace Specs.GeoVolumeTwo.RegularEvaluation
attribute [local instance] HasDerivedCategory.standard

/-- Perfect evaluation for a regular closed immersion, on the ambient unbounded
derived categories. Whiskering with the full inclusion gives the QC comparison. -/
def comparison : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ),
    (∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1) →
    ∀ [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
      (P R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules),
    (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) →
    ((Scheme.Modules.pushforward i).mapDerivedCategory ⊣ R) →
    let D := dual (exteriorPower (conormal i) c)
    IsLineBundle D →
    ∀ [(tensorLeft D).Additive] [PreservesFiniteLimits (tensorLeft D)]
      [PreservesFiniteColimits (tensorLeft D)],
    (R.obj ((DerivedCategory.singleFunctor X.Modules 0).obj (unit X)) ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj D)⟦-(c : ℤ)⟧) →
    Nonempty (P ⋙ (tensorLeft D).mapDerivedCategory ⋙ shiftFunctor _ (-(c : ℤ)) ≅ R)

end Specs.GeoVolumeTwo.RegularEvaluation
