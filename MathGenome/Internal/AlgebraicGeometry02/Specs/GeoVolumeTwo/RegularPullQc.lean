import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedDerivedPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)
universe u
namespace Specs.GeoVolumeTwo.RegularPullQc
attribute [local instance] HasDerivedCategory.standard

/-- Derived pullback along a regular immersion preserves quasi-coherent cohomology. -/
def mapsQc : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ),
    (∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1) →
    ∀ [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
      (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules),
      (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) →
      ∀ K, (∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent) →
        ∀ n : ℤ, ((DerivedCategory.homologyFunctor Z.Modules n).obj (P.obj K)).IsQuasicoherent
end Specs.GeoVolumeTwo.RegularPullQc
