import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotFilteredUniversalFactor
open GeoVolumeTwo.Mot

def Expected : Prop :=
  ∀ (J : SSet.{u+1}), Small.{u} J.N → Nonempty (Vertex J) →
  let A := Spaces.{u}
  let C := Mapping J A
  let D := diagonal J A
  ∀ (P R : C ⟶ A) (T : A ⟶ A) (δ : A ⟶ Mapping Δ[1] A),
    δ ≫ evalAt A 1 0 = 𝟙 A → δ ≫ evalAt A 1 1 = T →
    ∀ (L H : C ⟶ Mapping Δ[1] C),
    L ≫ evalAt C 1 0 = 𝟙 C → L ≫ evalAt C 1 1 = R ≫ D →
    H ≫ evalAt C 1 0 = 𝟙 C → H ≫ evalAt C 1 1 = P ≫ D →
    D ≫ L = δ ≫ (ihom Δ[1]).map D →
    (∀ f : J ⟶ A, ∃ c, IsColimit f c ∧ apex f c = P.app _ (Named f) ∧
      c.val.2 = H.app _ (Named f)) →
    ∃ W : C ⟶ Mapping Δ[2] A, W ≫ evalAt A 2 1 = R ∧ W ≫ edgeRestriction A 1 = P ≫ δ

end GeoVolumeTwo.MotFilteredUniversalFactor
