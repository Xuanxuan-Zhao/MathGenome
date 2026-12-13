import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTails

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotFilteredLimits.Boundary
open GeoVolumeTwo.Mot SSet Tails

/-- Allow any transformation with the two endpoints of the diagonal.
At a point both endpoints are terminal spaces. -/
def extension : Prop :=
  ∀ {κ : Cardinal.{u}} [Fact κ.IsRegular] (I : Type u)
    [SemilatticeSup I] [Nonempty I] [IsCardinalFiltered I κ]
    {C K : SSet.{u+1}} [C.Quasicategory] (_ : HasCardinalLT K.N κ)
    (D : K ⟶ C) (d : Vertex (cones D)), IsLimit D d →
    ∀ (P R : C ⟶ Spaces.{u}) (δ : Spaces.{u} ⟶ Mapping Δ[1] Spaces.{u}),
    δ ≫ evalAt _ 1 0 = 𝟙 _ → δ ≫ evalAt _ 1 1 = power I →
    ∀ W : C ⟶ Mapping Δ[2] Spaces.{u},
    W ≫ evalAt _ 2 1 = R → W ≫ edgeRestriction _ 1 = P ≫ δ →
    IsLimit (D ≫ R) ((coneImage D R).app _ d) →
    boundaryCondition (power I) (D ≫ P) ((coneImage D P).app _ d)

end GeoVolumeTwo.MotFilteredLimits.Boundary
