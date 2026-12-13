import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGenericSection

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.EtaHigherCover
open EtaGenericSection
set_option backward.isDefEq.respectTransparency false

/-- On each nonempty affine open the finite model is the normalization
in the generic algebra, with the affine hypotheses of section recovery. -/
def NormalCharts {D : Type u} [CommRing D] (X : SchemeOverRing D)
    (Y : Over X.left) : Prop :=
  ∀ (B : Type u) [CommRing B] [Nontrivial B] [Algebra D B]
    (j : Spec (.of B) ⟶ X.left) [IsOpenImmersion j],
    j ≫ X.hom = sp (algebraMap D B) →
    ∃ (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : IsNoetherianRing B)
      (_ : Module.Flat D B) (C : Type u) (_ : CommRing C) (_ : Algebra B C),
      EtaNormalCover.Chart B C ∧
      Nonempty ((baseChange j).obj Y ≅ Over.mk (sp (algebraMap B (integralClosure B C))))

end GeoVolumeTwo.EtaHigherCover

namespace Specs.GeoVolumeTwo.EtaHigherCover
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaGenericSection
open _root_.GeoVolumeTwo.EtaPuncturedSections _root_.GeoVolumeTwo.EtaHigherCover
set_option backward.isDefEq.respectTransparency false

/-- Étaleness above every point of the closed fibre, tested over the local rings. -/
def higher : Prop :=
  ∀ (D : Type u) [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
    [IsIntegrallyClosed D], 2 ≤ ringKrullDim D →
    ∀ (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
      (s : Spec (.of D) ⟶ X.left), s ≫ X.hom = 𝟙 _ →
    IsIrreducible (X.hom ⁻¹' {closedPoint D}) →
    ∀ (Y : Over X.left) [IsFinite Y.hom], NormalCharts X Y →
    Etale (structureMap Y (X.hom ⁻¹ᵁ punctured D).ι) →
    ∀ (I : Type u) [Finite I],
      Nonempty ((baseChange (sp (algebraMap D (FractionRing D)) ≫ s)).obj Y ≅
        sheets (FractionRing D) I) →
      ∀ x : X.left, X.hom x = closedPoint D →
        Etale (structureMap Y (X.left.fromSpecStalk x))

end Specs.GeoVolumeTwo.EtaHigherCover
