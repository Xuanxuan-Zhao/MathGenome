import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNormalRecovery
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFormalCover
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFormalChart

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.EtaGenericSection
open EtaPuncturedSections EtaFormalCover

abbrev sp {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

abbrev sheets (R I : Type u) [CommRing R] : SchemeOverRing R :=
  Over.mk (sp (algebraMap R (I → R)))

/-- Restrict first to the tube, then to the section on the punctured
base, then to its generic fibre. -/
abbrev genericZero (D : Type u) [CommRing D] [IsDomain D] [IsLocalRing D] :=
  baseChange (tube D).ι ⋙ baseChange (zero D) ⋙
    baseChange (pullback.fst (punctured D).ι (sp (algebraMap D (FractionRing D))))

end GeoVolumeTwo.EtaGenericSection
namespace Specs.GeoVolumeTwo.EtaGenericSection
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaGenericSection
open _root_.GeoVolumeTwo.EtaPuncturedSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def split : Prop :=
  ∀ (D B C : Type u) [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
    [IsIntegrallyClosed D] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [IsNoetherianRing B] [Algebra D B] [Module.Flat D B]
    [CommRing C] [Algebra B C], 2 ≤ ringKrullDim D → EtaNormalCover.Chart B C →
    ∀ (r : B →ₐ[D] D) (c : B →ₐ[D] PowerSeries D),
    PowerSeries.constantCoeff.comp c.toRingHom = r.toRingHom → c.toRingHom.Flat →
    let P := (maximalIdeal D).map (algebraMap D (PowerSeries D))
    ∀ [hp : P.IsPrime],
    let q := sp c.toRingHom (⟨P, inferInstance⟩ : PrimeSpectrum (PowerSeries D))
    let Y := Over.mk (sp (algebraMap B (integralClosure B C)))
    let X := (baseChange (sp c.toRingHom)).obj Y
    let W := sp (algebraMap D B) ⁻¹ᵁ punctured D
    Etale (structureMap Y W.ι) →
    ∀ (I : Type u) [Finite I],
      Nonempty ((genericZero D).obj X ≅ (genericZero D).obj (sheets (PowerSeries D) I)) →
      Nonempty (X ≅ sheets (PowerSeries D) I) ∧
      Etale (structureMap Y ((Spec (.of B)).fromSpecStalk q))

end Specs.GeoVolumeTwo.EtaGenericSection
