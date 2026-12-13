import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPuncturedSections
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLiftEtale

open AlgebraicGeometry CategoryTheory AdvCommAlg
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFormalCover
open EtaPuncturedSections
variable (D : Type u) [CommRing D] [IsLocalRing D]

def project : (tube D).toScheme ⟶ (punctured D).toScheme :=
  Spec.map (CommRingCat.ofHom (PowerSeries.C (R := D))) ∣_ punctured D

def zero : (punctured D).toScheme ⟶ (tube D).toScheme :=
  (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := D)))).resLE _ _ (by
    unfold tube
    rw [← Scheme.Hom.comp_preimage, ← Spec.map_comp]
    have h : CommRingCat.ofHom (PowerSeries.C (R := D)) ≫
        CommRingCat.ofHom (PowerSeries.constantCoeff (R := D)) = 𝟙 _ := by
      ext x
      exact PowerSeries.constantCoeff_C x
    rw [h, Spec.map_id, Scheme.Hom.id_preimage])

end GeoVolumeTwo.EtaFormalCover

namespace Specs.GeoVolumeTwo.EtaFormalCover
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaPuncturedSections
open _root_.GeoVolumeTwo.EtaFormalCover

def maps : Prop :=
  ∀ (D : Type u) [CommRing D] [IsNoetherianRing D] [IsLocalRing D],
    2 ≤ Depth.depth D D →
    ∀ (X Y : Over (tube D).toScheme) [IsFinite X.hom] [Etale X.hom]
      [IsFinite Y.hom] [Etale Y.hom],
      Function.Bijective (fun f : X ⟶ Y => (baseChange (zero D)).map f)

def fromZero : Prop :=
  ∀ (D : Type u) [CommRing D] [IsNoetherianRing D] [IsLocalRing D],
    2 ≤ Depth.depth D D →
    ∀ (X : Over (tube D).toScheme) [IsFinite X.hom] [Etale X.hom],
      let X₀ := (baseChange (zero D)).obj X
      IsFinite X₀.hom ∧ Etale X₀.hom ∧ Nonempty (X ≅ (baseChange (project D)).obj X₀)

end Specs.GeoVolumeTwo.EtaFormalCover
