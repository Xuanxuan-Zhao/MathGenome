import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBundleMatrix
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Henselian

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open GeoVolumeTwo GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaBundleMatrix
universe u
noncomputable section

namespace GeoVolumeTwo.EtaFlatLift

abbrev closedMap (R : Type u) [CommRing R] [IsLocalRing R]
    (Z : Over (line (CommRingCat.of R)).left) :=
  pullback.fst (Z.hom ≫ (line (CommRingCat.of R)).hom)
    (Spec.map (CommRingCat.ofHom (residue R)))

def Lifts {X S : Scheme.{u}} (i : X ⟶ S) {M : Type u} [Group M]
    (Y : X.Etale) (a : M → (Y ⟶ Y)) : Prop :=
  ∃ (T : S.Etale) (b : M → (T ⟶ T)), SchemeTorsor T b ∧
    ∃ e : (GeoVolumeTwo.Etale.change i).obj T ≅ Y,
      ∀ m, (GeoVolumeTwo.Etale.change i).map (b m) ≫ e.hom = e.hom ≫ a m

end GeoVolumeTwo.EtaFlatLift

namespace Specs.GeoVolumeTwo.EtaFlatLift
open _root_.GeoVolumeTwo.EtaFlatLift

def liftTorsor : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    (Z : Over (line (CommRingCat.of R)).left),
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ (M : Type u) [Group M] [Finite M]
      (Y : (pullback (Z.hom ≫ (line (CommRingCat.of R)).hom)
        (Spec.map (CommRingCat.ofHom (residue R)))).Etale)
      (a : M → (Y ⟶ Y)), SchemeTorsor Y a → Lifts (closedMap R Z) Y a

end Specs.GeoVolumeTwo.EtaFlatLift
