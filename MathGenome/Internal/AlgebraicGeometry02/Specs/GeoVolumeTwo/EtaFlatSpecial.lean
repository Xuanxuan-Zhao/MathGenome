import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatAlgebra

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open GeoVolumeTwo GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaFlatLift
open Specs.GeoVolumeTwo.EtaTorsorParam
universe u
namespace Specs.GeoVolumeTwo.EtaFlatSpecial
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def presentationBridge : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    (Z : Over (P (.of R)).left),
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ (M : Type u) [Group M] [Finite M]
      (Y : (pullback (Z.hom ≫ (P (.of R)).hom)
        (Spec.map (CommRingCat.ofHom (residue R)))).Etale)
      (a : M → (Y ⟶ Y)), SchemeTorsor Y a →
      ∃ (C : Charts (.of R)) (e : ℤ) (r s : ℕ)
        (b : Coeff r s (test R (ResidueField R)).left)
        (d : Values C Z M r s (test R (ResidueField R))),
        Valid e b d ∧
        ∀ (b' : Coeff r s (base R).left) (d' : Values C Z M r s (base R)),
          Valid e b' d' → coeffPull (special R).left b' = b →
          restrict d' (special R) = d → 
          ∃ (T : Z.left.Etale) (σ : M → (T ⟶ T)), SchemeTorsor T σ ∧
            Equivalent (Y := (GeoVolumeTwo.Etale.change
              (pullback.fst (Z.hom ≫ (P (.of R)).hom)
                (Spec.map (CommRingCat.ofHom (residue R))))).obj T)
              (fun m => (GeoVolumeTwo.Etale.change
                (pullback.fst (Z.hom ≫ (P (.of R)).hom)
                  (Spec.map (CommRingCat.ofHom (residue R))))).map (σ m)) a

end Specs.GeoVolumeTwo.EtaFlatSpecial
