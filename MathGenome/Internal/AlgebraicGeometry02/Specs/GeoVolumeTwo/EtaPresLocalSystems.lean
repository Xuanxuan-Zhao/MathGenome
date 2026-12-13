import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
universe u
namespace Specs.GeoVolumeTwo.EtaPresLocalSystems

def freeType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (R : Type u) [CommRing R] [Finite R]
    (U : X.Etale) [IsFinite U.hom], finiteLocallyConstantMod (free R U)

def coproductType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] {R : Type u} [CommRing R] [Finite R]
    {n : ℕ} {F : Fin n → ModSheaf X R} (c : Cofan F), IsColimit c →
    (∀ i, finiteLocallyConstantMod (F i)) → finiteLocallyConstantMod c.pt

def isoType : Prop :=
  ∀ {X : Scheme.{u}} {R : Type u} [CommRing R] {F G : ModSheaf X R},
    (F ≅ G) → finiteLocallyConstantMod F → finiteLocallyConstantMod G

def cokernelType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] {R : Type u} [CommRing R] [Finite R]
    {F G : ModSheaf X R} {f : F ⟶ G} (c : CokernelCofork f), IsColimit c →
    finiteLocallyConstantMod F → finiteLocallyConstantMod G → finiteLocallyConstantMod c.pt

end Specs.GeoVolumeTwo.EtaPresLocalSystems
