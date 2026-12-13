import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Presentation
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u
noncomputable section
namespace GeoVolumeTwo.Presentation

structure FiniteImage (X : Scheme.{u}) (R : Type u) [CommRing R] where
  Y : Scheme.{u}
  f : Y ⟶ X
  finite : IsFinite f
  fp : LocallyOfFinitePresentation f
  M : ModuleCat.{u} R
  small : Finite M

def FiniteImage.sheaf {X : Scheme.{u}} {R : Type u} [CommRing R]
    (B : FiniteImage X R) (c : continuousChange.{u}) : ModSheaf X R :=
  (direct (ModuleCat.{u} R) c B.f).obj ((constantMod B.Y R).obj B.M)

/-- Finite products in the abelian category of module sheaves are direct sums. -/
def Embeddable {X : Scheme.{u}} {R : Type u} [CommRing R]
    (F : ModSheaf X R) (c : continuousChange.{u}) : Prop :=
  ∃ (n : ℕ) (B : Fin n → FiniteImage X R)
    (P : Fan (fun i => (B i).sheaf c)) (e : F ⟶ P.pt), Nonempty (IsLimit P) ∧ Mono e

end GeoVolumeTwo.Presentation

namespace Specs.GeoVolumeTwo.EtaEmbed
def embedding : Prop :=
  ∀ (T : Scheme.{u} ⥤ Scheme.{u}),
    (T = 𝟭 _ ∨ T = prod.functor.obj (projectiveSpace (⊤_ Scheme.{u}) 1).left) →
    ∀ (A : CommRingCat.{u}) (R : Type u) [CommRing R] [Finite R]
      (F : ModSheaf (T.obj (Spec A)) R), Presented F →
      ∀ c : continuousChange.{u}, Embeddable F c
end Specs.GeoVolumeTwo.EtaEmbed
