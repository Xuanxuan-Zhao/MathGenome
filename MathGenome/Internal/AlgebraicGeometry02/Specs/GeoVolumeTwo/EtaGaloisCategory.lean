import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteCovers
import Mathlib.CategoryTheory.Galois.Basic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Etale GeoVolumeTwo.EtaFiniteCovers
universe u
namespace Specs.GeoVolumeTwo.EtaGaloisCategory

def preGalois : Prop := ∀ (X : Scheme.{u}) [ConnectedSpace X] [IsLocallyNoetherian X],
  PreGaloisCategory (Cover X)

def geometricFiber : Prop := ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)
    (h : ∀ Y, Finite ((lifts s).obj Y)),
    ∃ _p : PreGaloisCategory (Cover X), PreGaloisCategory.FiberFunctor (fiber s h)

def epi : Prop := ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)
    {Y Z : Cover X} (f : Y ⟶ Z), Epi f ↔ Function.Surjective ((lifts s).map f)

def connected : Prop := ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    (Y : Cover X), PreGaloisCategory.IsConnected Y ↔ ConnectedSpace Y.obj.left
end Specs.GeoVolumeTwo.EtaGaloisCategory
