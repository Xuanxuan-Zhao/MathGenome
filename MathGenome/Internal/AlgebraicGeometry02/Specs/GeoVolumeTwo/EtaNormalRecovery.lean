import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNormalCover

open AlgebraicGeometry Opposite
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaNormalRecovery

/-- Sections on the inverse image of the punctured local spectrum. -/
def Recovered {D S : Type u} [CommRing D] [IsLocalRing D] [CommRing S]
    (f : D →+* S) : Prop :=
  Function.Bijective (algebraMap S ((Spec.structureSheaf S).obj.obj
    (op (⨆ d : IsLocalRing.maximalIdeal D, PrimeSpectrum.basicOpen (f d)))))

end GeoVolumeTwo.EtaNormalRecovery

namespace Specs.GeoVolumeTwo.EtaNormalRecovery
open _root_.GeoVolumeTwo.EtaNormalCover _root_.GeoVolumeTwo.EtaNormalRecovery
set_option backward.isDefEq.respectTransparency false

def recovery : Prop :=
  ∀ (D B C : Type u) [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
    [IsIntegrallyClosed D] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [IsNoetherianRing B] [Algebra D B] [Module.Flat D B]
    [CommRing C] [Algebra B C], 2 ≤ ringKrullDim D → Chart B C →
    let N := integralClosure B C
    let f := (algebraMap B N).comp (algebraMap D B)
    Recovered f ∧
    (∀ (S : Type u) [CommRing S] [Algebra N S] [Module.Flat N S],
      Recovered ((algebraMap N S).comp f)) ∧
    ∀ (T : Type u) [CommRing T] [Algebra B T] [Module.Flat B T],
      Recovered ((algebraMap N (N ⊗[B] T)).comp f)

end Specs.GeoVolumeTwo.EtaNormalRecovery
