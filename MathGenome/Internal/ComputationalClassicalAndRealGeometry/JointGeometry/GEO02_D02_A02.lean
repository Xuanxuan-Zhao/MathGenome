import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Trace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Torsion

universe u

namespace JointGeometry.ShortWeierstrass

open Specs.JointGeometry.ShortWeierstrass (FrobeniusHasseTorsion)

theorem frobeniusHasseTorsion : FrobeniusHasseTorsion.{u} := by
  intro k _ _ hp E
  constructor
  · obtain ⟨π, hπ⟩ := Frobenius.existsFrobenius hp E
    obtain ⟨_, G, hzero, hadd, hsmul, B, _, _, _, hhasse, _, _, heq⟩ :=
      Frobenius.traceLaw hp π hπ
    exact ⟨π, hπ, G, hzero, hadd, hsmul, hhasse, heq⟩
  · intro ℓ hℓ hne
    obtain ⟨_, _, _, _, hequiv⟩ :=
      PrimeTorsion.primeToCharacteristicTorsion hp E ℓ hℓ hne
    exact hequiv

end JointGeometry.ShortWeierstrass
