import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ComplexPoints
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Analytification
namespace Specs.GeoVolumeTwo.BettiEtaleCount

def count : Prop :=
  ∀ {V U : Variety} (p : V ⟶ U) {n : ℕ}, good V → good U →
    IsAffine U.left → IsFinite p.left → Etale p.left →
    (let := p.left.appTop.hom.toAlgebra
     ∀ a : PrimeSpectrum Γ(U.left,⊤),
       Module.rankAtStalk (R := Γ(U.left,⊤)) Γ(V.left,⊤) a = n) →
    ∀ y : Points U, Nonempty ((GeoVolumeTwo.Analytification.push p ⁻¹' {y}) ≃ Fin n)

end Specs.GeoVolumeTwo.BettiEtaleCount
