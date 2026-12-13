import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatAlgebra

open AlgebraicGeometry CategoryTheory Limits
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo GeoVolumeTwo.EtaFlatLift
universe u

namespace Specs.GeoVolumeTwo.EtaFlatDeform
variable {R : Type u} [CommRing R]

def Formal (C : Charts (.of R)) (Z : Over (P (.of R)).left) (M : Type u) [Group M]
    (e : ℤ) (r s : ℕ) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [IsArtinianRing A] [IsArtinianRing B]
    (q : A →ₐ[R] B), Function.Surjective q → IsNilpotent (RingHom.ker q) →
    ∀ (a : Coeff r s (test R B).left) (d : Values C Z M r s (test R B)), Valid e a d →
      ∃ (b : Coeff r s (test R A).left) (c : Values C Z M r s (test R A)),
        Valid e b c ∧ coeffPull (along q).left b = a ∧ restrict c (along q) = d

def InfinitesimalBridge : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    (C : Charts (.of R)) (Z : Over (P (.of R)).left),
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ (M : Type u) [Group M] [Finite M] (e : ℤ) (r s : ℕ), Formal C Z M e r s

end Specs.GeoVolumeTwo.EtaFlatDeform
