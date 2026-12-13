import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local

open AlgebraicGeometry CategoryTheory IsLocalRing
open Specs.SchemeFoundations.SmoothEtaleLoci
universe u

namespace GeoVolumeTwo

/-- The augmentations identify both residue fields with the given base residue field. -/
def ArtinPointLifting {R : Type u} [CommRing R] [IsLocalRing R]
    {X : SchemeOverRing R} (p : FieldPoint X (ResidueField R)) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [IsArtinianRing A] [IsArtinianRing B]
    (q : A →ₐ[R] B) (_ : Function.Surjective q) (_ : IsNilpotent (RingHom.ker q))
    (e : B →ₐ[R] ResidueField R) (_ : Function.Surjective e)
    (a : Spec (CommRingCat.of B) ⟶ X.left),
    a ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)) →
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a = p.left →
    ∃ b : Spec (CommRingCat.of A) ⟶ X.left,
      b ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) ∧
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ b = a

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.EtaArtinSmooth
open _root_.GeoVolumeTwo

def criterion : Prop :=
  ∀ {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (X : SchemeOverRing R) [LocallyOfFiniteType X.hom]
    (p : FieldPoint X (ResidueField R)), ArtinPointLifting p →
    p.left (closedPoint (ResidueField R)) ∈ smoothLocusValue X.hom

end Specs.GeoVolumeTwo.EtaArtinSmooth
