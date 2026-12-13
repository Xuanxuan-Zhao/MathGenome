import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.NormModel

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.NormalSchemes
open GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.SURA09

/-- SUR-A09. The cartesian square specifies the entire generic fibre over K.
Birationality is expressed by the generic point and the induced isomorphism
of generic stalks. The centre is an ideal on the affine base. -/
def finiteModels : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let R := MvPowerSeries (Fin 2) k
    let S := Spec (CommRingCat.of R)
    ∀ (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
      [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
      (Y : Scheme.{u}) [IsIntegral Y] (f : Y ⟶ S) [IsProper f]
      (p : Spec (CommRingCat.of L) ⟶ Y),
      IsPullback p (Spec.map (CommRingCat.ofHom (algebraMap K L))) f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      ∃ I : S.IdealSheafData,
        let B := blowup S I
        ∃ hB : IsIntegral B.left,
          let q := extensionPoint B.left B.left.functionField
          ∃ (Z : Scheme.{u}) (hZ : IsIntegral Z) (g : Z ⟶ q.normalization) (π : Z ⟶ Y),
            isNormal Z ∧ IsFinite g ∧ IsProper π ∧ π ≫ f = g ≫ q.fromNormalization ≫ B.hom ∧
            π (genericPoint Z) = genericPoint Y ∧ IsIso (π.stalkMap (genericPoint Z))

end Specs.GeoVolumeTwo.SURA09
