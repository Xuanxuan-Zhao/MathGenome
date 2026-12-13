import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open SchemeFoundations.LineBundleSpecs (unit)
universe u

def Specs.GeoVolumeTwo.CubeGlue.glueType : Prop :=
  ∀ {Z T : Scheme.{u}} (p : Z ⟶ T) [IsIso p.c]
      (s : T ⟶ Z), s ≫ p = 𝟙 _ → ∀ L : LineBundle Z, Nonempty ((modulePullback s).obj L.val ≅ unit _) →
      (∀ b : T, ∃ U : T.Opens, b ∈ U ∧ Nonempty ((modulePullback (p ⁻¹ᵁ U).ι).obj L.val ≅ unit _)) →
      Nonempty (L.val ≅ unit Z)
