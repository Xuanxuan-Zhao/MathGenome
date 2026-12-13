import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj
universe u
noncomputable section

namespace GeoVolumeTwo.Av

abbrev IsAbelianVariety := @GeoVolumeTwo.IsAbelianVariety.{u}
abbrev translation := @GeoVolumeTwo.translation.{u}
abbrev translationAfter := @GeoVolumeTwo.translationAfter.{u}
abbrev intMultiplication := @GeoVolumeTwo.intMultiplication.{u}
abbrev groupKernel := @GeoVolumeTwo.groupKernel.{u}
abbrev IsIsogeny := @GeoVolumeTwo.IsIsogeny.{u}

theorem pointFormulas {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (a : 𝟙_ (Over S) ⟶ G) (n : ℤ) (X : Over S) (x : X ⟶ G) :
    x ≫ translation G a = (toUnit X ≫ a) * x ∧ x ≫ intMultiplication G n = x ^ n := by
  constructor
  · unfold translation GeoVolumeTwo.translation
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (x ≫ toUnit G) (toUnit X)]
  · unfold intMultiplication GeoVolumeTwo.intMultiplication
    rw [GrpObj.comp_zpow, Category.comp_id]

end GeoVolumeTwo.Av
