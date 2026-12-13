import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open SchemeFoundations

universe u
namespace GeoVolumeTwo.ProperCoh

theorem coherentHigherDirectImage : Specs.GeoVolumeTwo.ProperCoh.coherentHigherDirectImage.{u} :=
  ProperCohomologyFiniteness.coherentHigherDirectImage

theorem affineFiniteness : Specs.GeoVolumeTwo.ProperCoh.affineFiniteness.{u} :=
  ProperCohomologyFiniteness.affineFiniteness

open private coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

theorem localization : Specs.GeoVolumeTwo.ProperCoh.localization.{u} := by
  intro A _ X f _ F hF q
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨ZCoh.localization.1 f F q,
    ZCoh.localization.2.2.1 f F (coherent_isQuasicoherent hF) q⟩

end GeoVolumeTwo.ProperCoh
