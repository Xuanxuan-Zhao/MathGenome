import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_ConvenientStages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs

universe u

namespace JointGeometry.CWReplacement

open JointGeometry.CWReplacement.Specs

theorem cwReplacement : Expected.cwReplacement.{u} :=
  Cellular.cwReplacement

/-- The loop telescope functor on compactly generated weak Hausdorff spectra. -/
private def convenientTelescopeFunctor : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} :=
  convenientStages.lift (convenientStages.ι ⋙ telescopeSpectrumFunctor)
    ConvenientStages.telescopeStages_isCGWH

/-- The unit induced by the inclusion of the first stage of each telescope. -/
private def convenientTelescopeUnit :
    𝟭 ConvenientSpectrum.{u} ⟶ convenientTelescopeFunctor where
  app E := ⟨telescopeUnit E⟩
  naturality _ _ f := by
    apply ObjectProperty.hom_ext convenientStages
    exact (telescopeUnit_naturality f).symm

theorem telescopeSpectrification : Expected.telescopeSpectrification.{u} := by
  refine ⟨convenientTelescopeFunctor, convenientTelescopeUnit, fun E => ?_⟩
  refine ⟨fun n => Homeomorph.refl (omegaStage E.obj n), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rfl
  · intro n x
    exact telescopeUnit_level_apply E n x
  · intro n k s t x
    exact telescopeSpectrum_structureMap_mk E.obj n k s t x
  · exact OmegaAdjoints.telescopeSpectrum_isOmega E
  · exact telescopeUnit_stableEquivalence E

end JointGeometry.CWReplacement
