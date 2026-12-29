import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_EXACT_SECTIONS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClosedPush
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_EXACT_SECTIONS
open CategoryTheory CategoryTheory.Limits Opposite TopCat.Presheaf
namespace FourVolumes.AN05
open Godement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem quotientExtension_conditional (ex : Expected.exactSections) :
    Expected.quotientExtension := by
  intro X A hA F G q hF hG hq t
  let D : Modules A.ring ⥤ AbSheaf X := SheafOfModules.toSheaf A.ring
  have : PreservesFiniteLimits D := inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} A.ring))
  let S := ShortComplex.kernelSequence q
  have hK : coherent S.X₁ := (coherentMorphism q hF hG).1
  have left : Mono (D.map (kernel.ι q)) := D.map_mono _
  have hs := ex A hA S hK hF hG
  apply (AddCommGrpCat.epi_iff_surjective _).mp (hs ?_).epi_g t
  intro x
  refine ShortComplex.ShortExact.mk' ?_ ?_ ((AddCommGrpCat.epi_iff_surjective _).mpr (hq x))
  · apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp _ x
    have : D.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    exact (ShortComplex.kernelSequence_exact q).map_of_mono_of_preservesKernel D
      inferInstance inferInstance
  · exact (mono_iff_stalk_mono _).mp left x

theorem closedExtension_conditional (ex : Expected.exactSections) :
    Expected.closedExtension := by
  intro X Y A B hA i hi t
  let M := (ClosedPush.modules i.map i.pull).obj (SheafOfModules.unit B.ring)
  have hM : coherent M := ClosedPush.coherentPush i hi _ (Oka.okaSpace B)
  let Q : Rings X := directImage i.map B.ring
  let q : SheafOfModules.unit A.ring ⟶ M :=
    (SheafOfModules.unitHomEquiv M).symm
      ⟨fun U => (1 : Q.obj.obj U), fun {_ _} j => map_one (Q.obj.map j).hom⟩
  have eq (U : TopologicalSpace.Opens X) (s : Scalars A.ring U) :
      q.val.app (op U) s = (i.pull.hom.app (op U) s : Scalars Q U) :=
    mul_one (i.pull.hom.app (op U) s)
  have hq : modEpi q := by
    obtain ⟨J,j,_,hj⟩ := hi.2
    apply (locally_surjective_iff_surjective_on_stalks _).mp
    apply (isLocallySurjective_iff _).mpr
    intro U a x hx
    obtain ⟨V,h,⟨s,hs⟩,hv⟩ := (isLocallySurjective_iff _).mp hj.2.1 U a x hx
    exact ⟨V,h,⟨s,(eq V s).trans hs⟩,hv⟩
  obtain ⟨s,hs⟩ := quotientExtension_conditional ex A hA q (Oka.okaSpace A) hM hq t
  exact ⟨s,(eq ⊤ s).symm.trans hs⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«closedExtension» : _root_.«FourVolumes».«AN05».«Expected».«closedExtension» :=
  @_root_.«FourVolumes».«AN05».«closedExtension_conditional» (@_root_.«FourVolumes».«AN05».«exactSections»)
theorem _root_.«FourVolumes».«AN05».«quotientExtension» : _root_.«FourVolumes».«AN05».«Expected».«quotientExtension» :=
  @_root_.«FourVolumes».«AN05».«quotientExtension_conditional» (@_root_.«FourVolumes».«AN05».«exactSections»)
