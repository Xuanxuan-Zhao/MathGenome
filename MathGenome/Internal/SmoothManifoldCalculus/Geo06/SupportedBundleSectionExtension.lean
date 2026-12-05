import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SupportedBundleSectionExtension
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.SectionExtension

namespace Geo06.SupportedBundleSectionExtension

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.SectionExtensionData Bundle Set
open Specs.Geo06.SupportedBundleSectionExtension
open scoped ENNReal

universe u v w

theorem supported_extension : supported_extensionType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B A hA s hs U hU hAU
  apply _root_.SmoothManifolds.SectionExtension.supported_extension B A U hA hU hAU s
  intro p
  obtain ⟨V, hV, hpV, _, t, ht, heq⟩ := hs p
  let f : M → TotalSpace (ModelData.Euclidean r) E :=
    fun x => ⟨x, _root_.SmoothManifolds.SectionExtension.totalSection t x⟩
  have hf : MapData.ManifoldSmoothOn S.smoothStructure.val
      B.totalManifold.smoothStructure.val f V :=
    _root_.SmoothManifolds.SectionExtension.totalSection_smooth B hV t ht
  have hVU : IsOpen (V ∩ U) := hV.inter hU
  refine ⟨V ∩ U, hVU, ⟨hpV, hAU p.property⟩, inter_subset_right,
    fun q => _root_.SmoothManifolds.SectionExtension.totalSection t q.val, ?_, ?_⟩
  · exact (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
      S.smoothStructure.val B.totalManifold.smoothStructure.val f _ hVU).mp
      (fun x hx => hf x hx.1)
  · intro q hq
    change _root_.SmoothManifolds.SectionExtension.totalSection t q.val = s q
    rw [_root_.SmoothManifolds.SectionExtension.totalSection_of_mem t q.val hq.1]
    exact heq q hq.1

theorem frame_member_extension : frame_member_extensionType.{u,v,w} :=
  _root_.SmoothManifolds.SectionExtension.frame_member_extension

end Geo06.SupportedBundleSectionExtension
