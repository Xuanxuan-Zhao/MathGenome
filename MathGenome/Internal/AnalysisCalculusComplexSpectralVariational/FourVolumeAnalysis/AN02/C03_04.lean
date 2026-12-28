import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C03_03
import MathGenome.Internal.MultivariableAnalysis.D04.C04.SubmersionImmersion

open Set Filter Topology
open D04.SubmersionImmersion

namespace FourVolumeAnalysis.AN02

theorem submersion_coordinates : Specs.FourVolumeAnalysis.AN02.submersion_coordinates := by
  intro n m r U f a hr hU hf ha h
  obtain ⟨hmn, form, hp⟩ := submersion_normal_form r hr U hU f hf a ha h
  refine ⟨hmn, hp.mono (fun x hx => rank_of_submersion f x hx), form, ?_⟩
  intro S hS
  obtain ⟨V, hV, ho, hav⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds ha) (show {x | D04.SubmersionAt f x} ∈ 𝓝 a from hp))
  obtain ⟨W, hW, hw, haw⟩ := mem_nhds_iff.mp hS
  have him := open_image_of_submersion r hr V ho f
    (hf.mono (hV.trans inter_subset_left)) (fun _ hx => (hV hx).2)
    (V ∩ W) (ho.inter hw) inter_subset_left
  exact mem_of_superset (him.mem_nhds ⟨a, ⟨hav, haw⟩, rfl⟩)
    (image_mono (inter_subset_right.trans hW))

theorem immersion_coordinates : Specs.FourVolumeAnalysis.AN02.immersion_coordinates := by
  intro n m r U f a hr hU hf ha h
  obtain ⟨hnm, form, hp⟩ := immersion_normal_form r hr U hU f hf a ha h
  obtain ⟨X, ho, hx, hsub, he⟩ :=
    embedding_of_normal_form r U f a hnm hf.continuousOn form
  exact ⟨hnm, hp.mono (fun x hy => rank_of_immersion f x hy), form,
    X, ho, hx, hsub, he, D04.embeddingOn_homeomorph f X he⟩

end FourVolumeAnalysis.AN02
