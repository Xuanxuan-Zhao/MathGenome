import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C06.ExceptionalSlices

namespace FourVolumeAnalysis.AN02.Integration
open D04
open D04.Darboux (lowerSlice lowerSliceReverse)

theorem darbouxFubini : Specs.FourVolumeAnalysis.AN02.Integration.darbouxFubiniType := by
  intro p q hp hq A B _ _ f hf
  refine ⟨Darboux.fubini_lower_upper A B f hf, Darboux.fubini_reverse A B f hf,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, hn⟩ := ExceptionalSlices.exceptional_slices hp hq A B f hf
    apply NullCovers.null_mono _ hn
    rintro x ⟨hx, hlt⟩
    exact ⟨hx, fun hi => hlt.ne hi.2⟩
  · obtain ⟨_, _, _, _, _, hn⟩ := ExceptionalSlices.exceptional_slices_reverse hp hq A B f hf
    apply NullCovers.null_mono _ hn
    rintro y ⟨hy, hlt⟩
    exact ⟨hy, fun hi => hlt.ne hi.2⟩
  · intro hs
    -- The ordinary integral is definitionally the lower integral on integrable data.
    obtain ⟨hg, he⟩ := Darboux.fubini_slices A B f hf hs (lowerSlice f B) (fun _ _ => rfl)
    exact ⟨_, hg, fun _ _ => rfl, he⟩
  · intro hs
    obtain ⟨hg, he⟩ := Darboux.fubini_slices_reverse A B f hf hs
      (lowerSliceReverse f A) (fun _ _ => rfl)
    exact ⟨_, hg, fun _ _ => rfl, he⟩

end FourVolumeAnalysis.AN02.Integration
