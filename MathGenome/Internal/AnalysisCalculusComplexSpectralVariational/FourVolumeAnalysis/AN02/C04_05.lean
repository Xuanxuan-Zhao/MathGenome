import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_04

namespace FourVolumeAnalysis.AN02.Integration
open D04
open D04.Darboux (lowerSlice upperSlice productBox)

theorem fillExceptionalSlices :
    Specs.FourVolumeAnalysis.AN02.Integration.fillExceptionalSlicesType := by
  intro p q _ _ A B _ _ f hf
  have fill (k : E p → ℝ)
      (h : ∀ x ∈ carrier A, lowerSlice f B x ≤ k x ∧ k x ≤ upperSlice f B x) :
      ∃ hk : Integrable k A, integral k A hk = integral f (productBox A B) hf :=
    Darboux.Fubini.block_fubini finSumFinEquiv hf k
      (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
  refine ⟨fill, ?_⟩
  intro takeUpper
  let k := fun x : E p => if takeUpper x then upperSlice f B x else lowerSlice f B x
  have bounds (x : E p) (hx : x ∈ carrier A) :
      lowerSlice f B x ≤ k x ∧ k x ≤ upperSlice f B x := by
    have h : lowerSlice f B x ≤ upperSlice f B x :=
      Darboux.lowerIntegral_le_upperIntegral _ B
        (Darboux.Fubini.slice_bounded finSumFinEquiv hf.1 hx)
    unfold k
    split
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_rfl, h⟩
  obtain ⟨hk, he⟩ := fill k bounds
  refine ⟨k, hk, fun _ _ => rfl, ?_, he⟩
  intro x hx hs
  have eq : lowerSlice f B x = upperSlice f B x := hs.2
  exact le_antisymm ((bounds x hx).2.trans eq.ge) (bounds x hx).1

end FourVolumeAnalysis.AN02.Integration
