import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripCancellation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripFiber

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData Set StripSmoothing

/-- Smooth the embedded rectangle by a change of parameters fixed on the
two outer side collars. The transverse interval remains open at both ends. -/
theorem plane_strip_smoothing : plane_strip_smoothingSpec := by
  apply reduce_to_morse
  intro l r a b hl ha U B f hf p c v w u hw hwu huv axes d regular C A morse distinct fixed
  obtain ⟨D, free⟩ :=
    strip_cancel l r a b hl ha B f hf p c v w u hw hwu huv axes regular C A morse distinct fixed
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp : Continuous p := by
    rcases axes with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact continuous_fst
    · exact continuous_snd
  have hd : Continuous d := ((hp.comp continuous_subtype_val).sub continuous_const).abs
  have edge : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x :=
    fun x hx => regular x (hwu.le.trans hx.ge)
  obtain ⟨g, seed⟩ := strip_fiber_coordinate D hU hf hd (hw.trans hwu) huv edge free
  exact D.regular_of_fiber hU hf hd edge free (g := g) seed

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
