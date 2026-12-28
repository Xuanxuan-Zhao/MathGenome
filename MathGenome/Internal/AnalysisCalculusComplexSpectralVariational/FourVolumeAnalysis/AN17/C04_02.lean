import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_02
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory

namespace FourVolumeAnalysis.AN17

/-- AN17-C04-02. The critical values of a C¹ map on K form a null set. -/
theorem regularValuesEqualDimensions {n : ℕ} (_hn : 1 ≤ n)
    {K U : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hG : ContDiffOn ℝ 1 G U) :
    volume (G '' {x ∈ K | (fderiv ℝ G x).det = 0}) = 0 := by
  let S := {x ∈ K | (fderiv ℝ G x).det = 0}
  have hc : ContinuousOn (fun x => (fderiv ℝ G x).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  have hs : MeasurableSet S :=
    (hc.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))).measurableSet
  have hd : ∀ x ∈ S, HasFDerivWithinAt G (fderiv ℝ G x) S x := by
    intro x hx
    exact ((hG.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU hx.1))).hasFDerivAt.hasFDerivWithinAt
  apply le_antisymm _ bot_le
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hs hd).trans_eq ?_
  rw [setLIntegral_congr_fun hs (g := fun _ => 0) (by
    intro x hx
    simp [hx.2])]
  simp

end FourVolumeAnalysis.AN17
