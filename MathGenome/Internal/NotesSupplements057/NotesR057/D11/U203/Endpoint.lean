import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U203.Endpoint
import MathGenome.Internal.RealAnalysis.D11.Ch11.ConvolutionBound

open MeasureTheory D11.Ch03 D11.Ch11.ConvolutionBound Specs.D11.Ch03.LebesgueMeasures
open scoped ENNReal

namespace NotesR057.D11.U203

/-- R057-D11-203. The endpoint estimate only needs the measure-preserving
change of variables in the section at the specified point. -/
theorem endpoint :
    ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜],
    letI := lebesgueSpace_value d
    ∀ (k f : Point d → 𝕜), MemLp k 1 (lebesgue_value d) →
      MemLp f ∞ (lebesgue_value d) → ∀ x : Point d,
      Integrable (fun y => k y * f (x - y)) (lebesgue_value d) ∧
      ‖convolution d k f x‖ₑ ≤
        (∫⁻ y, ‖k y * f (x - y)‖ₑ ∂lebesgue_value d) ∧
      (∫⁻ y, ‖k y * f (x - y)‖ₑ ∂lebesgue_value d) ≤
        eLpNorm k 1 (lebesgue_value d) * eLpNorm f ∞ (lebesgue_value d) := by
  intro d hd 𝕜 inst
  letI := lebesgueSpace_value d
  intro k f hk hf x
  have hsub : eLpNorm (fun y => f (x - y)) ∞ (lebesgue_value d) =
      eLpNorm f ∞ (lebesgue_value d) :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_const_sub x)
  have hprod : eLpNorm (fun y => k y * f (x - y)) 1 (lebesgue_value d) ≤
      eLpNorm k 1 (lebesgue_value d) * eLpNorm f ∞ (lebesgue_value d) := by
    rw [← hsub]
    exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos
      (φ := k) (f := fun y => f (x - y)) 1 zero_lt_one
  exact ⟨memLp_one_iff_integrable.mp
    (hprod.trans_lt (ENNReal.mul_lt_top hk.eLpNorm_lt_top hf.eLpNorm_lt_top)),
    enorm_integral_le_lintegral_enorm _, lintegral_enorm_le_eLpNorm_one.trans hprod⟩

end NotesR057.D11.U203
