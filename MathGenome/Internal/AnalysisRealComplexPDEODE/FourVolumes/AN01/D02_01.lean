import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.VariationDefs
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_01

namespace FourVolumes.AN01.D02_01
open D02_10 SingleVariableAnalysis.Stieltjes

/-- Both limits use the original values of F, including at jumps and endpoints. -/
theorem continuous_bv_integral {a b : ℝ} (h : a < b) (f F : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hF : BV F a b) :
    ∃ I : ℝ, D02_10.RefinementLimit h f F I ∧ D02_10.MeshLimit h f F I ∧
      |I| ≤ sSup ((fun x => |f x|) '' Set.Icc a b) * (variation F a b).toReal ∧
      ∀ J : ℝ, D02_10.RefinementLimit h f F J ∨ D02_10.MeshLimit h f F J → J = I := by
  have hv := variation_eq_totalVariation F h.le
  change variation F a b < ⊤ at hF
  rw [hv] at hF
  obtain ⟨I, hi, bound, hm⟩ := real_continuous_bv_integral a b h.le f F hf hF
  have hr := ((integral_iff_of_le a b h.le f F I).mp hi).2.2
  refine ⟨I, hr, hm, ?_, ?_⟩
  · rw [hv]
    exact bound
  · intro J hj
    apply refinementLimit_unique _ hr
    exact hj.elim id (MeshBridge.refinementLimit_of_meshLimit h.le)

end FourVolumes.AN01.D02_01
