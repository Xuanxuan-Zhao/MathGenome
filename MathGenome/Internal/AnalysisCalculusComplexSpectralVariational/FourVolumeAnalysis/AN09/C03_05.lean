import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_05
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

namespace FourVolumeAnalysis.AN09

open ContinuousLinearMap

theorem positiveSquareRoot : Specs.FourVolumeAnalysis.AN09.positiveSquareRoot := by
  intro H _ _ _ B hB
  have h : 0 ≤ B := nonneg_iff_isPositive.mpr hB
  have hm : CFC.sqrt B ∈ StarAlgebra.elemental ℂ B := by
    have := StarAlgebra.elemental.isClosed ℂ B
    rw [CFC.sqrt_eq_cfc]
    exact cfc_nnreal_mem (𝕜 := ℂ) NNReal.sqrt (StarAlgebra.elemental.self_mem ℂ B)
  refine ⟨nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B), CFC.sq_sqrt B h, ?_, hm, ?_⟩
  · intro C hC hsq
    rw [← hsq, CFC.sqrt_sq C (nonneg_iff_isPositive.mpr hC)]
  · intro ε hε
    change CFC.sqrt B ∈ closure ((StarAlgebra.adjoin ℂ {B}).toSubalgebra :
      Set (H →L[ℂ] H)) at hm
    rw [StarAlgebra.adjoin_toSubalgebra, Set.star_singleton, hB.isSelfAdjoint.star_eq,
      Set.union_self, Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨y, ⟨p, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hm ε hε
    exact ⟨p, by rwa [← dist_eq_norm]⟩

end FourVolumeAnalysis.AN09
