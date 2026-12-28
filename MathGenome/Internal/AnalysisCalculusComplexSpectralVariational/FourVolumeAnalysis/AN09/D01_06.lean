import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactResolventDifference
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.InfinitesimalBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D01_04

open ExpandedFA.Unbounded Complex
namespace FourVolumeAnalysis.AN09

theorem compactResolventInvariance : PerturbationSpec.compactResolventInvariance :=
  CompactResolventDifference.essentialSpectrumEq

theorem relativelyCompactPerturbation : PerturbationSpec.relativelyCompactPerturbation := by
  intro H _ _ _ A B hA hB h K hk hK
  obtain ⟨b, hb, bound⟩ := infinitesimalBound A hA K hk (by
    intro x z
    rw [hK, hK]
    exact (IsSymmetric.inner_map (S := B) hB ⟨z, h z.prop⟩ ⟨x, h x.prop⟩).symm)
    (1 / 2) (by norm_num)
  obtain ⟨hs, hd, _⟩ := katoRellich A B hA hB h (1 / 2) b (by norm_num)
    (by norm_num) hb (fun x => by rw [← hK x]; exact bound x)
  refine ⟨hs, hd, ?_⟩
  obtain ⟨R, hR, _⟩ := nonreal_inverse A hA I (by simp)
  obtain ⟨S, hS, _⟩ := nonreal_inverse (A + B) hs I (by simp)
  obtain ⟨_, e, he⟩ := CompactResolventDifference.graphIso A hA
  -- The inverse of e takes values in the graph norm, so K acts compactly.
  have identity : R - S = S.comp (K.comp e.symm.toContinuousLinearMap) := by
    ext y
    obtain ⟨x, hx⟩ := (graphTests A).1.2 (e.symm y)
    have hy : A x - I • (x : H) = y := by
      have he' : e (graphPoint A x) = y := (congrArg e hx).trans (e.apply_symm_apply y)
      change e.toContinuousLinearMap (graphPoint A x) = y at he'
      rw [he] at he'
      exact he'
    change R y - S y = S (K (e.symm y))
    rw [← hx, hK, ← hy, hR, sub_eq_iff_eq_add, ← map_add]
    rw [show B ⟨x, h x.prop⟩ + (A x - I • (x : H)) =
        A x + B ⟨x, h x.prop⟩ - I • (x : H) by abel]
    exact (hS ⟨x, x.prop, h x.prop⟩).symm
  apply (compactResolventInvariance A (A + B) hA hs R S hR hS ?_).symm
  rw [identity]
  exact (hk.comp_clm e.symm.toContinuousLinearMap).clm_comp S

end FourVolumeAnalysis.AN09
