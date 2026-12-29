import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C04_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrequencyScale
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.SmoothPaleyWiener

namespace JointExpansions.AN16.C04_03

local notation "aπ" => (2 * Real.pi)

theorem smoothSupport : Expected.smoothSupport := by
  intro n K hK F
  have ha : aπ ≠ 0 := by positivity
  have scale (r : ℝ) : Differentiable ℂ (fun z : ComplexEuclidean n => r • z) :=
    differentiable_id.const_smul r
  have pw := ExpandedFA.Fourier.PaleyWiener.characterization n K hK.1 hK.2.1 hK.2.2
    (fun z => F (aπ • z))
  rw [FrequencyScale.rapid hK F]
  constructor
  · rintro ⟨f, hf, _, hs, he⟩
    have eq : ExpandedFA.Fourier.PaleyWiener.fourierLaplace f = fun z => F (aπ • z) := by
      funext z
      rw [← FrequencyScale.integral, he]
    obtain ⟨hd, hb⟩ := pw.mp ⟨f, ⟨hf, hs⟩, eq⟩
    refine ⟨?_, hb⟩
    simpa only [Function.comp_def, smul_inv_smul₀ ha] using hd.comp (scale aπ⁻¹)
  · rintro ⟨hd, hb⟩
    obtain ⟨f, ⟨hf, hs⟩, he⟩ := pw.mpr ⟨hd.comp (scale aπ), hb⟩
    refine ⟨f, hf, hK.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs, ?_⟩
    funext w
    obtain ⟨z, rfl⟩ : ∃ z, aπ • z = w := ⟨aπ⁻¹ • w, smul_inv_smul₀ ha _⟩
    exact (FrequencyScale.integral f z).trans (congrFun he z)

end JointExpansions.AN16.C04_03
