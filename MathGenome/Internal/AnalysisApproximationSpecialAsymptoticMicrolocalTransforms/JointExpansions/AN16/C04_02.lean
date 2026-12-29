import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C04_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SupportTransport

open JointExpansions.AN19
open ExpandedFA.Fourier.DistributionPaleyWiener (inverse SupportedIn)

namespace JointExpansions.AN16

local notation "aπ" => (2 * Real.pi)

theorem paleyWienerSchwartz : Expected.paleyWienerSchwartz := by
  intro n K hK F hF represents
  suffices hinv : PolynomialExponentialType K F → ∃! u, represents u by
    refine ⟨⟨?_, fun hb => (hinv hb).exists⟩, hinv⟩
    rintro ⟨u, hu, h, rfl⟩
    obtain ⟨_, _, hb, _⟩ := Direct.distribution hK u hu
    exact hb
  intro hb
  let G := fun z : ComplexEuclidean n => F (aπ • z)
  have hd : Differentiable ℂ (fun z : ComplexEuclidean n => aπ • z) := by
    simp only [← Complex.coe_smul]
    exact (differentiable_id (𝕜 := ℂ) (E := ComplexEuclidean n)).const_smul ((aπ : ℝ) : ℂ)
  obtain ⟨v, ⟨hv, hvG⟩, hunique⟩ := inverse n K hK.1 hK.2.1 hK.2.2 G
    (hF.comp hd) ((FrequencyScale.polynomial hK F).mp hb)
  let e := wholeDistributionEquiv n
  let u := e.symm v
  have eu : wholeDistributionEquiv n u = v := e.apply_symm_apply v
  have hu : relativeSupport u ⊆ K := by
    rw [← SupportTransport.supportTransport, eu]
    exact hv
  obtain ⟨h, _⟩ := Direct.distribution hK u hu
  have ha : aπ ≠ 0 := by positivity
  refine ⟨u, ⟨hu, h, ?_⟩, ?_⟩
  · funext ζ
    rw [SupportTransport.fourierLaplaceTransport, eu, hvG]
    exact congrArg F (smul_inv_smul₀ ha ζ)
  · rintro w ⟨hw, hwc, hwF⟩
    apply e.injective
    change wholeDistributionEquiv n w = wholeDistributionEquiv n u
    rw [eu]
    apply hunique
    constructor
    · unfold SupportedIn
      rw [SupportTransport.supportTransport]
      exact hw
    · funext z
      have hz := SupportTransport.fourierLaplaceTransport w hwc (aπ • z)
      rw [hwF, inv_smul_smul₀ ha] at hz
      exact hz.symm

end JointExpansions.AN16
