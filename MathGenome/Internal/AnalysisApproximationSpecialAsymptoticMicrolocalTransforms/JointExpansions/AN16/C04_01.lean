import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrequencyScale
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_06
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.SmoothPaleyWiener

open JointExpansions.AN19 MeasureTheory
open ExpandedFA.Fourier.PaleyWiener (realFrequency)

namespace JointExpansions.AN16.Direct

local notation "aπ" => (2 * Real.pi)

private theorem unscale {n : ℕ} (F : ComplexEuclidean n → ℂ)
    (h : Differentiable ℂ (fun z => F (aπ • z))) : Differentiable ℂ F := by
  have hd : Differentiable ℂ (fun z : ComplexEuclidean n => aπ⁻¹ • z) :=
    by
      simp only [← Complex.coe_smul]
      exact (differentiable_id (𝕜 := ℂ) (E := ComplexEuclidean n)).const_smul ((aπ⁻¹ : ℝ) : ℂ)
  simpa only [Function.comp_def, smul_inv_smul₀ (show aπ ≠ 0 by positivity)] using h.comp hd

theorem distribution : Expected.distribution := by
  intro n K hK u hu
  obtain ⟨h, hd, hb⟩ := JointAnalysis.AN11.fourierLaplaceBound K hK.1 hK.2.1 u hu
  have he := funext (FrequencyScale.distribution u h)
  refine ⟨h, unscale _ ?_, (FrequencyScale.polynomial hK _).mpr ?_, ?_⟩
  · rw [he]
    exact hd
  · rw [he]
    exact hb
  · intro ξ
    have hr : aπ⁻¹ • realFrequency ξ = realFrequency (frequencyScale n ξ) := by
      ext i
      change aπ⁻¹ • (ξ i : ℂ) = ((aπ⁻¹ * ξ i : ℝ) : ℂ)
      rw [Complex.real_smul, Complex.ofReal_mul]
    unfold fourierLaplace
    rw [hr]
    rfl

theorem smooth : Expected.smooth := by
  intro n K hK f hf
  obtain ⟨hd, hb⟩ := ExpandedFA.Fourier.PaleyWiener.forward n K hK.1 hK.2.1 hK.2.2 f hf
  have he := funext (FrequencyScale.integral f)
  refine ⟨unscale _ ?_, (FrequencyScale.rapid hK _).mpr ?_,
    FrequencyScale.regular f hf.1.continuous.locallyIntegrable
      (hK.2.1.of_isClosed_subset (isClosed_tsupport _) hf.2)⟩
  · rw [he]
    exact hd
  · rw [he]
    exact hb

theorem scalar : Expected.scalar := by
  constructor
  · intro f z
    rw [fourierLaplaceIntegral, euclideanVolume, volume_euclideanSpace_eq_dirac, integral_dirac]
    simp [complexPairing, ExpandedFA.Fourier.PaleyWiener.complexPairing]
  · intro u
    have h : IsCompact (relativeSupport u) := (Set.toFinite _).isCompact
    let φ : TestSpace (n := 0) ⊤ :=
      ⟨fun _ => 1, contDiff_const, (Set.toFinite _).isCompact, Set.subset_univ _⟩
    refine ⟨h, φ, fun _ => rfl, fun z => ?_⟩
    refine Eq.trans ?_ ((JointAnalysis.AN11.compactExtension_spec u h).1 φ)
    apply congrArg (JointAnalysis.AN11.compactExtension u h)
    apply Subtype.ext
    funext x
    change Complex.exp (-2 * Real.pi * Complex.I *
      ∑ j : Fin 0, (x j : ℂ) * (aπ⁻¹ • z) j) = 1
    simp

end JointExpansions.AN16.Direct
