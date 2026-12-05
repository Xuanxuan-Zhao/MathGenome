import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.ConvolutionBounds
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HomogeneousConvergence
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StrongTruncation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousTruncation

namespace AN06.SingularIntegrals

/-- The maximal radial truncation is bounded throughout the open Lᵖ range,
the cutoffs converge to the convolution extensions in norm and almost
everywhere, and the pointwise Cotlar bound holds on smooth tests. -/
theorem homogeneous_maximal_truncation :
    Specs.AN06.SingularIntegrals.homogeneousMaximalTruncationType := by
  intro d hd k T hk hT
  obtain ⟨⟨Aconv, hconv⟩, ⟨Astandard, hstandard⟩, _⟩ :=
    homogeneous_kernel_representation hd k T hk hT
  obtain ⟨_, _, hext⟩ := full_extension
  obtain ⟨_, R, _, _, _, hR, hpairwise, _⟩ := hext d hd T k Aconv hconv
  refine ⟨R, hR, hpairwise, ?_, ?_⟩
  · intro p
    obtain ⟨C, hC⟩ := strong_truncation d hd T (convolutionKernel k) 1 Astandard hstandard p
    refine ⟨C, fun f hf => ?_⟩
    obtain ⟨hmeas, hfinite, hmem, hbound, _⟩ := hC f hf
    obtain ⟨hcutoff, hae, hnorm⟩ := homogeneous_convergence hd k T hk hT p (R p) (hR p) f hf
    refine ⟨hmeas, hfinite, hmem, hbound, ?_, hae, hnorm⟩
    intro ε hε
    exact ⟨radialTruncation_integrable hd hstandard.measurable hstandard.size
      p.one_lt.le p.lt_top hf hε, hcutoff ε hε⟩
  · exact cotlar_inequality d hd T (convolutionKernel k) 1 Astandard hstandard

end AN06.SingularIntegrals
