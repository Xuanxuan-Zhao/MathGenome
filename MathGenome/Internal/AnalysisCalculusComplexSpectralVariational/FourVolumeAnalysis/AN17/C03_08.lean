import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_08
import MathGenome.Internal.VariationalMethods.VariationalNotes.Ch04.SubdifferentialAffineChain

universe u v

namespace FourVolumeAnalysis.AN17

theorem qualified_sum_rule : Specs.qualified_sum_rule.{u} := by
  intro X _ _ _ f g hf hfc hg hgc hqual
  obtain ⟨x₀, hfx, U, hU, hfin, hcont⟩ := hqual
  exact VariationalNotes.Ch04.subdifferential_sum_banach f g hf hfc hg hgc
    ⟨x₀, hfx, hfin (mem_of_mem_nhds hU), hcont.continuousAt hU⟩

theorem qualified_affine_chain_rule : Specs.qualified_affine_chain_rule.{u,v} := by
  intro X Y _ _ _ _ _ _ A b g hg hgc hqual
  obtain ⟨x₀, U, hU, hfin, hcont⟩ := hqual
  exact VariationalNotes.Ch04.subdifferential_affine_chain_banach A b g hg hgc
    ⟨x₀, hfin (mem_of_mem_nhds hU), hcont.continuousAt hU⟩

end FourVolumeAnalysis.AN17
