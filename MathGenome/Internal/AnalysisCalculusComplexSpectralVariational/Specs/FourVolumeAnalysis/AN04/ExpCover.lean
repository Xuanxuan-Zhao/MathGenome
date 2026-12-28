import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch20.ModelCoverings

open D12Complex D12Complex.Ch20.ModelCoverings Set

namespace FourVolumeAnalysis.AN04

theorem puncturedPlane_domain : IsDomain {z : ℂ | z ≠ 0} := by
  refine ⟨⟨1, one_ne_zero⟩, isOpen_ne_fun continuous_id continuous_const, ?_⟩
  have h : {z : ℂ | z ≠ 0} = range Complex.exp := by
    ext z
    exact ⟨fun hz => ⟨Complex.log z, Complex.exp_log hz⟩,
      by rintro ⟨w, rfl⟩; exact Complex.exp_ne_zero w⟩
  rw [h]
  exact isPreconnected_range Complex.continuous_exp

end FourVolumeAnalysis.AN04

namespace Specs.FourVolumeAnalysis.AN04
open _root_.FourVolumeAnalysis.AN04

def exp_holomorphicCovering_type : Prop :=
  HolomorphicCovering plane (planeDomain {z : ℂ | z ≠ 0} puncturedPlane_domain) expProjection

def exp_logSheets_type : Prop :=
  Specs.D12Complex.Ch20.ModelCoverings.exponential_sheets

end Specs.FourVolumeAnalysis.AN04
