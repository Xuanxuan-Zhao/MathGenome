import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_07
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.BoundaryModulus

namespace FourVolumeAnalysis.AN04.C01_07

theorem constant_of_local_maximum :
    Specs.FourVolumeAnalysis.AN04.C01_07.constant_of_local_maximum :=
  D12Complex.StrongModulus.constant_of_local_maximum_modulus

theorem constant_of_local_minimum :
    Specs.FourVolumeAnalysis.AN04.C01_07.constant_of_local_minimum :=
  D12Complex.StrongModulus.constant_of_local_minimum_modulus

theorem norm_le_of_boundary_limsup :
    Specs.FourVolumeAnalysis.AN04.C01_07.norm_le_of_boundary_limsup := by
  intro Ω f M hΩ hb hf hM hlim
  apply D12Complex.BoundaryModulus.norm_le_of_boundary_limsup Ω f M hΩ hb hf hM
  intro ξ hξ ε hε
  exact (hlim ξ hξ (ε / 2) (half_pos hε)).mono fun _ hz =>
    hz.trans_lt (add_lt_add_right (half_lt_self hε) M)

theorem boundary_maximum :
    Specs.FourVolumeAnalysis.AN04.C01_07.boundary_maximum := by
  intro Ω f hΩ hb hf hc
  exact ⟨D12Complex.BoundaryModulus.exists_boundary_maximum Ω f hΩ hb hf hc,
    D12Complex.BoundaryModulus.maximum_closure_eq_boundary Ω f hΩ hb hf hc⟩

end FourVolumeAnalysis.AN04.C01_07
