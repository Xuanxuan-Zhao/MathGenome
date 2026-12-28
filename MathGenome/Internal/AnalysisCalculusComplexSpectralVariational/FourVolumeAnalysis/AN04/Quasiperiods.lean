import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Quasiperiods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.LegendreLatticeShifts

namespace FourVolumeAnalysis.AN04.Quasiperiods
open D12Complex.Ch22
open D12Complex.Ch22.ZetaSigmaConvergence

theorem series : Specs.FourVolumeAnalysis.AN04.Quasiperiods.series :=
  ⟨factor_two, zeta_normal, zeta_locallyUniform, sigma_normal, sigma_locallyUniform,
    zeta_holomorphic, zeta_meromorphic, zeta_principal_part,
    sigma_entire, sigma_zero_iff, sigma_simple_zero,
    zeta_derivative, sigma_logDeriv, meromorphic_identities⟩

theorem translations : Specs.FourVolumeAnalysis.AN04.Quasiperiods.translations := by
  refine ⟨?_, ZetaSigmaQuasiperiods.zeta_quasiperiod,
    ZetaSigmaQuasiperiods.sigma_quasiperiod, LegendreLatticeShifts.legendre_relation⟩
  intro a b ha hb t ht
  obtain ⟨hmem, hhalf⟩ := ZetaSigmaQuasiperiods.generator_properties ha hb ht
  exact ZetaSigmaQuasiperiods.zeta_shift_off_lattice ha hb hmem hhalf

end FourVolumeAnalysis.AN04.Quasiperiods
