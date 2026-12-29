import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C02_08

namespace FourVolumes.AN01

theorem realSequenceLimitUnique : Specs.FourVolumes.AN01.realSequenceLimitUnique := by
  intro u a b ha hb
  exact tendsto_nhds_unique ha hb

theorem complexSequenceLimitUnique : Specs.FourVolumes.AN01.complexSequenceLimitUnique := by
  intro u a b ha hb
  exact tendsto_nhds_unique ha hb

theorem realSequenceLimitAlgebra : Specs.FourVolumes.AN01.realSequenceLimitAlgebra := by
  intro u v a b hu hv
  refine ⟨hu.add hv, hu.mul hv, fun c => hu.const_mul c, hu.norm, ?_⟩
  intro hb
  exact ⟨hv.eventually_ne hb, hu.div hv hb⟩

theorem complexSequenceLimitAlgebra : Specs.FourVolumes.AN01.complexSequenceLimitAlgebra := by
  intro u v a b hu hv
  refine ⟨hu.add hv, hu.mul hv, fun c => hu.const_mul c, hu.norm, ?_⟩
  intro hb
  exact ⟨hv.eventually_ne hb, hu.div hv hb⟩

theorem realSequenceLimitOrder : Specs.FourVolumes.AN01.realSequenceLimitOrder := by
  intro u v a b hu hv huv
  exact le_of_tendsto_of_tendsto hu hv huv

end FourVolumes.AN01
