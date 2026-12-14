import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyAssembly
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCore
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyTail
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyTail
namespace LocalUniformity.Eisenstein.ZEnergy

/-- The core and cusp estimates give operator-norm approximation of the
inclusion of the zero-horizontal-mean energy space. -/
theorem finite_rank_approximation_conditional
    (core : ZEnergySpec.coreStatement) (tail : ZEnergyTailSpec.tailStatement) :
    ZEnergySpec.approximationStatement := by
  intro H m hGeometry T hT d e S hMean
  exact approximation_of_cusp_estimates hT d e S hMean
    (tail H m hGeometry T hT d e) (core H m hGeometry T hT d e)

end LocalUniformity.Eisenstein.ZEnergy

theorem _root_.«LocalUniformity».«Eisenstein».«ZEnergy».«finite_rank_approximation» : _root_.«LocalUniformity».«Eisenstein».«ZEnergySpec».«approximationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZEnergy».«finite_rank_approximation_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZEnergy».«core_grid») (@_root_.«LocalUniformity».«Eisenstein».«ZEnergy».«tail_estimate»)
