import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyAssembly

namespace LocalUniformity.Eisenstein.ZEnergy

/-- Squared mass bound on the cusp tails for the zero-horizontal-mean space. -/
theorem tail_bound : ZEnergySpec.tailStatement :=
  tail_estimate

/-- Finite-rank chart-grid approximation on the compact truncation. -/
theorem core_approximation : ZEnergySpec.coreStatement :=
  core_grid

end LocalUniformity.Eisenstein.ZEnergy
