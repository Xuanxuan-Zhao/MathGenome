import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C01.Wiener
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.Wiener

namespace IndexGeometry.AN10.C01

open ExpandedFA.BanachAlgebra.Wiener
open Specs.ExpandedFA.BanachAlgebra.Wiener (series)

/-- AN-10, Corollary 1.5. Wiener's inversion lemma on the unit circle. -/
theorem wiener_inversion : Specs.IndexGeometry.AN10.C01.WienerInversion := by
  intro f a ha hf hzero
  change ∀ z, f z = series a z at hf
  obtain ⟨b, hb, hrec⟩ := wiener_reciprocal a ha (fun z => (hf z) ▸ hzero z)
  refine ⟨b, hb, fun z => ?_⟩
  rw [one_div, hf z, ← hrec z]
  exact (absolute_fourier_convergence b hb z).of_norm.hasSum

end IndexGeometry.AN10.C01
