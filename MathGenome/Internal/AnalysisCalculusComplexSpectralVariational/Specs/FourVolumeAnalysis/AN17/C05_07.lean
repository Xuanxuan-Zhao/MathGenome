import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Green

open Set
namespace FourVolumeAnalysis.AN17

def SemilinearDirichlet : Prop :=
  ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, -derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) t = u t ^ 3) ∧
    ∃ t ∈ Icc (0 : ℝ) 1, u t ≠ 0

end FourVolumeAnalysis.AN17
