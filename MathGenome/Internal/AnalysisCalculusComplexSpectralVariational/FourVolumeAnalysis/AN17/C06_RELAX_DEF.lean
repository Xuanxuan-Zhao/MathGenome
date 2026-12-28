import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_RELAX_DEF

namespace FourVolumeAnalysis.AN17

variable {X : Type*} [MetricSpace X]

/-- Sequential lower semicontinuity for nonnegative extended energies. -/
def SeqLowerSemicontinuous (G : X → ENNReal) : Prop :=
  Specs.FourVolumeAnalysis.AN17.SeqLowerSemicontinuous G

/-- AN-17, Definition 5.1. The relaxation of F is H. -/
def IsRelaxation (F H : X → ENNReal) : Prop :=
  SeqLowerSemicontinuous H ∧ H ≤ F ∧
    ∀ G : X → ENNReal, SeqLowerSemicontinuous G → G ≤ F → G ≤ H

end FourVolumeAnalysis.AN17
