import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_01

namespace FourVolumeAnalysis.AN17.C05_01

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (J : X → ℝ) (hJ : ContDiff ℝ 1 J)

def IsCriticalPoint (u : X) : Prop :=
  FourVolumeAnalysis.AN17.IsCriticalPoint J hJ u

def IsCriticalValue (c : ℝ) : Prop :=
  FourVolumeAnalysis.AN17.IsCriticalValue J hJ c

def PalaisSmaleAt (c : ℝ) : Prop :=
  FourVolumeAnalysis.AN17.PalaisSmaleAt J hJ c

end FourVolumeAnalysis.AN17.C05_01
