import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellValue

noncomputable section
namespace FourVolumeAnalysis.AN17.Incompatible

def identityMatrix : Gradient 2 2 :=
  WithLp.toLp 2 fun ij => if ij.1 = ij.2 then 1 else 0

def halfIdentity : Gradient 2 2 := (1 / 2 : ℝ) • identityMatrix

/-- Distance to a pair is the smaller of the two Euclidean distances. -/
def energy (p : ℝ) (A : Gradient 2 2) : ℝ :=
  (min ‖A‖ ‖A - identityMatrix‖) ^ p

def convexEnvelope (f : Gradient 2 2 → ℝ) (A : Gradient 2 2) : ℝ :=
  sSup {y : ℝ | ∃ g : Gradient 2 2 → ℝ, ConvexOn ℝ Set.univ g ∧ g ≤ f ∧ g A = y}

def statement : Prop :=
  ∀ p : ℝ, 2 ≤ p → 0 < CellSpecs.value (energy p) halfIdentity ∧
    convexEnvelope (energy p) halfIdentity = 0

end FourVolumeAnalysis.AN17.Incompatible
