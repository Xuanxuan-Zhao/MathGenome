import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.FourierSobolev.P102.Trace.FlatTrace

noncomputable section
open P102.U4 P102.Trace MeasureTheory
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal

namespace JointAnalysis.AN11.Expected

/-- Read the ordinary trace in the Euclidean coordinates of the Fourier blocks. -/
def jetBoundBoundaryLp {n : ℕ} {p : ℝ≥0∞} (g : BoundaryLp n ℂ p) :
    Lp ℂ p (volume : Measure (Space n)) :=
  Lp.compMeasurePreserving _ ((boundaryCoordinates_measurePreserving n).comp
    (PiLp.volume_preserving_ofLp (Fin n))) g

/-- Positive smoothness part of the zeroth jet estimate in AN11-C05-06.
The extended norm inequality includes membership. -/
def jetBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (r : InhomogeneousResolution n) (M : ℕ) (hM : 1 ≤ M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞), 0 < (M : ℝ) - 1 / p.toReal →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
      (u : Sobolev ℂ (halfSpace n) M p),
      inhomogeneousBesovNorm r ((M : ℝ) - 1 / p.toReal) p p
        (Tempered.regularLp (jetBoundBoundaryLp (flatJetValue hp T hT ⟨0, hM⟩ u))) ≤
        C * ENNReal.ofReal ‖u‖

end JointAnalysis.AN11.Expected
