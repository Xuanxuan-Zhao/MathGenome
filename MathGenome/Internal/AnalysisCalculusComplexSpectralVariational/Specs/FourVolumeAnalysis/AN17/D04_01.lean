import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Moreau
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_04

open Specs.FourVolumeAnalysis.AN09
open VariationalNotes.ConvexAnalysis.Specs (IsProximalMinimizer)

namespace FourVolumeAnalysis.AN17
universe u

/-- AN17-D04-01. The Hilbert graph uses the Riesz identification.
The minimizer equivalence characterizes the unique point attaining the infimum. -/
def Specs.subgradient_resolvent_and_envelope : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ μ : ℝ, 0 < μ →
      MaximalMonotone (hilbertSubdifferential f) ∧
      (∀ x p : H, IsProximalMinimizer f μ x p ↔ p = proximalMap f μ x) ∧
      (∀ x : H, moreauEnvelope f μ x =
        toEReal (proximalObjective f μ x (proximalMap f μ x))) ∧
      proximalMap f μ = resolvent (hilbertSubdifferential f) μ ∧
      (∀ x y : H, ‖proximalMap f μ x - proximalMap f μ y‖ ^ 2 ≤
        inner ℝ (proximalMap f μ x - proximalMap f μ y) (x - y)) ∧
      (∀ x : H, moreauEnvelope f μ x = (realMoreauEnvelope f μ x : EReal)) ∧
      ConvexOn ℝ Set.univ (realMoreauEnvelope f μ) ∧
      (∀ x : H, HasFDerivAt (realMoreauEnvelope f μ)
        (InnerProductSpace.toDual ℝ H (μ⁻¹ • (x - proximalMap f μ x))) x) ∧
      ∀ x y : H, ‖moreauGradient f μ x - moreauGradient f μ y‖ ≤ ‖x - y‖ / μ

end FourVolumeAnalysis.AN17
