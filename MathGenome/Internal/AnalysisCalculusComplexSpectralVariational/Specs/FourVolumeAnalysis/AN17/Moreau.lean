import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.ConvexAnalysis.EnvelopeGradient

namespace FourVolumeAnalysis.AN17
universe u

export VariationalNotes.ConvexAnalysis.Specs
  (proximalObjective proximalMap moreauEnvelope realMoreauEnvelope moreauGradient)

/-- The objective in AN-17, Theorem 9.1, in the order used in the text. -/
def Specs.proximalObjective_eq : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → WithTop ℝ) (μ : ℝ) (x y : H),
    proximalObjective f μ x y = f y + ((‖x - y‖ ^ 2 / (2 * μ) : ℝ) : WithTop ℝ)

/-- The real representative agrees everywhere with the extended infimum. -/
def Specs.moreauEnvelope_regular : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ μ : ℝ, 0 < μ →
      (∀ x : H, moreauEnvelope f μ x = (realMoreauEnvelope f μ x : EReal)) ∧
      ConvexOn ℝ Set.univ (realMoreauEnvelope f μ) ∧
      (∀ x : H, HasFDerivAt (realMoreauEnvelope f μ)
        (InnerProductSpace.toDual ℝ H (μ⁻¹ • (x - proximalMap f μ x))) x) ∧
      ∀ x y : H, ‖moreauGradient f μ x - moreauGradient f μ y‖ ≤ ‖x - y‖ / μ

end FourVolumeAnalysis.AN17
