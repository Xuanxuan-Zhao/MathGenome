import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LebesgueValues

open MeasureTheory Set Filter
open scoped Topology
namespace JointExpansions.AN16.Expected

def laplaceLebesgueValue : Prop :=
  ∀ (c t : ℝ) (f : ℝ → ℂ) (ℓ : ℂ), LaplaceMem c 1 f →
    HasPositiveLebesgueValue f t ℓ →
    HasLebesgueValue ((Ioi 0).indicator (laplaceWeight c f)) t (Real.exp (-c*t) • ℓ)

def logMeanBound : Prop :=
  ∀ (x : ℝ) (f : ℝ → ℂ) (ℓ : ℂ), HasPositiveLebesgueValue f x ℓ →
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ u in Icc (Real.log x - r) (Real.log x + r), ‖f (Real.exp u) - ℓ‖) / (2*r) ≤
      K * ((∫ y in Icc (x - C*r) (x + C*r), ‖f y - ℓ‖) / (2*(C*r)))

def mellinLebesgueValue : Prop :=
  ∀ (c x : ℝ) (f : ℝ → ℂ) (ℓ : ℂ), MellinMem c 1 f →
    HasPositiveLebesgueValue f x ℓ →
    HasLebesgueValue (fun u => Real.exp (c*u) • f (Real.exp u))
      (Real.log x) (Real.exp (c * Real.log x) • ℓ)

end JointExpansions.AN16.Expected
