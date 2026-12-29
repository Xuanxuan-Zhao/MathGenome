import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_06
import MathGenome.Internal.LinearPDE.P201Specs.Heat.LpSmoothing

noncomputable section
open scoped ContDiff
namespace FourVolumes.EQ01.C04_11.Spec
open P201Specs

def smoothing : Prop := Heat.lpSmoothingStatement

/-- The semigroup uses the convolution at positive times and the identity at
zero, with continuous orbits for finite p. -/
def recovery : Prop :=
  Heat.lpSemigroupStatement ∧ FourVolumes.EQ01.C04_06.Spec.recovery

def realRegularity : Prop := Heat.distributionRegularityStatement

/-- Time occupies coordinate zero. Complex distributions act linearly on tests. -/
def complexRegularity : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Domain (n + 1)) (u : Distribution ℂ Ω),
    distributionDerivative {(0 : Fin (n + 1))} u -
      (∑ i : Fin n, distributionDerivative ({i.succ, i.succ} : MultiIndex (n + 1)) u) = 0 →
    ∃ f : Space (n + 1) → ℂ, ContDiffOn ℝ ∞ f Ω ∧ regularDistribution Ω f = u

end FourVolumes.EQ01.C04_11.Spec
