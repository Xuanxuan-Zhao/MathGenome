import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies
import Mathlib.Analysis.RCLike.Sqrt

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ExcludedBase

def params : Parameters := ⟨1/8, 0, 0, 0⟩
def lift (t : ℂ) := t / (1 + t)
def y (x : ℂ) := lift x.sqrt

def exampleV : Prop :=
  0 ∉ base .V ∧
  (∀ x ∈ Complex.slitPlane, RegularAt .V params x y ∧
    x * deriv y x = y x * (1 - y x) / 2 ∧
    EnergyRow.V₀.regular x (y x) ∧ EnergyRow.V₀.E params x (y x) (deriv y x) = 0) ∧
  Tendsto (fun r : ℝ => y r) (𝓝[>] 0) (𝓝 0) ∧
  -- The lift under x = t² extends across zero with a nonzero linear term.
  (∀ t : ℂ, 0 < t.re → y (t^2) = lift t) ∧
  AnalyticAt ℂ lift 0 ∧ HasDerivAt lift 1 0 ∧
  ¬ ∃ g : ℂ → ℂ, MeromorphicAt g 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, g r = y r

end JointExpansions.AN14.Painleve.ExcludedBase
