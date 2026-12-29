import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartData
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
open Filter Topology Asymptotics
namespace JointExpansions.AN14.Painleve

def PoleExpansion (q : ℂ → ℂ) (a c : ℂ) : Prop :=
  (fun t => q t - (1/(t-a)^2 - a/10*(t-a)^2 - 1/6*(t-a)^3 + c*(t-a)^4))
    =O[𝓝[≠] a] (fun t => (t-a)^5)

namespace Spec

def poleData : Prop :=
  ∀ (p : Parameters) (a : ℂ) (q : ℂ → ℂ), MeromorphicSolutionAt .I p a q →
    meromorphicOrderAt q a < 0 → ∃ c : ℂ, PoleExpansion q a c

def realizePole : Prop :=
  ∀ (p : Parameters) (a c : ℂ), ∃ u v : ℂ → ℂ,
    AnalyticAt ℂ u a ∧ AnalyticAt ℂ v a ∧ u a = 0 ∧ deriv u a = 1 ∧
    c = -2 * v a / 7 ∧
    (∀ᶠ t in 𝓝 a, deriv u t = ChartRow.IInf.velocity p 1 t (u t) (v t)) ∧
    let q := fun t => 1/(u t)^2
    MeromorphicSolutionAt .I p a q ∧ meromorphicOrderAt q a = -2 ∧ PoleExpansion q a c

end Spec
end JointExpansions.AN14.Painleve
