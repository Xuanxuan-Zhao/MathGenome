import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartCompactness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ExcludedBase

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow.Spec

/-- The same field works near the whole vertical fibre. The acceleration
identity uses the partial derivatives of the first chart component. -/
def regularSystems : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (s a : ℂ), r.admissible p → r.sign p s →
    a ∈ base r.energy.equation →
    ∃ G : ℂ → ℂ → ℂ → ℂ, ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), ∀ v : ℂ,
      let x := w.1
      let u := w.2
      let D := r.velocity p s
      AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => (D z.1 z.2.1 z.2.2, G z.1 z.2.1 z.2.2)) (x,u,v) ∧
      (u ≠ 0 → r.regular x u ∧
        r.R p x u (D x u v) = deriv (fun t => D t u v) x +
          deriv (fun t => D x t v) u * D x u v + u^r.k * G x u v)

/-- Conditional extension on an arbitrary terminal interval. -/
def chartContinuation : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (l b : ℝ) (a : ℂ)
    (γ : ℝ → ℂ) (G : ℝ → ℂ → ℂ),
    r.admissible p → l < b → a ∈ base r.energy.equation →
    GermChain (fun y x => MeromorphicSolutionAt r.energy.equation p x y) (Set.Ioo l b) γ G →
    Tendsto γ (𝓝[<] b) (𝓝 a) →
    r.Approaches p γ G b → r.EnergyBound p γ G b →
    ExtendsAcross MeromorphicAt (Set.Ioo l b) γ G b a

def excludedExample : Prop := ExcludedBase.exampleV

end JointExpansions.AN14.Painleve.ChartRow.Spec
