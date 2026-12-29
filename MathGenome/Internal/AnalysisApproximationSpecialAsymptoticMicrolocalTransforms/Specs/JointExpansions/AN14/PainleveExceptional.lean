import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_ENERGY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_CHARTS

open Set Filter Topology
namespace JointExpansions.AN14.Painleve

def Spec.exceptionalContinuation : Prop :=
  ∀ (q : Equation) (p : Parameters) (l b : ℝ) (a : ℂ)
    (γ : ℝ → ℂ) (G : ℝ → ℂ → ℂ) (v : Option ℂ),
    (q = .III → ¬ (p.β = 0 ∧ p.δ = 0) ∧ ¬ (p.α = 0 ∧ p.γ = 0)) →
    (q = .V → ¬ (p.γ = 0 ∧ p.δ = 0)) →
    l < b → a ∈ base q → v ∈ exceptional q a →
    BoundedVariationOn γ (Ioo l b) →
    GermChain (fun y x => MeromorphicSolutionAt q p x y) (Ioo l b) γ G →
    Tendsto γ (𝓝[<] b) (𝓝 a) →
    EnergyRow.approaches v (fun t => sphericalValue (G t) (γ t)) b →
    ExtendsAcross MeromorphicAt (Ioo l b) γ G b a

end JointExpansions.AN14.Painleve
