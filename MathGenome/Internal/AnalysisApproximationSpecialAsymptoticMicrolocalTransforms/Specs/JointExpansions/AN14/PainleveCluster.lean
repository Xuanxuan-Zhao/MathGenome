import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_ENERGY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_COMPACT_DATA

open Filter Topology Set
namespace JointExpansions.AN14.Painleve.EnergyRow

def Spec.painleveCluster : Prop :=
  ∀ (e : EnergyRow) (p : Parameters) (a : ℂ) (l b : ℝ) (γ : ℝ → ℂ)
    (Y : ℝ → ℂ → ℂ) (r : ℂ), l < b → e.reference = some r → e.admissibleBase a →
    Tendsto γ (𝓝[<] b) (𝓝 a) → BoundedVariationOn γ (Ico l b) →
    GermChain (fun f x => MeromorphicSolutionAt e.equation p x f) (Ico l b) γ Y →
    let y := fun t => sphericalValue (Y t) (γ t)
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ico l b, ∀ w, y t = some w → ε ≤ ‖w-r‖) →
    let hasOrdinary := ∃ c, ordinary e.equation a c ∧
      ∀ δ : ℝ, 0 < δ → ∃ᶠ t in 𝓝[<] b, ∃ w, y t = some w ∧ ‖w-c‖ < δ
    (hasOrdinary → ExtendsAcross MeromorphicAt (Ico l b) γ Y b a) ∧
    (¬hasOrdinary → ∃ v ∈ exceptional e.equation a, approaches v y b)

end JointExpansions.AN14.Painleve.EnergyRow
