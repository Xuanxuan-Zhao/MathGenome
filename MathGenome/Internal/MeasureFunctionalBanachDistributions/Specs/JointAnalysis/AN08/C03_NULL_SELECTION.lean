import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.BasicSelection

/-! AN08-C03-NULL-SELECTION, paper.tex 7562–7568. -/
open Filter Topology ExpandedFA.P1
namespace JointAnalysis.AN08.Selection.Spec
universe u v

/-- The bound uses the supremum of the truncation norms on the closed span. -/
def normalized : Prop := BasicSelection.Spec.NormalizedBasicSequence.{u,v}

def weaklyNull : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (s : ℕ → E),
    Tendsto s atTop
      (@nhds E (C12DualPairSpec.DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜)
        (topDualPairing 𝕜 E)) 0) →
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ‖s (φ n)‖) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ EquivalentBases.Spec.IsBasicSequence (𝕜 := 𝕜) (s ∘ ψ)

end JointAnalysis.AN08.Selection.Spec
