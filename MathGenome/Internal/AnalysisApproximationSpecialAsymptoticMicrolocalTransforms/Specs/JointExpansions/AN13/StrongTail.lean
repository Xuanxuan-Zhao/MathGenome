import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData

namespace Specs.JointExpansions.AN13
universe u v w

/-- Strong coefficient estimate, with the finite ℓ^τ gauge written out. -/
def strongTail : Prop :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (α τ : ℝ), 0 < α → 0 < τ →
    1 / τ = 1 / 2 + α → Summable (fun i => coeffModulus b f i ^ τ) →
    ∀ n : ℕ, 1 ≤ n →
      termError b n f ≤ (2 / τ - 1) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-α) *
        (∑' i, coeffModulus b f i ^ τ) ^ (1 / τ)

end Specs.JointExpansions.AN13
