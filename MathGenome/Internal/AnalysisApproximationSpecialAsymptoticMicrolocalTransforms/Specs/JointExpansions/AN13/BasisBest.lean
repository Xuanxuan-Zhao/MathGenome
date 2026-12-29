import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData

namespace Specs.JointExpansions.AN13
universe u v w

def basisBest : Prop :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ), IsCoeffRearrangement b f c →
    ∀ n : ℕ,
      HasSum (fun k : ℕ => c (k + (n + 1)) ^ 2) (termError b n f ^ 2) ∧
      termError b n f = Real.sqrt (∑' k : ℕ, c (k + (n + 1)) ^ 2) ∧
      ∀ e : {m // 0 < c m} ≃ {i // 0 < coeffModulus b f i},
        (∀ m, c m.val = coeffModulus b f (e m).val) →
        ∃ s : Finset ι, s.card ≤ n ∧
          (∀ i, i ∈ s ↔ ∃ m : {m // 0 < c m}, m.val ≤ n ∧ (e m).val = i) ∧
          IsBest f (termSet b n) (∑ i ∈ s, b.repr f i • b i)

end Specs.JointExpansions.AN13
