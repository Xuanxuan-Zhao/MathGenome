import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData

namespace Specs.JointExpansions.AN13

universe u v w

def exists_coeffRearrangement : Prop :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H), ∃ c, IsCoeffRearrangement b f c

def sum_coeffModulus_sq_le : Prop :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]
    {b : HilbertBasis ι 𝕂 H} {f : H} {c : ℕ → ℝ}, IsCoeffRearrangement b f c →
    ∀ (n : ℕ) (s : Finset ι), s.card ≤ n →
      ∑ i ∈ s, coeffModulus b f i ^ 2 ≤ ∑ m ∈ Finset.Icc 1 n, c m ^ 2

end Specs.JointExpansions.AN13
