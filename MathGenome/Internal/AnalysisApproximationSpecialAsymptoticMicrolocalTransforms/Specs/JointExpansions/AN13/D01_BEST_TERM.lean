import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_HAAR_BASIS

open MeasureTheory JointExpansions.AN13.Grid

namespace Specs.JointExpansions.AN13
universe u v w

/-- Existence and optimality for every ordering of the positive coefficients,
including arbitrary tie breaking at the cutoff. -/
def bestTermAt {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]
    (b : HilbertBasis ι 𝕂 H) (f : H) : Prop :=
  (∃ c, IsCoeffRearrangement b f c) ∧
  ∀ c, IsCoeffRearrangement b f c → ∀ n : ℕ,
    HasSum (fun k : ℕ => c (k + (n + 1)) ^ 2) (termError b n f ^ 2) ∧
    termError b n f = Real.sqrt (∑' k : ℕ, c (k + (n + 1)) ^ 2) ∧
    ∀ e : {m // 0 < c m} ≃ {i // 0 < coeffModulus b f i},
      (∀ m, c m.val = coeffModulus b f (e m).val) →
      ∃ s : Finset ι, s.card ≤ n ∧
        (∀ i, i ∈ s ↔ ∃ m : {m // 0 < c m}, m.val ≤ n ∧ (e m).val = i) ∧
        IsBest f (termSet b n) (∑ i ∈ s, b.repr f i • b i)

def countableBestTerm : Prop :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H), bestTermAt b f

def haarBestTerm : Prop :=
  ∀ (d : ℕ) (𝕂 : Type) [RCLike 𝕂],
    ∃ b : HilbertBasis (HaarIndex d) 𝕂 (Lp 𝕂 2 (domainMeasure d)),
      (∀ i, ⇑(b i) =ᵐ[domainMeasure d] haarValue 𝕂 i) ∧
      ∀ f, bestTermAt b f

end Specs.JointExpansions.AN13
