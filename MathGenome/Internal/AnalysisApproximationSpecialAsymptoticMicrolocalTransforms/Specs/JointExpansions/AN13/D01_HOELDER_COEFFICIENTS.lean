import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_HAAR_BASIS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData

open MeasureTheory
namespace JointExpansions.AN13.Grid.Expected

/-- In (8.1) the level is the first field of the dyadic cube.
The integral is the τ-th power of the L^τ gauge. -/
def hoelderCoefficients : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (𝕜 : Type) [RCLike 𝕜],
  ∃ B : HilbertBasis (HaarIndex d) 𝕜 (Lp 𝕜 2 (domainMeasure d)),
    (∀ i, ⇑(B i) =ᵐ[domainMeasure d] haarValue 𝕜 i) ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 →
    (∀ (f : Point d → 𝕜) (L : ℝ), 0 ≤ L →
      (∀ x ∈ omega d, ∀ y ∈ omega d, ‖f x - f y‖ ≤ L * dist x y ^ s) →
      ∃ F : Lp 𝕜 2 (domainMeasure d), ⇑F =ᵐ[domainMeasure d] f ∧
        ∀ n : ℕ, 1 ≤ n → Specs.JointExpansions.AN13.termError B n F ≤
          (d : ℝ) ^ (s/2) * 2 ^ s * L * (n : ℝ) ^ (-s/d)) ∧
    (∀ (τ : ℝ), 0 < τ → 1 / τ = 1 / 2 + s/d →
      ∀ F : Lp 𝕜 2 (domainMeasure d),
      Summable (fun i : Cube d × {e : Bits d // e ≠ 0} =>
        (2 : ℝ) ^ ((i.1.level : ℝ) * s * τ) *
          ∫ x, ‖B.repr F (some i) * haarValue 𝕜 (some i) x‖ ^ τ ∂domainMeasure d) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        Specs.JointExpansions.AN13.termError B n F ≤ C * (n : ℝ) ^ (-s/d))

end JointExpansions.AN13.Grid.Expected
