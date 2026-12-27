import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PROJECTIONS

open ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Bases.Spec

/-- The basis constant is at most K exactly when all initial sums obey
this bound on the closed span. -/
def blockConclusion {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (e u : ℕ → E) (K : ℝ) : Prop :=
  (∃ h : IsBasicSequence (𝕜 := 𝕜) u, ∀ m x, ‖initialSumValue h m x‖ ≤ K * ‖x‖) ∧
  (IsUnconditionalBasisValue (𝕜 := 𝕜) e →
    IsUnconditionalBasisValue (𝕜 := 𝕜) (spanVector (𝕜 := 𝕜) u))

/-- Each block is a linear combination on the zero-based interval [m j,m (j+1)). -/
def blockBasicityType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E} (h : IsSchauderBasisValue (𝕜 := 𝕜) e)
    (K : ℝ), (∀ n x, ‖initialSumValue h n x‖ ≤ K * ‖x‖) →
    ∀ (m : ℕ → ℕ), m 0 = 0 → StrictMono m → ∀ (u : ℕ → E), (∀ j, u j ≠ 0) →
    (∀ j, ∃ a : ℕ → 𝕜, u j = ∑ i ∈ Finset.Ico (m j) (m (j+1)), a i • e i) →
    blockConclusion (𝕜 := 𝕜) e u K

def subsequenceBasicityType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E} (h : IsSchauderBasisValue (𝕜 := 𝕜) e)
    (K : ℝ), (∀ n x, ‖initialSumValue h n x‖ ≤ K * ‖x‖) →
    ∀ (s : ℕ → ℕ), StrictMono s → blockConclusion (𝕜 := 𝕜) e (e ∘ s) K

end JointAnalysis.AN08.Bases.Spec
