import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BLOCK
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PERTURB

open Filter Topology ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Bases.Spec

def blockApproximation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (e z u : ℕ → E) (ε : ℝ) : Prop :=
  (∃ m : ℕ → ℕ, m 0 = 0 ∧ StrictMono m ∧ ∀ j, u j ≠ 0 ∧
    ∃ a : ℕ → 𝕜, u j = ∑ i ∈ Finset.Ico (m j) (m (j+1)), a i • e i) ∧
  Summable (fun j => ‖z j - u j‖) ∧ (∑' j, ‖z j - u j‖) < ε ∧
  IsBasicSequence (𝕜 := 𝕜) u ∧ IsBasicSequence (𝕜 := 𝕜) z ∧
  EquivalentFamilies (𝕜 := 𝕜) u z ∧
  ∃ U : E ≃L[𝕜] E, (∀ j, U (u j) = z j) ∧
    ‖U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ < ε ∧
    ‖U.symm.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ < ε

def glidingType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E} (h : IsSchauderBasisValue (𝕜 := 𝕜) e)
    (z : ℕ → E), (∃ a : ℝ, 0 < a ∧ ∀ j, a ≤ ‖z j‖) →
    (∀ N, Tendsto (fun j => initialSumValue h N (z j)) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ → ℕ) (u : ℕ → E), StrictMono s ∧
      blockApproximation (𝕜 := 𝕜) e (z ∘ s) u ε

def weakNullProjectionsType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E} (h : IsSchauderBasisValue (𝕜 := 𝕜) e)
    (z : ℕ → E), (∀ f : E →L[𝕜] 𝕜, Tendsto (fun j => f (z j)) atTop (𝓝 0)) →
    ∀ N, Tendsto (fun j => initialSumValue h N (z j)) atTop (𝓝 0)

def glidingSubspaceType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E}, IsSchauderBasisValue (𝕜 := 𝕜) e →
    ∀ Y : Submodule 𝕜 E, IsClosed (Y : Set E) → ¬ FiniteDimensional 𝕜 Y →
    ∀ ε : ℝ, 0 < ε → ∃ z u : ℕ → E, (∀ j, z j ∈ Y ∧ ‖z j‖ = 1 ∧ ‖u j‖ = 1) ∧
      blockApproximation (𝕜 := 𝕜) e z u ε

end JointAnalysis.AN08.Bases.Spec
