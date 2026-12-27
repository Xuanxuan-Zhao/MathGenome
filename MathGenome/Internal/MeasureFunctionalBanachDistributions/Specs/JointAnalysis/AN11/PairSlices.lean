import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests

open TopologicalSpace P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.Expected

/-- The estimate is stated for every nonnegative upper bound on the mixed
derivatives, including their supremum (zero for an empty rectangle).
The empty horizontal multi-index gives the pairing itself. -/
def pairSlices : Prop :=
  ∀ {d e : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {U : Opens (Space d)} {V : Opens (Space e)}
    (K : Compacts (Space d)) (L : Compacts (Space e))
    (_hK : (K : Set (Space d)) ⊆ U) (hL : (L : Set (Space e)) ⊆ V)
    (v : DistributionSpace 𝕜 V) (n : ℕ) (C : ℝ), 0 ≤ C →
    (∀ φ : FixedSupport e 𝕜 L,
      ‖v (stageInclusion 𝕜 hL φ)‖ ≤ C * coordinateSupSeminorm 𝕜 L n φ) →
    ∀ f : Space d × Space e → 𝕜, ContDiff ℝ (⊤ : ℕ∞) f →
    Function.support f ⊆ (K : Set (Space d)) ×ˢ (L : Set (Space e)) →
    ∃ ψ : FixedSupport d 𝕜 K,
      (∀ (α : MultiIndex d) (x : Space d), ∃ φ : FixedSupport e 𝕜 L,
        (∀ y, φ y = multiPartial (fun z => f (z,y)) α x) ∧
        multiPartial ψ α x = v (stageInclusion 𝕜 hL φ)) ∧
      ∀ (m : ℕ) (B : ℝ), 0 ≤ B →
        (∀ α : MultiIndex d, α.card ≤ m → ∀ β : MultiIndex e, β.card ≤ n →
          ∀ x ∈ K, ∀ y ∈ L,
            ‖multiPartial (fun t => multiPartial (fun z => f (z,t)) α x) β y‖ ≤ B) →
        coordinateSupSeminorm 𝕜 K m ψ ≤ C * B

end JointAnalysis.AN11.Expected
