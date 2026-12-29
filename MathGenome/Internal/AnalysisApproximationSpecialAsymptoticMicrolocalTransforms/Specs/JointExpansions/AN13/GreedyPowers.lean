import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D02_GREEDY_BLOCK

namespace Specs.JointExpansions.AN13

def greedyPowersHilbert : Prop :=
  ∀ (γ α C₀ s : ℝ), 0 < γ → 0 < α → 
    ∃ D : ℝ, 0 < D ∧
    ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
      [InnerProductSpace 𝕜 X] [CompleteSpace X] {F : Set X}
      {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
      subspaceError F (V 0) = s →
      (∀ n : ℕ, 1 ≤ n → kolmogorovWidth 𝕜 F n ≤ C₀ * (n : ℝ) ^ (-α)) →
      ∀ n : ℕ, 1 ≤ n → subspaceError F (V n) ≤ D * (n : ℝ) ^ (-α)

def greedyPowersBanach : Prop :=
  ∀ (γ α C₀ s : ℝ), 0 < γ → 0 < α → ∀ η : ℝ, 0 < η →
    ∃ D : ℝ, 0 < D ∧
    ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
      [NormedSpace 𝕜 X] [CompleteSpace X] {F : Set X}
      {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
      subspaceError F (V 0) = s →
      (∀ n : ℕ, 1 ≤ n → kolmogorovWidth 𝕜 F n ≤ C₀ * (n : ℝ) ^ (-α)) →
      ∀ n : ℕ, 1 ≤ n → subspaceError F (V n) ≤ D * (n : ℝ) ^ (-α + 1/2 + η)

end Specs.JointExpansions.AN13
