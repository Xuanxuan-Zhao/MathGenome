import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_ATTAINMENT

namespace Specs.JointExpansions.AN13

universe u v

/-- Only the modulus at the single scale 1/n is needed. -/
def inverseBlocks : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ (C : ℝ), 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧
    ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      (V : ℕ → Submodule 𝕜 X), Monotone V → (∀ m, FiniteDimensional 𝕜 (V m)) →
    ∀ (n : ℕ), 1 ≤ n → ∀ (W : X → ℝ),
      (∀ x y, W (x + y) ≤ W x + W y) →
      (∀ x ∈ V 0, W x = 0) →
      (∀ x, W x ≤ 2 ^ r * ‖x‖) →
      (∀ m : ℕ, 1 ≤ m → ∀ x ∈ V m, W x ≤ C * ((m : ℝ) * (1 / (n : ℝ))) ^ r * ‖x‖) →
      ∀ f : X, W f ≤ D * (1 / (n : ℝ)) ^ r *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * Metric.infDist f (V k : Set X)

end Specs.JointExpansions.AN13
