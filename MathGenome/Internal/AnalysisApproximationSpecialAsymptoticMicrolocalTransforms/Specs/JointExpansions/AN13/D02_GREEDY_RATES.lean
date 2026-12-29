import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GreedyPowers

open Filter Topology
namespace Specs.JointExpansions.AN13

def greedyRootHilbert : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
    ∀ m : ℕ, 1 ≤ m → subspaceError F (V (2*m)) ≤
      Real.sqrt 2 * γ⁻¹ * Real.sqrt (subspaceError F (V 0) * kolmogorovWidth 𝕜 F m)

def greedyRootBanach : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
    ∀ m : ℕ, 1 ≤ m → subspaceError F (V (2*m)) ≤
      Real.sqrt 2 * γ⁻¹ * Real.sqrt (subspaceError F (V 0) * kolmogorovWidth 𝕜 F m) *
        Real.sqrt ((2*m : ℕ) : ℝ)

def greedyPolynomialRates.{u,v} : Prop :=
  greedyPowersHilbert.{u,v} ∧ greedyPowersBanach.{u,v} ∧
  ∀ α η D : ℝ, 1/2 + η < α →
    Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-α + 1/2 + η)) atTop (𝓝 0)

-- The normed space statement applies also to every complete inner product space.
def greedyStretchedExp : Prop :=
  ∀ γ α c₀ C₀ s : ℝ, 0 < γ → 0 < α → 0 < c₀ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
      [NormedSpace 𝕜 X] [CompleteSpace X] {F : Set X}
      {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
      subspaceError F (V 0) = s →
      (∀ n : ℕ, 1 ≤ n → kolmogorovWidth 𝕜 F n ≤ C₀ * Real.exp (-c₀ * (n : ℝ) ^ α)) →
      ∀ n : ℕ, 1 ≤ n → subspaceError F (V n) ≤ C * Real.exp (-c * (n : ℝ) ^ α)

end Specs.JointExpansions.AN13
