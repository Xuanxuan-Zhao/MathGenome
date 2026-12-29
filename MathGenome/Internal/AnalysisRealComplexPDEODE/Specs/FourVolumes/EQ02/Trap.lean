import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability

open Set Metric
namespace FourVolumes.EQ02.Trap.Types
universe u

def uniformTrap : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {R : ℝ}
    (ho : RelativelyOpenDomain (Ici 0) U)
    (hf : ContinuousOn (Function.uncurry f) U)
    (hR : 0 < R) (hU : Ici 0 ×ˢ ball (0 : E) R ⊆ U)
    (hz : ∀ t ≥ 0, f t 0 = 0)
    (V : ℝ → E → ℝ) (W₁ W₂ : E → ℝ)
    (h₁ : ContinuousOn W₁ (ball 0 R)) (p₁ : PositiveDefiniteNearZero W₁)
    (h₂ : ContinuousOn W₂ (ball 0 R)) (p₂ : PositiveDefiniteNearZero W₂)
    (bounds : ∀ t ≥ 0, ∀ x : E, ‖x‖ < R → W₁ x ≤ V t x ∧ V t x ≤ W₂ x)
    (dec : ∀ I x, ClassicalSolution U f I x → ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      (∀ u ∈ Icc s t, ‖x u‖ < R) → V t (x t) ≤ V s (x s)),
    UniformlyStable U f

def quadraticTrap : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {R c₁ c₂ c₃ : ℝ}
    (ho : RelativelyOpenDomain (Ici 0) U)
    (hf : ContinuousOn (Function.uncurry f) U)
    (hR : 0 < R) (hU : Ici 0 ×ˢ ball (0 : E) R ⊆ U)
    (hz : ∀ t ≥ 0, f t 0 = 0)
    (V : ℝ → E → ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (bounds : ∀ t ≥ 0, ∀ x : E, ‖x‖ < R →
      c₁ * ‖x‖^2 ≤ V t x ∧ V t x ≤ c₂ * ‖x‖^2)
    (dec : ∀ I x, ClassicalSolution U f I x → ∀ t ∈ I, ‖x t‖ < R →
      ∃ d, HasDerivWithinAt (fun u => V u (x u)) d I t ∧ d ≤ -c₃ * ‖x t‖^2),
    ∃ r : ℝ, 0 < r ∧ ∀ s ≥ 0,
      ExponentialEstimateAt U f s r (Real.sqrt (c₂ / c₁)) (c₃ / (2*c₂))

end FourVolumes.EQ02.Trap.Types
