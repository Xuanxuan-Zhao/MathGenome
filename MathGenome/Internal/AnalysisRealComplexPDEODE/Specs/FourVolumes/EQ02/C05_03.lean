import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set Metric
namespace FourVolumes.EQ02.C05_03.Types
universe u

def stable : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → E} {R : ℝ}
    (ho : IsOpen Ω) (hf : ContinuousOn f Ω) (hz : f 0 = 0)
    (hR : 0 < R) (hΩ : ball 0 R ⊆ Ω)
    (V : E → ℝ) (hv : ContDiffOn ℝ 1 V (ball 0 R))
    (hp : PositiveDefiniteNearZero V)
    (hd : ∀ x ∈ ball 0 R, LyapunovDerivative V f x ≤ 0),
    UniformlyStable (Ici 0 ×ˢ Ω) (fun _ => f)

def asymptoticallyStable : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → E} {R : ℝ}
    (ho : IsOpen Ω) (hf : ContinuousOn f Ω) (hz : f 0 = 0)
    (hR : 0 < R) (hΩ : ball 0 R ⊆ Ω)
    (V : E → ℝ) (hv : ContDiffOn ℝ 1 V (ball 0 R))
    (hp : PositiveDefiniteNearZero V)
    (hd : ∀ x ∈ ball 0 R, x ≠ 0 → LyapunovDerivative V f x < 0),
    ∀ s ≥ 0, AsymptoticallyStableAt (Ici 0 ×ˢ Ω) (fun _ => f) s

def exponential : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → E} {R c₁ c₂ c₃ : ℝ}
    (ho : IsOpen Ω) (hf : ContinuousOn f Ω) (hz : f 0 = 0)
    (hR : 0 < R) (hΩ : ball 0 R ⊆ Ω)
    (V : E → ℝ) (hv : ContDiffOn ℝ 1 V (ball 0 R))
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hb : ∀ x ∈ ball 0 R, c₁ * ‖x‖^2 ≤ V x ∧ V x ≤ c₂ * ‖x‖^2)
    (hd : ∀ x ∈ ball 0 R, LyapunovDerivative V f x ≤ -c₃ * ‖x‖^2),
    ∃ r : ℝ, 0 < r ∧ ∀ s ≥ 0,
      ExponentialEstimateAt (Ici 0 ×ˢ Ω) (fun _ => f) s r (Real.sqrt (c₂ / c₁)) (c₃ / (2*c₂))

end FourVolumes.EQ02.C05_03.Types
