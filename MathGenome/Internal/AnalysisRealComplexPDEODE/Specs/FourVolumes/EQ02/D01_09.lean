import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
namespace FourVolumes.EQ02.InitialSlopeTypes
universe u

def ScalarUniqueness (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 b) →
    (∀ t ∈ Icc 0 b, 0 ≤ ρ t) → ρ 0 = 0 → HasDerivWithinAt ρ 0 (Ici 0) 0 →
    (∀ t ∈ Ioc 0 b, HasDerivWithinAt ρ (ψ t (ρ t)) (Icc 0 b) t) →
    ∀ t ∈ Icc 0 b, ρ t = 0

/-- Test the bound only along the two graphs on any common directed segment. -/
def Agreement (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E}
    {s b σ : ℝ}, 0 ≤ b → |σ| = 1 →
    ContinuousOn (Function.uncurry f) U →
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    MapsTo (fun t => s + σ*t) (Icc 0 b) (I ∩ J) → x s = y s →
    (∀ t ∈ Ioc 0 b, ‖f (s + σ*t) (x (s + σ*t)) - f (s + σ*t) (y (s + σ*t))‖ ≤
      ψ |(s + σ*t) - s| ‖x (s + σ*t) - y (s + σ*t)‖) →
    ∀ t ∈ Icc 0 b, x (s + σ*t) = y (s + σ*t)

def initialSlopeTest : Prop :=
  ∀ ψ : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry ψ) (Ioi 0 ×ˢ Ici 0) →
    (∀ t > 0, ∀ r ≥ 0, 0 ≤ ψ t r) → (∀ t > 0, ψ t 0 = 0) →
    ScalarUniqueness ψ → Agreement.{u} ψ

def nagumoScalar : Prop := ScalarUniqueness (fun t r => r / t)

def nagumo : Prop := Agreement.{u} (fun t r => r / t)

end FourVolumes.EQ02.InitialSlopeTypes
