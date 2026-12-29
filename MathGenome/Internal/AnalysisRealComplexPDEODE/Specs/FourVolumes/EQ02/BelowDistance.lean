import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
namespace FourVolumes.EQ02.DistanceTypes
universe u

def belowDistance : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E}
    {s b σ : ℝ} {ψ : ℝ → ℝ → ℝ},
    0 < b → |σ| = 1 →
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    MapsTo (fun t => s + σ*t) (Icc 0 b) (I ∩ J) → x s = y s →
    ContinuousOn (Function.uncurry ψ) (Ioi 0 ×ˢ Ici 0) →
    (∀ t > 0, ∀ r ≥ 0, 0 ≤ ψ t r) → (∀ t > 0, ψ t 0 = 0) →
    (∀ t ∈ Ioc 0 b, ‖f (s + σ*t) (x (s + σ*t)) - f (s + σ*t) (y (s + σ*t))‖ ≤
      ψ |(s + σ*t) - s| ‖x (s + σ*t) - y (s + σ*t)‖) →
    let d := fun t => ‖x (s + σ*t) - y (s + σ*t)‖
    0 < d b →
    (∀ R : ℝ, (∀ t ∈ Icc 0 b, d t < R) → ∀ η ∈ Ioo 0 b,
      ∃ z, ClassicalIVP (Icc η b ×ˢ univ)
        (fun t r => ψ t (min R (max r 0)) + η) (Icc η b) z b (d b / 2) ∧
        ∀ t ∈ Icc η b, -η*b ≤ z t ∧ z t < d t) ∧
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 b) ∧ ρ 0 = 0 ∧
      HasDerivWithinAt ρ 0 (Ici 0) 0 ∧ ρ b = d b / 2 ∧
      (∀ t ∈ Icc 0 b, 0 ≤ ρ t ∧ ρ t ≤ d t) ∧
      ∀ t ∈ Ioc 0 b, HasDerivWithinAt ρ (ψ t (ρ t)) (Icc 0 b) t

end FourVolumes.EQ02.DistanceTypes
