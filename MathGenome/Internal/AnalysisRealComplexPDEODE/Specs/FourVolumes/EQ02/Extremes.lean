import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set Metric Filter
open scoped Topology
namespace FourVolumes.EQ02.ExtremeTypes

def extremes : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {s η : ℝ},
    U ∈ 𝓝[Ici s ×ˢ (univ : Set ℝ)] (s, η) →
    ContinuousOn (Function.uncurry f) U →
    ∃ h b M : ℝ, 0 < h ∧ 0 < b ∧ 0 ≤ M ∧ M*h < b ∧
      (Icc s (s+h) ×ˢ closedBall η b) ⊆ U ∧
      (∀ p ∈ Icc s (s+h) ×ˢ closedBall η b, ‖f p.1 p.2‖ ≤ M) ∧
      ∃ lo hi : ℝ → ℝ,
        ClassicalIVP U f (Icc s (s+h)) lo s η ∧
        ClassicalIVP U f (Icc s (s+h)) hi s η ∧
        (∀ t ∈ Icc s (s+h), dist (lo t) η ≤ M*(t-s) ∧ dist (hi t) η ≤ M*(t-s)) ∧
        (∀ x, ClassicalIVP U f (Icc s (s+h)) x s η →
          ∀ t ∈ Icc s (s+h), lo t ≤ x t ∧ x t ≤ hi t) ∧
        (∀ I u, BarrierCurve U I u → s ∈ I → u s ≤ η →
          (∀ t ∈ I, barrierResidual f I u t ≤ 0) →
          ∀ t ∈ I ∩ Icc s (s+h), u t ≤ hi t) ∧
        (∀ I v, BarrierCurve U I v → s ∈ I → η ≤ v s →
          (∀ t ∈ I, 0 ≤ barrierResidual f I v t) →
          ∀ t ∈ I ∩ Icc s (s+h), lo t ≤ v t)

end FourVolumes.EQ02.ExtremeTypes
