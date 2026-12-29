import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.WeakOrder

open Set
namespace FourVolumes.EQ02.C06_03Spec

def comparison : Prop := WeakOrderSpec.comparison

def backwards : Prop :=
  ∀ {s : ℝ} {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {v w : ℝ → ℝ},
    BarrierField (Ici s) U f → LocalStateLipschitzOnTime (Ici s) U f →
    DifferentiableOn ℝ v (Ici s) → DifferentiableOn ℝ w (Ici s) →
    (∀ t ∈ Ici s, v t ≤ w t) →
    (∀ t ∈ Ici s, ∀ y ∈ Icc (v t) (w t), (t,y) ∈ U) →
    (∀ t ∈ Ici s, barrierResidual f (Ici s) w t ≤ 0) →
    (∀ t ∈ Ici s, 0 ≤ barrierResidual f (Ici s) v t) →
    ∃ x, ClassicalSolution U f (Ici s) x ∧ ∀ t ∈ Ici s, x t ∈ Icc (v t) (w t)

def unitStrip : Prop :=
  ∀ s ξ : ℝ, (∃ x, ClassicalIVP univ (fun _ y : ℝ => y) (Ici s) x s ξ ∧
    ∀ t ∈ Ici s, x t ∈ Icc (-1) 1) ↔ ξ = 0

end FourVolumes.EQ02.C06_03Spec
