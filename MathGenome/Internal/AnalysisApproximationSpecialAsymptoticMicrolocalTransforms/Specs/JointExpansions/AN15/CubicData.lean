import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Specs.JointExpansions.AN15

def cubicPhaseType := ℂ → ℂ → ℂ
def cubicPhase (ζ t : ℂ) : ℂ := t ^ 3 / 3 - ζ * t

def realCubicPhaseType := ℝ → ℝ → ℝ
def realCubicPhase (ζ t : ℝ) : ℝ := t ^ 3 / 3 - ζ * t

def foldInputType := (ℂ × ℂ → ℂ) → ℂ → Prop

/-- The phase and the particular choice of cube root in AN15-D01-FOLD. -/
def foldInput (φ : ℂ × ℂ → ℂ) (c : ℂ) : Prop :=
  AnalyticAt ℂ φ (0, 0) ∧
  deriv (fun x => φ (x, 0)) 0 = 0 ∧
  iteratedDeriv 2 (fun x => φ (x, 0)) 0 = 0 ∧
  iteratedDeriv 3 (fun x => φ (x, 0)) 0 ≠ 0 ∧
  c ^ 3 = iteratedDeriv 3 (fun x => φ (x, 0)) 0 / 2

def normalizedFoldChartType :=
  (ℂ × ℂ → ℂ) → ℂ → (ℂ → ℂ) → (ℂ → ℂ) → (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ) → Prop

/-- A normalized chart with inverse X. Each x-slice maps injectively onto
an image containing the same open output disk for all small parameters. -/
def normalizedFoldChart (φ : ℂ × ℂ → ℂ) (c : ℂ) (A ζ : ℂ → ℂ)
    (t X : ℂ × ℂ → ℂ) : Prop :=
  foldInput φ c ∧
  A 0 = φ (0, 0) ∧ ζ 0 = 0 ∧ t (0, 0) = 0 ∧
  HasDerivAt (fun x => t (x, 0)) c 0 ∧
  ∃ r ρ δ : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < δ ∧
    AnalyticOnNhd ℂ A (Metric.ball 0 δ) ∧
    AnalyticOnNhd ℂ ζ (Metric.ball 0 δ) ∧
    AnalyticOnNhd ℂ t (Metric.ball 0 r ×ˢ Metric.ball 0 δ) ∧
    AnalyticOnNhd ℂ X (Metric.ball 0 ρ ×ˢ Metric.ball 0 δ) ∧
    ∀ s : ℂ, ‖s‖ < δ →
      (∀ x : ℂ, ‖x‖ < r → φ (x, s) = A s + cubicPhase (ζ s) (t (x, s))) ∧
      Set.InjOn (fun x => t (x, s)) (Metric.ball 0 r) ∧
      ∀ u : ℂ, ‖u‖ < ρ → ‖X (u, s)‖ < r ∧ t (X (u, s), s) = u

end Specs.JointExpansions.AN15
