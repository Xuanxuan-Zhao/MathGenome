import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace Specs.FourVolumeAnalysis.AN02

universe u v

def quadraticRemainder : Prop :=
  ∀ {P : Type u} {Y : Type v}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {c : P} {R k : ℝ} {f : P → Y} {D : P → P →L[ℝ] Y}
    (_hf : ∀ x ∈ Metric.ball c R, HasFDerivAt f (D x) x)
    (_hk : 0 ≤ k)
    (_hD : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R, ‖D x - D y‖ ≤ k * ‖x - y‖)
    {p q : P} (_hp : p ∈ Metric.ball c R) (_hq : q ∈ Metric.ball c R),
    ‖f q - f p - D p (q - p)‖ ≤ k / 2 * ‖p - q‖ ^ 2

def ballIncrementBound : Prop :=
  ∀ {P : Type u} {Y : Type v}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {c : P} {R M : ℝ} {f : P → Y} {D : P → P →L[ℝ] Y}
    (_hf : ∀ x ∈ Metric.ball c R, HasFDerivAt f (D x) x)
    (_hD : ∀ x ∈ Metric.ball c R, ‖D x‖ ≤ M)
    {p q : P} (_hp : p ∈ Metric.ball c R) (_hq : q ∈ Metric.ball c R),
    ‖f q - f p‖ ≤ M * ‖p - q‖

end Specs.FourVolumeAnalysis.AN02
