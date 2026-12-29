import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02

def commonInterval : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type*} [MetricSpace P] {f : ℝ → E → P → E}
    {s₀ a : ℝ} {ξ₀ : E} {b : ℝ} {p₀ : P} {r M L h : ℝ},
    ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2)
      (ClosedBox s₀ a ξ₀ b ×ˢ Metric.closedBall p₀ r) →
    (∀ z ∈ ClosedBox s₀ a ξ₀ b, ∀ p ∈ Metric.closedBall p₀ r, ‖f z.1 z.2 p‖ ≤ M) →
    0 ≤ L → (∀ p ∈ Metric.closedBall p₀ r, ∀ t ∈ Icc (s₀ - a) (s₀ + a),
      ∀ x ∈ Metric.closedBall ξ₀ b, ∀ y ∈ Metric.closedBall ξ₀ b,
        ‖f t x p - f t y p‖ ≤ L * ‖x - y‖) →
    0 < h → h ≤ a → M * h ≤ b / 2 → L * h < 1 →
    ∀ p ∈ Metric.closedBall p₀ r, ∀ ξ : E, ‖ξ - ξ₀‖ ≤ b / 2 →
    let J := Icc (s₀ - h / 2) (s₀ + h / 2)
    ∀ s ∈ J, ∃ x : ℝ → E, ClassicalIVP (ClosedBox s₀ a ξ₀ b) (FieldSlice f p) J x s ξ ∧
      ∀ y, ClassicalIVP (ClosedBox s₀ a ξ₀ b) (FieldSlice f p) J y s ξ → EqOn y x J

end Specs.FourVolumes.EQ02
