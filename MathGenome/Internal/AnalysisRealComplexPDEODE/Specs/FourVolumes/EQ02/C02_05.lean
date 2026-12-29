import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration

import Mathlib.Analysis.SpecialFunctions.Exp

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02

def fourVariablesType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type*} [NormedAddCommGroup P] {f : ℝ → E → P → E}
    {s₀ a : ℝ} {ξ₀ : E} {b : ℝ} {p₀ : P} {r M L h : ℝ},
    ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2)
      (ClosedBox s₀ a ξ₀ b ×ˢ Metric.closedBall p₀ r) →
    (∀ z ∈ ClosedBox s₀ a ξ₀ b, ∀ p ∈ Metric.closedBall p₀ r, ‖f z.1 z.2 p‖ ≤ M) →
    0 ≤ L → (∀ p ∈ Metric.closedBall p₀ r, ∀ t ∈ Icc (s₀ - a) (s₀ + a),
      ∀ x ∈ Metric.closedBall ξ₀ b, ∀ y ∈ Metric.closedBall ξ₀ b,
        ‖f t x p - f t y p‖ ≤ L * ‖x - y‖) →
    0 < h → h ≤ a → M * h ≤ b / 2 → L * h < 1 →
    let J := Icc (s₀ - h / 2) (s₀ + h / 2)
    let B := ClosedBox s₀ a ξ₀ b
    let Q := Metric.closedBall p₀ r
    let A := ↥J × ↥(Metric.closedBall ξ₀ (b / 2)) × ↥Q
    let δ := fun p q : ↥Q =>
      sSup ((fun z : ↥B => ‖f z.val.1 z.val.2 p - f z.val.1 z.val.2 q‖) '' univ)
    ∃ X : A → ℝ → E,
      (∀ w : A, ClassicalIVP B (FieldSlice f w.2.2.val) J (X w) w.1 w.2.1) ∧
      Continuous (fun v : ↥J × A => X v.2 v.1) ∧
      ∀ (t : ↥J) (w : A) (u : ↥J) (v : A),
        let bound := fun D : ℝ =>
          Real.exp (L * |t.val - w.1.val|) *
            (‖w.2.1.val - v.2.1.val‖ + M * |w.1.val - v.1.val|) +
          D * (∫ z in (0 : ℝ)..|t.val - w.1.val|, Real.exp (L * z)) +
          M * |t.val - u.val|
        ‖X w t - X v u‖ ≤ bound (δ w.2.2 v.2.2) ∧
        ∀ H : ℝ, (∀ z ∈ B, ∀ p ∈ Q, ∀ q ∈ Q,
          ‖f z.1 z.2 p - f z.1 z.2 q‖ ≤ H * ‖p - q‖) →
          δ w.2.2 v.2.2 ≤ H * ‖w.2.2.val - v.2.2.val‖ ∧
          ‖X w t - X v u‖ ≤ bound (H * ‖w.2.2.val - v.2.2.val‖)

end Specs.FourVolumes.EQ02
