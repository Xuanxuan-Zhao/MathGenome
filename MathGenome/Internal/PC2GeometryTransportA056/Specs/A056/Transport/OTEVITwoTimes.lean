import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_05
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set
namespace A056.Transport
universe u

/-- First weak partial on a square, with the differentiated coordinate first.
Tests may be any continuous functions with continuous first partial and zero
traces on the two corresponding faces. -/
def SquarePartial (D P : ℝ × ℝ → ℝ) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  let μ := volume.restrict (Ioo a b)
  Measurable P ∧ Integrable P (μ.prod μ) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo a b,
    AbsolutelyContinuousOnInterval (fun t => D (t,r)) a b ∧
    ∀ᵐ t ∂μ, HasDerivAt (fun s => D (s,r)) (P (t,r)) t ∧ |P (t,r)| ≤ C * g t) ∧
  ∀ φ ψ : ℝ × ℝ → ℝ, Continuous φ → Continuous ψ →
    (∀ r ∈ Ioo a b, φ (a,r) = 0 ∧ φ (b,r) = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s => φ (s,r)) (ψ (t,r)) t) →
    (∫ z, D z * ψ z ∂μ.prod μ) = -(∫ z, P z * φ z ∂μ.prod μ)

/-- The second partial is written in reversed coordinates. The a.e.
inequality of the L¹ densities gives the distributional order. -/
def Expected.eviTwoTimes : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {k : ℝ} {f h : ℝ → Z},
  EVI F k f → EVI F k h → ∀ a b : ℝ, 0 < a → a < b →
  let D := fun z : ℝ × ℝ => dist (f z.1) (h z.2) ^ 2 / 2
  let μ := volume.restrict (Ioo a b)
  ContinuousOn D (Icc a b ×ˢ Icc a b) ∧
  ∃ P Q : ℝ × ℝ → ℝ,
    SquarePartial D P a b (metricSpeed f (Icc a b)) ∧
    SquarePartial (D ∘ Prod.swap) Q a b (metricSpeed h (Icc a b)) ∧
    ∀ᵐ z ∂μ.prod μ, P z + Q z.swap ≤ -2 * k * D z

end A056.Transport
