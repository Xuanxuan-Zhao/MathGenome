import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution

open MeasureTheory
namespace A056.Smoothing.Spec

/-- The coordinate measures are the distributional derivatives, tested on
smooth compactly supported scalar functions. Equality of the original
measures holds on all continuous compactly supported tests in Ω. -/
def bvFromMeasure : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω →
    ∀ (μ : LocalVectorMeasure Ω ℝ) (D : Fin n → LocalVectorMeasure Ω ℝ),
    (∀ i, weak Ω [EuclideanSpace.single i 1] (byVector μ) (byVector (D i))) →
    ∃ u : E n → ℝ, IsBVLoc Ω u ∧
      (∀ φ : E n → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        byVector μ φ = byFunction Ω u φ) ∧
      ∀ i, weak Ω [EuclideanSpace.single i 1] (byFunction Ω u) (byVector (D i))

end A056.Smoothing.Spec
