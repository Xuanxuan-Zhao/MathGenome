import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory Metric
open scoped ENNReal
namespace A056.SphericalCapsSpec

def sphericalCaps : Prop :=
  ∀ m : ℕ, ∃ a b : ℝ≥0∞, 0 < a ∧ a ≤ b ∧ b < ∞ ∧
    ∀ z ∈ sphere (0 : E (m+1)) 1, ∀ u : ℝ, 0 < u → u < 1/2 →
      a * ENNReal.ofReal u ^ m ≤ H m (sphere (0 : E (m+1)) 1 ∩ ball z u) ∧
      H m (sphere (0 : E (m+1)) 1 ∩ ball z u) ≤ b * ENNReal.ofReal u ^ m

def sphereSurface : Prop :=
  ∀ m : ℕ, let σ := (H m).restrict (sphere (0 : E (m+1)) 1)
           IsFiniteMeasure σ ∧ σ ≠ 0 ∧ Measure.Regular σ

def sphereZeroCounting : Prop :=
  (H 0).restrict (sphere (0 : E 1) 1) = Measure.count.restrict (sphere (0 : E 1) 1)

end A056.SphericalCapsSpec
