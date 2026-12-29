import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory Set
namespace A056.CriticalSlicesSpec

def criticalSlices : Prop :=
  ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → ∀ {U : Set (E n)} {f : E n → E k},
    IsOpen U → LocallyLipschitzOn U f →
    ∀ᵐ y ∂euclideanVolume k,
      H (↑(n-k) : ℝ) (fiber {x ∈ U | DifferentiableAt ℝ f x ∧
        ¬ Function.Surjective (fderiv ℝ f x)} f y) = 0 ∧
      H (↑(n-k) : ℝ) (fiber {x ∈ U | ¬ DifferentiableAt ℝ f x} f y) = 0

end A056.CriticalSlicesSpec
