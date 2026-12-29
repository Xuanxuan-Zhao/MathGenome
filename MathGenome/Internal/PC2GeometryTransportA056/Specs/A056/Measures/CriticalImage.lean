import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FullColumnArea

namespace A056.CriticalImageSpec

def criticalImage : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
  ∀ {U : Set (E m)} {f : E m → E n}, IsOpen U → LocallyLipschitzOn U f →
    H m (f '' (U \ ({x | DifferentiableAt ℝ f x} ∩
      {x | Function.Injective (fderiv ℝ f x)}))) = 0

end A056.CriticalImageSpec
