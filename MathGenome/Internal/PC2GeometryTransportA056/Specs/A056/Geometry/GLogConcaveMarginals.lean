import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLogConcaveLine
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOrthogonalSlices

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace A056.Geometry

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

structure LogDensity (f : X → ℝ) : Prop where
  integrable : Integrable f
  nonneg : ∀ x, 0 ≤ f x
  isOpen : IsOpen {x | 0 < f x}
  nonempty : {x | 0 < f x}.Nonempty
  continuousOn : ContinuousOn f {x | 0 < f x}
  concave : ∀ x y (t : ℝ), 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)
  decay : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x, f x ≤ A * Real.exp (-c * ‖x‖)

def directionalMarginal (f : X → ℝ) (u : X) (t : ℝ) : ℝ :=
  ∫ w : (ℝ ∙ u)ᗮ, f (t • u + (w : X))

def densityMean (f : X → ℝ) : X :=
  (∫ x, f x)⁻¹ • ∫ x, f x • x

def LogConcaveMarginalsSpec : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f g h : V → ℝ) (l : ℝ), LogDensity f → LogDensity g → LogDensity h →
    0 < l → l < 1 →
    (∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) →
    let F := ∫ x, f x
    let G := ∫ x, g x
    let H := ∫ x, h x
    F ^ (1 - l) * G ^ l ≤ H ∧
      (H = F ^ (1 - l) * G ^ l →
        Integrable (fun x => f x • x) ∧ Integrable (fun x => g x • x) ∧
        ∀ u : V, ‖u‖ = 1 → ∀ t : ℝ,
          directionalMarginal g u (t + ⟪u, densityMean g - densityMean f⟫) / G =
            directionalMarginal f u t / F)

end A056.Geometry
