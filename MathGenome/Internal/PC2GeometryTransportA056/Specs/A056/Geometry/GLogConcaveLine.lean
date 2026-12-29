import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory
namespace A056.Geometry

def LineDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧
  IsOpen {x | 0 < f x} ∧ OrdConnected {x | 0 < f x} ∧
  {x | 0 < f x}.Nonempty ∧ ContinuousOn f {x | 0 < f x} ∧
  (∀ x y t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y)) ∧
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x, f x ≤ A * Real.exp (-c * |x|)

def LogConcaveLineSpec : Prop :=
  ∀ (f g h : ℝ → ℝ) (l : ℝ), LineDensity f → LineDensity g → LineDensity h →
    0 < l → l < 1 →
    (∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) →
    let F := ∫ x, f x
    let G := ∫ x, g x
    let H := ∫ x, h x
    F ^ (1 - l) * G ^ l ≤ H ∧
      (H = F ^ (1 - l) * G ^ l → ∃ m : ℝ, ∀ x, g (x + m) / G = f x / F)

end A056.Geometry
