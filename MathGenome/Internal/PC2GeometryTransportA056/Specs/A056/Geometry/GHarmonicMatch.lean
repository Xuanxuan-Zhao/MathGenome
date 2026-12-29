import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory
namespace A056.Geometry

structure HeightProfile (f : ℝ → ℝ) (A : ℝ) : Prop where
  height : 0 < A
  nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x
  integrable : IntegrableOn f (Ioi 0)
  continuous : ContinuousOn f (Ioo 0 A)
  positive : ∀ x ∈ Ioo 0 A, 0 < f x
  above : ∀ x, A < x → f x = 0

def HarmonicMatchSpec : Prop :=
  ∀ (f g h : ℝ → ℝ) (A B D : ℝ),
    HeightProfile f A → HeightProfile g B → HeightProfile h D →
    (∀ a ∈ Ioo 0 A, ∀ b ∈ Ioo 0 B,
      f a ^ (b / (a+b)) * g b ^ (a / (a+b)) ≤ h (2*a*b / (a+b))) →
    let F := ∫ x in Ioi 0, f x
    let G := ∫ x in Ioi 0, g x
    let H := ∫ x in Ioi 0, h x
    2 / (1/F + 1/G) ≤ H ∧
      (F = G → G = H → A = B ∧ B = D ∧ EqOn f g (Ioo 0 A) ∧ EqOn f h (Ioo 0 A))

end A056.Geometry
