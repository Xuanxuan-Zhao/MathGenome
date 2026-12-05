import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
open scoped ContDiff

namespace Specs.AN06.Oscillation

/-- Local quadratic normal form at a nondegenerate stationary point, together with
the change of variables for each smooth amplitude supported inside the chart. -/
def StationaryCoordinate : Prop :=
  ∀ (U : Set ℝ) (φ : ℝ → ℝ) (t₀ : ℝ),
    IsOpen U → t₀ ∈ U → ContDiffOn ℝ ∞ φ U →
    deriv φ t₀ = 0 → deriv (deriv φ) t₀ ≠ 0 →
    let D := deriv (deriv φ) t₀
    let s := Real.sign D
    ∃ (a b c d : ℝ) (y z : ℝ → ℝ),
      t₀ ∈ Ioo a b ∧ Ioo a b ⊆ U ∧ (0 : ℝ) ∈ Ioo c d ∧
      MapsTo y (Ioo a b) (Ioo c d) ∧ MapsTo z (Ioo c d) (Ioo a b) ∧
      LeftInvOn z y (Ioo a b) ∧ RightInvOn z y (Ioo c d) ∧
      ContDiffOn ℝ ∞ y (Ioo a b) ∧ ContDiffOn ℝ ∞ z (Ioo c d) ∧
      y t₀ = 0 ∧ deriv y t₀ = Real.sqrt |D| ∧
      (∀ t ∈ Ioo a b, 0 < deriv y t) ∧
      (∀ t ∈ Ioo a b, φ t = φ t₀ + s * y t ^ 2 / 2) ∧
      ∀ v : ℝ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ioo a b →
        ∃ w : ℝ → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioo c d ∧
          w = (Ioo c d).indicator (fun r => (Complex.ofReal (deriv z r)) * v (z r)) ∧
          w 0 = v t₀ / (Complex.ofReal (Real.sqrt |D|)) ∧
          ∀ lam : ℝ,
            (∫ t in U, Complex.exp (Complex.I * (Complex.ofReal (lam * φ t))) * v t) =
              Complex.exp (Complex.I * (Complex.ofReal (lam * φ t₀))) *
                (∫ r : ℝ, Complex.exp (Complex.I * (Complex.ofReal (lam * (s * r ^ 2 / 2)))) * w r)

end Specs.AN06.Oscillation
