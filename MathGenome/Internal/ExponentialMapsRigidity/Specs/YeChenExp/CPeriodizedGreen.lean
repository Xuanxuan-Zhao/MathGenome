import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

noncomputable section

open scoped ENNReal

namespace Specs.YeChenExp.CPeriodizedGreen

abbrev halfPlaneGreenTerm_type := ℝ → ℝ → ℝ → ℤ → ℝ≥0∞

/-- The Green term for the lift with imaginary coordinate `θ + 2πj`. -/
def halfPlaneGreenTerm : halfPlaneGreenTerm_type := fun u t θ j =>
  let d := (t - u)^2 + (θ + 2 * Real.pi * (j : ℝ))^2
  if d = 0 then ⊤ else ENNReal.ofReal (Real.log (1 + 4 * u * t / d) / 2)

def halfPlaneGreenTerm_eq_green_type : Prop :=
  ∀ {u t θ : ℝ}, 0 < u → 0 < t → ∀ j : ℤ,
    halfPlaneGreenTerm u t θ j =
      Green.planeGreenExtended {w : ℂ | 0 < w.re} (u : ℂ)
        (⟨t, θ + 2 * Real.pi * (j : ℝ)⟩ : ℂ)

def diskGreen_periodization_type : Prop :=
  ∀ {u t θ : ℝ}, 0 < u → 0 < t → -Real.pi < θ → θ ≤ Real.pi →
    Green.planeGreenExtended Base.unitDisk (Complex.exp (-(u : ℂ)))
      (Complex.exp (-(⟨t, θ⟩ : ℂ))) =
      ∑' j : ℤ, halfPlaneGreenTerm u t θ j

def diskGreen_periodization_pole_type : Prop :=
  ∀ {u : ℝ}, 0 < u →
    Green.planeGreenExtended Base.unitDisk (Complex.exp (-(u : ℂ)))
        (Complex.exp (-(u : ℂ))) = ⊤ ∧
      (∑' j : ℤ, halfPlaneGreenTerm u u 0 j) = ⊤

def diskGreen_cosh_type : Prop :=
  ∀ {u t θ : ℝ}, 0 < u → 0 < t → -Real.pi < θ → θ ≤ Real.pi →
    (t ≠ u ∨ θ ≠ 0) →
    Green.planeGreen Base.unitDisk (Complex.exp (-(u : ℂ)))
      (Complex.exp (-(⟨t, θ⟩ : ℂ))) =
      Real.log ((Real.cosh (t + u) - Real.cos θ) /
        (Real.cosh (t - u) - Real.cos θ)) / 2

/-- The series of absolute values converges locally uniformly off the pole. -/
def diskGreen_periodization_locally_absolute_type : Prop :=
  HasSumLocallyUniformlyOn
    (fun (j : ℤ) (p : ℝ × ℝ × ℝ) => ‖(halfPlaneGreenTerm p.1 p.2.1 p.2.2 j).toReal‖)
    (fun p => Green.planeGreen Base.unitDisk (Complex.exp (-(p.1 : ℂ)))
      (Complex.exp (-(⟨p.2.1, p.2.2⟩ : ℂ))))
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ -Real.pi < p.2.2 ∧ p.2.2 ≤ Real.pi ∧
      (p.2.1 ≠ p.1 ∨ p.2.2 ≠ 0)}

end Specs.YeChenExp.CPeriodizedGreen
