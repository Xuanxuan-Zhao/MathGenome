import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section

open Set
open scoped Topology

namespace Specs.ComplexShiftLimits.Companion.BoxCoefficients

/-- The kernel lives on the real plane by extension by zero from the square. -/
abbrev Kernel := ℝ × ℝ → ℂ

def partialIn (v : ℝ × ℝ) (K : Kernel) : Kernel := fun z => fderiv ℝ K z v

def mixed (p q : ℕ) (K : Kernel) : Kernel :=
  (partialIn (0, 1))^[q] ((partialIn (1, 0))^[p] K)

/-- The support has positive distance from all four edges. -/
def interiorSupport (a b : ℝ) (K : Kernel) : Prop :=
  ∃ δ > 0, Function.support K ⊆ Icc (a + δ) (b - δ) ×ˢ Icc (a + δ) (b - δ)

def derivativeBound (a b B : ℝ) (j : ℕ) (K : Kernel) : Prop :=
  ∀ p q : ℕ, p + q ≤ 2 * j + 4 →
    ∀ z ∈ Icc a b ×ˢ Icc a b, ‖mixed p q K z‖ ≤ B

abbrev Torus := UnitAddTorus (Fin 2)

/-- Periodization in turns with phase zero at the lower left corner. -/
def periodize (a b : ℝ) (K : Kernel) (t : Torus) : ℂ :=
  K (a + (b - a) * (AddCircle.equivIoc 1 0 (t 0) : ℝ),
     a + (b - a) * (AddCircle.equivIoc 1 0 (t 1) : ℝ))

abbrev CoefficientType := ℝ → ℝ → Kernel → (Fin 2 → ℤ) → ℂ

def coefficientValue : CoefficientType :=
  fun a b K n => UnitAddTorus.mFourierCoeff (periodize a b K) n

def weight (j : ℕ) (r : ℤ) : ℝ := 1 / (1 + |(r : ℝ)|) ^ (j + 2)

def estimate : Prop :=
  ∀ (a b : ℝ), a < b → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel) (B : ℝ), 0 ≤ B →
      ContDiff ℝ (↑(2 * j + 4 : ℕ)) K → interiorSupport a b K →
      derivativeBound a b B j K → ∀ n : Fin 2 → ℤ,
      ‖coefficientValue a b K n‖ ≤ C * B * weight j (n 0) * weight j (n 1)

def expansion : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (j : ℕ) (K : Kernel) (B : ℝ), 0 ≤ B →
    ContDiff ℝ (↑(2 * j + 4 : ℕ)) K → interiorSupport a b K →
    derivativeBound a b B j K →
    ∃ F : C(Torus, ℂ), (⇑F = periodize a b K) ∧
      Summable (fun n => ‖coefficientValue a b K n • UnitAddTorus.mFourier n‖) ∧
      HasSum (fun n => coefficientValue a b K n • UnitAddTorus.mFourier n) F ∧
      ∀ z ∈ Icc a b ×ˢ Icc a b,
        F (fun i => (if i = 0 then (z.1 - a) / (b - a)
                     else (z.2 - a) / (b - a) : ℝ)) = K z

end Specs.ComplexShiftLimits.Companion.BoxCoefficients
