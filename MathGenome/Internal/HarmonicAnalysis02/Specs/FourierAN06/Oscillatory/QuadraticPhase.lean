import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped Asymptotics BigOperators ContDiff FourierTransform

namespace FourierAN06.Oscillatory

/-- The signed sum of squares in the normal coordinates. -/
def signedSquares {d : ℕ} (ε : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, ε j * y j ^ 2

/-- The constant multiplying the local amplitude in the quadratic model. -/
noncomputable def quadraticLeadingFactor {d : ℕ} (ε : Fin d → ℝ) (L : ℝ) : ℂ :=
  ((2 * Real.pi / L) ^ ((d : ℝ) / 2) : ℝ) *
    Complex.exp ((↑(Real.pi * (∑ j, ε j) / 4) : ℂ) * Complex.I)

/-- The local integral in the signed quadratic normal form. -/
noncomputable def quadraticIntegral {d : ℕ} (ε : Fin d → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℂ) (L : ℝ) : ℂ :=
  ∫ y, Complex.exp ((↑(L * signedSquares ε y / 2) : ℂ) * Complex.I) * b y

end FourierAN06.Oscillatory

namespace Specs.FourierAN06.Oscillatory

open _root_.FourierAN06.Oscillatory

/-- The exact frequency representation of the quadratic oscillatory integral. -/
def quadraticPhaseFourierType : Prop :=
  ∀ (d : ℕ) (ε : Fin d → ℝ), (∀ j, ε j = -1 ∨ ε j = 1) →
    ∀ (b : EuclideanSpace ℝ (Fin d) → ℂ), ContDiff ℝ ∞ b → HasCompactSupport b →
      ∀ (L : ℝ), 0 < L →
        quadraticIntegral ε b L =
          quadraticLeadingFactor ε L *
            ∫ ξ, 𝓕 b ξ *
              Complex.exp ((↑((-2 * Real.pi ^ 2 * signedSquares ε ξ / L : ℝ)) : ℂ) * Complex.I)

/-- The leading term and remainder for the quadratic model. -/
def quadraticPhaseType : Prop :=
  ∀ (d : ℕ) (ε : Fin d → ℝ), (∀ j, ε j = -1 ∨ ε j = 1) →
    ∀ (b : EuclideanSpace ℝ (Fin d) → ℂ), ContDiff ℝ ∞ b → HasCompactSupport b →
      (fun L : ℝ => quadraticIntegral ε b L - quadraticLeadingFactor ε L * b 0)
        =O[atTop] (fun L : ℝ => L ^ (-(d : ℝ) / 2 - 1))

end Specs.FourierAN06.Oscillatory
