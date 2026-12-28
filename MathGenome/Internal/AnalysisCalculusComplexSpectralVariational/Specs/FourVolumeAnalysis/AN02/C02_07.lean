import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace Specs.FourVolumeAnalysis.AN02

local notation "M[" n "]" => (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

def matrix_cube : Prop :=
  ∀ (n : ℕ) (A H J : M[n]),
    let P := fun X : M[n] => X ^ 3
    DifferentiableAt ℝ P A ∧
    DifferentiableAt ℝ (fderiv ℝ P) A ∧
    fderiv ℝ P A H = H * A^2 + A * H * A + A^2 * H ∧
    fderiv ℝ (fderiv ℝ P) A J H =
      H * J * A + H * A * J + J * H * A + A * H * J + J * A * H + A * J * H ∧
    P (A + H) - (P A + fderiv ℝ P A H +
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ P) A H H) = H^3 ∧
    ‖H^3‖ ≤ ‖H‖^3

end Specs.FourVolumeAnalysis.AN02
