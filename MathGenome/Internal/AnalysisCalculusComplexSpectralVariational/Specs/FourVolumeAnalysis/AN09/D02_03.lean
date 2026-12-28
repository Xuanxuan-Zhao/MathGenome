import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Specs.FourVolumeAnalysis.AN09

/-- The bound includes a point attaining the maximum on the unit circle. -/
def vonNeumannInequality : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), ‖T‖ ≤ 1 → ∀ p : Polynomial ℂ,
      ∃ z : ℂ, ‖z‖ = 1 ∧ (∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ ‖p.eval z‖) ∧
        ‖Polynomial.aeval T p‖ ≤ ‖p.eval z‖

end Specs.FourVolumeAnalysis.AN09
