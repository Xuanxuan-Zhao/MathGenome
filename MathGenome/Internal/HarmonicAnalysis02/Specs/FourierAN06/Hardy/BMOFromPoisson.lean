import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonCarlesonData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO

/-! The reverse estimate in the Poisson–Carleson characterization of cube BMO. -/

open scoped ENNReal

namespace Specs.FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.FourierAN06.Testing (cubeBMOENormValue)

/-- Uniform control of the cube BMO seminorm by the square root of
the full Poisson gradient Carleson quantity. -/
def CubeBMOLePoissonCarleson : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ b : Euclidean d → ℂ, PoissonWeightedIntegrable b →
      poissonCarlesonENorm b < ∞ →
      cubeBMOENormValue b ≤ ENNReal.ofReal C * poissonCarlesonENorm b

end Specs.FourierAN06.Hardy
