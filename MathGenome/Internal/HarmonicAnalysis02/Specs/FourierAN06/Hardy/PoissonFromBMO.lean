import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonCarlesonData

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.FourierAN06.Testing (cubeBMOENormValue)

def bmoPoissonWeightedIntegrableStatement : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {b : Euclidean d → ℂ},
    LocallyIntegrable b volume → cubeBMOENormValue b < ∞ →
    PoissonWeightedIntegrable b

def poissonCarlesonLeBMOStatement : Prop :=
  ∀ {d : ℕ}, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ {b : Euclidean d → ℂ}, LocallyIntegrable b volume →
      cubeBMOENormValue b < ∞ →
      poissonCarlesonENorm b ≤ ENNReal.ofReal C * cubeBMOENormValue b

end Specs.FourierAN06.Hardy
