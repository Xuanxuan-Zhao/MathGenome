import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Algebra.StarSubalgebra

namespace Specs.FourVolumeAnalysis.AN09

def positiveSquareRoot : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H), B.IsPositive →
    (CFC.sqrt B).IsPositive ∧ (CFC.sqrt B) ^ 2 = B ∧
    (∀ C : H →L[ℂ] H, C.IsPositive → C ^ 2 = B → C = CFC.sqrt B) ∧
    CFC.sqrt B ∈ StarAlgebra.elemental ℂ B ∧
    ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ, ‖CFC.sqrt B - Polynomial.aeval B p‖ < ε

end Specs.FourVolumeAnalysis.AN09
