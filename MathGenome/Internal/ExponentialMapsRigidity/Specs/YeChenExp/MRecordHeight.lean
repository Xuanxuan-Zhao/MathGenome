import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef

open scoped ENNReal

namespace Specs.YeChenExp.MRecordHeight

open MRegime CPuzzleDef CHeightDef

/-- The heights at nonzero positive lags of record segments are uniformly bounded
over all base depths, for the fixed parameter, field and puzzle boundary. -/
def record_height_bound_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime c μ → PuzzleBoundary c Γ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : ℂ) (q m : ℕ), PuzzleAdmissible c Γ x q m →
        0 < ‖lagPoint c x q 0‖ →
        (∀ i ≤ q, lagPoint c x q i ≠ 0 → ‖lagPoint c x q 0‖ ≤ ‖lagPoint c x q i‖) →
        ∀ i, 1 ≤ i → i ≤ q → lagPoint c x q i ≠ 0 →
          lagHeight c Γ x q m i ≤ ENNReal.ofReal C

end Specs.YeChenExp.MRecordHeight
