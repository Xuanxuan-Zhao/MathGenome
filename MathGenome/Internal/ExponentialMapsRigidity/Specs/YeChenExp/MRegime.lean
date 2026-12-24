import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing

noncomputable section

open scoped ENNReal

namespace Specs.YeChenExp.MRegime

abbrev MRegime_type := ℂ → (ℂ → ℂ) → Prop

/-- The standing hypotheses with recurrence of the omitted value. -/
def MRegime : MRegime_type := fun c μ =>
  Standing.Standing_value c μ ∧ Exp.Recurs c

abbrev StrictRecord_type := ℂ → ℕ → Prop

/-- A positive time when the singular orbit reaches a new minimum modulus. -/
def StrictRecord : StrictRecord_type := fun c p =>
  1 ≤ p ∧ ENNReal.ofReal ‖Exp.a c p‖ < Exp.b c (p - 1)

abbrev univalenceRadius_type := (ℂ → ℂ) → ℝ≥0∞

/-- The supremum of positive radii of disks about zero on which the map is univalent. -/
def univalenceRadius : univalenceRadius_type := fun g =>
  sSup {R : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ R = ENNReal.ofReal r ∧
    Base.UnivalentOn (Base.disk 0 r) g}

/-- A recurrent singular orbit misses any puzzle boundary. -/
def centralOrbitAvoids_of_recurs_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ), CPuzzleDef.PuzzleBoundary c Γ → Exp.Recurs c →
    CPuzzleDef.CentralOrbitAvoids c Γ

end Specs.YeChenExp.MRegime
