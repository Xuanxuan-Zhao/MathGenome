import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactLimits
import Mathlib.Dynamics.Ergodic.Ergodic

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FullFixedSpec

open ShiftSpec ResidueSpec ApproximationSpec RadialSpec PhaseModelSpec ComplexModelSpec
open ComplexNecessitySpec

/-- The fixed phase can have arbitrary values at erased primes. -/
def fullFixedStatement : Prop :=
  ∀ (f : Positive → ℂ) (g : Phase) (e : Positive) (χ : ModelCharacter)
    (w : Phase) (t ℓ : ℝ),
    IsCompletelyMultiplicative f →
    (∀ (p : Nat.Primes), f ⟨p.val, p.property.pos⟩ ≠ 0 →
      (g p.val : ℂ) = f ⟨p.val, p.property.pos⟩ / (‖f ⟨p.val, p.property.pos⟩‖ : ℂ)) →
    exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) →
    IsExactPretence (g ^ (e : ℕ)) χ w t →
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    AdmissibleRadial B a →
    Tendsto (radialCentre B a) atTop (𝓝 ℓ) →
    ((∃ X, IsFullShiftLimit (extend f) X) ↔
      t = 0 ∧ ∃ c : Circle, Tendsto (centreRotation w) atTop (𝓝 c)) ∧
    ∀ c : Circle, t = 0 → Tendsto (centreRotation w) atTop (𝓝 c) →
      let phase := PhaseModelData.fixed e χ (eraseBadPhase B w) 0
        (c * Circle.exp (-badAngleCentre B w))
      let X := complexModelLaw (.nonzero B a ℓ phase)
      IsAdmissibleComplexModel (.nonzero B a ℓ phase) ∧
        IsFullShiftLimit (extend f) X ∧
        Ergodic (shift : Path ℂ → Path ℂ) (X : Measure (Path ℂ))

end ComplexShiftLimits.FullFixedSpec
