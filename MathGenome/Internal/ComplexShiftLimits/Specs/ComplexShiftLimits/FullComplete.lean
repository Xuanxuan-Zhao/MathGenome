import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FullFixed
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Collapse
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Strength

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FullCompleteSpec

open ShiftSpec ResidueSpec RadialSpec ComplexNecessitySpec ComplexModelSpec
open ApproximationSpec CollapseTransformSpec ProbeSpec

/-- An arbitrary fixed circle-valued phase on the good primes. -/
def IsPhaseExtension (f : Positive → ℂ) (g : Phase) : Prop :=
  ∀ p : Nat.Primes, f ⟨p.val, p.property.pos⟩ ≠ 0 →
    (g p.val : ℂ) = f ⟨p.val, p.property.pos⟩ / (‖f ⟨p.val, p.property.pos⟩‖ : ℂ)

def fullZeroStatement : Prop :=
  CollapseSpec.identicallyZeroCollapse ∧
    ∀ (f : Positive → ℂ), f 1 = 1 → IsCompletelyMultiplicative f →
      ∀ W, IsCollapseWeight W →
        (IsFullShiftLimit (extend f) zeroComplexLaw ↔
          Tendsto (fun N : Positive => CollapseSpec.geometricTransform f W N 0 / 2 +
            (1 / (Real.pi : ℂ)) *
              ((∫ s : ℝ in Set.Ioi (0 : ℝ), Real.exp (-s) *
                (CollapseSpec.geometricTransform f W N s).im / s : ℝ) : ℂ)) atTop (𝓝 0))

def fullRadialNecessityStatement : Prop :=
  ∀ (f : Positive → ℂ) (X : ProcessLaw ℂ), IsCompletelyMultiplicative f →
    IsFullShiftLimit (extend f) X → X ≠ zeroComplexLaw →
    AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f) ∧
      ∃ ℓ : ℝ, Tendsto (radialCentre (badPrimeSet f) (goodPrimeLogs f)) atTop (𝓝 ℓ)

def fullHaarStatement : Prop :=
  ∀ (f : Positive → ℂ) (g : Phase) (ℓ : ℝ), IsCompletelyMultiplicative f →
    IsPhaseExtension f g → exactPowers g = {0} →
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    AdmissibleRadial B a →
    Tendsto (radialCentre B a) atTop (𝓝 ℓ) →
    let X := complexModelLaw (.nonzero B a ℓ .haar)
    IsAdmissibleComplexModel (.nonzero B a ℓ .haar) ∧
    Ergodic (shift : Path ℂ → Path ℂ) (X : Measure (Path ℂ)) ∧
    ((∃ Y, IsFullShiftLimit (extend f) Y) ↔
      ∀ b J : Positive, Tendsto (harmonicProbe ((b : ℕ) : ℤ) J f) atTop (𝓝 0)) ∧
    ∀ Y, IsFullShiftLimit (extend f) Y → Y = X

def phaseExtensionIndependenceStatement : Prop :=
  ∀ (f : Positive → ℂ) (g₁ g₂ : Phase),
    Summable (fun p : badPrimeSet f => 1 / (p.val.val : ℝ)) →
    IsPhaseExtension f g₁ → IsPhaseExtension f g₂ → exactPowers g₁ = exactPowers g₂

def fullCompleteStatement : Prop :=
  fullZeroStatement ∧ fullRadialNecessityStatement ∧ FullFixedSpec.fullFixedStatement ∧
    fullHaarStatement ∧ phaseExtensionIndependenceStatement ∧
    ∀ (f : Positive → ℂ) (X : ProcessLaw ℂ), IsCompletelyMultiplicative f →
      IsFullShiftLimit (extend f) X → Ergodic (shift : Path ℂ → Path ℂ) (X : Measure (Path ℂ))

end ComplexShiftLimits.FullCompleteSpec
