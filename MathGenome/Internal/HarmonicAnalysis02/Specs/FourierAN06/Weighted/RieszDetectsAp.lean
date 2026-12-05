import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.RieszTransforms
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularOperator

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Weighted.RieszDetectsAp

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals (Operator)
open Specs.AN06.Weighted (WeightedComplexOperator weightMeasureValue isWeightValue isApValue)
open Specs.FourierAN06.Testing.RieszTransforms (rieszL2Value)

/-- The extension agrees with the Lebesgue L² transform on bounded, compactly supported
inputs. The two membership witnesses give the classes of the same test function. -/
def AgreesOnTests {d : ℕ} (T : Operator d) {p : ℝ} {w : Point d → ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (S : WeightedComplexOperator p w) : Prop :=
  ∀ (f : Point d → ℂ), HasCompactSupport f → (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) →
    ∀ (h₂ : MemLp f 2 volume) (hp : MemLp f (ENNReal.ofReal p) (weightMeasureValue w)),
      (S (hp.toLp f) : Point d → ℂ) =ᵐ[volume] (T (h₂.toLp f) : Point d → ℂ)

/-- Bounded weighted extension of one fixed normalized Riesz transform
characterizes the Muckenhoupt class for finite real exponents strictly above one. -/
def characterization : Prop :=
  ∀ {d : ℕ} (j : Fin d) (p : ℝ) (hp : 1 < p) (w : Point d → ℝ), isWeightValue w →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    (∃ S : WeightedComplexOperator p w, AgreesOnTests (rieszL2Value j) S) ↔ isApValue p w

end Specs.FourierAN06.Weighted.RieszDetectsAp
