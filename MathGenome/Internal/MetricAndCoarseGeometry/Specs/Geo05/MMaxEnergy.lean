import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusFormula
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRCD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Geo05.MMaxEnergySpec

open MTorusSpec
open _root_.Specs.Geo05.MCheeger

private theorem sinPeriod : Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * x)) 1 :=
  fun x => by simpa only [mul_add, mul_one] using Real.sin_add_two_pi (2 * Real.pi * x)

private theorem cosPeriod :
    Function.Periodic (fun x : ℝ => 2 * Real.pi * Real.cos (2 * Real.pi * x)) 1 :=
  fun x => by simp only [mul_add, mul_one, Real.cos_add_two_pi]

/-- The sine of the indicated torus coordinate in radians. -/
def sine (i : Fin 2) (x : T) : ℝ := sinPeriod.lift (x i)

/-- The ordinary coordinate derivative of the periodic sine. -/
def sineDerivative (i : Fin 2) (x : T) : ℝ := cosPeriod.lift (x i)

def MaxDual : Prop :=
  ∀ a : E, dualNorm maxNorm a = |a 0| + |a 1|

/-- The two sine classes have positive Cheeger parallelogram defect. -/
def SineEnergyDefect : Prop :=
  ∀ [m : MetricSpace (Flat maxNorm)] [CompactSpace (Flat maxNorm)] [BorelSpace (Flat maxNorm)]
    [IsProbabilityMeasure (flatMeasure maxNorm)], m.toDist.dist = flatDist maxNorm →
    ∃ f g : Lp ℝ 2 (flatMeasure maxNorm),
      (f : Flat maxNorm → ℝ) =ᵐ[flatMeasure maxNorm] sine 0 ∘ (torusEquiv maxNorm).symm ∧
      (g : Flat maxNorm → ℝ) =ᵐ[flatMeasure maxNorm] sine 1 ∘ (torusEquiv maxNorm).symm ∧
      cheegerEnergyValue (flatMeasure maxNorm) f < ⊤ ∧
      cheegerEnergyValue (flatMeasure maxNorm) g < ⊤ ∧
      cheegerEnergyValue (flatMeasure maxNorm) (f + g) < ⊤ ∧
      cheegerEnergyValue (flatMeasure maxNorm) (f - g) < ⊤ ∧
      (cheegerEnergyValue (flatMeasure maxNorm) (f + g)).toReal +
        (cheegerEnergyValue (flatMeasure maxNorm) (f - g)).toReal -
        2 * (cheegerEnergyValue (flatMeasure maxNorm) f).toReal -
        2 * (cheegerEnergyValue (flatMeasure maxNorm) g).toReal =
          2 * (∫ x, |sineDerivative 0 x * sineDerivative 1 x| ∂haar) ∧
      0 < 2 * (∫ x, |sineDerivative 0 x * sineDerivative 1 x| ∂haar)

def MaxNotQuadratic : Prop :=
  ∀ [m : MetricSpace (Flat maxNorm)] [CompactSpace (Flat maxNorm)] [BorelSpace (Flat maxNorm)]
    [IsProbabilityMeasure (flatMeasure maxNorm)], m.toDist.dist = flatDist maxNorm →
    ¬ CheegerQuadraticValue (flatMeasure maxNorm)

def MaxNotRCD : Prop :=
  ∀ [m : MetricSpace (Flat maxNorm)] [CompactSpace (Flat maxNorm)] [BorelSpace (Flat maxNorm)]
    [Nonempty (Flat maxNorm)] [IsProbabilityMeasure (flatMeasure maxNorm)],
    m.toDist.dist = flatDist maxNorm → ∀ K : ℝ,
      ¬ Geo05.Specs.MRCD.rcdValue (flatMeasure maxNorm) K

end Geo05.MMaxEnergySpec
