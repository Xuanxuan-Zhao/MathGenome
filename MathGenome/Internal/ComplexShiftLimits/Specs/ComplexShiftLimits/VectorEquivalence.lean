import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorAmbiguity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedKernel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopLaw

open MeasureTheory

namespace ComplexShiftLimits.VectorEquivalenceSpec

noncomputable section

open ShiftSpec (Path ProcessLaw)
open ResidueSpec (ProfiniteInt residueHaar translate)
open JointMaskedSpec
open NoiseSpec (Torus)
open VectorAmbiguitySpec (degrees localFactors ambiguity)
open ApproximateSelectorSpec (LowerCoefficients fixedTopPaths)
open MaskedKernelSpec (BackgroundLetter siteObservation)
open ShiftLimits.ProcessSpec (iid)

variable {s b l : ℕ}

/-- With the top vector fixed, draw all lower binomial coefficients independently
from circle Haar. The degree-zero entries have no lower coefficients. -/
def lowerLaw (d : JointMaskedModelData s b l) : Measure (LowerCoefficients (degrees d)) :=
  Measure.pi fun i => Measure.pi fun _ : Fin (degrees d i) => TopLawSpec.haar

/-- The signal with prescribed top vector and the local factors included. -/
def frozenSignal (d : JointMaskedModelData s b l) (T : Torus (b + l))
    (z : ProfiniteInt) (q : LowerCoefficients (degrees d)) (h : ℤ) : Torus (b + l) :=
  localFactors d (translate h z) * fun i => fixedTopPaths T q i h

/-- In the frozen observation law, position is no longer needed once the
top vector is given. The residues, lower coefficients, and iid innovations
and lift tags are independent. -/
def frozenLaw (d : JointMaskedModelData s b l) (T : Torus (b + l)) :
    ProcessLaw (Fin s → ℂ) :=
  letI : IsProbabilityMeasure (lowerLaw d) := by unfold lowerLaw; infer_instance
  let μ : ProbabilityMeasure
      (ProfiniteInt × LowerCoefficients (degrees d) × Path (JointMaskedSiteNoise d)) :=
    ⟨residueHaar.prod ((lowerLaw d).prod (iid (jointMaskedSiteNoiseLaw d) : Measure _)),
      inferInstance⟩
  μ.map fun x h => siteObservation d (translate h x.1, 0, frozenSignal d T x.1 x.2.1 h) (x.2.2 h)

abbrev frozenLawType := type_of% @frozenLaw

def frozenLawEqStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) (T₁ T₂ : Torus (b + l)),
    T₂ / T₁ ∈ ambiguity d → frozenLaw d T₁ = frozenLaw d T₂

end

end ComplexShiftLimits.VectorEquivalenceSpec
