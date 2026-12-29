import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacksonMoment
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Specs.JointExpansions.AN13.Periodic

def jacksonOperator {K : Type} [RCLike K] (r s m : ℕ) (f : Circle → K) (x : Circle) : K :=
  ∫ t, jacksonKernel s m t •
    ∑ j ∈ (Finset.range (r+1)).erase 0,
      (-((-1 : ℝ)^j * r.choose j)) • f (x + j • t) ∂haar

def operatorType := ∀ {K : Type} [RCLike K], ℕ → ℕ → ℕ → (Circle → K) → Circle → K

def jacksonPoly : Prop :=
  ∀ r s m : ℕ, 1 ≤ r → r + 1 < 2*s → 1 ≤ m →
    (∀ f : Circle → ℂ, Integrable f haar →
      ∃ g ∈ complexTrigDegree (s*(m-1)), ⇑g = jacksonOperator r s m f) ∧
    (∀ f : Circle → ℝ, Integrable f haar →
      ∃ g ∈ realTrigDegree (s*(m-1)), ⇑g = jacksonOperator r s m f)

def jacksonCongr : Prop :=
  ∀ {K : Type} [RCLike K] (r s m : ℕ) (f g : Circle → K),
    f =ᵐ[haar] g → jacksonOperator r s m f = jacksonOperator r s m g

def jacksonLp : Prop :=
  ∀ {K : Type} [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]
    (r s m : ℕ), 1 ≤ r → r + 1 < 2*s → 1 ≤ m →
    ∀ (f : XLp K p) (g : XSup K), ⇑g = jacksonOperator r s m f →
      ‖f - ContinuousMap.toLp p haar K g‖ ≤
        ∫ t : Circle, jacksonKernel s m t * ‖differenceLp p r (Quotient.out t) f‖ ∂haar

def jacksonSup : Prop :=
  ∀ {K : Type} [RCLike K] (r s m : ℕ), 1 ≤ r → r + 1 < 2*s → 1 ≤ m →
    ∀ (f g : XSup K), ⇑g = jacksonOperator r s m f →
      ‖f - g‖ ≤ ∫ t : Circle, jacksonKernel s m t * ‖differenceSup r (Quotient.out t) f‖ ∂haar

end Specs.JointExpansions.AN13.Periodic
