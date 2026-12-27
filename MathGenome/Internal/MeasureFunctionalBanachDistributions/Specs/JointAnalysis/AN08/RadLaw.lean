import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Rademacher
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory
namespace JointAnalysis.AN08.Specs

/-- All real test functions on the finite sign support, with arbitrary
changes of the digits on null sets (in particular dyadic endpoints). -/
def radLawType : Prop :=
  ∀ (N : ℕ) (r : ℕ → ℝ → ℝ)
    (_ : ∀ j : ℕ, r (j+1) =ᵐ[radMeasure] rademacher (j+1))
    (F : (Fin N → ℝ) → ℝ),
    (∫ x, F (fun i => r (i.val+1) x) ∂radMeasure) =
      _root_.Specs.JointAnalysis.AN08.SignLaw.expectation
        (fun ω => F (fun i => _root_.Specs.JointAnalysis.AN08.SignLaw.sign i ω))

def radOrthogonalType : Prop :=
  ∀ (i j : ℕ) (f g : ℝ → ℝ)
    (_ : f =ᵐ[radMeasure] rademacher (i+1))
    (_ : g =ᵐ[radMeasure] rademacher (j+1)),
    (∫ x, f x * g x ∂radMeasure) = if i = j then 1 else 0

end JointAnalysis.AN08.Specs
