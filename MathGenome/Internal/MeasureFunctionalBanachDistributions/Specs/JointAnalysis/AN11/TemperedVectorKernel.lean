import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SchwartzExpansion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests

open P102.Specs.U3 JointAnalysis.AN07
namespace JointAnalysis.AN11.TemperedVectorKernelSpec
universe u

/-- Representation on elementary Schwartz tests in the manuscript coordinate order.
Local convexity is expressed via the continuous complex seminorms. -/
def statement : Prop :=
  ∀ {a b : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [PolynormableSpace ℂ E] [CompleteSpace E]
    (B : Test a →ₗ[ℂ] Test b →ₗ[ℂ] E),
    (∀ y, Continuous (fun x => B x y)) → (∀ x, Continuous (B x)) →
    ∃! K : VectorTestsSpec.TemperedValue (a+b) E,
      ∀ (x : Test a) (y : Test b) (φ : Test (a+b)),
        (∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2) →
        K φ = B x y

end JointAnalysis.AN11.TemperedVectorKernelSpec
