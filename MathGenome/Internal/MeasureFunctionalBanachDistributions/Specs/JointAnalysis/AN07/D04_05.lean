import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusProduct

open ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07.D04_05Spec
open TorusProductSpec

/-- AN07-D04-05. The two coordinate blocks identify the product with the
torus of dimension a+b in the definition of tensor. -/
def schwartzKernel : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ,
    let represents := fun U : TorusDistribution ℂ (a+b) =>
      ∀ f g, B f g = U (tensor f g)
    (Continuous (fun z : Smooth ℂ a × Smooth ℂ b => B z.1 z.2) ↔
      ∃ U, represents U) ∧
    ∀ U V, represents U → represents V → U = V

end JointAnalysis.AN07.D04_05Spec
