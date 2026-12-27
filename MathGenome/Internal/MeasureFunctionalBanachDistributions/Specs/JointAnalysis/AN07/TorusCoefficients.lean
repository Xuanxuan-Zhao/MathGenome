import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusProduct

open ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07.TorusCoefficientsSpec
open TorusProductSpec

/-- The coefficients in the forward construction of AN07-D04-05. -/
def coefficients : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ,
    Continuous (fun z : Smooth ℂ a × Smooth ℂ b => B z.1 z.2) →
    let c := fun n : Lattice (a+b) =>
      B (character (-(blocks a b ℤ n).1)) (character (-(blocks a b ℤ n).2))
    PolynomialGrowth c ∧
      ∃! U : TorusDistribution ℂ (a+b), ∀ n, U (character (-n)) = c n

end JointAnalysis.AN07.TorusCoefficientsSpec
