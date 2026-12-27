import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

def GlobalKernel : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
  ∀ (U : Opens (Space a)) (V : Opens (Space b))
    (B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ),
    (∀ g, Continuous (fun f => B f g)) → (∀ f, Continuous (B f)) →
    ∃ K : DistributionSpace ℂ (productOpen U V),
      ∀ (f : TestSpace ℂ U) (g : TestSpace ℂ V) (h : TestSpace ℂ (productOpen U V)),
        (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
        B f g = K h

end JointAnalysis.AN07.Expected
