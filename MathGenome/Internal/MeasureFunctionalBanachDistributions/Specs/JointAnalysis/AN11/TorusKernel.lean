import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_05

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07.TorusProductSpec

namespace JointAnalysis.AN11.TorusKernel.Spec

def Forms : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ,
    let sep := (∀ g, Continuous (fun f => B f g)) ∧ (∀ f, Continuous (B f))
    (sep ↔ ∃! U : TorusDistribution ℂ (a+b), ∀ f g, B f g = U (tensor f g)) ∧
    (sep ↔ ∃! A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b), ∀ f g, B f g = A f g)

def Operators : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    (∀ A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b),
      ∃! U : TorusDistribution ℂ (a+b), ∀ f g, A f g = U (tensor f g)) ∧
    (∀ U : TorusDistribution ℂ (a+b),
      ∃! A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b),
        ∀ f g, A f g = U (tensor f g))

end JointAnalysis.AN11.TorusKernel.Spec
