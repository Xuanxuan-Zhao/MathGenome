import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

/-- Evaluate on every test equal to the indicated elementary tensor. -/
def Represents {a b : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}
    (B : TestSpace ℂ U → TestSpace ℂ V → ℂ)
    (K : DistributionSpace ℂ (productOpen U V)) : Prop :=
  ∀ (f : TestSpace ℂ U) (g : TestSpace ℂ V) (h : TestSpace ℂ (productOpen U V)),
    (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
    B f g = K h

def SchwartzKernel : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
  ∀ (U : Opens (Space a)) (V : Opens (Space b)),
    (∀ B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ,
      ((∀ g, Continuous fun f => B f g) ∧ (∀ f, Continuous (B f))) ↔
      ∃! K : DistributionSpace ℂ (productOpen U V), Represents (fun f g => B f g) K) ∧
    (∀ A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V,
      ∃! K : DistributionSpace ℂ (productOpen U V), Represents (fun f g => A f g) K) ∧
    (∀ K : DistributionSpace ℂ (productOpen U V),
      ∃! A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V, Represents (fun f g => A f g) K)

end JointAnalysis.AN07.Expected
