import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrongDual

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

def StrongKernel : Prop :=
  ∀ (a b : ℕ) (U : Opens (Space a)) (V : Opens (Space b))
    (K : DistributionSpace ℂ (productOpen U V)),
  ∃ T : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] TestSpace ℂ (productOpen U V),
    (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
    (∀ g, Continuous fun f => K (T f g)) ∧
    (∀ f, Continuous fun g => K (T f g)) ∧
    ∃ A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V,
      (∀ f g, A f g = K (T f g)) ∧
      ∀ (M : Set (TestSpace ℂ V)), Bornology.IsVonNBounded ℂ M →
      ∀ (I : Compacts (Space a)) (hI : (I : Set (Space a)) ⊆ U),
      ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FixedSupport a ℂ I,
        StrongDualSpec.qValue ℂ _ M (A (stageInclusion ℂ hI f)) ≤
          C * coordinateSupSeminorm ℂ I m f

def OperatorSeparate : Prop :=
  ∀ (a b : ℕ) (U : Opens (Space a)) (V : Opens (Space b))
    (A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V),
    (∀ g, Continuous fun f => A f g) ∧ (∀ f, Continuous fun g => A f g)

end JointAnalysis.AN07.Expected
