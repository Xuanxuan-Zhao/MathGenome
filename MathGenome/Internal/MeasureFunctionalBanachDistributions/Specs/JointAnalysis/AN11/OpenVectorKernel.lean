import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LocalVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_07

open TopologicalSpace P102.U4 JointAnalysis.AN07
namespace JointAnalysis.AN11.OpenKernelSpec
universe u

def density : Prop :=
  ∀ {a b : ℕ} (X : Opens (Space a)) (Y : Opens (Space b)),
    Dense (productSpan X Y : Set (TestSpace ℂ (productOpen X Y)))

def existence : Prop :=
  ∀ {a b : ℕ} {X : Opens (Space a)} {Y : Opens (Space b)}
    {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
    (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E),
    (∀ g, Continuous (fun f => B f g)) → (∀ f, Continuous (B f)) →
    ∃! T : TestSpace ℂ (productOpen X Y) →L[ℂ] E,
      ∀ (f : TestSpace ℂ X) (g : TestSpace ℂ Y) (φ : TestSpace ℂ (productOpen X Y)),
        (∀ z, φ z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
        T φ = B f g

end JointAnalysis.AN11.OpenKernelSpec
