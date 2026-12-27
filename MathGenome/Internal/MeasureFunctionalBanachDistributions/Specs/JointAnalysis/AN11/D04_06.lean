import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TestTensor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.LCSCompletion

open scoped TensorProduct
open UniformSpace TopologicalSpace P102.U4 JointAnalysis.AN07
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.D04_06Spec
open TestTensorSpec

def Canonical {A B C : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    [TopologicalSpace (A ⊗[ℂ] B)] (T : A → B → C) : Prop :=
  ∃ (_ : IsTopologicalAddGroup (A ⊗[ℂ] B)) (_ : ContinuousSMul ℂ (A ⊗[ℂ] B)),
    letI := IsTopologicalAddGroup.rightUniformSpace (A ⊗[ℂ] B)
    letI : IsUniformAddGroup (A ⊗[ℂ] B) := isUniformAddGroup_of_addCommGroup
    letI := uniformContinuousConstSMul_of_continuousConstSMul ℂ (A ⊗[ℂ] B)
    ∃ e : Completion (A ⊗[ℂ] B) ≃L[ℂ] C, ∀ f g, e ↑(f ⊗ₜ[ℂ] g) = T f g

def compact : Prop :=
  ∀ {a b : ℕ} (X : Opens (Space a)) (Y : Opens (Space b)),
    letI := iotaTopology (TestSpace ℂ X) (TestSpace ℂ Y)
    ∃ T : TestSpace ℂ X → TestSpace ℂ Y → TestSpace ℂ (productOpen X Y),
      (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
      Canonical T

def schwartz : Prop :=
  ∀ a b : ℕ,
    letI := piTopology (SpaceValue a) (SpaceValue b)
    ∃ T : SpaceValue a → SpaceValue b → SpaceValue (a+b),
      (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
      Canonical T

end JointAnalysis.AN11.D04_06Spec
