import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorOperators
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTorus

open TopologicalSpace P102.U4 JointAnalysis.AN07 ExpandedFA.PartIV.Periodic
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.D04_04Spec
open VectorOperatorsSpec
universe u

/-- The inner continuous linear map space has the strong (bounded convergence)
topology. The first test is always the argument of the operator. -/
def Correspondence {A B C : Type} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    (T : A → B → C) (E : Type u) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] : Prop :=
  (∀ b : A →ₗ[ℂ] B →ₗ[ℂ] E,
    (Separate b ↔ ∃! K : C →L[ℂ] E, ∀ f g, K (T f g) = b f g) ∧
    (Separate b ↔ ∃! L : A →L[ℂ] B →L[ℂ] E, ∀ f g, L f g = b f g)) ∧
  (∀ K : C →L[ℂ] E, ∃! L : A →L[ℂ] B →L[ℂ] E, ∀ f g, L f g = K (T f g)) ∧
  (∀ L : A →L[ℂ] B →L[ℂ] E, ∃! K : C →L[ℂ] E, ∀ f g, K (T f g) = L f g)

def kernels : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [T2Space E] [LocallyConvexSpace ℝ E] [CompleteSpace E] (a b : ℕ),
    (∀ (X : Opens (Space a)) (Y : Opens (Space b)),
      ∃ T : TestSpace ℂ X → TestSpace ℂ Y → TestSpace ℂ (productOpen X Y),
        (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
        Correspondence T E) ∧
    (∃ T : SpaceValue a → SpaceValue b → SpaceValue (a+b),
      (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
      Correspondence T E) ∧
    Correspondence (@TorusProductSpec.tensor a b) E

end JointAnalysis.AN11.D04_04Spec
