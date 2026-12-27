import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorOperators
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_03

noncomputable section
open scoped TensorProduct
open TopologicalSpace P102.U4 ExpandedFA.P1
open JointAnalysis.AN07 Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.TestTensorSpec
open VectorOperatorsSpec
universe u

section
variable (A B : Type) [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]

def admissible (p : Seminorm ℂ (A ⊗[ℂ] B)) : Prop :=
  (∀ y : B, Continuous (fun x : A => p (x ⊗ₜ[ℂ] y))) ∧
  (∀ x : A, Continuous (fun y : B => p (x ⊗ₜ[ℂ] y)))

def family (p : {p // admissible A B p}) := p.val

def iotaTopology : TopologicalSpace (A ⊗[ℂ] B) :=
  (SeminormFamily.moduleFilterBasis (family A B)).topology

def piTopology : TopologicalSpace (A ⊗[ℂ] B) :=
  TensorTopologySpec.topology true ℂ A B

variable {A B}
def condition (joint : Bool) {G : Type*} [AddCommGroup G] [Module ℂ G]
    [TopologicalSpace G] (b : A →ₗ[ℂ] B →ₗ[ℂ] G) : Prop :=
  if joint then Continuous (fun z : A × B => b z.1 z.2) else Separate b

variable [Module ℝ A] [IsScalarTower ℝ ℂ A]
def tensorLaw (joint : Bool) (t : TopologicalSpace (A ⊗[ℂ] B)) : Prop :=
  letI := t
  LCS ℂ (A ⊗[ℂ] B) ∧ condition joint (TensorProduct.mk ℂ A B) ∧
  (∀ (s : TopologicalSpace (A ⊗[ℂ] B)), (letI := s
     T2Space (A ⊗[ℂ] B) ∧ LCS ℂ (A ⊗[ℂ] B) ∧ condition joint (TensorProduct.mk ℂ A B)) →
     t ≤ s) ∧
  ∀ {G : Type u} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
    [TopologicalSpace G] [T2Space G], LCS ℂ G → ∀ b : A →ₗ[ℂ] B →ₗ[ℂ] G,
    condition joint b ↔ Continuous (TensorProduct.lift b)
end

def compact : Prop :=
  ∀ {a b : ℕ} (X : Opens (Space a)) (Y : Opens (Space b)),
    letI := iotaTopology (TestSpace ℂ X) (TestSpace ℂ Y)
    tensorLaw.{u} false (iotaTopology (TestSpace ℂ X) (TestSpace ℂ Y)) ∧
    T2Space (TestSpace ℂ X ⊗[ℂ] TestSpace ℂ Y) ∧
    ∃ T : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] TestSpace ℂ (productOpen X Y),
      (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
      Separate T ∧ Continuous (TensorProduct.lift T) ∧ Function.Injective (TensorProduct.lift T)

def schwartz : Prop :=
  ∀ a b : ℕ,
    letI := piTopology (SpaceValue a) (SpaceValue b)
    tensorLaw.{u} true (piTopology (SpaceValue a) (SpaceValue b)) ∧
    T2Space (SpaceValue a ⊗[ℂ] SpaceValue b) ∧
    ∃ T : SpaceValue a →ₗ[ℂ] SpaceValue b →ₗ[ℂ] SpaceValue (a+b),
      (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
      Continuous (fun z : SpaceValue a × SpaceValue b => T z.1 z.2) ∧
      Continuous (TensorProduct.lift T) ∧ Function.Injective (TensorProduct.lift T)

end JointAnalysis.AN11.TestTensorSpec
