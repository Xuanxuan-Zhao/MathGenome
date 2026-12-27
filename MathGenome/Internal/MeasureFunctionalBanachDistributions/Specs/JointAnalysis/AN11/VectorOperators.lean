import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

open TopologicalSpace P102.U4 JointAnalysis.AN07
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.VectorOperatorsSpec
universe u

variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
  [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
  [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]

def Separate {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (b : A →ₗ[ℂ] B →ₗ[ℂ] E) : Prop :=
  (∀ g, Continuous (fun f => b f g)) ∧ (∀ f, Continuous (b f))

def Evaluations (T : A →ₗ[ℂ] B →ₗ[ℂ] C) : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E]
    (K : C →L[ℂ] E), ∃ b : A →ₗ[ℂ] B →ₗ[ℂ] E,
      Separate b ∧ ∀ f g, b f g = K (T f g)

def Operators (A B : Type) [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E]
    (b : A →ₗ[ℂ] B →ₗ[ℂ] E), Separate b ↔
      ∃ L : A →L[ℂ] (B →L[ℂ] E), ∀ f g, L f g = b f g

def compactTensor : Prop :=
  ∀ {a b : ℕ} (X : Opens (Space a)) (Y : Opens (Space b)),
    ∃ T : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] TestSpace ℂ (productOpen X Y),
      (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
      Separate T ∧ Evaluations.{u} T

def schwartzTensor : Prop :=
  ∀ a b : ℕ, ∃ T : SpaceValue a →ₗ[ℂ] SpaceValue b →ₗ[ℂ] SpaceValue (a+b),
    (∀ f g z, T f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2) ∧
    Continuous (fun p : SpaceValue a × SpaceValue b => T p.1 p.2) ∧ Evaluations.{u} T

def compactOperators : Prop :=
  ∀ {a b : ℕ} (X : Opens (Space a)) (Y : Opens (Space b)),
    Operators.{u} (TestSpace ℂ X) (TestSpace ℂ Y)

def schwartzOperators : Prop :=
  ∀ a b : ℕ, Operators.{u} (SpaceValue a) (SpaceValue b)

end JointAnalysis.AN11.VectorOperatorsSpec
