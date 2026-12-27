import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TorusKernel

open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic
open JointAnalysis.AN07 JointAnalysis.AN07.TorusProductSpec

namespace JointAnalysis.AN11.D04_01.Spec

def Euclidean : Prop :=
  ∀ (a b : ℕ),
  ∀ (U : Opens (Space a)) (V : Opens (Space b)),
    (∀ B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ,
      ((∀ g, Continuous fun f => B f g) ∧ (∀ f, Continuous (B f))) ↔
      ∃! K : DistributionSpace ℂ (productOpen U V), Expected.Represents (fun f g => B f g) K) ∧
    (∀ A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V,
      ∃! K : DistributionSpace ℂ (productOpen U V), Expected.Represents (fun f g => A f g) K) ∧
    (∀ K : DistributionSpace ℂ (productOpen U V),
      ∃! A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V, Expected.Represents (fun f g => A f g) K)

def Forms : Prop :=
  ∀ (a b : ℕ),
    ∀ B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ,
    let sep := (∀ g, Continuous (fun f => B f g)) ∧ (∀ f, Continuous (B f))
    (sep ↔ ∃! U : TorusDistribution ℂ (a+b), ∀ f g, B f g = U (tensor f g)) ∧
    (sep ↔ ∃! A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b), ∀ f g, B f g = A f g)

def Operators : Prop :=
  ∀ (a b : ℕ),
    (∀ A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b),
      ∃! U : TorusDistribution ℂ (a+b), ∀ f g, A f g = U (tensor f g)) ∧
    (∀ U : TorusDistribution ℂ (a+b),
      ∃! A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b),
        ∀ f g, A f g = U (tensor f g))

end JointAnalysis.AN11.D04_01.Spec
