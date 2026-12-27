import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.RegularDerivatives

open TopologicalSpace P102.U4 MeasureTheory
namespace JointAnalysis.AN07.Expected

def RepresentsDiagonalOperator {a : ℕ} {U : Opens (Space a)}
    (A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ U)
    (K : DistributionSpace ℂ (productOpen U U)) : Prop :=
  ∀ (f g : TestSpace ℂ U) (h : TestSpace ℂ (productOpen U U)),
    (∀ z, h z = f (splitCoords a a z).1 * g (splitCoords a a z).2) →
    A f g = K h

def UniqueDiagonalKernel {a : ℕ} {U : Opens (Space a)}
    (A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ U)
    (K : DistributionSpace ℂ (productOpen U U)) : Prop :=
  RepresentsDiagonalOperator A K ∧ ∀ L, RepresentsDiagonalOperator A L → L = K

def diagonalDistribution : Prop :=
  ∀ (a : ℕ) (U : Opens (Space a)),
  ∃ K : DistributionSpace ℂ (productOpen U U),
    (∀ h, K h = ∫ x in U, h ((splitCoords a a).symm (x,x))) ∧
    (∃ A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ U,
      Function.Injective A ∧ (∀ f g, A f g = ∫ x in U, f x * g x) ∧
      UniqueDiagonalKernel A K) ∧
    ∀ α : MultiIndex a, ∃ A : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ U,
      (∀ f g, A f g = ∫ x in U, multiPartial f α x * g x) ∧
      UniqueDiagonalKernel A
        (((-1 : ℂ) ^ α.card) • distributionPartial (productIndex α (0 : MultiIndex a)) K)

end JointAnalysis.AN07.Expected
