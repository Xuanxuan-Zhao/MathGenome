import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch23.MeromorphicGreatPicard

open D12Complex Set
open scoped Topology

namespace Specs.FourVolumeAnalysis.AN04.D03_02

def holomorphic : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ), EssentialSingularityAt f a →
    (finitePreimageValues f a).encard ≤ 1 ∧
    ∀ v ∉ finitePreimageValues f a, ∀ U ∈ 𝓝[≠] a,
      {z | z ∈ U ∧ z ≠ a ∧ f z = v}.Infinite

def sphere : Prop :=
  ∀ (f : ℂ → RiemannSphere) (a : ℂ) (R : ℝ), 0 < R →
    PlaneSphereHolomorphicOn (puncturedDisk a R) f →
    ¬ SpherePunctureExtensionAt f a →
    (finitePreimageValues f a).encard ≤ 2 ∧
    ∀ v ∉ finitePreimageValues f a, ∀ U ∈ 𝓝[≠] a,
      {z | z ∈ U ∧ z ≠ a ∧ f z = v}.Infinite

def meromorphic : Prop :=
  ∀ (f : ℂ → RiemannSphere) (a : ℂ) (R : ℝ), 0 < R →
    ScalarMeromorphicOn (puncturedDisk a R) f →
    ¬ SpherePunctureExtensionAt f a →
    (finitePreimageValues f a).encard ≤ 2 ∧
    ∀ v ∉ finitePreimageValues f a, ∀ U ∈ 𝓝[≠] a,
      {z | z ∈ U ∧ z ≠ a ∧ f z = v}.Infinite

end Specs.FourVolumeAnalysis.AN04.D03_02
