import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_04

open P102.U4 TopologicalSpace Filter MeasureTheory Set
open scoped Topology
namespace JointAnalysis.AN11.Expected
variable {d : ℕ} {U : Opens (Space d)}

def ProductLimit (u v w : DistributionSpace ℂ U) : Prop :=
  ∀ (ρ : WholeTests d ℂ), (∫ x, ρ x) = 1 → ∀ φ : TestSpace ℂ U,
    Tendsto (fun ε => ∫ x, localConvolution u (Mollification.scaledKernel ρ ε) x *
      localConvolution v (Mollification.scaledKernel ρ ε) x * φ x) (𝓝[>] 0) (𝓝 (w φ))

/-- The product graph is symmetric. On every open region the first input
may be replaced by a linear combination and the second by any locally
equal distribution, whenever the three products are defined. -/
def hormanderProduct : Prop :=
  ∀ {d : ℕ} {U : Opens (Space d)},
  (∀ u v : DistributionSpace ℂ U,
    (∀ x ξ, (x,ξ) ∈ wavefrontSetValue u → (x,-ξ) ∉ wavefrontSetValue v) →
    ∃ w, ProductLimit u v w ∧
      (∀ z, ProductLimit u v z → z = w) ∧
      relativeSupport w ⊆ relativeSupport u ∩ relativeSupport v ∧
      ∀ x ζ, (x,ζ) ∈ wavefrontSetValue w → ζ ≠ 0 ∧
        ∃ ξ η, (x,ξ) ∈ wavefrontSetZeroValue u ∧
          (x,η) ∈ wavefrontSetZeroValue v ∧ ξ + η = ζ) ∧
  (∀ u v w z : DistributionSpace ℂ U, ProductLimit u v w → ProductLimit u v z → z = w) ∧
  (∀ u v w : DistributionSpace ℂ U, ProductLimit u v w →
    ∀ (V : Opens (Space d)) (i : V ≤ U),
      ProductLimit (restrictDistribution i u) (restrictDistribution i v) (restrictDistribution i w)) ∧
  (∀ u v w : DistributionSpace ℂ U, ProductLimit u v w → ProductLimit v u w) ∧
  (∀ u v w : DistributionSpace ℂ U, ProductLimit u v w →
    ∀ f : SmoothCoefficient ℂ U, u = regularDistribution U f.val →
      ∀ φ, w φ = v (coefficientTestProduct f φ)) ∧
  ∀ (u v w p q r s t z : DistributionSpace ℂ U), ProductLimit u v w →
    ProductLimit p q r → ProductLimit s t z →
    ∀ (A : Set (Space d)), IsOpen A → A ⊆ U → ∀ a b : ℂ,
    (∀ φ : TestSpace ℂ U, tsupport φ ⊆ A →
      s φ = a * u φ + b * p φ ∧ t φ = v φ ∧ q φ = v φ) →
    ∀ φ : TestSpace ℂ U, tsupport φ ⊆ A → z φ = a * w φ + b * r φ

end JointAnalysis.AN11.Expected
