import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_06

open P102.U4 TopologicalSpace Filter MeasureTheory Set
open scoped Topology ContDiff
namespace JointAnalysis.AN11.Expected

def IsPullbackLimit {d m : ℕ} {U : Opens (Space d)} {V : Opens (Space m)}
    (F : Space d → Space m) (u : DistributionSpace ℂ V) (w : DistributionSpace ℂ U) : Prop :=
  ∀ (φ : TestSpace ℂ U) (v : DistributionSpace ℂ (Ambient m)),
    IsCompact (relativeSupport v) → agreesNear u v (F '' tsupport φ) →
    ∀ ρ : WholeTests m ℂ, (∫ z, ρ z) = 1 →
    Tendsto (fun ε => ∫ x, localConvolution v (Mollification.scaledKernel ρ ε) (F x) * φ x)
      (𝓝[>] 0) (𝓝 (w φ))

def noncharacteristicPullback : Prop :=
  ∀ {d m : ℕ} {U : Opens (Space d)} {V : Opens (Space m)}
    (F : Space d → Space m) (u : DistributionSpace ℂ V),
    MapsTo F U V → ContDiffOn ℝ ∞ F U →
    (∀ x ∈ U, ∀ η, (F x, η) ∈ wavefrontSetValue u → (fderiv ℝ F x).adjoint η ≠ 0) →
    ∃ w : DistributionSpace ℂ U, IsPullbackLimit F u w ∧
      (∀ z, IsPullbackLimit F u z → z = w) ∧
      (∀ f : Space m → ℂ, ContDiffOn ℝ ∞ f V → u = regularDistribution V f →
        w = regularDistribution U (f ∘ F)) ∧
      ((∀ x ∈ U, Function.Surjective (fderiv ℝ F x)) →
        ∀ T : Submersion.Operator U V, Submersion.Extends U V F T → w = T u) ∧
      ∀ x ξ, (x, ξ) ∈ wavefrontSetValue w →
        ∃ η, (F x, η) ∈ wavefrontSetValue u ∧ (fderiv ℝ F x).adjoint η = ξ

end JointAnalysis.AN11.Expected
