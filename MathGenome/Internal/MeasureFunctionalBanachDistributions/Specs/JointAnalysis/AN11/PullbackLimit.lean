import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_02

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
namespace JointAnalysis.AN11.Expected
variable {d m : ℕ} {X : Opens (Space d)} {V : Opens (Space m)}

def pullbackIntegrand (F : Space d → Space m) (u : DistributionSpace ℂ V)
    (a : TestSpace ℂ V) (φ : TestSpace ℂ X) (η : Space m) :=
  localizedFourierValue u a η *
    ∫ x, Complex.exp (2 * Real.pi * Complex.I * ↑⟪F x, η⟫) * φ x

def agreesNear (u : DistributionSpace ℂ V) (v : DistributionSpace ℂ (Ambient m))
    (S : Set (Space m)) : Prop :=
  ∃ W : Opens (Space m), S ⊆ W ∧ W ≤ V ∧
    ∀ ψ : WholeTests m ℂ, tsupport ψ ⊆ W →
      ∀ θ : TestSpace ℂ V, (∀ x, θ x = ψ x) → v ψ = u θ

def pullbackLimit : Prop :=
  ∀ {d m : ℕ} {X : Opens (Space d)} {V : Opens (Space m)}
    (F : Space d → Space m) (u : DistributionSpace ℂ V)
    (a : TestSpace ℂ V) (φ : TestSpace ℂ X), ContDiffOn ℝ ∞ F X →
    (∀ y ∈ F '' tsupport φ, ∀ᶠ z in 𝓝 y, a z = 1) →
    Integrable (pullbackIntegrand F u a φ) →
    ∀ v : DistributionSpace ℂ (Ambient m), IsCompact (relativeSupport v) →
    agreesNear u v (F '' tsupport φ) →
    ∀ ρ : WholeTests m ℂ, (∫ z, ρ z) = 1 →
    Tendsto (fun ε => ∫ x, localConvolution v (Mollification.scaledKernel ρ ε) (F x) * φ x)
      (𝓝[>] 0) (𝓝 (∫ η, pullbackIntegrand F u a φ η))

def pullbackOverlap : Prop :=
  ∀ {d m : ℕ} {X : Opens (Space d)} {V : Opens (Space m)}
    (F : Space d → Space m) (u : DistributionSpace ℂ V)
    (a b : TestSpace ℂ V) (φ : TestSpace ℂ X), ContDiffOn ℝ ∞ F X →
    (∀ y ∈ F '' tsupport φ, ∀ᶠ z in 𝓝 y, a z = 1) →
    (∀ y ∈ F '' tsupport φ, ∀ᶠ z in 𝓝 y, b z = 1) →
    Integrable (pullbackIntegrand F u a φ) → Integrable (pullbackIntegrand F u b φ) →
    (∫ η, pullbackIntegrand F u a φ η) = ∫ η, pullbackIntegrand F u b φ η

end JointAnalysis.AN11.Expected
