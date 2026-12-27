import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_01
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open P102.U4 MeasureTheory Set
namespace JointAnalysis.AN11.C02_07
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

def half (n : ℕ) : Set (Space (n+1)) := {x | 0 ≤ x 0}

def extend (f : Space (n+1) → 𝕜) : Space (n+1) → 𝕜 :=
  {x : Space (n+1) | 0 < x 0}.indicator f

def normal (f : Space (n+1) → 𝕜) (x : Space (n+1)) : 𝕜 :=
  fderivWithin ℝ f (half n) x (coordinateVector (n+1) 0)

def point (t : ℝ) (y : Fin n → ℝ) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons t y)

def Expected.jump : Prop :=
  ∀ (n : ℕ) (𝕜 : Type) [RCLike 𝕜] (f : Space (n+1) → 𝕜),
    ContDiffOn ℝ 1 f (half n) →
    ∀ φ : TestSpace 𝕜 (⊤ : TopologicalSpace.Opens (Space (n+1))),
    distributionPartial {0} (regularDistribution ⊤ (extend f)) φ =
      regularDistribution ⊤ (extend (normal f)) φ +
      ∫ y : Fin n → ℝ, f (point 0 y) * φ (point 0 y)

def Expected.step : Prop :=
  ∀ (n : ℕ) (𝕜 : Type) [RCLike 𝕜]
    (φ : TestSpace 𝕜 (⊤ : TopologicalSpace.Opens (Space (n+1)))),
    distributionPartial {0} (regularDistribution ⊤
      (extend (fun _ : Space (n+1) => (1 : 𝕜)))) φ =
      ∫ y : Fin n → ℝ, φ (point 0 y)
end JointAnalysis.AN11.C02_07
