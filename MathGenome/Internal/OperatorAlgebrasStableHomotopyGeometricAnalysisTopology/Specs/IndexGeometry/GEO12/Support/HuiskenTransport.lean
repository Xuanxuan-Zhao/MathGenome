import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
namespace IndexGeometry.GEO12.HuiskenTransport
variable {M : Manifold} {m : ℕ}

def weightedIntegral (P : ChartPartition M) (f : M → Ambient m)
    (x₀ : Ambient m) (t₀ t : ℝ) (u : M → ℝ) :=
  Integration.chartSum P fun a x => u x * huiskenKernel x₀ t₀ t (f x) *
    Real.sqrt (inducedGram f x (chartFrame a x)).det

def weightedArea (F : ℝ → M → Ambient m) (x₀ : Ambient m) (t₀ : ℝ) (x : M)
    (b : Frame M x) (s : ℝ) :=
  huiskenKernel x₀ t₀ s (F s x) * Real.sqrt (inducedGram (F s) x b).det

def Transport : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m},
  closedMCF I F → ∀ (P : ChartPartition M) (x₀ : Ambient m) (t₀ t : ℝ),
  t ∈ I → t < t₀ → ∀ R : M → ℝ,
  (∀ x (b : Frame M x), HasDerivWithinAt (weightedArea F x₀ t₀ x b)
    (R x * weightedArea F x₀ t₀ x b t) I t) →
  HasDerivWithinAt (gaussianMass P F x₀ t₀) (weightedIntegral P (F t) x₀ t₀ t R) I t


end IndexGeometry.GEO12.HuiskenTransport
