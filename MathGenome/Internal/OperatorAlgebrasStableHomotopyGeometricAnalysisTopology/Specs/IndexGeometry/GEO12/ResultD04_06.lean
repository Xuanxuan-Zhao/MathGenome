import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow

namespace IndexGeometry.GEO12.Huisken
variable {M : Manifold} {m : ℕ}

/-- Orthogonal projection onto the normal line, using the same choice as meanVector. -/
def perp (f : M → Ambient m) (x : M) (y : Ambient m) : Ambient m := by
  classical
  exact if h : ∃ n, unitNormal f x n then ⟪y, h.choose⟫_ℝ • h.choose else 0

def defect (f : M → Ambient m) (x₀ : Ambient m) (τ : ℝ) (x : M) :=
  meanVector f x + (2 * τ)⁻¹ • perp f x (f x - x₀)

def dissipation (P : Geometry.ChartPartition M) (f : M → Ambient m)
    (x₀ : Ambient m) (t₀ t : ℝ) : ℝ :=
  Integration.chartSum P fun a x =>
    ‖defect f x₀ (t₀ - t) x‖ ^ 2 * huiskenKernel x₀ t₀ t (f x) *
      Real.sqrt (inducedGram f x (Geometry.chartFrame a x)).det

end IndexGeometry.GEO12.Huisken

namespace Specs.IndexGeometry.GEO12
def huiskenMonotonicity : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m},
    closedMCF I F → ∀ (P : Geometry.ChartPartition M) (x₀ : Ambient m) (t₀ t : ℝ),
    t ∈ I → t < t₀ → HasDerivWithinAt (gaussianMass P F x₀ t₀)
      (-Huisken.dissipation P (F t) x₀ t₀ t) I t
end Specs.IndexGeometry.GEO12
