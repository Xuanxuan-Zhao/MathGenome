import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

noncomputable section
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength
namespace Specs.IndexGeometry.GEO12.LengthGrowth

/-- Fixed endpoints in a common component, including cut pairs. -/
def distanceDecrease : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    ∃ A : ℝ, 0 < A ∧ ∀ p x : M, x ∈ connectedComponent p →
      let d := fun s => (distance (g s) p x).toReal
      (∀ s ∈ Ico 0 T, distance (g s) p x ≠ ⊤) ∧
      (∀ b ∈ Ico 0 T, ∃ K, LipschitzOnWith K d (Icc 0 b)) ∧
      (∀ s ∈ Ioo 0 T, DifferentiableAt ℝ d s →
        -A / Real.sqrt (T - s) ≤ deriv d s) ∧
      ∀ᵐ s ∂volume.restrict (Ico 0 T), DifferentiableAt ℝ d s ∧
        -A / Real.sqrt (T - s) ≤ deriv d s

/-- Uniform in both times and both points on a common component. -/
def quadraticBounds : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (t₀ : ℝ) (p : M) (t : ℝ) (x : M),
      RegularDomain T t₀ p t x →
      let q := (distance (g t) p x).toReal ^ 2 / backwardTime t₀ t
      c * q - B ≤ ordinary g t₀ p t x ∧ ordinary g t₀ p t x ≤ B * (1 + q)

end Specs.IndexGeometry.GEO12.LengthGrowth
