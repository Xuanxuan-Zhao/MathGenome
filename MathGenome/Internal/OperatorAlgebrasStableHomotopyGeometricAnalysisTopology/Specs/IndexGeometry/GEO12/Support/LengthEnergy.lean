import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionMinimum

noncomputable section
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength
namespace Specs.IndexGeometry.GEO12.Support.LengthEnergy

/-- The integral is the defining expression of ActionMinimum.rootEnergy. -/
def localEnergy : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M) (t : ℝ) (x : M),
    Closed M → IsFlow g (Ico 0 T) → RegularDomain T t₀ p t x →
    ∃ (J : Set ℝ) (U : Set M) (K : ℝ), IsOpen J ∧ t ∈ J ∧ IsOpen U ∧ x ∈ U ∧ 0 < K ∧
      ∀ u ∈ J, ∀ y ∈ U, RegularDomain T t₀ p u y →
        ∀ γ, Admissible g t₀ p u y γ → action g t₀ u γ = leastAction g t₀ p u y →
          let b := Real.sqrt (backwardTime t₀ u)
          let c := fun r : ℝ => γ (r^2)
          IntegrableOn (speedSq (g t₀) c (Icc 0 b)) (Icc 0 b) ∧
          (∫ r in Icc 0 b, speedSq (g t₀) c (Icc 0 b) r) ≤ K

end Specs.IndexGeometry.GEO12.Support.LengthEnergy
