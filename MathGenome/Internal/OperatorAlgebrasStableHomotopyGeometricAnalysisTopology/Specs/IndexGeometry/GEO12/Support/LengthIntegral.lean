import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set

open scoped Manifold ContDiff
open MeasureTheory Set IndexGeometry.GEO12 IndexGeometry.GEO12.MetricVariation

namespace IndexGeometry.GEO12.Support.LengthIntegral

structure DensityBounds {M : Manifold} (h : RiemannianMetric M) (U : Set M)
    (b : ℝ) (F : M → ℝ → ℝ) (m : ℝ → ℝ) : Prop where
  pos : 0 < b
  opened : IsOpen U
  smooth : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun p : M × ℝ => F p.1 p.2) (U ×ˢ Icc 0 b)
  integrable : IntegrableOn m (Icc 0 b)
  bound : ∀ z ∈ U, ∀ r ∈ Icc 0 b, ∀ v : Tangent M z,
    |hess h (fun y => F y r) z v v| ≤ m r * h.g z v v

end IndexGeometry.GEO12.Support.LengthIntegral

namespace Specs.IndexGeometry.GEO12.Support.LengthIntegral
open _root_.IndexGeometry.GEO12.Support.LengthIntegral

def integralSupport : Prop :=
  ∀ {M : Manifold} {h : RiemannianMetric M} {U : Set M} {b : ℝ}
    {F : M → ℝ → ℝ} {m : ℝ → ℝ}, DensityBounds h U b F m →
    let f := fun z => (∫ r in Icc 0 b, F z r) / (2*b)
    ScalarOn M U f ∧ ∀ z ∈ U, ∀ v : Tangent M z,
      |hess h f z v v| ≤ ((∫ r in Icc 0 b, m r) / (2*b)) * h.g z v v

end Specs.IndexGeometry.GEO12.Support.LengthIntegral
