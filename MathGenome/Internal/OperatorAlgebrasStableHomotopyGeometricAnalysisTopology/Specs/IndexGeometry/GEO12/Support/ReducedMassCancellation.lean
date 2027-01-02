import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLimit

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLimit
namespace Specs.IndexGeometry.GEO12.ReducedMassCancellation
local instance (M : Manifold) : MeasurableSpace M := borel M

def cancellation : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (V : ∀ t, Volume (g t))
    (f : ℝ → M → ℝ) (m : ℝ),
  let v := fun t => density (-t) (f t)
  (∀ t < 0, (∀ x, 0 ≤ v t x) ∧ Integrable (v t) (V t).measure.μ ∧
    massAt (V t) (-t) (f t) = m) →
  ∀ a b C : ℝ, a < b → b < 0 → (∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ C) →
  ∀ η : ℝ → ℝ, (∀ t, 0 ≤ η t) → ContDiff ℝ 1 η → tsupport η ⊆ Icc a b →
  ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
  ∀ P c : ℕ → ℝ → ℝ, (∀ k, Continuous (P k) ∧ Continuous (c k)) →
  (∀ k, ∀ r ∈ Icc 0 (ε k), P k r = 0 ∧ c k r = 0) →
  (∀ k, ∀ r ≥ 0, 0 ≤ P k r ∧ P k r ≤ r * c k r ∧ r * c k r ≤ r ∧
    r - P k r ≤ 2 * ε k) →
  ∀ H : ℕ → ℝ → ℝ, (∀ k, IntegrableOn (H k) (Iio 0)) →
  (∀ k, ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)),
    ∃ (S : Finset M) (ρ : S → M → ℝ), (∀ i, ContMDiff M.model 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ x, t ∈ Icc a b → ε k ≤ v t x →
        (∑ i, ρ i x) = 1 ∧ ∀ w : Tangent M x, (∑ i, d (ρ i) x w) = 0) ∧
      let F := (fun i (x : M) =>
        let r := v t x;
        -P k r * deriv η t * ρ i x +
          scalar (g t) x * (P k r - r * c k r) * (η t * ρ i x) -
          c k r * (η t * d (ρ i) x (gradient (g t) (v t) x)))
      (∀ i, Integrable (F i) (V t).measure.μ) ∧
        H k t = ∑ i, ∫ x, F i x ∂(V t).measure.μ) →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (∫ t in Iio 0, H k t) ≤ δ
end Specs.IndexGeometry.GEO12.ReducedMassCancellation
