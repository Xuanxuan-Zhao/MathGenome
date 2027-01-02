import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphPeak

noncomputable section
open Metric
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.GraphCoordinates
open Geometry GraphPeak

def coordinates : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ h : RiemannianMetric N,
  ∃ (ρ B : ℝ) (C : ℕ → ℝ), 0 < ρ ∧ 0 ≤ B ∧
  ∀ (s : Sheet h) (p : s.S) (L : ℝ), 1 ≤ L →
  ∃ (T : Space ≃ₗ[ℝ] Tangent N (s.f p)) (e : OpenPartialHomeomorph Space N)
    (W : Space → (Space →L[ℝ] Space →L[ℝ] ℝ) × (Space →L[ℝ] Space →L[ℝ] Space)),
    (∀ v w, h.g (s.f p) (T v) (T w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2) ∧
    (∀ v : Plane, ∃ w, mfderiv s.S.model N.model s.f p w = T (v,0)) ∧
    ball 0 ρ ⊆ e.source ∧ e 0 = s.f p ∧
    (∀ z ∈ ball 0 ρ, expGraph h (s.f p) (L⁻¹ • T z) (e z)) ∧
    ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 ρ) ∧
    ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' ball 0 ρ) ∧
    (∀ v, (mfderiv s.S.model 𝓘(ℝ, Space) (e.symm ∘ s.f) p v : Space).2 = 0) ∧
    (∀ v w, ∀ k : ℕ, ∀ z ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (scaledMetric h L e v w) z‖ ≤ C k * ‖v‖ * ‖w‖) ∧
    ContDiffOn ℝ ∞ W (ball 0 ρ) ∧
    (∀ k : ℕ, ∀ t ∈ ball 0 ρ, ‖iteratedFDeriv ℝ k W t‖ ≤ C k) ∧
    (∀ t ∈ ball 0 ρ,
      let J := mfderiv 𝓘(ℝ, Space) N.model e t
      (∀ v w, (W t).1 v w = scaledMetric h L e v w t) ∧
      (∀ (l : Space →L[ℝ] ℝ) (v w : Space), l ((W t).2 v w) =
        h.g (e t) (J w) (leviCivita h (gradient h (l ∘ e.symm)) (e t) (J v))) ∧
      (∀ v, ‖v‖^2 ≤ 4 * (W t).1 v v) ∧ (∀ v, (W t).1 v v ≤ 4 * ‖v‖^2)) ∧
    ∀ y ∈ e '' ball 0 ρ, ∀ m : Plane →L[ℝ] ℝ, ‖m‖ ≤ 1/10 →
      let φ := fun x => (e.symm x).2 - m (e.symm x).1
      let speed := fun v => Real.sqrt (h.g y v v)
      (∀ v, ‖d φ y v‖ ≤ B * (L * speed v)) ∧
      (∀ v w, ‖h.g y w (leviCivita h (gradient h φ) y v)‖ ≤
        B * (L * speed v) * (L * speed w))

end IndexGeometry.GEO12.GraphCoordinates
