import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupportDistribution

open MeasureTheory IndexGeometry.GEO12.SupportDistribution

namespace Specs.IndexGeometry.GEO12.GeodesicStepIdentity

def finiteStep : Prop :=
  ∀ {m n : ℕ} (g : MetricField m n) (P : Flow m n) (u φ : Domain m n → ℝ)
    (K : Set (Domain m n)) (r : ℝ) (μ : Domain m n → Measure (V n))
    (V₀ : Domain m n → V n → V n),
  MeasurableSet K → r ≠ 0 →
  (∀ z ∈ K, IsProbabilityMeasure (μ z)) →
  (∀ z ∈ K, ∀ F, angular g z F = ∫ x, F (V₀ z x) ∂μ z) →
  IntegrableOn (fun z => u z * φ z * density g z) K →
  (∀ s : ℝ, s = r ∨ s = -r →
    (∀ z ∈ K,
      Integrable (fun x => u (z.1,(P z (V₀ z x) s).1)) (μ z) ∧
      Integrable (fun x => φ (z.1,(P z (V₀ z x) s).1)) (μ z) ∧
      Integrable (fun x => (u * φ) (z.1,(P z (V₀ z x) s).1)) (μ z)) ∧
    IntegrableOn (fun z => avg g P s (u * φ) z * density g z) K ∧
    IntegrableOn (fun z => u z * avg g P s φ z * density g z) K ∧
    IntegrableOn (fun z => φ z * avg g P s u z * density g z) K ∧
    (∫ z in K, avg g P s (u * φ) z * density g z) =
      (∫ z in K, u z * φ z * density g z) ∧
    (∫ z in K, u z * avg g P s φ z * density g z) =
      (∫ z in K, φ z * avg g P s u z * density g z)) →
  let J := fun s : ℝ => ∫ z in K, (n : ℝ) * angular g z (fun v =>
    (s⁻¹ * (u (z.1,(P z v s).1) - u z)) *
    (s⁻¹ * (φ (z.1,(P z v s).1) - φ z))) * density g z
  (∫ z in K, (n : ℝ) * angular g z (fun v =>
    (u (z.1,(P z v r).1) + u (z.1,(P z v (-r)).1) - 2 * u z) / r^2) *
    (φ z * density g z)) = -(J r + J (-r)) / 2

end Specs.IndexGeometry.GEO12.GeodesicStepIdentity
