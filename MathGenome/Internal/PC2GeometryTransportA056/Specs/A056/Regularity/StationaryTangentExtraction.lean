import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldRescaling

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace A056
def stationaryTangentExtractionSpec : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
  ∀ (a : E N), a ∈ U → ∀ θ : ℝ≥0∞, 0 < θ → θ < ∞ → V.HasTheta a θ →
  ∀ ν, V.HasFirstVariation ν →
  (∃ A : ℝ≥0∞, A < ∞ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ν.variation (Subtype.val ⁻¹' ball a t) ≤ A * V.ballMass a t) →
  ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
  let D := fun i => η a (r i) '' U
  (∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i) ∧
  ∃ (B : ∀ i, Varifold (D i) m) (τ : ∀ i, LocalVectorMeasure (D i) (E N)),
    (∀ i, (B i).val = V.rescale a (r i) (hr i) ∧ (B i).HasFirstVariation (τ i)) ∧
    (∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0)) ∧
    ∃ (φ : ℕ → ℕ) (C : Varifold (univ : Set (E N)) m), StrictMono φ ∧
      VaguelyConverges atTop (fun i => (B (φ i)).val.map
        (Prod.map (inclusion (subset_univ (D (φ i)))) id)) C.val ∧
      C.Stationary ∧ ∀ R : ℝ, 0 < R →
        C.ballMass 0 R = θ * ω m * ENNReal.ofReal R ^ m
end A056
