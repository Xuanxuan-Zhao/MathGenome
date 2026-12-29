import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ProjectedMultiplicity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData

open MeasureTheory Filter Topology Metric
namespace A056.Projected

def planeMultiplicityIntegerSpec : Prop :=
  ∀ {N m : ℕ} {U : ℕ → Set (E N)}, 1 ≤ m →
    ∀ (W : ∀ i, Varifold (U i) m), (∀ i, (W i).IsIntegral) →
    (∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) →
    ∀ (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P) (b : ℝ), 0 ≤ b →
    VaguelyConverges atTop (fun i => ambient (W i))
      (ENNReal.ofReal b • volume.map (fun x : E m => ((e x : E N), P))) →
    ∀ σ : ∀ i, Measure (U i), (∀ i, (W i).HasFirstVariationNorm (σ i)) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i => σ i (Subtype.val ⁻¹' ball 0 R)) atTop (𝓝 0)) →
    ∃ z : ℤ, b = z

end A056.Projected
