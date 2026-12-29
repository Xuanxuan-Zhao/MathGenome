import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryTangentExtraction

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace A056

/-- Only the lower tail of approximate continuity is needed. The lower density
represents the ordinary density almost everywhere by the density theorem. -/
def fullDensityTangentPlaneSpec : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
  ∀ (a : E N), a ∈ U → ∀ θ : ℝ≥0∞, 0 < θ → θ < ∞ → V.HasTheta a θ →
  ∀ ν, V.HasFirstVariation ν →
  (∃ A : ℝ≥0∞, A < ∞ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ν.variation (Subtype.val ⁻¹' ball a t) ≤ A * V.ballMass a t) →
  (∀ b : ℝ, 0 < b → ENNReal.ofReal b < θ →
    Tendsto (fun t => V.ambientWeight ({x | V.lowerTheta x < ENNReal.ofReal b} ∩
      ball a t) / V.ballMass a t) (𝓝[>] (0 : ℝ)) (𝓝 0)) →
  ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
  ∀ C : Varifold (univ : Set (E N)) m,
    VaguelyConverges atTop (fun i => (V.rescale a (r i) (hr i)).map
      (Prod.map (inclusion (subset_univ (η a (r i) '' U))) id)) C.val →
    ∃ P : G N m, C.val = θ • unitPlaneVarifold univ 0 P
end A056
