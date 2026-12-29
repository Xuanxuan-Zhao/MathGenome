import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegralLimitData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GoodBallRestrictions

open MeasureTheory TopologicalSpace Metric Filter
open scoped ENNReal Topology
namespace A056.CheapBallFillings
open GoodBallRestrictions

def slicesSpec : Prop :=
  ∀ {N : ℕ} {m : ℤ}, 0 < m → ClosureInDegree N (m - 1) →
    ∀ (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m),
    CycleLimitData S T → ∀ (h : HasLocallyFiniteMass T) (x : E N),
      ∀ᵐ r ∂(volume : Measure ℝ), 0 < r →
        IsIntegralCurrent (currentBoundary (cut T h x r)) ∧
        ∃ d : ℝ, HasDerivAt (fun s => (currentMeasure T h (Subtype.val ⁻¹' ball x s)).toReal) d r ∧
          currentMass (currentBoundary (cut T h x r)) ≤ ENNReal.ofReal d

def fillingsSpec : Prop :=
  ∀ (N : ℕ) (m : ℤ), 0 < m → ∃ β : ℝ, 0 < β ∧
    (ClosureInDegree N (m - 1) →
    ∀ (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m),
    CycleLimitData S T → ∀ (h : HasLocallyFiniteMass T) (x : E N), x ∈ currentSupport T →
    let μ := currentMeasure T h
    limsup (fun r : ℝ => μ (Subtype.val ⁻¹' ball x r) / (ENNReal.ofReal r) ^ m.toNat)
      (𝓝[>] 0) < (ENNReal.ofReal β) ^ m.toNat →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ μ (Subtype.val ⁻¹' sphere x r) = 0 ∧
      IsIntegralCurrent (currentBoundary (cut T h x r)) ∧
      ∃ R : Current (⊤ : Opens (E N)) m, IsNormalCurrent R ∧
        currentSupport R ⊆ closedBall x r ∧ currentBoundary R = currentBoundary (cut T h x r) ∧
        currentMass R ≤ μ (Subtype.val ⁻¹' ball x r) / 2)

end A056.CheapBallFillings
