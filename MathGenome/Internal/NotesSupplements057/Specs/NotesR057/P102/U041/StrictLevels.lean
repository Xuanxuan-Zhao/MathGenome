import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZWeakExtension

/-! R057-P1-02-041. Strict superlevel estimates for the weak extension. -/
open MeasureTheory Filter Set P102.U2.CZWeak
open scoped Topology

namespace Specs.P102.U2.CZWeak

def strictLevel_le_of_tendsto_ae : Prop :=
  ∀ {d : ℕ} (u : ℕ → Classes d) (h : Classes d)
    (b : ℕ → ℝ) (B t : ℝ), 0 < t → (∀ n, 0 ≤ b n) → 0 ≤ B →
    Tendsto b atTop (𝓝 B) →
    (∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (h x))) →
    (∀ n, volume {x | t < ‖u n x‖} ≤ ENNReal.ofReal (b n)) →
    volume {x | t < ‖h x‖} ≤ ENNReal.ofReal B

def strictLevel_le_of_tendstoInMeasure : Prop :=
  ∀ {d : ℕ} (u : ℕ → Classes d) (h : Classes d)
    (b : ℕ → ℝ) (B t : ℝ), 0 < t → (∀ n, 0 ≤ b n) → 0 ≤ B →
    Tendsto b atTop (𝓝 B) →
    (TendstoInMeasure volume (fun n => (u n : Point d → ℂ)) atTop h) →
    (∀ n, volume {x | t < ‖u n x‖} ≤ ENNReal.ofReal (b n)) →
    volume {x | t < ‖h x‖} ≤ ENNReal.ofReal B

end Specs.P102.U2.CZWeak
