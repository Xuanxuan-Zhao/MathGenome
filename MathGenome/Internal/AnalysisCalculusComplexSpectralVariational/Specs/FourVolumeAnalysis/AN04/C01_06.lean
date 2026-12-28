import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.HolomorphicLimits
import Mathlib.Topology.MetricSpace.Thickening

namespace Specs.FourVolumeAnalysis.AN04.C01_06
open _root_.D12Complex Metric Filter

/-- The closed distance neighborhood is taken in the ambient complex plane. -/
def compactCauchyBound_type : Prop :=
  ∀ (Ω K : Set ℂ) (δ : ℝ) (f : ℂ → ℂ), K.Nonempty → IsCompact K →
    0 < δ → cthickening δ K ⊆ Ω → HolomorphicOn Ω f →
    ∀ n : ℕ, sSup ((fun a => ‖iteratedDeriv n f a‖) '' K) ≤
      (n.factorial : ℝ) / δ ^ n * sSup ((fun z => ‖f z‖) '' cthickening δ K)

def holomorphicLimit_type : Prop :=
  ∀ (Ω : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), IsOpen Ω →
    (∀ j, HolomorphicOn Ω (F j)) → TendstoLocallyUniformlyOn F f atTop Ω →
    HolomorphicOn Ω f ∧ ∀ n : ℕ,
      TendstoLocallyUniformlyOn (fun j => iteratedDeriv n (F j)) (iteratedDeriv n f) atTop Ω

end Specs.FourVolumeAnalysis.AN04.C01_06
