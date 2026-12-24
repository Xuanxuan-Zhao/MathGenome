import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Set Filter
open scoped Topology

namespace YeChenII.RtGrowthSpec

/-- Exponential rescaling of a displacement with an unbounded normalization
(paper.tex, proof of Lemma 10.2, through the smallness of the rescaled step). -/
def exponentialRescaling_type : Prop :=
  ∀ (domains : ℕ → Set ℂ) (g : ℕ → ℂ → ℂ) (θ : ℕ → ℝ),
    (∀ᶠ n in atTop, IsOpen (domains n) ∧ DiskSpec.HolomorphicOn (domains n) (g n)) →
    LimitSpec.TendstoLocallyUniformlyOn atTop dist domains g univ (fun _ => 0) →
    (∀ᶠ n in atTop, 0 < θ n) → Tendsto θ atTop (𝓝 0) →
    let boundedOn := fun U : Set ℂ =>
      ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ,
        ∀ᶠ n in atTop, ∀ z ∈ K, ‖g n z / (θ n : ℂ)‖ ≤ C
    (∃ a : ℂ, ∃ r > 0, boundedOn (Metric.ball a r)) →
    ¬ boundedOn univ →
    ∃ (R : ℝ) (φ : ℕ → ℕ) (z b : ℕ → ℂ),
      0 < R ∧ StrictMono φ ∧
      (∀ n, z n ∈ domains (φ n) ∧ 0 < ‖z n‖ ∧ ‖z n‖ < R ∧
        g (φ n) (z n) ≠ 0 ∧
        b n = (((R - ‖z n‖)^2 : ℝ) : ℂ) * (z n / (‖z n‖ : ℂ))) ∧
      Tendsto (fun n => ‖z n‖) atTop (𝓝 R) ∧
      LimitSpec.TendstoLocallyUniformlyOn atTop dist
        (fun n => (fun u => z n + b n * u) ⁻¹' domains (φ n))
        (fun n u => g (φ n) (z n + b n * u) / g (φ n) (z n)) univ Complex.exp ∧
      Tendsto (fun n => ‖g (φ n) (z n) / b n‖) atTop (𝓝 0)

end YeChenII.RtGrowthSpec
