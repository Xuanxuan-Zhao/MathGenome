import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchApproach

open Filter Set

namespace Specs.YeChenExp.MMatchPair

open Base (unitDisk)
open Limits (freeFilter)
open MImages (sourceImage)

/-- The matching pair in §17.2, before taking either inverse composition.
The two variable lags converge on one source neighborhood along the
original free ultrafilter. -/
def source_matching_pair_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ (G₀ : ℂ → ℂ) (a b : ℕ → ℕ) (ρ : ℝ) (u : ℂ),
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
        (freeFilter U) unitDisk ∧
      G₀ 0 = w ∧
      (∀ᶠ n in freeFilter U, a n < b n ∧ b n < H.q n) ∧
      0 < ρ ∧ ρ < 1 ∧ ‖u‖ = 1 ∧
      let D := Metric.ball (0 : ℂ) ρ
      let G := fun z => G₀ (u * z)
      D12Complex.HolomorphicOn D G ∧ InjOn G D ∧ G 0 = w ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (a n)) G
        (freeFilter U) D ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (b n)) G
        (freeFilter U) D

end Specs.YeChenExp.MMatchPair
