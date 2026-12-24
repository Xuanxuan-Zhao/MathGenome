import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MImageField

open Base (unitDisk UnivalentOn)
open Limits (freeFilter)
open MImages MRegular

/-- The normalization and image-field conclusions in the opening of the
proof of Proposition 17.2. Each finite nonconstant image limit is tested on
the original common source disk, at an arbitrary eventually valid lag. -/
def source_image_field_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ (χ G₀ : ℂ → ℂ) (ω : ℂ),
      TendstoLocallyUniformlyOn
        (fun n z => (H.chart n (H.q n) z - H.x n) / deriv (H.chart n (H.q n)) 0)
        χ (freeFilter U) unitDisk ∧
      UnivalentOn unitDisk χ ∧ χ 0 = 0 ∧ deriv χ 0 = 1 ∧ ‖ω‖ = 1 ∧
      Field.LocallyL1ConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
        (fun n => Field.pullback (H.chart n (H.q n)) μ) (Field.pullback χ (fun _ => ω)) ∧
      (∀ (i : ℕ → ℕ) (G : ℂ → ℂ), (∀ᶠ n in freeFilter U, i n < H.q n) →
        IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G) →
        (∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G z ≠ G v) →
        G '' unitDisk ⊆ regularLocus U r μ ∧
        EqOn (Field.pullback G (regularField U r μ)) (Field.pullback χ (fun _ => ω)) unitDisk) ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀ (freeFilter U) unitDisk ∧
      G₀ 0 = w ∧
      Disjoint (G₀ '' unitDisk) (MSingularSet.closedSingularSet c U r) ∧
      connectedComponentIn (regularLocus U r μ) w =
        connectedComponentIn (MSingularSet.closedSingularSet c U r)ᶜ w ∧
      Geometry.PlaneHolomorphicCover unitDisk (connectedComponentIn (regularLocus U r μ) w) G₀ ∧
      IsSimplyConnected unitDisk

end Specs.YeChenExp.MImageField
