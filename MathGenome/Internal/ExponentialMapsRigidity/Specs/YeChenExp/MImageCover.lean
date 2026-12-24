import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageField

open Filter Set Function

namespace Specs.YeChenExp.MImageCover

open Base (unitDisk)
open Geometry (PlaneHolomorphicCover)
open Limits (freeFilter HolomorphicConvergesOn)
open MImages (sourceImage)
open MRegular (regularLocus)
open Scales (effectiveTimes rescaledIterate)

/-- The continuation and universal covering conclusions in the proof of
Proposition 17.2. Deck group inclusion is stated on biholomorphic disk
automorphisms, with total representatives compared on the disk. -/
def source_image_cover_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    let R := regularLocus U r μ
    let Ω₀ := connectedComponentIn R w
    ∃ G₀ : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
        (freeFilter U) unitDisk ∧
      G₀ 0 = w ∧ PlaneHolomorphicCover unitDisk Ω₀ G₀ ∧
      IsSimplyConnected unitDisk ∧
      ∀ (i : ℕ → ℕ) (G : ℂ → ℂ), i ∈ effectiveTimes c U r →
        (∀ᶠ n in freeFilter U, i n < H.q n) →
        TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
          (freeFilter U) unitDisk →
        (∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G z ≠ G v) →
        let Ω := connectedComponentIn R (G 0)
        ∃ Q : ℂ → ℂ,
          HolomorphicConvergesOn (freeFilter U) (fun _ => univ) Ω (rescaledIterate c r i) Q ∧
          PlaneHolomorphicCover Ω Ω₀ Q ∧
          (i =ᶠ[freeFilter U] (fun _ => 0) → Q = id) ∧
          EqOn (Q ∘ G) G₀ unitDisk ∧ PlaneHolomorphicCover unitDisk Ω G ∧
          ∀ T S : ℂ → ℂ, D12Complex.BiholomorphicPair unitDisk unitDisk T S →
            EqOn (G ∘ T) G unitDisk → EqOn (G₀ ∘ T) G₀ unitDisk

end Specs.YeChenExp.MImageCover
