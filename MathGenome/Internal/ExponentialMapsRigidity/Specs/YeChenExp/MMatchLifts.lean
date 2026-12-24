import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDeckCyclic

open Filter Set Function
open _root_.D12Complex (BiholomorphicPair upperHalfPlane)

namespace Specs.YeChenExp.MMatchLifts

open Base (unitDisk)
open LAut (Aut toPlaneMap)
open Limits (FreeUltrafilter freeFilter)
open MDeckCyclic (deckGroup)
open MImages (SourceDiskData sourceImage)
open MRegular (regularLocus)
open Scales (effectiveTimes)

/-- The lift `T` represents an effective lag before the end of the history.
The source maps at that lag converge to `G₀ ∘ T` on the common disk, and
the limit belongs to the same regular component as the terminal map. -/
def IsMatchingLift (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (H : SourceDiskData) (w : ℂ) (G₀ : ℂ → ℂ) (k : ℕ → ℕ) (T : Aut unitDisk) : Prop :=
  k ∈ effectiveTimes c U r ∧
  (∀ᶠ n in freeFilter U, k n < H.q n) ∧
  TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (k n))
    (G₀ ∘ toPlaneMap T) (freeFilter U) unitDisk ∧
  connectedComponentIn (regularLocus U r μ) ((G₀ ∘ toPlaneMap T) 0) =
    connectedComponentIn (regularLocus U r μ) w

/-- In the proof of Proposition 17.2, only the identity matching lift at
zero lag fixes the center. With trivial deck group the lifts commute.
Each lift conjugates the deck group into itself, and for a hyperbolic
cyclic deck group it preserves the axis endpoints as an unordered pair.
In upper half-plane coordinates the last assertion is expressed by
either a positive dilation or a positive dilation composed with inversion
`z ↦ -1/z`. -/
def source_matching_lifts_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ G₀ : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
        (freeFilter U) unitDisk ∧
      G₀ 0 = w ∧
      let Δ := deckGroup G₀
      let matching := IsMatchingLift c μ U r H w G₀
      (∀ k T, matching k T → toPlaneMap T 0 = 0 →
        k =ᶠ[freeFilter U] (fun _ => 0) ∧ T = 1) ∧
      (Δ = ⊥ → ∀ i j S T, matching i S → matching j T → Commute S T) ∧
      (∀ k T, matching k T → ∀ D ∈ Δ, T⁻¹ * D * T ∈ Δ) ∧
      (∀ (D : Aut unitDisk) (p q : ℂ → ℂ) (a : ℝ),
        Δ = Subgroup.zpowers D → BiholomorphicPair unitDisk upperHalfPlane p q →
        0 < a → a ≠ 1 →
        EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) unitDisk →
        ∀ k T, matching k T →
          (T⁻¹ * D * T = D ∨ T⁻¹ * D * T = D⁻¹) ∧
          ((∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T)
              (fun z => (b : ℂ) * p z) unitDisk) ∨
           (∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T)
              (fun z => -(b : ℂ) / p z) unitDisk)))

end Specs.YeChenExp.MMatchLifts
