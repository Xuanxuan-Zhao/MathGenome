import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDeckCyclic

open Set
open _root_.D12Complex (BiholomorphicPair upperHalfPlane)

namespace Specs.YeChenExp.MDeck

open Base (unitDisk)
open LAut (Aut toPlaneMap)
open MDeckCyclic (deckGroup)

/-- For the terminal map on the common source disk, the deck group is trivial
or infinite cyclic with a hyperbolic generator. -/
def source_deck_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ (χ G₀ : ℂ → ℂ),
      TendstoLocallyUniformlyOn
        (fun n z => (H.chart n (H.q n) z - H.x n) / deriv (H.chart n (H.q n)) 0)
        χ (Limits.freeFilter U) unitDisk ∧
      TendstoLocallyUniformlyOn (fun n => MImages.sourceImage c r H n 0) G₀
        (Limits.freeFilter U) unitDisk ∧
      let Δ := deckGroup G₀
      Δ = ⊥ ∨
        ∃ D : Aut unitDisk, Δ = Subgroup.zpowers D ∧
          Nonempty (Δ ≃* Multiplicative ℤ) ∧
          ∃ (p q : ℂ → ℂ) (a : ℝ), BiholomorphicPair unitDisk upperHalfPlane p q ∧
            0 < a ∧ a ≠ 1 ∧
            EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) unitDisk

end Specs.YeChenExp.MDeck
