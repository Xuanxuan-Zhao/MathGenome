import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageField
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAutomorphism

noncomputable section

open Set
open _root_.D12Complex (BiholomorphicPair)

namespace Specs.YeChenExp.MDeckCyclic

open Base (unitDisk)
open LAut (Aut toPlaneMap)

/-- Deck automorphisms of a map on the source disk. -/
def deckGroup (G : ℂ → ℂ) : Subgroup (Aut unitDisk) where
  carrier := {T | ∀ z : unitDisk, G (T.val z : ℂ) = G z}
  one_mem' := fun _ => rfl
  mul_mem' := fun hT hS z => (hT (_ : unitDisk)).trans (hS z)
  inv_mem' := by
    intro T hT z
    change G (T.val.symm z : ℂ) = G z
    simpa using (hT (T.val.symm z)).symm

/-- The disk deck action in the limiting field coordinate and the classification
of its possible generators before the exclusion of the punctured disk. -/
def source_deck_cyclic_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ (χ G₀ : ℂ → ℂ),
      TendstoLocallyUniformlyOn
        (fun n z => (H.chart n (H.q n) z - H.x n) / deriv (H.chart n (H.q n)) 0)
        χ (Limits.freeFilter U) unitDisk ∧
      TendstoLocallyUniformlyOn (fun n => MImages.sourceImage c r H n 0) G₀
        (Limits.freeFilter U) unitDisk ∧
      ∃ (k : ℂ → ℂ) (E : Aut unitDisk ≃* Aut (χ '' unitDisk)),
        BiholomorphicPair unitDisk (χ '' unitDisk) χ k ∧
        (∀ T : Aut unitDisk,
          EqOn (toPlaneMap (E T) ∘ χ) (χ ∘ toPlaneMap T) unitDisk) ∧
        let Δ := deckGroup G₀
        (∀ T ∈ Δ, ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ a ≠ -1 ∧
          EqOn (toPlaneMap (E T)) (fun z => (a : ℂ) * z + b) (χ '' unitDisk)) ∧
        (∀ T ∈ Δ, ∀ z ∈ unitDisk, toPlaneMap T z = z → T = 1) ∧
        DiscreteTopology Δ ∧
        (∀ T ∈ Δ, ∀ S ∈ Δ, Commute T S) ∧
        (Δ = ⊥ ∨
          ∃ D : Aut unitDisk, Δ = Subgroup.zpowers D ∧
            Nonempty (Δ ≃* Multiplicative ℤ) ∧
            ((∃ (p q : ℂ → ℂ) (b : ℝ),
                BiholomorphicPair unitDisk _root_.D12Complex.upperHalfPlane p q ∧ b ≠ 0 ∧
                EqOn (p ∘ toPlaneMap D) (fun z => p z + (b : ℂ)) unitDisk) ∨
             (∃ (p q : ℂ → ℂ) (a : ℝ),
                BiholomorphicPair unitDisk _root_.D12Complex.upperHalfPlane p q ∧
                0 < a ∧ a ≠ 1 ∧
                EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) unitDisk)))

end Specs.YeChenExp.MDeckCyclic
