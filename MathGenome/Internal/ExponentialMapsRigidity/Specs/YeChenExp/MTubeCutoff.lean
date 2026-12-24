import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MTubeCutoff

open MImages MSingularSet

/-- The phase choice and slow cutoff in the first paragraph of the proof of
Lemma 16.3 (source label `thm:11.3`). The tube can be any bounded open
neighborhood of the path with closure disjoint from the closed singular set. -/
def source_tube_cutoff_type : Prop :=
  ∀ c μ Γ U r m H G₀,
    IsSourceDiskHistory c μ Γ U r m H → SourceCapHypotheses c Γ U r m H G₀ →
    let l := Limits.freeFilter U
    ∃ (phase : ℕ → ℕ → ℂ),
      (∀ n i, ‖phase n i‖ = 1) ∧
      (∀ n, phase n (H.q n) = 1) ∧
      let H' : SourceDiskData :=
        { H with
          chart := fun n i z => H.chart n i (phase n i * z)
          invChart := fun n i w => (phase n i)⁻¹ * H.invChart n i w }
      IsSourceDiskHistory c μ Γ U r m H' ∧
      (∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ H.q n →
        ∃ d : ℝ, 0 < d ∧ deriv (sourceTransition c H' n i) 0 = (d : ℂ)) ∧
      ∀ (w : ℂ) (γ : Path (G₀ 0) w) (T : Set ℂ),
        IsOpen T → IsCompact (closure T) → range γ ⊆ T →
        Disjoint (closure T) (closedSingularSet c U r) →
        ∃ δ : ℕ → PositiveRational,
          Tendsto (fun n => ((δ n).1 : ℝ)) l (𝓝 0) ∧
          let N n := MRescale.cutoffTime c r ((δ n).1 : ℝ) n
          let a n := min (H.q n) (N n)
          (∀ᶠ n in l, 1 ≤ N n ∧
            ∀ j, 1 ≤ j → j ≤ N n → Scales.rescaledOrbit c r (fun _ => j) n ∉ closure T) ∧
          Tendsto (fun n => (Exp.b c (N n)).toReal / r n) l (𝓝 0) ∧
          TendstoLocallyUniformlyOn (fun n => sourceTransition c H' n (a n)) id
            l Base.unitDisk ∧
          TendstoLocallyUniformlyOn
            (fun n z => (Exp.f c)^[a n] (H'.chart n (a n) z) / (r n : ℂ))
            G₀ l Base.unitDisk

end Specs.YeChenExp.MTubeCutoff
