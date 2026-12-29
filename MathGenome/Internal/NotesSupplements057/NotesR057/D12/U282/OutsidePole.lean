import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U282.OutsidePole
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum

open D12Complex Metric Filter
open scoped Topology

namespace NotesR057.D12.U282

/-- R057-D12-282, the exterior pole example. -/
theorem outsidePole : Specs.NotesR057.D12.U282.outsidePole_type := by
  let f : ℂ → ℂ := fun z => 1 / (z - 2)
  have hd (z : ℂ) (hz : z ≠ 2) : DifferentiableAt ℂ f z := by
    simp only [f, one_div]
    exact (differentiableAt_id.sub_const (2 : ℂ)).inv (sub_ne_zero.mpr hz)
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine ⟨zero_lt_one, isOpen_ball, closedBall_subset_ball (by norm_num),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.coe_empty, Set.sdiff_empty]
    refine ⟨isOpen_ball, fun z hz => hd z ?_⟩
    rintro rfl
    norm_num [mem_ball, dist_zero_right, hn] at hz
  · norm_num [mem_closedBall, dist_zero_right, hn]
  · refine ⟨le_rfl, ⟨1, zero_lt_one, ?_, ?_⟩, 1, zero_lt_one, fun _ => 1,
      ⟨isOpen_ball, fun _ _ => differentiableAt_const _⟩, one_ne_zero, ?_⟩
    · exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm |>.inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    · exact fun z hz => hd z (sub_ne_zero.mp (norm_pos_iff.mp hz.1))
    · intro z _
      simp [one_div]
  · intro B hB h
    have h2 : (2 : ℂ) ∉ B := fun hb => by
      have := hB 2 hb
      norm_num [hn] at this
    have hc : ContinuousAt f 2 := (h.2 2 ⟨Set.mem_univ _, h2⟩).continuousAt
    have ht : Tendsto (fun z : ℂ => (z - 2) * f z) (𝓝[≠] 2) (𝓝 0) := by
      have hp : ContinuousAt (fun z : ℂ => (z - 2) * f z) 2 :=
        (continuousAt_id.sub continuousAt_const).mul hc
      simpa using hp.tendsto.mono_left (nhdsWithin_le_nhds (s := {(2 : ℂ)}ᶜ))
    have he : (fun z : ℂ => (z - 2) * f z) =ᶠ[𝓝[≠] 2] fun _ => 1 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact by simp [f, one_div, sub_ne_zero.mpr (show z ≠ 2 from hz)]
    exact zero_ne_one (tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds)

end NotesR057.D12.U282
