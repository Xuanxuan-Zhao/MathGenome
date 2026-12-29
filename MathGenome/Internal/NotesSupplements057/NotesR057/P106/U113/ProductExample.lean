import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U113.ProductExample

open Topology
namespace NotesR057.P106.U113

/-- R057-P1-06-113. A coordinate outside the finite constraints is free. -/
private lemma contains_line {ι : Type*} [Infinite ι] {U : Set (ι → ℝ)}
    (h : U ∈ 𝓝 0) : ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ U := by
  classical
  rw [nhds_pi] at h
  obtain ⟨s, hs, V, hV, sub⟩ := Filter.mem_pi.mp h
  obtain ⟨i, hi⟩ := hs.exists_notMem
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro e
    simpa using congrFun e i
  · intro t
    apply sub
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simpa [hji] using mem_of_mem_nhds (hV j)

/-- R057-P1-06-113. In a Hausdorff seminormed space, rescaling
a nonzero vector takes it out of the open unit ball. -/
private lemma no_unit_ball_line {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [T2Space E] {v : E} (hv : v ≠ 0)
    (h : ∀ t : ℝ, t • v ∈ Metric.ball (0 : E) 1) : False := by
  have hp : 0 < ‖v‖ := by
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds (show (0 : E) ∈ ({v} : Set E)ᶜ from Ne.symm hv))
    exact hr.trans_le (le_of_not_gt fun hlt =>
      sub (Metric.mem_ball.mpr (by rwa [dist_zero_right])) rfl)
  have ht := Metric.mem_ball.mp (h ‖v‖⁻¹)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne'] at ht
  exact lt_irrefl _ ht

theorem productExample : Specs.productExample := by
  intro ι _
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hn
  let := IsNormableSpace.toSeminormedAddCommGroup ℝ (ι → ℝ)
  let := IsNormableSpace.toNormedSpace ℝ (ι → ℝ)
  obtain ⟨v, hv, h⟩ := contains_line (ι := ι) (Metric.ball_mem_nhds 0 zero_lt_one)
  exact no_unit_ball_line hv h

end NotesR057.P106.U113
