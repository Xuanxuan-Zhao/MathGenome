import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NullSequences

noncomputable section
open Filter
open scoped Topology ENNReal
universe u v
namespace JointAnalysis.AN08

abbrev C0 (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] := NullSequences 𝕜 X

abbrev c0Single (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) := nullSingle 𝕜 X n

theorem nullSequences_scalar : NullSpec.Scalar.{u} := by
  intro 𝕜 _
  rfl

theorem nullSequences_identification : NullSpec.Identification.{u,v} := by
  intro 𝕜 _ X _ _
  refine ⟨?_, fun y => lp.norm_eq_ciSup y.val, ?_⟩
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      have hb : BddAbove (Set.range fun n => ‖x n‖) := hx.norm.bddAbove_range
      exact ⟨⟨⟨x, memℓp_infty hb⟩, hx⟩, rfl⟩
  · intro n x
    refine ⟨lp.norm_single (E := fun _ : ℕ => X) (show (0 : ℝ≥0∞) < ∞ from zero_lt_one.trans_le le_top) n x, ?_⟩
    intro j
    change lp.single (E := fun _ : ℕ => X) ∞ n x j = _
    by_cases h : j = n <;> simp [h]

theorem isClosed_nullSubmodule (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsClosed (nullSubmodule 𝕜 X : Set (lp (fun _ : ℕ => X) ∞)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun n => x n) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  change Tendsto (fun n => y n) atTop (𝓝 0) at hy
  filter_upwards [Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)] with n hn
  have h : dist (x n) (y n) < ε / 2 := by
    rw [dist_eq_norm] at hxy ⊢
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n).trans_lt hxy
  exact (dist_triangle (x n) (y n) 0).trans_lt
    ((add_lt_add h hn).trans_eq (add_halves ε))

theorem nullSequences_complete : NullSpec.Complete.{u,v} := by
  intro 𝕜 _ X _ _ _
  exact (isClosed_nullSubmodule 𝕜 X).completeSpace_coe

end JointAnalysis.AN08
