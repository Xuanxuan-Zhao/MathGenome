import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U132.BallExample

open VariationalNotes.ConvexAnalysis.Specs VariationalNotes.Ch04.Specs
open Set Filter
open scoped Topology

namespace NotesR057.P106.U132

/-- R057-P1-06-132. Closed unit ball example for local sensitivity. -/
theorem ballExample : Specs.ballExample := by
  have hv (u : ℝ) : marginal ballPerturbation u = if |u| ≤ 1 then 0 else ⊤ := by
    unfold marginal ballPerturbation
    dsimp only
    rw [iInf_const]
    by_cases hu : |u| ≤ 1
    · simp [VariationalNotes.ConvexAnalysis.Specs.indicator, hu]
      rfl
    · simp [VariationalNotes.ConvexAnalysis.Specs.indicator, hu]
      rfl
  refine ⟨⟨(0, 0), ?_⟩, ?_, hv, ?_, ?_, ?_, hasFDerivAt_const _ _, ?_⟩
  · simp [ballPerturbation, VariationalNotes.ConvexAnalysis.Specs.indicator]
  · have he : epigraph ballPerturbation =
        (univ ×ˢ Icc (-1 : ℝ) 1) ×ˢ Ici (0 : ℝ) := by
      ext ⟨⟨x, u⟩, t⟩
      by_cases hu : |u| ≤ 1 <;>
        simp [epigraph, ballPerturbation, VariationalNotes.ConvexAnalysis.Specs.indicator,
          hu, ← abs_le, ← WithTop.coe_zero]
    unfold IsConvex
    rw [he]
    exact (convex_univ.prod (convex_Icc _ _)).prod (convex_Ici _)
  · intro u
    rw [hv]
    split <;> simp
  · simp [hv]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
    have h : |u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    simp [hv, h.le]
  · rintro ⟨f, hf⟩
    have h := hf 2
    norm_num [hv] at h

end NotesR057.P106.U132
