import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Actions

open scoped NNReal

namespace Geo05

universe u v

variable {G : Type u} {X : Type v} [Group G] [MetricSpace X] [ProperSpace X]
  [MulAction G X] [IsIsometricSMul G X]

/-- An isometric action on a proper metric space is proper exactly when all
bounded displacement sets at the chosen basepoint are finite. -/
theorem isProperAction_iff_hasFiniteDisplacements (o : X) :
    IsProperAction G X ↔ HasFiniteDisplacements G o := by
  constructor
  · intro h R
    refine (h (Metric.closedBall o R) (isCompact_closedBall o R)).subset ?_
    intro g hg
    exact ⟨o, Metric.mem_closedBall_self R.coe_nonneg, Metric.mem_closedBall'.2 hg⟩
  · intro h K hK
    obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_closedBall_lt 0 o
    let R : ℝ≥0 := ⟨r, hr.le⟩
    refine (h (R + R)).subset ?_
    rintro g ⟨x, hx, hgx⟩
    change dist o (g • o) ≤ ((R + R : ℝ≥0) : ℝ)
    rw [NNReal.coe_add]
    calc
      dist o (g • o) ≤ dist o (g • x) + dist (g • x) (g • o) := dist_triangle _ _ _
      _ = dist o (g • x) + dist x o := by rw [dist_smul]
      _ ≤ (R : ℝ) + (R : ℝ) :=
        add_le_add (Metric.mem_closedBall'.1 (hKr hgx)) (Metric.mem_closedBall.1 (hKr hx))

/-- The stabilizer is finite by the displacement bound at radius zero. -/
theorem finite_stabilizer_of_isProperAction (o : X) (h : IsProperAction G X) :
    Finite (MulAction.stabilizer G o) := by
  apply Set.finite_coe_iff.mpr
  refine ((isProperAction_iff_hasFiniteDisplacements o).mp h 0).subset ?_
  intro g hg
  change dist o (g • o) ≤ ((0 : ℝ≥0) : ℝ)
  rw [MulAction.mem_stabilizer_iff.mp hg, dist_self, NNReal.coe_zero]

end Geo05
