import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Averages
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_05
import MathGenome.Internal.RealAnalysis.D11.Ch13.RegularShrinking

noncomputable section
universe u
namespace JointAnalysis.AN03.C05_05
open MeasureTheory D11.Ch03 D11.Ch13.RegularShrinking

theorem regular_shrinking : Specs.JointAnalysis.AN03.C05_05.regular_shrinking.{u} :=
  D11.Ch13.RegularShrinking.regular_shrinking

theorem cubes_shrinking : Specs.JointAnalysis.AN03.C05_05.cubes_shrinking.{u} :=
  D11.Ch13.RegularShrinking.cubes_shrinking

theorem cube_families_shrinking :
    Specs.JointAnalysis.AN03.C05_05.cube_families_shrinking.{u} :=
  D11.Ch13.RegularShrinking.cube_families_shrinking

private lemma dist_center_le {d : ℕ} (e : Point d ≃ᵢ Point d) {s : ℝ}
    (hs : 0 < s) {x : Point d} (hx : x ∈ closedCube e s) :
    dist x (e 0) ≤ Real.sqrt d * (s / 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [e.dist_eq, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    _ ≤ ∑ _ : Fin d, (s / 2) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact sq_le_sq.mpr (by simpa only [abs_of_pos (half_pos hs)] using hy j)
    _ = _ := by simp

local instance (d : ℕ) [NeZero d] : MeasurableSpace (Point d) :=
  LebesgueMeasures.lebesgueSpace d

theorem cube_fraction : Specs.JointAnalysis.AN03.C05_05.cube_fraction := by
  intro d hd e s hs Q hi ho x hx
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd.out
  have hk : 0 < 4 * Real.sqrt d := by positivity
  refine ⟨inv_pos.mpr (pow_pos hk d), ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_ball]
    have h := dist_triangle y (e 0) x
    rw [dist_comm (e 0) x] at h
    linarith [dist_center_le e hs hx, dist_center_le e hs (ho hy),
      mul_pos (Real.sqrt_pos.mpr hd') hs]
  · change ENNReal.ofReal (((4 * Real.sqrt d) ^ d)⁻¹) *
        LebesgueMeasures.lebesgue d (Metric.ball x (2 * Real.sqrt d * s)) ≤
      LebesgueMeasures.lebesgue d Q
    rw [show 2 * Real.sqrt d * s = 4 * Real.sqrt d * (s / 2) by ring,
      ball_scaling x (e 0) (s / 2) _ hk, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hk.le d)),
      inv_mul_cancel₀ (pow_pos hk d).ne', ENNReal.ofReal_one, one_mul]
    exact measure_mono ((ball_subset_openCube e s).trans hi)

end JointAnalysis.AN03.C05_05
