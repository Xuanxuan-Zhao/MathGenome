import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KBusemann
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLineConcavity
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The distance law for lines with prescribed Busemann increase in C04.10. -/

namespace Geo05.KLineLaw

universe u

variable {X : Type u} [MetricSpace X]

theorem dist_sq_along_line (h : ReverseSquaredDistanceComparison X)
    {b : X → ℝ} (hb : LipschitzWith 1 b) {x : X} {α : GeodesicLine X}
    (hα : PrescribedBusemannIncrease b x α) (z : X) (t : ℝ) :
    dist z (α.val t) ^ 2 = dist z x ^ 2 + 2 * (b x - b z) * t + t ^ 2 := by
  have hlower (r : ℝ) :
      2 * (b x - b z) * r + (b x - b z) ^ 2 ≤ dist z (α.val r) ^ 2 - r ^ 2 := by
    have habs := hb.dist_le_mul (α.val r) z
    rw [Real.dist_eq, NNReal.coe_one, one_mul, hα.2 r, dist_comm (α.val r) z] at habs
    have hsq := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).2 habs
    rw [sq_abs] at hsq
    calc
      2 * (b x - b z) * r + (b x - b z) ^ 2 = (b x + r - b z) ^ 2 - r ^ 2 := by ring
      _ ≤ dist z (α.val r) ^ 2 - r ^ 2 := sub_le_sub_right hsq _
  obtain ⟨k, hk⟩ := KLineConcavity.exists_const_of_concaveOn_affine_lower_bound
    (fun r => dist z (α.val r) ^ 2 - r ^ 2) (2 * (b x - b z)) ((b x - b z) ^ 2)
    (KLineConcavity.concaveOn_sq_dist_sub_sq h α z) hlower
  have hzero := hk 0
  norm_num [hα.1] at hzero
  linarith only [hk t, hzero]

theorem line_unique (h : ReverseSquaredDistanceComparison X) {b : X → ℝ}
    (hb : LipschitzWith 1 b) {x : X} {α β : GeodesicLine X}
    (hα : PrescribedBusemannIncrease b x α) (hβ : PrescribedBusemannIncrease b x β) :
    α = β := by
  apply Subtype.ext
  funext t
  have ha := dist_sq_along_line h hb hα (β.val t) t
  have hβdist := dist_sq_along_line h hb hβ (β.val t) t
  rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hβdist
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (ha.trans hβdist.symm))).symm

theorem exists_shifted_line {b : X → ℝ} {x : X} {α : GeodesicLine X}
    (hα : PrescribedBusemannIncrease b x α) (s : ℝ) :
    ∃ β : GeodesicLine X, PrescribedBusemannIncrease b (α.val s) β ∧
      ∀ t : ℝ, β.val t = α.val (s + t) := by
  have hshift : Isometry (fun t : ℝ => α.val (s + t)) := Isometry.of_dist_eq (fun t r => by
    rw [α.property.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub])
  refine ⟨⟨_, hshift⟩, ⟨by simp, fun t => ?_⟩, fun _ => rfl⟩
  change b (α.val (s + t)) = b (α.val s) + t
  rw [hα.2 (s + t), hα.2 s, add_assoc]

end Geo05.KLineLaw
