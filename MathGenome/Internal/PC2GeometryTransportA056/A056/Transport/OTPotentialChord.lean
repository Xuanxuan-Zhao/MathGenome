import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotentialChord
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

namespace A056

/-- The pointwise potential estimate used in AN20-D02-05 and AN20-D02-06. -/
theorem potentialChord {d : ℕ} (V : E d → ℝ) (K : ℝ)
    (hV : ConvexOn ℝ Set.univ (fun z => V z - K / 2 * ‖z‖ ^ 2))
    (x y : E d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    V ((1 - t) • x + t • y) ≤
      (1 - t) * V x + t * V y - K / 2 * t * (1 - t) * ‖x - y‖ ^ 2 := by
  have h := hV.2 (Set.mem_univ x) (Set.mem_univ y)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  refine (sub_le_iff_le_add.mp h).trans_eq ?_
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  ring

end A056
