import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CompactBM
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes

open MeasureTheory Metric Set
open scoped Pointwise
namespace A056

private theorem halfDiff {d : ℕ} (hd : 1 ≤ d) {K : Set (E d)}
    (hk : IsCompact K) (hne : K.Nonempty) :
    volume K ≤ volume (closedBall (0 : E d) (diam K / 2)) := by
  let M := (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • (-K)
  have hm : IsCompact M := (hk.smul _).add (hk.neg.smul _)
  have sub : M ⊆ closedBall (0 : E d) (diam K / 2) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have h := dist_le_diam_of_mem hk.isBounded hx (show -y ∈ K from hy)
    rw [dist_eq_norm, sub_neg_eq_add] at h
    dsimp only
    rw [mem_closedBall, dist_zero_right, ← smul_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  refine le_trans ?_ (measure_mono sub)
  apply (ENNReal.toReal_le_toReal hk.measure_ne_top hm.measure_ne_top).mp
  change volume.real K ≤ volume.real M
  apply (Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg
    (show 0 < 1 / (d : ℝ) by positivity)).mp
  have h := CompactBM.inequality hd K (-K) hk hk.neg hne hne.neg (1/2)
    (by constructor <;> norm_num)
  have hn : volume.real (-K) = volume.real K := by
    rw [Measure.real, Measure.measure_neg, Measure.real]
  rw [hn, show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← add_mul,
    show (1 : ℝ)/2 + 1/2 = 1 by norm_num, one_mul] at h
  exact h

theorem isodiametric {d : ℕ} (A : Set (E d)) (ha : Bornology.IsBounded A) :
    lebesgueVolume d A ≤ ω d * ENNReal.ofReal (diam A / 2) ^ d := by
  rw [← lebesgueVolume_closedBall (0 : E d) (div_nonneg (diam_nonneg (s := A)) (by norm_num : (0 : ℝ) ≤ 2)),
    lebesgueVolume_apply, lebesgueVolume_apply]
  by_cases hd : d = 0
  · subst d
    apply measure_mono
    intro x _
    rw [Subsingleton.elim x (0 : E 0)]
    exact mem_closedBall_self (div_nonneg (diam_nonneg (s := A)) (by norm_num : (0 : ℝ) ≤ 2))
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [← diam_closure A]
  exact le_trans (measure_mono subset_closure)
    (halfDiff (Nat.one_le_iff_ne_zero.mpr hd) ha.isCompact_closure hne.closure)

end A056
