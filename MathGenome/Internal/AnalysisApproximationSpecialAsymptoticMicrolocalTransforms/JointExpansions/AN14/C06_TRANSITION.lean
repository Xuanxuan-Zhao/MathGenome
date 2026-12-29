import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_TRANSITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_BESSEL_TRANSITION

open Filter Complex
namespace JointExpansions.AN14

lemma besselJ_nat_eq_series (n : ℕ) (z : ℂ) (hz : z ∈ slitPlane) :
    Complex.besselJ n z = AN15.besselJ n z := by
  rw [← (first_series n z hz).1.tsum_eq, AN15.besselJ]
  apply tsum_congr
  intro k
  unfold cylinderTerm AN15.besselTerm
  rw [← Nat.cast_add, ← Nat.cast_add, cpow_natCast, Gamma_nat_eq_factorial,
    Nat.add_comm (2*k) n, Nat.add_comm k n]

theorem compactBesselTransition : Specs.compactBesselTransition := by
  intro K hK
  obtain ⟨T,hT,bound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨C,hC,est⟩ := AN15.besselTransition T hT.le
  refine ⟨C,hC,?_⟩
  have growth : Tendsto (fun n : ℕ => (n : ℝ) ^ (2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [est,growth.eventually (eventually_gt_atTop T)] with n hn hlarge
  refine ⟨hn.1,?_⟩
  intro s hs
  have h : |s| ≤ T := by simpa using bound s hs
  have nx : 0 < (n : ℝ) := by exact_mod_cast hn.1
  have pos : 0 < (n : ℝ) + s * (n : ℝ) ^ (1/3 : ℝ) := by
    have hp : 0 < (n : ℝ) ^ (2/3 : ℝ) + s :=
      neg_lt_iff_pos_add.mp ((neg_le_abs s).trans_lt (h.trans_lt hlarge))
    have prod := mul_pos hp (Real.rpow_pos_of_pos nx (1/3 : ℝ))
    rw [add_mul, ← Real.rpow_add nx, show (2/3 : ℝ) + 1/3 = 1 by norm_num,
      Real.rpow_one] at prod
    exact prod
  rw [besselJ_nat_eq_series]
  · exact hn.2 s h
  · left
    simpa using pos

end JointExpansions.AN14
