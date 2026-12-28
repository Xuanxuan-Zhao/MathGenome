import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_CONNECTED_WELLS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_CELL_ENVELOPE
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Metric
namespace FourVolumeAnalysis.AN17

variable {m n : ℕ} [NeZero m] [NeZero n] {p : ℝ}

private lemma sumPowerBound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := by
  have h : x + y ≤ 2 * max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  refine (Real.rpow_le_rpow (add_nonneg hx hy) h hp).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · rw [max_eq_left hxy]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private lemma pairGrowth (hp : 1 < p) (L R : Gradient m n) :
    ∃ α C, CellGrowth (fun X => infDist X ({L, R} : Set (Gradient m n)) ^ p) p α C := by
  let S : Set (Gradient m n) := {L, R}
  let M := max ‖L‖ ‖R‖
  let K := (2 : ℝ) ^ p
  have hp0 : 0 ≤ p := by linarith
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hK : 0 < K := by unfold K; positivity
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) hp0
  refine ⟨K⁻¹, K * (1 + M ^ p), hp, inv_pos.mpr hK,
    (continuous_infDist_pt S).rpow_const (fun _ => .inr hp0), ?_⟩
  intro X
  have hL : L ∈ S := by simp [S]
  have hc : IsCompact S := ((Set.finite_singleton R).insert L).isCompact
  obtain ⟨Y, hY, he⟩ := hc.exists_infDist_eq_dist ⟨L, hL⟩ X
  have hy : ‖Y‖ ≤ M := by
    rcases Set.mem_insert_iff.mp hY with rfl | h
    · exact le_max_left ..
    · have : Y = R := h
      rw [this]
      exact le_max_right ..
  have hl : ‖X‖ ≤ infDist X S + M := by
    rw [he, dist_eq_norm]
    simpa only [sub_add_cancel] using
      (norm_add_le (X - Y) Y).trans (add_le_add le_rfl hy)
  have hu : infDist X S ≤ ‖X‖ + M := by
    rw [he, dist_eq_norm]
    exact (norm_sub_le X Y).trans (add_le_add le_rfl hy)
  change K⁻¹ * ‖X‖ ^ p - K * (1 + M ^ p) ≤ infDist X S ^ p ∧
    infDist X S ^ p ≤ K * (1 + M ^ p) * (1 + ‖X‖ ^ p)
  constructor
  · rw [sub_le_iff_le_add, inv_mul_le_iff₀ hK]
    refine (Real.rpow_le_rpow (norm_nonneg _) hl hp0).trans
      ((sumPowerBound infDist_nonneg hM hp0).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact add_le_add le_rfl ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) hK1))
  · refine (Real.rpow_le_rpow infDist_nonneg hu hp0).trans
      ((sumPowerBound (norm_nonneg _) hM hp0).trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    nlinarith [mul_nonneg (Real.rpow_nonneg hM p) (Real.rpow_nonneg (norm_nonneg X) p)]

omit [NeZero m] [NeZero n] in
private lemma distancePowerConvex (hp : 1 < p) {S : Set (Gradient m n)}
    (hc : IsCompact S) (hn : S.Nonempty) (hv : Convex ℝ S) :
    ConvexOn ℝ Set.univ (fun X => infDist X S ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ r s hr hs hrs
  obtain ⟨U, hu, hx⟩ := hc.exists_infDist_eq_dist hn X
  obtain ⟨V, hv', hy⟩ := hc.exists_infDist_eq_dist hn Y
  have h : infDist (r • X + s • Y) S ≤ r • infDist X S + s • infDist Y S := by
    refine (infDist_le_dist_of_mem (hv hu hv' hr hs hrs)).trans ?_
    rw [hx, hy, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show r • X + s • Y - (r • U + s • V) = r • (X - U) + s • (Y - V) by
        simp only [smul_sub]; abel]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
      smul_eq_mul] using norm_add_le (r • (X - U)) (s • (Y - V))
  exact (Real.rpow_le_rpow infDist_nonneg h (zero_le_one.trans hp.le)).trans
    ((convexOn_rpow hp.le).2 (Set.mem_Ici.mpr infDist_nonneg)
      (Set.mem_Ici.mpr infDist_nonneg) hr hs hrs)

/-- AN-17, Example 6.11. The cell formula for two rank-one connected wells. -/
theorem connectedWells (hp : 1 < p) (L R : Gradient m n) (_hne : L ≠ R)
    (hconn : ∃ (a : State m) (ν : State n), R - L = rankOne a ν) (A : Gradient m n) :
    cellValue (fun X => infDist X ({L, R} : Set (Gradient m n)) ^ p) A =
      infDist A (segment ℝ L R) ^ p := by
  let W : Set (Gradient m n) := {L, R}
  let S := segment ℝ L R
  let f := fun X => infDist X W ^ p
  let g := fun X => infDist X S ^ p
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  obtain ⟨α, C, hg⟩ := pairGrowth hp L R
  have hc : IsCompact S := by
    unfold S
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hn : S.Nonempty := ⟨L, left_mem_segment ℝ L R⟩
  have hw : W ⊆ S := Set.insert_subset (left_mem_segment ℝ L R)
    (Set.singleton_subset_iff.mpr (right_mem_segment ℝ L R))
  apply le_antisymm
  · obtain ⟨a, ν, ha⟩ := hconn
    obtain ⟨hcont, _, hqc, hle, ⟨K, hb⟩, _⟩ := cellEnvelope hg
    obtain ⟨B, hB, hd⟩ := hc.exists_infDist_eq_dist hn A
    obtain ⟨r, s, hr, hs, hrs, he⟩ := hB
    let D := A - B
    have heq : r • (D + L) + s • (D + R) = A := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul, he]
      exact sub_add_cancel A B
    have hdiff : D + R - (D + L) = rankOne a ν := by rw [add_sub_add_left_eq_sub, ha]
    have hseg := quasiconvex_segment (p := ⟨p, hp.le⟩) hp hcont.upperSemicontinuous hb hqc
      (D + L) (D + R) a ν hdiff hr hs hrs
    rw [heq] at hseg
    have bound (Z : Gradient m n) (hz : Z ∈ W) : cellValue f (D + Z) ≤ dist A B ^ p := by
      refine (hle _).trans (Real.rpow_le_rpow infDist_nonneg ?_ hp0)
      refine (infDist_le_dist_of_mem hz).trans ?_
      rw [dist_eq_norm, add_sub_cancel_right, dist_eq_norm]
    rw [hd]
    refine hseg.trans ?_
    simp only [smul_eq_mul]
    calc
      _ ≤ r * dist A B ^ p + s * dist A B ^ p :=
        add_le_add (mul_le_mul_of_nonneg_left (bound L (by simp [W])) hr)
          (mul_le_mul_of_nonneg_left (bound R (by simp [W])) hs)
      _ = _ := by rw [← add_mul, hrs, one_mul]
  · have hconv : ConvexOn ℝ Set.univ g := distancePowerConvex hp hc hn (convex_segment L R)
    have hgf : g ≤ f := fun X => Real.rpow_le_rpow infDist_nonneg
      (infDist_le_infDist_of_subset hw ⟨L, by simp [W]⟩) hp0
    exact le_cellValue hg ((continuous_infDist_pt S).rpow_const (fun _ => .inr hp0))
      (polyconvex_isQuasiconvex g (convex_isPolyconvex g hconv)) hgf A

end FourVolumeAnalysis.AN17
