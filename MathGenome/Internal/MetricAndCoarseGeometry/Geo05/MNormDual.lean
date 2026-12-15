import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

noncomputable section

open scoped BigOperators

namespace Geo05

private theorem planeNorm_pos {F : PlaneNorm} {v : E} (hv : v ≠ 0) : 0 < F.1 v :=
  lt_of_le_of_ne (apply_nonneg F.1 v) (Ne.symm fun h => hv (F.2 v h))

private theorem seminorm_normalize (p : Seminorm ℝ E) {v : E} (hv : 0 < p v) :
    p ((p v)⁻¹ • v) = 1 := by
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

private theorem planeNorm_upper (F : PlaneNorm) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, F.1 v ≤ C * ‖v‖ := by
  let e (i : Fin 2) : E := Pi.single i 1
  have he (i : Fin 2) : e i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [e] at hi
  have hsingle (i : Fin 2) (v : E) : Pi.single i (v i) = v i • e i := by
    simp [e, ← Pi.single_smul, smul_eq_mul]
  refine ⟨F.1 (e 0) + F.1 (e 1), add_pos (planeNorm_pos (he 0)) (planeNorm_pos (he 1)),
    fun v => ?_⟩
  have hdecomp : v = v 0 • e 0 + v 1 • e 1 := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin 2 => ℝ) v, Fin.sum_univ_two]
    rw [hsingle, hsingle]
  calc
    F.1 v ≤ F.1 (v 0 • e 0) + F.1 (v 1 • e 1) := by
      conv_lhs => rw [hdecomp]
      exact map_add_le_add F.1 _ _
    _ ≤ ‖v‖ * F.1 (e 0) + ‖v‖ * F.1 (e 1) := by
      simp only [map_smul_eq_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm v 0) (apply_nonneg _ _))
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm v 1) (apply_nonneg _ _))
    _ = (F.1 (e 0) + F.1 (e 1)) * ‖v‖ := by ring

theorem planeNorm_continuous (F : PlaneNorm) : Continuous (F.1 : E → ℝ) := by
  obtain ⟨C, hC, hbound⟩ := planeNorm_upper F
  let Cnn : NNReal := ⟨C, hC.le⟩
  let q : Seminorm ℝ E := Cnn • normSeminorm ℝ E
  have hq (v : E) : q v = C * ‖v‖ := rfl
  apply Seminorm.continuous_of_le (q := q)
  · change Continuous fun v : E => q v
    simp only [hq]
    exact continuous_const.mul continuous_norm
  · intro v
    rw [hq]
    exact hbound v

theorem planeNorm_comparison_max (F : PlaneNorm) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : E, c * ‖v‖ ≤ F.1 v ∧ F.1 v ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hupper⟩ := planeNorm_upper F
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨Pi.single 0 1, by rw [mem_sphere_zero_iff_norm, Pi.norm_single]; simp⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
    (planeNorm_continuous F).continuousOn
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hpos : 0 < F.1 u := planeNorm_pos (norm_pos_iff.mp (by rw [hun]; norm_num))
  refine ⟨F.1 u, C, hpos, hC, fun v => ⟨?_, hupper v⟩⟩
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le),
      inv_mul_cancel₀ hvpos.ne']
  have h := hmin hw
  change F.1 u ≤ F.1 (‖v‖⁻¹ • v) at h
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hvpos).mp h

theorem planeNorm_comparison_euclidean (F : PlaneNorm) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ v : E, c * euclideanNorm.1 v ≤ F.1 v ∧ F.1 v ≤ C * euclideanNorm.1 v := by
  obtain ⟨c, C, hc, hC, hF⟩ := planeNorm_comparison_max F
  obtain ⟨l, L, hl, hL, hEucl⟩ := planeNorm_comparison_max euclideanNorm
  refine ⟨c / L, C / l, div_pos hc hL, div_pos hC hl, fun v => ⟨?_, ?_⟩⟩
  · calc
      c / L * euclideanNorm.1 v ≤ c / L * (L * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hEucl v).2 (div_nonneg hc.le hL.le)
      _ = c * ‖v‖ := by field_simp
      _ ≤ F.1 v := (hF v).1
  · calc
      F.1 v ≤ C * ‖v‖ := (hF v).2
      _ = C / l * (l * ‖v‖) := by field_simp
      _ ≤ C / l * euclideanNorm.1 v :=
        mul_le_mul_of_nonneg_left (hEucl v).1 (div_nonneg hC.le hl.le)

theorem planeNorm_unitBall_compact (F : PlaneNorm) : IsCompact {v : E | F.1 v ≤ 1} := by
  obtain ⟨c, _, hc, _, hbound⟩ := planeNorm_comparison_max F
  apply (isCompact_closedBall (0 : E) (1 / c)).of_isClosed_subset
    (isClosed_le (planeNorm_continuous F) continuous_const)
  intro v hv
  rw [mem_closedBall_zero_iff, le_div_iff₀ hc, mul_comm]
  exact (hbound v).1.trans hv

private def absPairing (a v : E) : ℝ := |∑ i, a i * v i|

private theorem absPairing_comm (a v : E) : absPairing a v = absPairing v a := by
  simp only [absPairing, mul_comm (a _)]

private theorem absPairing_smul (r : ℝ) (a v : E) :
    absPairing (r • a) v = |r| * absPairing a v := by
  simp only [absPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, abs_mul]

private theorem absPairing_smul_right (r : ℝ) (a v : E) :
    absPairing a (r • v) = |r| * absPairing a v := by
  rw [absPairing_comm a, absPairing_smul, absPairing_comm v a]

private theorem continuous_absPairing (a : E) : Continuous (absPairing a) := by
  unfold absPairing
  apply Continuous.abs
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem dualNorm_attains (F : PlaneNorm) (a : E) :
    ∃ v : E, F.1 v = 1 ∧ |∑ i, a i * v i| = dualNorm F a := by
  let s : Set E := {v : E | F.1 v = 1}
  have hs : IsCompact s := (planeNorm_unitBall_compact F).of_isClosed_subset
    (isClosed_eq (planeNorm_continuous F) continuous_const) (fun _ hv => le_of_eq hv)
  let e : E := Pi.single 0 1
  have he : 0 < F.1 e := by
    apply planeNorm_pos
    intro h
    have h0 := congrFun h (0 : Fin 2)
    simp [e] at h0
  have hsne : s.Nonempty := ⟨(F.1 e)⁻¹ • e, seminorm_normalize F.1 he⟩
  obtain ⟨u, hu, hmax⟩ := hs.exists_isMaxOn hsne (continuous_absPairing a).continuousOn
  have hbound (v : {v : E // F.1 v ≤ 1}) : absPairing a v.1 ≤ absPairing a u := by
    by_cases hv : v.1 = 0
    · simp [absPairing, hv]
    have hp := planeNorm_pos (F := F) hv
    have hw : (F.1 v.1)⁻¹ • v.1 ∈ s := seminorm_normalize F.1 hp
    have hm := isMaxOn_iff.mp hmax _ hw
    rw [absPairing_smul_right, abs_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul] at hm
    exact ((div_le_iff₀ hp).mp hm).trans
      (mul_le_of_le_one_right (abs_nonneg _) v.2)
  have hbdd : BddAbove (Set.range fun v : {v : E // F.1 v ≤ 1} => absPairing a v.1) :=
    ⟨absPairing a u, Set.forall_mem_range.mpr hbound⟩
  have : Nonempty {v : E // F.1 v ≤ 1} := ⟨⟨u, le_of_eq hu⟩⟩
  refine ⟨u, hu, le_antisymm ?_ (ciSup_le hbound)⟩
  exact le_ciSup hbdd ⟨u, le_of_eq hu⟩

theorem dualNorm_pairing_le (F : PlaneNorm) (a v : E) :
    |∑ i, a i * v i| ≤ dualNorm F a * F.1 v := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := planeNorm_pos (F := F) hv
  have hbound : BddAbove
      (Set.range fun w : {w : E // F.1 w ≤ 1} => absPairing a w.1) := by
    apply ((planeNorm_unitBall_compact F).image (continuous_absPairing a)).bddAbove.mono
    rintro _ ⟨w, rfl⟩
    exact ⟨w.1, w.2, rfl⟩
  have h := le_ciSup hbound ⟨_, (seminorm_normalize F.1 hp).le⟩
  change absPairing a ((F.1 v)⁻¹ • v) ≤ dualNorm F a at h
  rw [absPairing_smul_right, abs_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hp).mp h

private theorem dualNorm_add_le (F : PlaneNorm) (a b : E) :
    dualNorm F (a + b) ≤ dualNorm F a + dualNorm F b := by
  obtain ⟨v, hv, he⟩ := dualNorm_attains F (a + b)
  rw [← he]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have ha := dualNorm_pairing_le F a v
  have hb := dualNorm_pairing_le F b v
  rw [hv, mul_one] at ha hb
  exact (abs_add_le ..).trans (add_le_add ha hb)

private theorem dualNorm_smul (F : PlaneNorm) (r : ℝ) (a : E) :
    dualNorm F (r • a) = ‖r‖ * dualNorm F a := by
  obtain ⟨u, hu, hu'⟩ := dualNorm_attains F a
  obtain ⟨v, hv, hv'⟩ := dualNorm_attains F (r • a)
  change absPairing a u = dualNorm F a at hu'
  change absPairing (r • a) v = dualNorm F (r • a) at hv'
  rw [Real.norm_eq_abs]
  apply le_antisymm
  · rw [← hv', absPairing_smul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
    simpa only [absPairing, hv, mul_one] using dualNorm_pairing_le F a v
  · rw [← hu', ← absPairing_smul]
    simpa only [absPairing, hu, mul_one] using dualNorm_pairing_le F (r • a) u

theorem dualNorm_isNorm (F : PlaneNorm) : ∃ G : PlaneNorm, ∀ a : E, G.1 a = dualNorm F a := by
  refine ⟨⟨Seminorm.of (dualNorm F) (dualNorm_add_le F) (dualNorm_smul F), ?_⟩, fun _ => rfl⟩
  intro a ha
  change dualNorm F a = 0 at ha
  funext i
  have h := dualNorm_pairing_le F a (Pi.single i 1)
  have hsum : (∑ j, a j * (Pi.single i (1 : ℝ) : E) j) = a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [hsum, ha, zero_mul] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

theorem dualNorm_continuous (F : PlaneNorm) : Continuous (dualNorm F) := by
  obtain ⟨G, hG⟩ := dualNorm_isNorm F
  rw [← funext hG]
  exact planeNorm_continuous G

theorem dualNorm_comparison_euclidean (F : PlaneNorm) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : E,
      c * euclideanNorm.1 a ≤ dualNorm F a ∧ dualNorm F a ≤ C * euclideanNorm.1 a := by
  obtain ⟨G, hG⟩ := dualNorm_isNorm F
  simpa only [hG] using planeNorm_comparison_euclidean G

end Geo05
