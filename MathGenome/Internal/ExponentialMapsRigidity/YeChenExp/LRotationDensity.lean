import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRotationDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

open Set

namespace YeChenExp

/-- Every tail of the nonnegative orbit of an irrational angle is dense. -/
private theorem denseRange_addCircle_tail {a p : ℝ} (hp : 0 < p)
    (h : Irrational (a / p)) (N : ℕ) :
    DenseRange (fun n : ℕ => (n + N) • (a : AddCircle p)) := by
  let : Fact (0 < p) := ⟨hp⟩
  have hd : DenseRange (fun n : ℕ => n • (a : AddCircle p)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr h)
  have hsurj : Function.Surjective (fun x : AddCircle p => x + N • (a : AddCircle p)) := by
    intro x
    exact ⟨x - N • (a : AddCircle p), sub_add_cancel _ _⟩
  simpa only [Function.comp_def, add_nsmul] using
    hsurj.denseRange.comp hd (continuous_id.add continuous_const)

/-- Positive iterates of rotation by an irrational angle fill the starting
point's centered circle densely. -/
theorem irrationalRotationOrbitDense (θ : ℝ) (z : ℂ)
    (hθ : Irrational (θ / (2 * Real.pi))) :
    closure {w : ℂ | ∃ n : ℕ, 0 < n ∧ w = (Circle.exp θ : ℂ) ^ n * z} =
      Metric.sphere (0 : ℂ) ‖z‖ := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_sphere
    rintro _ ⟨n, _, rfl⟩
    simp [norm_pow]
  · let f : Circle → ℂ := fun u => (u : ℂ) * z
    have hf : Continuous f := continuous_subtype_val.mul continuous_const
    have hd := denseRange_addCircle_tail (by positivity : 0 < 2 * Real.pi) hθ 1
    have he : DenseRange
        (fun n : ℕ => AddCircle.homeomorphCircle' ((n + 1) • (θ : AddCircle (2 * Real.pi)))) :=
      AddCircle.homeomorphCircle'.surjective.denseRange.comp hd
        AddCircle.homeomorphCircle'.continuous
    have hpow (n : ℕ) :
        AddCircle.homeomorphCircle' ((n + 1) • (θ : AddCircle (2 * Real.pi))) =
          Circle.exp θ ^ (n + 1) := by
      rw [← AddCircle.coe_nsmul, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_nsmul]
    intro w hw
    have hw' : w ∈ range f := by
      rcases eq_or_ne z 0 with rfl | hz
      · have hw0 : w = 0 := by simpa [mem_sphere_zero_iff_norm] using hw
        exact ⟨1, by simp [f, hw0]⟩
      · refine ⟨⟨w / z, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
        · rw [norm_div, mem_sphere_zero_iff_norm.mp hw, div_self (norm_ne_zero_iff.mpr hz)]
        · exact div_mul_cancel₀ w hz
    refine closure_mono ?_ (hf.range_subset_closure_image_dense he hw')
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, Nat.succ_pos n, by simp [f, hpow]⟩

/-- The forward displacements of two translations of opposite signs and
irrational length ratio are dense in the real line. -/
theorem positiveDifferencesDense (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : Irrational (a / b)) :
    Dense {x : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = (m : ℝ) * a - (n : ℝ) * b} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((x + ε) / a)
  let q : ℝ → AddCircle b := fun v => (v : AddCircle b)
  have hq : IsOpenMap q := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
  obtain ⟨j, hj⟩ := (denseRange_addCircle_tail hb h (K + 1)).exists_mem_open
    (hq _ Metric.isOpen_ball) (Set.Nonempty.image _ ⟨x, Metric.mem_ball_self hε⟩)
  let m := j + (K + 1)
  obtain ⟨y, hy, hyq⟩ := hj
  have hzero : (↑((m : ℝ) * a - y) : AddCircle b) = 0 := by
    change (y : AddCircle b) = m • (a : AddCircle b) at hyq
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hyq, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff b).mp hzero
  rw [zsmul_eq_mul] at hk
  have hym : y < (m : ℝ) * a := by
    have hyUpper : y < x + ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      linarith [hy.2]
    have hKm : (K : ℝ) ≤ m := by
      exact_mod_cast (show K ≤ m by dsimp [m]; omega)
    exact hyUpper.trans_le (((div_lt_iff₀ ha).mp hK).le.trans
      (mul_le_mul_of_nonneg_right hKm ha.le))
  have hkpos : 0 < k := by
    exact_mod_cast (pos_of_mul_pos_left (hk ▸ sub_pos.mpr hym) hb.le : 0 < (k : ℝ))
  refine ⟨y, hy, m, k.toNat, Nat.succ_pos (j + K), (by omega), ?_⟩
  have hcast : (k.toNat : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hkpos.le
  rw [hcast]
  linarith
end YeChenExp
