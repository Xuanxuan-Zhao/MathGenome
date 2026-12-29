import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_A01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GUnconditionalLogs
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLogConcaveEquality
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace A056.Geometry
open LogBody
open private posSet mid_mem flip_apply from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GUnconditionalLogs
variable {n : ℕ}

private def scaleExp (m : E n) : E n ≃ₗ[ℝ] E n where
  toFun x := WithLp.toLp 2 (fun i => Real.exp (m i / 2) * x i)
  invFun x := WithLp.toLp 2 (fun i => Real.exp (-m i / 2) * x i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' r x := by
    ext i
    simp [mul_left_comm]
  left_inv x := by
    ext i
    simp [neg_div, Real.exp_neg, Real.exp_ne_zero]
  right_inv x := by
    ext i
    simp [neg_div, Real.exp_neg, Real.exp_ne_zero]

private lemma scale_apply (m x : E n) (i : Fin n) :
    scaleExp m x i = Real.exp (m i / 2) * x i := rfl

private lemma scale_bound {K : Set (E n)} (hu : Unconditional K)
    (hv : Convex ℝ K) (hi : (interior K).Nonempty) (m : E n)
    (h : ∀ x, coordExp x ∈ interior K →
      coordExp ((1/2:ℝ) • x + (1/2:ℝ) • (x + m)) ∈ interior (unitBody (E n) : Set (E n))) :
    ∀ x ∈ K, ‖scaleExp m x‖ ≤ 1 := by
  have hp (z : E n) (hz : z ∈ interior K) (hzp : ∀ i, 0 < z i) :
      ‖scaleExp m z‖ ≤ 1 := by
    let x : E n := WithLp.toLp 2 (fun i => Real.log (z i))
    have ex : coordExp x = z := by
      ext i
      exact Real.exp_log (hzp i)
    have e : scaleExp m z = coordExp ((1/2:ℝ) • x + (1/2:ℝ) • (x + m)) := by
      ext i
      change Real.exp (m i / 2) * z i = Real.exp (1/2 * x i + 1/2 * (x i + m i))
      rw [show 1/2 * x i + 1/2 * (x i + m i) = m i / 2 + x i by ring, Real.exp_add]
      exact congrArg (Real.exp (m i / 2) * ·) (congrArg (fun w : E n => w i) ex.symm)
    rw [e]
    exact mem_closedBall_zero_iff.mp (interior_subset (h x (ex.symm ▸ hz)))
  have hc : IsClosed {x | ‖scaleExp m x‖ ≤ 1} :=
    isClosed_le (scaleExp m).toLinearMap.continuous_of_finiteDimensional.norm continuous_const
  suffices hs : interior K ⊆ {x | ‖scaleExp m x‖ ≤ 1} by
    have ht := closure_minimal hs hc
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hi] at ht
    exact fun _ hx => ht (subset_closure hx)
  intro x hx
  let s := fun i => decide (x i < 0)
  let y := flipSigns s x
  have hy := hu.interior_mem s hx
  let v : E n := WithLp.toLp 2 (fun _ => 1)
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
    have c : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hyb : ‖scaleExp m y‖ ≤ 1 := by
    apply hc.mem_of_tendsto ht
    filter_upwards [eventually_mem_nhdsWithin, ht.eventually (isOpen_interior.eventually_mem hy)]
      with t ht' hyt
    apply hp _ hyt
    intro i
    have hi' : 0 ≤ y i := by
      simp [y, flip_apply, s]
      split <;> linarith
    change 0 < y i + t * 1
    exact add_pos_of_nonneg_of_pos hi' (mul_pos ht' zero_lt_one)
  have en : ‖scaleExp m x‖ ^ 2 = ‖scaleExp m y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [scale_apply, y, flip_apply]
    split <;> simp
  change ‖scaleExp m x‖ ≤ 1
  nlinarith [norm_nonneg (scaleExp m y)]

private lemma rigidity {K : Set (E n)} (hc : IsCompact K) (hv : Convex ℝ K)
    (hz : 0 ∈ interior K) (hu : Unconditional K) (m : E n)
    (he : {y | 0 < density (diamondPolar K) y} =
      (fun x => x + m) '' {x | 0 < density K x}) : IsCenteredEllipsoid K := by
  obtain ⟨_, _, hpv, _, hpz, hb⟩ := diamondPolar_body hc hv hz
  rw [posSet, posSet] at he
  have hK := scale_bound hu hv ⟨0, hz⟩ m (by
    intro x hx
    apply mid_mem hx
    change x + m ∈ coordExp ⁻¹' interior (diamondPolar K)
    rw [he]
    exact ⟨x, hx, rfl⟩)
  have hP := scale_bound hu.polar hpv ⟨0, hpz⟩ (-m) (by
    intro y hy
    rw [add_comm]
    refine mid_mem (K := K) ?_ hy
    change y ∈ coordExp ⁻¹' interior (diamondPolar K) at hy
    rw [he] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using (show coordExp x ∈ interior K from hx))
  refine ⟨(scaleExp m).symm, Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨scaleExp m x, mem_closedBall_zero_iff.mpr (hK x hx),
      (scaleExp m).symm_apply_apply x⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    apply hb ▸ (show (scaleExp m).symm x ∈ diamondPolar (diamondPolar K) from ?_)
    intro y hy
    have e : ⟪(scaleExp m).symm x, y⟫ = ⟪x, scaleExp (-m) y⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      change y i * (Real.exp (-m i / 2) * x i) = Real.exp (-m i / 2) * y i * x i
      ring
    rw [e]
    exact (real_inner_le_norm _ _).trans
      (mul_le_one₀ hn (norm_nonneg _) (hP y hy))

private lemma regularLog {f : E n → ℝ} (hf : Regular f) : LogDensity f := by
  obtain ⟨hn,hi,ho,he,hc,hl,hd⟩ := hf
  exact ⟨hi,hn,ho,he,hc,fun x y t ht ht' =>
    hl x y (1-t) t (sub_pos.mpr ht') ht (sub_add_cancel _ _),hd⟩

theorem unconditionalPolarVolume : unconditionalPolarVolumeSpec := by
  intro n hn C hc hv hi hs
  obtain ⟨hz, hu, _, _, rf, rg, rh, hm, ef, eg, eh⟩ := unconditionalLogs hn C hc hv hi hs
  have hf := regularLog rf
  have hg := regularLog rg
  have hh := regularLog rh
  have half : (1:ℝ) - 1/2 = 1/2 := by norm_num
  let f := density C
  let g := density (diamondPolar C)
  let h := density (unitBody (E n) : Set (E n))
  have hp : ∀ x y, f x ^ (1 - 1/2 : ℝ) * g y ^ (1/2 : ℝ) ≤
      h ((1 - 1/2 : ℝ) • x + (1/2 : ℝ) • y) := by
    rw [half]
    exact hm
  have hle := (logConcaveMarginals f g h (1/2) hf hg hh (by norm_num) (by norm_num) hp).1
  have mass : (∫ x, f x) ^ (1 - 1/2 : ℝ) * (∫ x, g x) ^ (1/2 : ℝ) =
      Real.sqrt (volume C * volume (diamondPolar C)).toReal / 2^n := by
    unfold f g
    rw [ef, eg, half, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity), div_mul_div_comm, ← sq, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity), ENNReal.toReal_mul]
  have hfin : volume C * volume (diamondPolar C) ≠ ∞ :=
    ENNReal.mul_ne_top hc.measure_lt_top.ne
      (diamondPolar_body hc hv hz).2.2.2.1.measure_lt_top.ne
  have kb : κ n ≠ ∞ := (unitBody (E n)).isCompact.measure_lt_top.ne
  have hd : (0:ℝ) < 2^n := by positivity
  constructor
  · apply (ENNReal.toReal_le_toReal hfin (ENNReal.pow_ne_top kb)).mp
    rw [ENNReal.toReal_pow]
    rw [mass, show (∫ x, h x) = _ from eh] at hle
    exact (Real.sqrt_le_iff.mp ((div_le_div_iff_of_pos_right hd).mp hle)).2
  · intro he
    have eq : (∫ x, h x) = (∫ x, f x) ^ (1 - 1/2 : ℝ) * (∫ x, g x) ^ (1/2 : ℝ) := by
      rw [mass, he, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]
      exact eh
    exact rigidity hc hv hz hu _
      (logConcaveEquality f g h (1/2) hf hg hh (by norm_num) (by norm_num) hp eq)

end A056.Geometry
