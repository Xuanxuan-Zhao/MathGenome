import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.MovingFrequency
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Periodic

namespace ShiftLimits.MovingFrequency

open Filter Function Dynamics
open scoped Topology ENNReal
open MovingFrequencySpec

noncomputable section

abbrev torusStep := MovingFrequencySpec.step
abbrev startState := MovingFrequencySpec.initial
abbrev firstCoordinate := MovingFrequencySpec.observe

private theorem circle_dist (z w : Circle) : dist z w = ‖(z : ℂ) - w‖ := by
  change dist (z : ℂ) (w : ℂ) = _
  exact dist_eq_norm _ _

private theorem exp_dist_le (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x - y| := by
  rw [circle_dist]
  have hderiv (u : ℝ) :
      HasDerivAt (fun v : ℝ ↦ (Circle.exp v : ℂ))
        ((Circle.exp u : ℂ) * Complex.I) u := by
    have hh := (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, Circle.coe_exp] using hh.cexp
  simpa only [Real.norm_eq_abs, one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hderiv u).hasDerivWithinAt)
      (C := 1) (fun u _ ↦ by simp)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)

private theorem log_linear_error {u : ℝ} (hu : 0 ≤ u) : |Real.log (1 + u) - u| ≤ u^2 := by
  have hp : 0 < 1 + u := by positivity
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  have hhi := Real.log_le_sub_one_of_pos hp
  have hh : (1 + u)⁻¹ ≤ u ^ 2 - u + 1 := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg hu (sq_nonneg u)]
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem linear_approximation : linearApproximation := by
  intro X a t H j hX hXa _ ht hj
  have ha : 0 < a := hX.trans_le hXa
  have hja : 0 ≤ (j : ℝ) / a := by positivity
  have hl : Real.log (a + j) = Real.log a + Real.log (1 + j / a) := by
    rw [← Real.log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
  rw [initial, ← Circle.coe_mul, ← Circle.exp_add]
  calc
    _ ≤ |(-t * Real.log (a + j)) - (-t * Real.log a + -t * j / a)| :=
      by simpa only [circle_dist] using exp_dist_le (-t * Real.log (a + j)) (-t * Real.log a + -t * j / a)
    _ = |t| * |Real.log (1 + j / a) - j / a| := by
      rw [hl, show -t * (Real.log a + Real.log (1 + j / a)) -
        (-t * Real.log a + -t * j / a) = -t * (Real.log (1 + j / a) - j / a) by ring,
        abs_mul, abs_neg]
    _ ≤ X * ((j : ℝ) / a)^2 :=
      mul_le_mul ht (log_linear_error hja) (abs_nonneg _) hX.le
    _ ≤ X * ((H : ℝ) / X)^2 := by gcongr
    _ = (H : ℝ)^2 / X := by field_simp

private theorem step_iterate (p : Torus) (j : ℕ) :
    step^[j] p = (p.1 * p.2 ^ j, p.2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, step, pow_succ, mul_assoc]

theorem orbit_formula : orbitFormula := by
  refine ⟨continuous_fst.mul continuous_snd |>.prodMk continuous_snd,
    continuous_subtype_val.comp continuous_fst, ?_⟩
  intro a t j
  rw [step_iterate]
  change ((Circle.exp (-t * Real.log a) * Circle.exp (-t / a) ^ j : Circle) : ℂ) = _
  rw [← Circle.exp_natCast_mul, Circle.coe_mul, show (j : ℝ) * (-t / a) = -t * j / a by ring]
  rfl

private def meshAngle (M k : ℕ) : ℝ := (k : ℝ) / M - Real.pi

private theorem angle_mesh (M : ℕ) (hM : 0 < M) (z : Circle) :
    ∃ θ : ℝ, Circle.exp θ = z ∧
      ∃ k < 8 * M + 1, |θ - meshAngle M k| < 1 / (M : ℝ) := by
  let θ := Complex.arg (z : ℂ)
  have hangle : Circle.exp θ = z := by
    apply Subtype.ext
    simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  have habs := Complex.abs_arg_le_pi (z : ℂ)
  change |θ| ≤ Real.pi at habs
  have hnonneg : 0 ≤ θ + Real.pi := by linarith [(abs_le.mp habs).1]
  let x := (θ + Real.pi) * (M : ℝ)
  let k := ⌊x⌋₊
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h₁ : (k : ℝ) ≤ x := Nat.floor_le (by dsimp [x]; positivity)
  have h₂ : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx : x ≤ (8 : ℝ) * M := by
    dsimp [x]
    gcongr
    linarith [(abs_le.mp habs).2, Real.pi_lt_four]
  have hk : k ≤ 8 * M := by exact_mod_cast h₁.trans hx
  refine ⟨θ, hangle, k, by omega, ?_⟩
  have hl : (k : ℝ) / M ≤ θ + Real.pi := (div_le_iff₀ hM').2 h₁
  rw [meshAngle, abs_of_nonneg (by linarith)]
  apply (lt_div_iff₀ hM').2
  rw [show (θ - ((k : ℝ) / M - Real.pi)) * M = x - k by
    dsimp [x]; field_simp; ring]
  linarith

theorem polynomial_covers : polynomialCovers := by
  classical
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hK' : (0 : ℝ) < K := (by positivity : 0 < 1 / δ).trans hK
  refine ⟨(8 * K + 1)^2, fun H ↦ ?_⟩
  let M := K * (H + 1)
  have hM : 0 < M := Nat.mul_pos (by exact_mod_cast hK') (by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let r := Finset.range (8 * M + 1)
  let grid : ℕ × ℕ → Torus := fun (k,l) ↦ (Circle.exp (meshAngle M k), Circle.exp (meshAngle M l))
  refine ⟨(r ×ˢ r).image grid, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp only [r, Finset.card_product, Finset.card_range, ← pow_two]
    rw [← mul_pow]
    gcongr
    dsimp [M]
    nlinarith
  · intro p
    obtain ⟨θ, hθ, k, hk, hθk⟩ := angle_mesh M hM p.1
    obtain ⟨φ, hφ, l, hl, hφl⟩ := angle_mesh M hM p.2
    refine ⟨grid (k,l), Finset.mem_image.mpr ⟨(k,l), by simp [r, hk, hl], rfl⟩, ?_⟩
    have hd : (H + 1 : ℝ) * (1 / M) < δ := by
      rw [mul_one_div, div_lt_iff₀ hM']
      have hδK := (div_lt_iff₀ hδ).1 hK
      have h := mul_lt_mul_of_pos_right hδK (show 0 < (H : ℝ) + 1 by positivity)
      simpa [M, Nat.cast_mul, Nat.cast_add, mul_left_comm, mul_comm, mul_assoc] using h
    intro j hj
    have hjH : (j : ℝ) ≤ H := by exact_mod_cast hj.le
    have hq : 1 / (M : ℝ) ≤ (H + 1 : ℝ) * (1 / M) := by
      have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ H + 1 by linarith [Nat.cast_nonneg (α := ℝ) H])
        (show 0 ≤ 1 / (M : ℝ) by positivity)
      simpa only [one_mul] using hh
    rw [step_iterate, step_iterate, Prod.dist_eq]
    change max (dist (p.1 * p.2 ^ j)
      (Circle.exp (meshAngle M k) * Circle.exp (meshAngle M l) ^ j))
      (dist p.2 (Circle.exp (meshAngle M l))) < δ
    rw [← hθ, ← hφ, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul,
      ← Circle.exp_add, ← Circle.exp_add, max_lt_iff]
    refine ⟨(exp_dist_le _ _).trans_lt ?_, (exp_dist_le _ _).trans_lt (hφl.trans_le hq |>.trans hd)⟩
    rw [show θ + (j : ℝ) * φ - (meshAngle M k + j * meshAngle M l) =
      (θ - meshAngle M k) + j * (φ - meshAngle M l) by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
    apply lt_of_lt_of_le (add_lt_add_of_lt_of_le hθk
      (mul_le_mul_of_nonneg_left hφl.le (Nat.cast_nonneg j))) _
      |>.trans hd
    rw [add_mul, one_mul, add_comm ((H : ℝ) * (1 / M))]
    gcongr

private theorem polynomial_growth (C : ℕ) (hC : 0 < C) :
    ExpGrowth.expGrowthSup (fun n : ℕ ↦ ((C * (n + 1)^2 : ℕ) : ℝ≥0∞)) = 0 := by
  have h₁ : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    refine (show Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) by
      simpa using hi.const_add 1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    have hn' : (0 : ℝ) < n := by exact_mod_cast h
    field_simp
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / (n + 1)) *
        (((n : ℝ) + 1) / n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using (h₁.comp hn).mul hshift
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hreal : Tendsto (fun n : ℕ ↦ Real.log (C * ((n : ℝ) + 1)^2) / n) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ Real.log C * (n : ℝ)⁻¹ +
        2 * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hi.const_mul (Real.log C)).add (hlog.const_mul 2)
    refine hsum.congr' ?_
    filter_upwards with n
    rw [Real.log_mul (by exact_mod_cast hC.ne') (by positivity), Real.log_pow, add_div, mul_div_assoc,
      div_eq_mul_inv (Real.log C)]
    norm_num
  unfold ExpGrowth.expGrowthSup
  have he := EReal.tendsto_coe.2 hreal
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl]
  apply Filter.Tendsto.limsup_eq
  refine he.congr' ?_
  filter_upwards with n
  rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by positivity),
    ← EReal.coe_coe_eq_natCast, ← EReal.coe_div]
  push_cast
  rfl

theorem zero_entropy : zeroEntropy := by
  change coverEntropy step Set.univ = 0
  apply le_antisymm _ (coverEntropy_nonneg _ Set.univ_nonempty)
  unfold coverEntropy
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.mp hU
  have hball : {p : Torus × Torus | dist p.1 p.2 < δ} ⊆ U :=
    fun p hp ↦ hsub (a := p.1) (b := p.2) hp
  refine (coverEntropyEntourage_antitone step Set.univ hball).trans ?_
  obtain ⟨C, hC⟩ := polynomial_covers δ hδ
  have hbound (n : ℕ) :
      coverMincard step Set.univ {p : Torus × Torus | dist p.1 p.2 < δ} n ≤
        ((C + 1) * (n + 1)^2 : ℕ) := by
    obtain ⟨s, hs, hcover⟩ := hC n
    have hdyn : IsDynCoverOf step Set.univ {p : Torus × Torus | dist p.1 p.2 < δ} n s := by
      intro p _
      obtain ⟨q, hq, hclose⟩ := hcover p
      exact ⟨q, hq, mem_dynEntourage.mpr hclose⟩
    apply hdyn.coverMincard_le_card.trans
    exact_mod_cast hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  unfold coverEntropyEntourage
  refine (ExpGrowth.expGrowthSup_monotone (b := fun n ↦
    (((C + 1) * (n + 1)^2 : ℕ) : ℝ≥0∞)) (fun n ↦ ?_)).trans_eq
      (polynomial_growth (C + 1) (by omega))
  exact ENat.toENNReal_le_natCast.mpr (hbound n)

private theorem block_error (X t : ℝ) (a H j : ℕ) (hX : 0 < X)
    (hXa : X ≤ a) (ha : (a : ℝ) ≤ 2 * X) (ht : |t| ≤ X) (hj : j < H) :
    ‖((Phase.twist (-t) (a + j) : Circle) : ℂ) -
        observe (step^[j] (initial a t))‖ ≤ (H : ℝ)^2 / X := by
  rw [orbit_formula.2.2]
  simpa only [Phase.twist, Phase.ofFun, Nat.cast_add] using
    linear_approximation X a t H j hX hXa ha ht hj

theorem periodic_approximation : periodicApproximation := by
  intro w d hd hper
  let C : ℝ := ∑ m ∈ Finset.range d, ‖w m‖
  have hC (n : ℕ) : ‖w n‖ ≤ C := by
    rw [← hper.map_mod_nat n]
    exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (w m))
      (Finset.mem_range.2 (Nat.mod_lt n hd))
  refine ⟨C, (norm_nonneg (w 0)).trans (hC 0), ?_⟩
  intro X t a H j hX hXa ha ht hj
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hC _) (block_error X t a H j hX hXa ha ht hj) (norm_nonneg _) ((norm_nonneg (w 0)).trans (hC 0))

private theorem length_tendsto : Tendsto blockLength atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))

private theorem error_tendsto :
    Tendsto (fun X : ℝ ↦ (blockLength X : ℝ)^2 / X) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun X : ℝ ↦ X ^ (-(1 / 3 : ℝ)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hfloor : (blockLength X : ℝ) ≤ X ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    calc
      _ ≤ (X ^ (1 / 3 : ℝ))^2 / X := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_sub_one hX.ne']
        congr 1
        norm_num
  · exact tendsto_rpow_neg_atTop (by norm_num)

private theorem count_tendsto :
    Tendsto (fun X : ℝ ↦ (blockCount X : ℝ) / X) atTop (𝓝 0) := by
  have hlength : Tendsto (fun X : ℝ ↦ (blockLength X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp length_tendsto
  have hinv := tendsto_inv_atTop_zero.comp hlength
  apply squeeze_zero' (g := fun X : ℝ ↦ (blockLength X : ℝ)⁻¹ + X⁻¹)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [blockCount, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (X / (blockLength X : ℝ) + 1) / X := by
        have hdiv : ((⌊X⌋₊ / blockLength X : ℕ) : ℝ) ≤ X / (blockLength X : ℝ) :=
          Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX.le) (by positivity))
        gcongr
      _ = _ := by
        rw [add_div, div_eq_mul_inv X, mul_comm X, mul_div_assoc, div_self hX.ne', mul_one, one_div]
  · simpa using hinv.add tendsto_inv_atTop_zero

theorem dyadic_restarts : dyadicRestarts := by
  refine ⟨count_tendsto, error_tendsto, ?_⟩
  intro X n hX hXn hn
  have hX' : 0 < X := by linarith
  have hH : 0 < blockLength X :=
    Nat.floor_pos.mpr (Real.one_le_rpow hX (by norm_num))
  have hceil : ⌈X⌉₊ ≤ n := Nat.ceil_le.mpr hXn
  let m := n - ⌈X⌉₊
  let k := m / blockLength X
  let j := m % blockLength X
  have hj : j < blockLength X := Nat.mod_lt _ hH
  have hsplit : n = blockStart X k + j := by
    have h := Nat.mod_add_div m (blockLength X)
    rw [mul_comm (blockLength X)] at h
    dsimp [blockStart, k, j, m] at h ⊢
    omega
  have ha : blockStart X k ≤ n := by omega
  have ha₁ : X ≤ (blockStart X k : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (Nat.le_add_right ⌈X⌉₊ (k * blockLength X)))
  have ha₂ : (blockStart X k : ℝ) ≤ 2 * X := (by exact_mod_cast ha : (blockStart X k : ℝ) ≤ n).trans hn
  have hm : m ≤ ⌊X⌋₊ := by
    apply Nat.le_floor
    dsimp [m]
    rw [Nat.cast_sub hceil]
    linarith [Nat.le_ceil X]
  have hk : k < blockCount X := Nat.lt_succ_of_le (Nat.div_le_div_right hm)
  refine ⟨k, hk, j, hj, hsplit, ha₁, ha₂, fun t ht ↦ ?_⟩
  conv_lhs => rw [hsplit]
  exact block_error X t (blockStart X k) (blockLength X) j hX' ha₁ ha₂ ht hj

end
end ShiftLimits.MovingFrequency
