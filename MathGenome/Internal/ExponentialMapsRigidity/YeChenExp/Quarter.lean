import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Quarter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExteriorArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section

namespace YeChenExp

open Set Metric Filter D12Complex
open scoped Topology

private theorem ud_zero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
private theorem ud_open : IsOpen unitDisk := isOpen_ball
private theorem ud_nhds : unitDisk ∈ 𝓝 (0 : ℂ) := ud_open.mem_nhds ud_zero

private theorem ud_simplyConnected : IsSimplyConnected unitDisk := by
  let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
  exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk))

private theorem holo_of_diffOn {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : HolomorphicOn U f :=
  ⟨hU, fun _ hz => hf.differentiableAt (hU.mem_nhds hz)⟩

private theorem diffOn_of_holo {U : Set ℂ} {f : ℂ → ℂ}
    (hf : HolomorphicOn U f) : DifferentiableOn ℂ f U :=
  fun z hz => (hf.2 z hz).differentiableWithinAt

private theorem mul_dslope_zero (f : ℂ → ℂ) (z : ℂ) :
    z * dslope f 0 z = f z - f 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [dslope_of_ne f hz, slope_def_module]
    simp [hz]

private theorem second_deriv_mul_id {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) :
    deriv (deriv (fun z : ℂ => z * f z)) 0 = 2 * deriv f 0 := by
  have hEq : deriv (fun z : ℂ => z * f z) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => f z + z * deriv f z) := by
    filter_upwards [ud_nhds] with z hz
    have hd := (hf.differentiableAt (ud_open.mem_nhds hz)).hasDerivAt
    simpa using ((hasDerivAt_id z).fun_mul hd).deriv
  have h₀ := (hf.differentiableAt ud_nhds).hasDerivAt
  have h₁ := (hf.deriv ud_open).differentiableAt ud_nhds
  rw [hEq.deriv_eq]
  have h : HasDerivAt (fun z : ℂ => f z + z * deriv f z) _ 0 :=
    h₀.add ((hasDerivAt_id (0 : ℂ)).fun_mul h₁.hasDerivAt)
  rw [h.deriv]
  simp [two_mul]

private theorem deriv_dslope_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) :
    deriv (dslope f 0) 0 = deriv (deriv f) 0 / 2 := by
  have hd := (Complex.differentiableOn_dslope ud_nhds).2 hf
  have he : (fun z : ℂ => z * dslope f 0 z) = fun z => f z - f 0 :=
    funext (mul_dslope_zero f)
  have he' : deriv (fun z : ℂ => z * dslope f 0 z) = deriv f := by
    rw [he]
    funext z
    exact deriv_sub_const _
  have h := second_deriv_mul_id hd
  rw [he'] at h
  linear_combination -h / 2

private theorem square_mem_ud {z : ℂ} (hz : z ∈ unitDisk) : z ^ 2 ∈ unitDisk := by
  rw [show unitDisk = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  nlinarith [norm_nonneg z]

private theorem inverse_square_mem_ud {w : ℂ} (hw : 1 < ‖w‖) : w⁻¹ ^ 2 ∈ unitDisk := by
  apply square_mem_ud
  rw [show unitDisk = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff]
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hw

/-- The normalized inverse square-root transform on the exterior disk. Its square
is the reciprocal of the original map at the inverse square of the variable. -/
private theorem exterior_transform {f g : ℂ → ℂ} (hf : InjOn f unitDisk) (hf0 : f 0 = 0)
    (hg : DifferentiableOn ℂ g unitDisk)
    (hrel : ∀ z ∈ unitDisk, g z ^ 2 * dslope f 0 z = 1) :
    UnivalentOn {w : ℂ | 1 < ‖w‖} (fun w => w * g (w⁻¹ ^ 2)) := by
  have ho : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨⟨ho, ?_⟩, ?_⟩
  · intro w hw
    have hw' : 1 < ‖w‖ := hw
    have hn : w ≠ 0 := by rintro rfl; norm_num at hw'
    have hpow := (((hasDerivAt_id w).differentiableAt).inv hn).pow 2
    exact (hasDerivAt_id w).differentiableAt.mul
      ((hg.differentiableAt (ud_open.mem_nhds (inverse_square_mem_ud hw'))).comp w hpow)
  · intro w hw v hv he
    have hw' : 1 < ‖w‖ := hw
    have hv' : 1 < ‖v‖ := hv
    have hn : w ≠ 0 := by rintro rfl; norm_num at hw'
    have hm : v ≠ 0 := by rintro rfl; norm_num at hv'
    have hinv (x : ℂ) (hx : x ≠ 0) (hx' : 1 < ‖x‖) :
        (x * g (x⁻¹ ^ 2)) ^ 2 * f (x⁻¹ ^ 2) = 1 := by
      have he := mul_dslope_zero f (x⁻¹ ^ 2)
      rw [hf0, sub_zero] at he
      rw [← he, mul_pow]
      calc
        x ^ 2 * g (x⁻¹ ^ 2) ^ 2 * (x⁻¹ ^ 2 * dslope f 0 (x⁻¹ ^ 2)) =
            (x * x⁻¹) ^ 2 * (g (x⁻¹ ^ 2) ^ 2 * dslope f 0 (x⁻¹ ^ 2)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hx, hrel _ (inverse_square_mem_ud hx')]; simp
    change w * g (w⁻¹ ^ 2) = v * g (v⁻¹ ^ 2) at he
    have hW := hinv w hn hw'
    have hV := hinv v hm hv'
    have hne : (v * g (v⁻¹ ^ 2)) ^ 2 ≠ 0 := by intro h; rw [h, zero_mul] at hV; exact zero_ne_one hV
    rw [he] at hW
    have hsq := hf (inverse_square_mem_ud hw') (inverse_square_mem_ud hv')
      (mul_left_cancel₀ hne (hW.trans hV.symm))
    rw [hsq] at he
    apply mul_right_cancel₀ _ he
    intro h
    apply hne
    rw [h, mul_zero, zero_pow (by decide : 2 ≠ 0)]

private theorem exterior_transform_series {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g unitDisk)
    (hg0 : g 0 = 1) :
    ∃ b : ℕ → ℂ, b 0 = deriv g 0 ∧
      ∀ w : ℂ, 1 < ‖w‖ →
        HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (w * g (w⁻¹ ^ 2) - w - 0) := by
  -- Subtract the leading term through a divided difference at the origin.
  let k : ℂ → ℂ := fun z => z * dslope g 0 (z ^ 2)
  have hq := (Complex.differentiableOn_dslope ud_nhds).2 hg
  have hk : DifferentiableOn ℂ k unitDisk :=
    differentiableOn_id.mul (hq.comp (differentiableOn_id.pow 2) (fun _ hz => square_mem_ud hz))
  have hk0 : k 0 = 0 := zero_mul _
  have hkd : deriv k 0 = deriv g 0 := by
    have hq' : DifferentiableAt ℂ (dslope g 0) ((0 : ℂ) ^ 2) := by
      simpa using hq.differentiableAt ud_nhds
    have hd' : DifferentiableAt ℂ (fun z : ℂ => dslope g 0 (z ^ 2)) 0 :=
      hq'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).differentiableAt.pow 2)
    simpa [k, dslope_same] using ((hasDerivAt_id (0 : ℂ)).fun_mul hd'.hasDerivAt).deriv
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n k 0
  refine ⟨fun n => a (n + 1), by simp [a, hkd], ?_⟩
  intro w hw
  have hn : w ≠ 0 := by rintro rfl; norm_num at hw
  have hi : w⁻¹ ∈ unitDisk := by
    rw [show unitDisk = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff]
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hs : HasSum (fun n : ℕ => a n * w⁻¹ ^ n) (k w⁻¹) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_right_comm, mul_assoc] using
      (Complex.hasSum_taylorSeries_on_ball hk hi)
  have hs' := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.sum_range_one, pow_zero, mul_one, a, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, iteratedDeriv_zero, hk0, sub_zero] at hs' ⊢
  have he := mul_dslope_zero g (w⁻¹ ^ 2)
  rw [hg0] at he
  have hval : k w⁻¹ = w * g (w⁻¹ ^ 2) - w := by
    change w⁻¹ * dslope g 0 (w⁻¹ ^ 2) = _
    calc
      w⁻¹ * dslope g 0 (w⁻¹ ^ 2) = w * (w⁻¹ ^ 2 * dslope g 0 (w⁻¹ ^ 2)) := by
        field_simp [hn]
      _ = _ := by rw [he]; ring
  rwa [hval] at hs'

theorem second_coefficient_bound : Specs.YeChenExp.Quarter.second_coefficient_bound_type := by
  intro f hf hf0 hf1
  have hd := diffOn_of_holo hf.1
  have hq := (Complex.differentiableOn_dslope ud_nhds).2 hd
  have hq0 : dslope f 0 0 = 1 := by rw [dslope_same, hf1]
  have hn (z : ℂ) (hz : z ∈ unitDisk) : dslope f 0 z ≠ 0 := by
    intro h
    have hz0 : z = 0 := hf.2 hz ud_zero (sub_eq_zero.mp (by simpa [h] using (mul_dslope_zero f z).symm))
    rw [hz0, hq0] at h
    exact one_ne_zero h
  have hdom : IsDomain unitDisk :=
    ⟨⟨0, ud_zero⟩, ud_open, ud_simplyConnected.isPathConnected.isConnected.isPreconnected⟩
  obtain ⟨L, hL, he⟩ := exists_holomorphicLog unitDisk hdom ud_simplyConnected
    (dslope f 0) (holo_of_diffOn ud_open hq) hn
  -- Subtracting the logarithm at zero normalizes the square root there.
  let g : ℂ → ℂ := fun z => Complex.exp (-(L z - L 0) / 2)
  have hg0 : g 0 = 1 := by simp [g]
  have hg : DifferentiableOn ℂ g unitDisk :=
    ((diffOn_of_holo hL).sub_const (L 0) |>.neg |>.div_const 2).cexp
  have hrel (z : ℂ) (hz : z ∈ unitDisk) : g z ^ 2 * dslope f 0 z = 1 := by
    have hzexp := he z hz
    have h0exp := he 0 ud_zero
    rw [hq0] at h0exp
    rw [← hzexp, show g z ^ 2 = Complex.exp (-(L z - L 0)) by
      change Complex.exp (-(L z - L 0) / 2) ^ 2 = _;
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, ← Complex.exp_add]
    convert h0exp using 2
    ring
  have hderiv : 2 * deriv g 0 + deriv (dslope f 0) 0 = 0 := by
    have hEq : (fun z => g z ^ 2 * dslope f 0 z) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
      filter_upwards [ud_nhds] with z hz using hrel z hz
    have h := hEq.deriv_eq
    have hD : HasDerivAt (fun z => g z ^ 2 * dslope f 0 z) _ 0 :=
      (((hg.differentiableAt ud_nhds).hasDerivAt).pow 2).fun_mul
        (hq.differentiableAt ud_nhds).hasDerivAt
    rw [hD.deriv, deriv_const] at h
    simpa [hg0, hf1] using h
  obtain ⟨b, hb0, hb⟩ := exterior_transform_series hg hg0
  obtain ⟨hs, hsum⟩ := areaExterior (fun w => w * g (w⁻¹ ^ 2)) 0 b
    (exterior_transform hf.2 hf0 hg hrel) hb
  have hle := hs.le_tsum 0 (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))
  have hnorm : ‖deriv g 0‖ ≤ 1 := by
    have hh : ‖deriv g 0‖ ^ 2 ≤ 1 := by simpa [hb0] using hle.trans hsum
    nlinarith [norm_nonneg (deriv g 0)]
  have hc : deriv (deriv f) 0 / 2 = -(2 : ℂ) * deriv g 0 := by
    rw [← deriv_dslope_zero hd]
    linear_combination hderiv
  rw [hc, norm_mul, norm_neg, Complex.norm_ofNat]
  linarith

theorem omitted_value_bound : Specs.YeChenExp.Quarter.omitted_value_bound_type := by
  intro f c hf hf0 hf1 hc
  have hn (z : ℂ) (hz : z ∈ unitDisk) : c - f z ≠ 0 := by
    intro h
    exact hc ⟨z, hz, (sub_eq_zero.mp h).symm⟩
  have hc0 : c ≠ 0 := by simpa [hf0] using hn 0 ud_zero
  let h : ℂ → ℂ := fun z => c * f z / (c - f z)
  have hd := diffOn_of_holo hf.1
  have hh : DifferentiableOn ℂ h unitDisk :=
    (hd.const_mul c).div (hd.const_sub c) hn
  have hi : InjOn h unitDisk := by
    intro z hz w hw he
    apply hf.2 hz hw
    change c * f z / (c - f z) = c * f w / (c - f w) at he
    have he' := (div_eq_div_iff (hn z hz) (hn w hw)).mp he
    apply mul_left_cancel₀ (mul_ne_zero hc0 hc0)
    linear_combination he'
  -- The Möbius transform adds a term vanishing to second order at zero.
  let q := dslope f (0 : ℂ)
  let k : ℂ → ℂ := fun z => q z ^ 2 / (c - f z)
  have hk : DifferentiableOn ℂ k unitDisk :=
    ((Complex.differentiableOn_dslope ud_nhds).2 hd |>.pow 2).div
      (hd.const_sub c) hn
  have hk0 : k 0 = c⁻¹ := by simp [k, q, dslope_same, hf0, hf1, ← one_div]
  have heq : h =ᶠ[𝓝 (0 : ℂ)] (fun z => f z + z * (z * k z)) := by
    filter_upwards [ud_nhds] with z hz
    have hq : z * q z = f z := by simpa [hf0, q] using mul_dslope_zero f z
    change c * f z / (c - f z) = f z + z * (z * (q z ^ 2 / (c - f z)))
    field_simp [hn z hz]
    linear_combination -(f z + z * q z) * hq
  have h0 : h 0 = 0 := by simp [h, hf0]
  have hzk : DifferentiableOn ℂ (fun z => z * k z) unitDisk := differentiableOn_id.mul hk
  have hz2k : DifferentiableOn ℂ (fun z => z * (z * k z)) unitDisk :=
    differentiableOn_id.mul hzk
  have hzk' : HasDerivAt (fun z => z * k z) (c⁻¹) 0 := by
    simpa [hk0] using ((hasDerivAt_id (0 : ℂ)).fun_mul (hk.differentiableAt ud_nhds).hasDerivAt)
  have h1 : deriv h 0 = 1 := by
    have hD : HasDerivAt (fun z => f z + z * (z * k z)) _ 0 :=
      (hd.differentiableAt ud_nhds).hasDerivAt.add ((hasDerivAt_id (0 : ℂ)).fun_mul hzk')
    rw [heq.deriv_eq, hD.deriv]
    simp [hf1]
  have h2 : deriv (deriv h) 0 = deriv (deriv f) 0 + 2 * c⁻¹ := by
    have hsum : deriv (fun z => f z + z * (z * k z)) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => deriv f z + deriv (fun t => t * (t * k t)) z) := by
      filter_upwards [ud_nhds] with z hz
      exact (((hd.differentiableAt (ud_open.mem_nhds hz)).hasDerivAt).add
        (hz2k.differentiableAt (ud_open.mem_nhds hz)).hasDerivAt).deriv
    have hD : HasDerivAt (fun z => deriv f z + deriv (fun t => t * (t * k t)) z) _ 0 :=
      ((hd.deriv ud_open).differentiableAt ud_nhds).hasDerivAt.add
        ((hz2k.deriv ud_open).differentiableAt ud_nhds).hasDerivAt
    rw [heq.deriv.deriv_eq, hsum.deriv_eq, hD.deriv, second_deriv_mul_id hzk, hzk'.deriv]
  have hb := second_coefficient_bound f hf hf0 hf1
  have hb' := second_coefficient_bound h ⟨holo_of_diffOn ud_open hh, hi⟩ h0 h1
  have hsub : c⁻¹ = deriv (deriv h) 0 / 2 - deriv (deriv f) 0 / 2 := by
    linear_combination -h2 / 2
  have hc4 : ‖c⁻¹‖ ≤ 4 := calc
    ‖c⁻¹‖ = ‖deriv (deriv h) 0 / 2 - deriv (deriv f) 0 / 2‖ := by rw [← hsub]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 4 := by linarith
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr hc0)] at hc4
  linarith

private theorem affine_disk_maps {z : ℂ} {R : ℝ} (hR : 0 < R) :
    MapsTo (fun w : ℂ => z + (R : ℂ) * w) unitDisk (disk z R) := by
  intro w hw
  rw [show unitDisk = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at hw
  change dist (z + (R : ℂ) * w) z < R
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR]
  simpa using mul_lt_mul_of_pos_left hw hR

theorem quarter : Specs.YeChenExp.Quarter.quarter_type := by
  intro F z R hR hF y hy
  have hz : z ∈ disk z R := mem_ball_self hR
  have hd : DifferentiableAt ℂ F z := hF.1.2 z hz
  have hdom : IsDomain (disk z R) := ⟨⟨z, hz⟩, isOpen_ball, (convex_ball z R).isPreconnected⟩
  have hdz : deriv F z ≠ 0 :=
    UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero (disk z R) F
      hdom hF.1 hF.2 z hz
  let a : ℂ := (R : ℂ) * deriv F z
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have ha : a ≠ 0 := mul_ne_zero hRc hdz
  let f : ℂ → ℂ := fun w => (F (z + (R : ℂ) * w) - F z) / a
  have hA (w : ℂ) : HasDerivAt (fun t : ℂ => z + (R : ℂ) * t) (R : ℂ) w := by
    simpa using ((hasDerivAt_id w).const_mul (R : ℂ)).const_add z
  have hf : UnivalentOn unitDisk f := by
    refine ⟨⟨ud_open, fun w hw => ?_⟩, ?_⟩
    · exact ((hF.1.2 _ (affine_disk_maps hR hw)).comp w (hA w).differentiableAt
        |>.sub_const (F z)).div_const a
    · intro v hv w hw he
      have harg := hF.2 (affine_disk_maps hR hv) (affine_disk_maps hR hw)
        (sub_left_injective ((div_left_inj' ha).mp he))
      exact mul_left_cancel₀ hRc (add_left_cancel harg)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : deriv f 0 = 1 := by
    have hA0 : z + (R : ℂ) * 0 = z := by simp
    have hd' : HasDerivAt F (deriv F z) (z + (R : ℂ) * 0) := by rw [hA0]; exact hd.hasDerivAt
    have hh := (((hd'.comp (0 : ℂ) (hA 0)).sub_const (F z)).div_const a).deriv
    change deriv f 0 = deriv F z * (R : ℂ) / a at hh
    rw [hh, mul_comm (deriv F z), ← show a = _ from rfl, div_self ha]
  have hy' : ‖(y - F z) / a‖ < 1 / 4 := by
    have hnorm : ‖a‖ = R * ‖deriv F z‖ := by
      rw [show a = (R : ℂ) * deriv F z from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha), hnorm]
    change dist y (F z) < R * ‖deriv F z‖ / 4 at hy
    simpa [dist_eq_norm, div_eq_mul_inv, mul_comm, mul_left_comm] using hy
  have hm : (y - F z) / a ∈ f '' unitDisk := by
    by_contra hn
    exact (not_lt_of_ge (omitted_value_bound f _ hf hf0 hf1 hn)) hy'
  obtain ⟨w, hw, he⟩ := hm
  refine ⟨_, affine_disk_maps hR hw, ?_⟩
  have he' : F (z + (R : ℂ) * w) - F z = y - F z := (div_left_inj' ha).mp he
  exact sub_left_injective he'

theorem conformalRadius_boundary_bounds :
    Specs.YeChenExp.Quarter.conformalRadius_boundary_bounds_type := by
  intro U x hU hs hproper hx
  obtain ⟨y, hy, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  have hfcom : frontier U ⊆ Uᶜ := by rw [frontier, hU.interior_eq]; exact sdiff_subset_compl _ _
  have hdist : infDist x (frontier U) = infDist x Uᶜ := by
    exact le_antisymm ((infDist_le_dist_of_mem hy).trans_eq hyd.symm)
      (infDist_le_infDist_of_subset hfcom ⟨y, hy⟩)
  let R := infDist x Uᶜ
  have hR : 0 < R :=
    (hU.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.2 hproper)).mp (by simpa using hx)
  have hcomp : connectedComponentIn U x = U :=
    hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  have hRU := isRiemannComponent_of_domain hU hs hproper hx
  have hu := isRiemannComponent_of_domain ud_open ud_simplyConnected
    (by intro h; have hm : (1 : ℂ) ∈ unitDisk := h ▸ mem_univ _; rw [show unitDisk = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at hm; simp at hm)
    ud_zero
  have hunit : connectedComponentIn unitDisk (0 : ℂ) = unitDisk :=
    ud_simplyConnected.isPathConnected.isConnected.isPreconnected.connectedComponentIn ud_zero
  let A : ℂ → ℂ := fun w => x + (R : ℂ) * w
  have hA0 : A 0 = x := by simp [A]
  have hAd (w : ℂ) : HasDerivAt A (R : ℂ) w := by
    simpa [A] using ((hasDerivAt_id w).const_mul (R : ℂ)).const_add x
  have hLower : R ≤ conformalRadius U x := by
    have hmaps : MapsTo A (connectedComponentIn unitDisk 0) (connectedComponentIn U (A 0)) := by
      rw [hA0, hunit, hcomp]
      exact (affine_disk_maps hR).mono_right ball_infDist_compl_subset
    have hHol : HolomorphicOn (connectedComponentIn unitDisk 0) A := by
      rw [hunit]
      exact ⟨ud_open, fun w _ => (hAd w).differentiableAt⟩
    have hRU' : IsRiemannComponent U (A 0) := hA0 ▸ hRU
    have hh := conformalRadius_comp_le hu hRU' hHol hmaps
    rw [hA0, (hAd 0).deriv, conformalRadius_unitDisk ud_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hh
    exact hh
  let ψ := (normalizedRiemannPair U x).1
  obtain ⟨_, hp, hψ0, _⟩ := normalized_riemann_pair hRU
  change ψ 0 = x at hψ0
  have hUniv : UnivalentOn unitDisk ψ := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
  have hψmaps : MapsTo ψ unitDisk U := by
    have hm := hp.2.2.1
    rwa [hcomp] at hm
  have hCR : conformalRadius U x = ‖deriv ψ 0‖ :=
    conformalRadius_eq_norm_deriv hRU hp hψ0
  have hUpper : conformalRadius U x ≤ 4 * R := by
    by_contra! hh
    have hyball : y ∈ disk (ψ 0) (1 * ‖deriv ψ 0‖ / 4) := by
      change dist y (ψ 0) < _
      rw [hψ0, ← hCR, dist_comm, ← hyd, one_mul]
      change R < _
      linarith
    obtain ⟨w, hw, he⟩ := quarter ψ 0 1 zero_lt_one hUniv hyball
    exact hfcom hy (he ▸ hψmaps hw)
  rw [hdist]
  exact ⟨hLower, hUpper⟩

end YeChenExp
