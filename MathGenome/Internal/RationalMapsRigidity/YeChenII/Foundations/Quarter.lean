import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Quarter
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.AreaExterior
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section

namespace YeChenII

open Set
open scoped Nat Topology

private abbrev U := DiskSpec.unitDisk

private theorem zero_mem_unit : (0 : ℂ) ∈ U := Metric.mem_ball_self zero_lt_one

private theorem unit_open : IsOpen U := Metric.isOpen_ball

private theorem unit_nhds : U ∈ 𝓝 (0 : ℂ) := unit_open.mem_nhds zero_mem_unit

private theorem unit_convex : Convex ℝ U := convex_ball _ _

private theorem mem_unit {z : ℂ} : z ∈ U ↔ ‖z‖ < 1 :=
  mem_ball_zero_iff

private theorem sq_maps_unit : MapsTo (fun z : ℂ => z ^ 2) U U := by
  intro z hz
  rw [mem_unit, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_unit.mp hz) (by decide)

private theorem unit_square_root {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q U)
    (hqn : ∀ z ∈ U, q z ≠ 0) (hq0 : q 0 = 1) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k U ∧ k 0 = 1 ∧ ∀ z ∈ U, k z ^ 2 = q z := by
  have hd : DiskSpec.IsDomain U :=
    ⟨⟨0, zero_mem_unit⟩, unit_open, unit_convex.isPreconnected⟩
  have : ContractibleSpace U := unit_convex.contractibleSpace ⟨0, zero_mem_unit⟩
  have hs : IsSimplyConnected U := by
    change SimplyConnectedSpace U
    infer_instance
  obtain ⟨r, hr, hr_sq⟩ := (simply_connected_planar_calculus U hd hs).2.2 q
    ⟨unit_open, fun z hz => hq.differentiableAt (unit_open.mem_nhds hz)⟩ hqn 2 (by decide)
  have hr0 : r 0 ^ 2 = 1 := (hr_sq 0 zero_mem_unit).trans hq0
  refine ⟨fun z => r 0 * r z, (differentiableOn_const (c := r 0)).mul
    (fun z hz => (hr.2 z hz).differentiableWithinAt), ?_, ?_⟩
  · simpa [pow_two] using hr0
  · intro z hz
    rw [mul_pow, hr0, one_mul, hr_sq z hz]

private theorem mul_dslope_zero {f : ℂ → ℂ} (h : f 0 = 0) (z : ℂ) :
    z * dslope f 0 z = f z := by
  simpa [h, smul_eq_mul] using sub_smul_dslope f 0 z

private theorem deriv_dslope_at_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0) : deriv (dslope f 0) 0 = iteratedDeriv 2 f 0 / 2 := by
  let u := dslope f 0
  have hu : DifferentiableOn ℂ u U := (Complex.differentiableOn_dslope unit_nhds).mpr hf
  have hu' := (hu.deriv unit_open).differentiableAt unit_nhds
  have he : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z => u z + z * deriv u z := by
    filter_upwards [unit_nhds] with z hz
    have hh := (hasDerivAt_id z).mul (hu.differentiableAt (unit_open.mem_nhds hz)).hasDerivAt
    have hfun : (fun x => x * u x) = f := funext (mul_dslope_zero hf0)
    change HasDerivAt (fun x => x * u x) _ z at hh
    rw [hfun] at hh
    simpa [add_comm] using hh.deriv
  have hd := (hu.differentiableAt unit_nhds).hasDerivAt.add ((hasDerivAt_id (0 : ℂ)).mul hu'.hasDerivAt)
  have hd' := (hd.congr_of_eventuallyEq he).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hd']
  simp only [id_eq, zero_mul, one_mul, add_zero]
  ring

private theorem exterior_of_root {f k : ℂ → ℂ} (hf : DiskSpec.UnivalentOn U f) (hf0 : f 0 = 0)
    (hk : DifferentiableOn ℂ k U) (hks : ∀ z ∈ U, k z ^ 2 = (dslope f 0 z)⁻¹)
    (hun : ∀ z ∈ U, dslope f 0 z ≠ 0) :
    DiskSpec.UnivalentOn {w : ℂ | 1 < ‖w‖} (fun w => w * k (w⁻¹ ^ 2)) := by
  have hn (w : ℂ) (hw : 1 < ‖w‖) : w ≠ 0 := by
    rintro rfl
    exact (by norm_num : ¬ (1 : ℝ) < 0) (by simpa only [norm_zero] using hw)
  have hm (w : ℂ) (hw : 1 < ‖w‖) : w⁻¹ ^ 2 ∈ U := by
    apply sq_maps_unit
    rw [mem_unit, norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hsq (w : ℂ) (hw : 1 < ‖w‖) :
      (w * k (w⁻¹ ^ 2)) ^ 2 = (f (w⁻¹ ^ 2))⁻¹ := by
    rw [mul_pow, hks _ (hm w hw), ← mul_dslope_zero hf0 (w⁻¹ ^ 2), mul_inv_rev, inv_pow,
      inv_inv, mul_comm]
  have hkn (w : ℂ) (hw : 1 < ‖w‖) : k (w⁻¹ ^ 2) ≠ 0 := by
    have h := inv_ne_zero (hun _ (hm w hw))
    rwa [← hks _ (hm w hw), pow_ne_zero_iff (by decide)] at h
  refine ⟨⟨isOpen_lt continuous_const continuous_norm, ?_⟩, ?_⟩
  · intro w hw
    have hi := ((differentiableAt_id : DifferentiableAt ℂ id w).inv (hn w hw)).pow 2
    exact differentiableAt_id.mul
      ((hk.differentiableAt (unit_open.mem_nhds (hm w hw))).comp w hi)
  · intro w hw v hv he
    change w * k (w⁻¹ ^ 2) = v * k (v⁻¹ ^ 2) at he
    have h : f (w⁻¹ ^ 2) = f (v⁻¹ ^ 2) := by
      apply inv_injective
      rw [← hsq w hw, ← hsq v hv, he]
    have hpow := hf.2 (hm w hw) (hm v hv) h
    rw [hpow] at he
    exact mul_right_cancel₀ (hkn v hv) he

private theorem exterior_root_coefficient {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k U)
    (hk0 : k 0 = 1)
    (hG : DiskSpec.UnivalentOn {w : ℂ | 1 < ‖w‖} (fun w => w * k (w⁻¹ ^ 2))) :
    ‖deriv k 0‖ ≤ 1 := by
  -- The Taylor series of L at zero supplies the Laurent tail by L(w⁻¹) = G(w) - w.
  let L : ℂ → ℂ := fun z => z * dslope k 0 (z ^ 2)
  have hd := (Complex.differentiableOn_dslope unit_nhds).mpr hk
  have hL : DifferentiableOn ℂ L U := differentiableOn_id.mul
    (hd.comp (differentiableOn_id.pow 2) sq_maps_unit)
  have hL₀ : L 0 = 0 := by simp [L]
  have hL' : deriv L 0 = deriv k 0 := by
    have hsq : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) 0 := differentiableAt_id.pow 2
    have hinner : DifferentiableAt ℂ (dslope k 0) ((fun z : ℂ => z ^ 2) 0) := by
      simpa using hd.differentiableAt unit_nhds
    have hh := hinner.comp 0 hsq
    have he := ((hasDerivAt_id (0 : ℂ)).mul hh.hasDerivAt).deriv
    change deriv L 0 = _ at he
    simpa only [id_eq, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, one_mul,
      Function.comp_apply, dslope_same] using he
  let a : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n L 0
  have hs (w : ℂ) (hw : 1 < ‖w‖) :
      HasSum (fun n : ℕ => a (n + 1) * w⁻¹ ^ (n + 1)) (w * k (w⁻¹ ^ 2) - w - 0) := by
    have hw' : w⁻¹ ∈ U := by
      rw [mem_unit, norm_inv]
      exact inv_lt_one_of_one_lt₀ hw
    have hseries : HasSum (fun n : ℕ => a n * w⁻¹ ^ n) (L w⁻¹) := by
      simpa [a, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using
        Complex.hasSum_taylorSeries_on_ball hL hw'
    have htail := (hasSum_nat_add_iff' 1).mpr hseries
    simp only [Finset.sum_range_one, a, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, hL₀, mul_zero, zero_mul, sub_zero] at htail
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact (by norm_num : ¬ (1 : ℝ) < 0) (by simpa only [norm_zero] using hw)
    have hvalue : L w⁻¹ = w * k (w⁻¹ ^ 2) - w := by
      have hh := sub_smul_dslope k 0 (w⁻¹ ^ 2)
      simp only [sub_zero, smul_eq_mul, hk0] at hh
      have hm := congrArg (fun y : ℂ => w * y) hh
      change w * (w⁻¹ ^ 2 * dslope k 0 (w⁻¹ ^ 2)) = w * (k (w⁻¹ ^ 2) - 1) at hm
      rw [← mul_assoc, pow_two, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul, mul_sub,
        mul_one] at hm
      simpa only [L, pow_two] using hm
    simpa only [a, sub_zero, hvalue] using htail
  obtain ⟨hsum, hle⟩ := areaExterior _ 0 (fun n => a (n + 1)) hG hs
  have hb := hsum.le_tsum 0 (fun n _ => mul_nonneg (by positivity) (sq_nonneg _))
  simp only [Nat.cast_zero, zero_add, one_mul, a, Nat.factorial_one, Nat.cast_one,
    inv_one, iteratedDeriv_one, hL'] at hb
  nlinarith [norm_nonneg (deriv k 0)]

theorem secondCoefficient_bound : QuarterSpec.secondCoefficient_bound_type := by
  intro f hf hf0 hf'
  let u := dslope f 0
  have hu : DifferentiableOn ℂ u U :=
    (Complex.differentiableOn_dslope unit_nhds).mpr (fun z hz => (hf.1.2 z hz).differentiableWithinAt)
  have hu0 : u 0 = 1 := (dslope_same f 0).trans hf'
  have hun (z : ℂ) (hz : z ∈ U) : u z ≠ 0 := by
    intro h
    have hz0 : z = 0 := hf.2 hz zero_mem_unit (by
      calc
        f z = z * u z := (mul_dslope_zero hf0 z).symm
        _ = f 0 := by rw [h, mul_zero, hf0])
    subst z
    exact one_ne_zero (hu0.symm.trans h)
  -- The exterior map w * k(w⁻¹ ^ 2) is the reciprocal of the odd square root
  -- of f(z ^ 2) evaluated at z = w⁻¹.
  obtain ⟨k, hk, hk0, hks⟩ := unit_square_root (hu.inv hun) (fun z hz => inv_ne_zero (hun z hz))
    (by simp [hu0])
  have hk' := exterior_root_coefficient hk hk0 (exterior_of_root hf hf0 hk hks hun)
  have he : (fun z => k z ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun z => (u z)⁻¹ :=
    Filter.eventually_of_mem unit_nhds hks
  have hleft := ((hk.differentiableAt unit_nhds).hasDerivAt.pow 2).deriv
  have hright := ((hu.differentiableAt unit_nhds).hasDerivAt.inv (by rw [hu0]; exact one_ne_zero)).deriv
  have hrel := he.deriv_eq
  change deriv (k ^ 2) 0 = deriv u⁻¹ 0 at hrel
  rw [hleft, hright, hk0, hu0] at hrel
  have hrel' : deriv u 0 = -(2 * deriv k 0) := by
    norm_num at hrel
    rw [hrel, neg_neg]
  rw [← deriv_dslope_at_zero (fun z hz => (hf.1.2 z hz).differentiableWithinAt) hf0]
  change ‖deriv u 0‖ ≤ 2
  rw [hrel', norm_neg, norm_mul, Complex.norm_two]
  linarith


theorem omittedValue_bound : QuarterSpec.omittedValue_bound_type := by
  intro f hf hf0 hf' c hc
  have hcf (z : ℂ) (hz : z ∈ U) : c - f z ≠ 0 :=
    sub_ne_zero.mpr (fun e => hc ⟨z, hz, e.symm⟩)
  have hc0 : c ≠ 0 := by simpa [hf0] using hcf 0 zero_mem_unit
  let g : ℂ → ℂ := fun z => c * f z / (c - f z)
  have hg : DiskSpec.UnivalentOn U g := by
    refine ⟨⟨unit_open, fun z hz => ((differentiableAt_const (c := c)).mul (hf.1.2 z hz)).div
      ((differentiableAt_const (c := c)).sub (hf.1.2 z hz)) (hcf z hz)⟩, ?_⟩
    intro x hx y hy h
    apply hf.2 hx hy
    change c * f x / (c - f x) = c * f y / (c - f y) at h
    have he := (div_eq_div_iff (hcf x hx) (hcf y hy)).mp h
    apply mul_left_cancel₀ (mul_ne_zero hc0 hc0)
    linear_combination he
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hfd := (hf.1.2 0 zero_mem_unit).hasDerivAt
  have hgd := ((hasDerivAt_const (0 : ℂ) c).mul hfd).div
    ((hasDerivAt_const (0 : ℂ) c).sub hfd) (hcf 0 zero_mem_unit)
  have hg' : deriv g 0 = 1 := by
    change deriv ((fun _ => c) * f / ((fun _ => c) - f)) 0 = 1
    rw [hgd.deriv]
    simp [hf0, hf', pow_two, hc0]
  let u := dslope f 0
  have hu : DifferentiableOn ℂ u U :=
    (Complex.differentiableOn_dslope unit_nhds).mpr (fun z hz => (hf.1.2 z hz).differentiableWithinAt)
  have hu0 : u 0 = 1 := (dslope_same f 0).trans hf'
  have he : dslope g 0 =ᶠ[𝓝 (0 : ℂ)] fun z => c * u z / (c - f z) := by
    filter_upwards [unit_nhds] with z hz
    by_cases hz0 : z = 0
    · subst z
      rw [dslope_same, hg', hu0, hf0, sub_zero, mul_one, div_self hc0]
    · apply mul_left_cancel₀ hz0
      rw [mul_dslope_zero hg0]
      change c * f z / (c - f z) = z * (c * u z / (c - f z))
      rw [mul_div_assoc', mul_left_comm z c, mul_dslope_zero hf0]
  have hd := ((hasDerivAt_const (0 : ℂ) c).mul (hu.differentiableAt unit_nhds).hasDerivAt).div
    ((hasDerivAt_const (0 : ℂ) c).sub hfd) (hcf 0 zero_mem_unit)
  have hshift : deriv (dslope g 0) 0 = deriv u 0 + c⁻¹ := by
    rw [he.deriv_eq]
    change deriv ((fun _ => c) * u / ((fun _ => c) - f)) 0 = _
    rw [hd.deriv]
    simp only [Pi.mul_apply, Pi.sub_apply, hf0, hf', hu0, sub_zero, zero_add,
      mul_one, zero_sub]
    field_simp
    ring
  have hb := secondCoefficient_bound f hf hf0 hf'
  have hb' := secondCoefficient_bound g hg hg0 hg'
  rw [← deriv_dslope_at_zero (fun z hz => (hf.1.2 z hz).differentiableWithinAt) hf0] at hb
  rw [← deriv_dslope_at_zero (fun z hz => (hg.1.2 z hz).differentiableWithinAt) hg0, hshift] at hb'
  have ht := norm_sub_le (deriv u 0 + c⁻¹) (deriv u 0)
  rw [add_sub_cancel_left, norm_inv] at ht
  have hinv : 1 / ‖c‖ ≤ 4 := by rw [one_div]; linarith
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have hp := (div_le_iff₀ (norm_pos_iff.mpr hc0)).mp hinv
  linarith

theorem quarter : QuarterSpec.quarter_type := by
  intro F z R hR hF y hy
  let d : ℂ := deriv F z * (R : ℂ)
  have hd_norm : ‖d‖ = R * ‖deriv F z‖ := by
    simp [d, Complex.norm_real, abs_of_pos hR, mul_comm]
  have hy' : ‖y - F z‖ < ‖d‖ / 4 := by
    rw [hd_norm]
    exact mem_ball_iff_norm.mp hy
  have hd : d ≠ 0 := by
    intro e
    rw [e, norm_zero, zero_div] at hy'
    exact (norm_nonneg _).not_gt hy'
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let T : ℂ → ℂ := fun w => z + (R : ℂ) * w
  have hT : MapsTo T U (DiskSpec.disk z R) := by
    intro w hw
    apply mem_ball_iff_norm.mpr
    have he : T w - z = (R : ℂ) * w := by dsimp [T]; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    simpa using mul_lt_mul_of_pos_left (mem_unit.mp hw) hR
  let f : ℂ → ℂ := fun w => (F (T w) - F z) / d
  have hTd (w : ℂ) : HasDerivAt T (R : ℂ) w := by
    simpa [T] using ((hasDerivAt_id w).const_mul (R : ℂ)).const_add z
  have hf : DiskSpec.UnivalentOn U f := by
    refine ⟨⟨unit_open, fun w hw =>
      (((hF.1.2 (T w) (hT hw)).comp w (hTd w).differentiableAt).sub_const _).div_const _⟩, ?_⟩
    intro a ha b hb hab
    change (F (T a) - F z) / d = (F (T b) - F z) / d at hab
    have he : F (T a) = F (T b) := sub_left_injective (div_left_inj' hd |>.mp hab)
    exact mul_left_cancel₀ hR0 (add_right_injective z (hF.2 (hT ha) (hT hb) he))
  have hT0 : T 0 = z := by simp [T]
  have hf0 : f 0 = 0 := by simp [f, hT0]
  have hzd : z ∈ DiskSpec.disk z R := Metric.mem_ball_self hR
  have hFD : HasDerivAt F (deriv F z) (T 0) := by
    rw [hT0]
    exact (hF.1.2 z hzd).hasDerivAt
  have hder := ((hFD.comp (0 : ℂ) (hTd 0)).sub_const (F z)).div_const d
  have hf' : deriv f 0 = 1 := by
    change HasDerivAt f (d / d) 0 at hder
    rw [hder.deriv, div_self hd]
  let c := (y - F z) / d
  have hcsmall : ‖c‖ < 1 / 4 := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hd)]
    linarith
  have hc : c ∈ f '' U := by
    by_contra hn
    exact hcsmall.not_ge (omittedValue_bound f hf hf0 hf' c hn)
  obtain ⟨w, hw, hw'⟩ := hc
  refine ⟨T w, hT hw, ?_⟩
  exact sub_left_injective (div_left_inj' hd |>.mp hw')

end YeChenII
