import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.RingMetric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import Mathlib.Analysis.Complex.CoveringMap
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Function Filter Complex
open GermSpec LiftSpec RadiusSpec RingMetricSpec
open DiskSpec (unitDisk)
open scoped Topology ComplexConjugate

open private coordinate_order from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private inverse_pair_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

private abbrev PlaneCover := HolomorphicCover (E := .plane) (B := .plane)
private abbrev PlaneHolomorphic := Holomorphic (M := .plane) (N := .plane)

private theorem exp_cover {V : Set ℂ} (hV : IsOpen V) (hV₀ : V ⊆ {0}ᶜ) :
    PlaneCover (exp ⁻¹' V) V exp := by
  have hU : IsOpen (exp ⁻¹' V) := hV.preimage continuous_exp
  have hh : PlaneHolomorphic (exp ⁻¹' V) exp :=
    ⟨hU, fun _ _ => differentiableAt_exp⟩
  refine ⟨hh, hV, ⟨fun _ hx => hx, ?_, (isCoveringMapOn_exp.mono hV₀).isCoveringMap_restrictPreimage⟩, ?_⟩
  · intro y
    have he : exp (log (y : ℂ)) = y := exp_log (by simpa using hV₀ y.property)
    exact ⟨⟨log y, by rw [mem_preimage, he]; exact y.property⟩, Subtype.ext he⟩
  · have hn : GermSpec.ComponentwiseNonconstant (X := ℂ) (Y := ℂ) (exp ⁻¹' V) exp := by
      intro x hx heq
      have hnear : connectedComponentIn (exp ⁻¹' V) x ∈ 𝓝 x :=
        hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
      have he : exp =ᶠ[𝓝 x] fun _ => exp x := Filter.mem_of_superset hnear heq
      exact exp_ne_zero x (((hasDerivAt_exp x).congr_of_eventuallyEq he.symm).unique
        (hasDerivAt_const x (exp x)))
    intro x hx
    have hcritical := (Germs.derivative_order (M := .plane) (N := .plane) () () hh hn hx
      (by trivial) (by trivial)).2
    have hd : deriv exp x ≠ 0 := (hasDerivAt_exp x).deriv ▸ exp_ne_zero x
    have hncrit : ¬ 1 < degree (M := .plane) (N := .plane) exp x :=
      fun h => hd (hcritical.mp ⟨hx, h⟩)
    have hpos : 0 < degree (M := .plane) (N := .plane) exp x := by
      -- A nonconstant germ has positive order after subtracting its value.
      exact (coordinate_order (M := .plane) (N := .plane) hh hn hx
        (c := ()) (d := ()) (by trivial) (by trivial)).2
    obtain ⟨W, Z, g, hxW, heZ, hWU, hf, hg, hp, hq, hl, hr⟩ :=
      Germs.local_inverse hh hx (by omega)
    exact ⟨W, Z, g, hf.1, hg.1, hxW, heZ, hWU,
      fun y hy => hr hy ▸ hWU (hq hy), hp, hq, hl, hr, hg⟩

private theorem pointed_of_disk_cover {V : Set ℂ} {f : ℂ → ℂ}
    (hf : PlaneCover unitDisk V f) : PointedDiskCover (M := .plane) V (f 0) f := by
  obtain ⟨hm, hs, _⟩ := hf.2.2.1
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have himage : f '' unitDisk = V := by
    refine Subset.antisymm (image_subset_iff.mpr hm) ?_
    intro y hy
    obtain ⟨x, hxy⟩ := hs ⟨y, hy⟩
    exact ⟨x, x.property, congrArg Subtype.val hxy⟩
  have hc : IsPreconnected V := himage ▸
    (convex_ball (0 : ℂ) 1).isPreconnected.image f
      (fun x hx => (hf.1.2 x hx).continuousAt.continuousWithinAt)
  have heq : connectedComponentIn V (f 0) = V :=
    Subset.antisymm (connectedComponentIn_subset _ _) (hc.subset_connectedComponentIn (hm hzero) subset_rfl)
  exact ⟨hm hzero, heq.symm ▸ hf, rfl⟩

private def upperHalfPlane : Set ℂ := {w | 0 < w.im}

private theorem upperHalfPlane_open : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_im

private def diskToHalfPlane (v z : ℂ) : ℂ :=
  (v - conj v * z) / (1 - z)

private def halfPlaneToDisk (v w : ℂ) : ℂ :=
  (w - v) / (w - conj v)

private theorem disk_ne_one {z : ℂ} (hz : z ∈ unitDisk) : 1 - z ≠ 0 := by
  intro he
  have hz' : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
  simp [← sub_eq_zero.mp he] at hz'

private theorem halfPlane_den_ne {v w : ℂ} (hv : v ∈ upperHalfPlane)
    (hw : w ∈ upperHalfPlane) : w - conj v ≠ 0 := by
  have h : 0 < (w - conj v).im := by
    simp only [sub_im, conj_im, sub_neg_eq_add]
    exact add_pos hw hv
  intro he
  simp [he] at h

private theorem diskToHalfPlane_cover {v : ℂ} (hv : v ∈ upperHalfPlane) :
    PlaneCover unitDisk upperHalfPlane (diskToHalfPlane v) := by
  have hv' : 0 < v.im := hv
  have hf : MapsTo (diskToHalfPlane v) unitDisk upperHalfPlane := by
    intro z hz
    have hn : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
    have hzsq : normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
    change 0 < (diskToHalfPlane v z).im
    rw [diskToHalfPlane, div_im, ← sub_div]
    apply div_pos _ (normSq_pos.mpr (disk_ne_one hz))
    convert mul_pos hv' (sub_pos.mpr hzsq) using 1
    simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im, normSq_apply]
    ring
  have hg : MapsTo (halfPlaneToDisk v) upperHalfPlane unitDisk := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hlt : normSq (w - v) < normSq (w - conj v) := by
      simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
      nlinarith [mul_pos hv' hw']
    have hn : ‖w - v‖ < ‖w - conj v‖ := by
      rw [← Complex.sq_norm, ← Complex.sq_norm] at hlt
      nlinarith [norm_nonneg (w - v), norm_nonneg (w - conj v)]
    simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball, halfPlaneToDisk, norm_div,
      div_lt_one (norm_pos_iff.mpr (halfPlane_den_ne hv hw))] using hn
  refine inverse_pair_cover (M := .plane) (N := .plane) (g := halfPlaneToDisk v) ?_ ?_ hf hg ?_ ?_
  · refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
    unfold diskToHalfPlane
    exact (by fun_prop : DifferentiableAt ℂ (fun z => v - conj v * z) z).div
      (by fun_prop) (disk_ne_one hz)
  · refine ⟨upperHalfPlane_open, fun w hw => ?_⟩
    unfold halfPlaneToDisk
    exact (by fun_prop : DifferentiableAt ℂ (fun w => w - v) w).div
      (by fun_prop) (halfPlane_den_ne hv hw)
  · intro z hz
    have hd := halfPlane_den_ne hv (hf hz)
    change (diskToHalfPlane v z - v) / (diskToHalfPlane v z - conj v) = z
    apply (div_eq_iff hd).mpr
    unfold diskToHalfPlane
    field_simp [disk_ne_one hz]
    ring
  · intro w hw
    have hd := disk_ne_one (hg hw)
    change (v - conj v * halfPlaneToDisk v w) / (1 - halfPlaneToDisk v w) = w
    apply (div_eq_iff hd).mpr
    unfold halfPlaneToDisk
    field_simp [halfPlane_den_ne hv hw]
    ring

private theorem diskToHalfPlane_zero (v : ℂ) : diskToHalfPlane v 0 = v := by
  simp [diskToHalfPlane]

private theorem diskToHalfPlane_deriv (v : ℂ) :
    HasDerivAt (diskToHalfPlane v) (v - conj v) 0 := by
  unfold diskToHalfPlane
  convert ((hasDerivAt_const (0 : ℂ) v).sub ((hasDerivAt_id (0 : ℂ)).const_mul (conj v))).div
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))) (by simp) using 1
  · rfl
  · simp [sub_eq_add_neg, add_comm]

private theorem diskToHalfPlane_derivNorm {v : ℂ} (hv : v ∈ upperHalfPlane) :
    ‖v - conj v‖ = 2 * v.im := by
  have he : v - conj v = ((2 * v.im : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [he, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg (mul_nonneg (by norm_num) (show 0 ≤ v.im from hv.le))]

private def strip (A k : ℝ) : Set ℂ := {w | A < w.re ∧ w.re < A + k * Real.pi}

private def halfPlaneToStrip (A k : ℝ) (w : ℂ) : ℂ :=
  (A : ℂ) + (k : ℂ) * (-I) * log w

private def stripAngle (A k : ℝ) (w : ℂ) : ℂ :=
  I * (w - (A : ℂ)) / (k : ℂ)

private theorem stripAngle_im (A k : ℝ) (w : ℂ) :
    (stripAngle A k w).im = (w.re - A) / k := by
  simp [stripAngle, div_ofReal_im, mul_im]

private theorem stripAngle_bounds {A k : ℝ} (hk : 0 < k) {w : ℂ} (hw : w ∈ strip A k) :
    0 < (stripAngle A k w).im ∧ (stripAngle A k w).im < Real.pi := by
  rw [stripAngle_im]
  exact ⟨div_pos (sub_pos.mpr hw.1) hk, (div_lt_iff₀ hk).mpr (by linarith [hw.2])⟩

private theorem halfPlane_slit {w : ℂ} (hw : w ∈ upperHalfPlane) : w ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (show 0 < w.im from hw).ne')

private theorem halfPlaneToStrip_deriv (A k : ℝ) {w : ℂ} (hw : w ∈ upperHalfPlane) :
    HasDerivAt (halfPlaneToStrip A k) ((k : ℂ) * (-I) * w⁻¹) w := by
  exact ((hasDerivAt_log (halfPlane_slit hw)).const_mul ((k : ℂ) * (-I))).const_add (A : ℂ)

private theorem halfPlaneToStrip_right {A k : ℝ} (hk : 0 < k) {w : ℂ}
    (hw : w ∈ strip A k) : halfPlaneToStrip A k (exp (stripAngle A k w)) = w := by
  obtain ⟨hlo, hhi⟩ := stripAngle_bounds hk hw
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  unfold halfPlaneToStrip
  rw [log_exp (by linarith [Real.pi_pos]) hhi.le]
  have he : (k : ℂ) * (-I) * stripAngle A k w = w - (A : ℂ) := by
    unfold stripAngle
    rw [← mul_div_assoc]
    apply (div_eq_iff hk').mpr
    linear_combination (-(k : ℂ) * (w - (A : ℂ))) * I_mul_I
  rw [he]
  ring

private theorem halfPlaneToStrip_cover {A k : ℝ} (hk : 0 < k) :
    PlaneCover upperHalfPlane (strip A k) (halfPlaneToStrip A k) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hm : MapsTo (exp ∘ stripAngle A k) (strip A k) upperHalfPlane := by
    intro w hw
    obtain ⟨hlo, hhi⟩ := stripAngle_bounds hk hw
    change 0 < (exp (stripAngle A k w)).im
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hlo hhi)
  refine inverse_pair_cover (M := .plane) (N := .plane)
    (g := exp ∘ stripAngle A k) ⟨upperHalfPlane_open, fun _ hw =>
      (halfPlaneToStrip_deriv A k hw).differentiableAt⟩ ?_ ?_ hm ?_ ?_
  · refine ⟨(isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const), fun w hw => ?_⟩
    exact differentiableAt_exp.comp w (by unfold stripAngle; fun_prop)
  · intro w hw
    have hw' : 0 < w.im := hw
    have ha : 0 < arg w := lt_of_le_of_ne (arg_nonneg_iff.mpr hw'.le)
      (fun he => hw'.ne' ((arg_eq_zero_iff.mp he.symm).2))
    have hb : arg w < Real.pi := arg_lt_pi_iff.mpr (Or.inr hw'.ne')
    have he : (halfPlaneToStrip A k w).re = A + k * arg w := by
      simp [halfPlaneToStrip, mul_re, mul_im, log_im]
    exact ⟨by rw [he]; linarith [mul_pos hk ha],
      by rw [he]; linarith [mul_lt_mul_of_pos_left hb hk]⟩
  · intro w hw
    have he : stripAngle A k (halfPlaneToStrip A k w) = log w := by
      unfold stripAngle halfPlaneToStrip
      apply (div_eq_iff hk').mpr
      linear_combination (-((k : ℂ) * log w)) * I_mul_I
    change exp (stripAngle A k (halfPlaneToStrip A k w)) = w
    rw [he, exp_log (slitPlane_ne_zero (halfPlane_slit hw))]
  · exact fun _ hw => halfPlaneToStrip_right hk hw

private theorem exp_comp_deriv {f : ℂ → ℂ} {d x : ℂ} (hf : HasDerivAt f d x) :
    HasDerivAt (exp ∘ f) (exp (f x) * d) x :=
  (hasDerivAt_exp (f x)).comp x hf

private theorem annulus_disk_cover {a b : ℝ} {z : ℂ}
    (ha : 0 < a) (haz : a < ‖z‖) (hzb : ‖z‖ < b) :
    ∃ f : ℂ → ℂ, PlaneCover unitDisk {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} f ∧ f 0 = z ∧
      ‖deriv f 0‖ = 2 * (‖z‖ * (Real.log (b / a) / Real.pi) *
        Real.sin (Real.pi * Real.log (‖z‖ / a) / Real.log (b / a))) := by
  let V : Set ℂ := {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}
  let A := Real.log a
  let k := Real.log (b / a) / Real.pi
  have hb : 0 < b := ha.trans (haz.trans hzb)
  have hz : 0 < ‖z‖ := ha.trans haz
  have hk : 0 < k := div_pos (Real.log_pos ((one_lt_div ha).mpr (haz.trans hzb))) Real.pi_pos
  have hlog : A + k * Real.pi = Real.log b := by
    dsimp [A, k]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, Real.log_div hb.ne' ha.ne']
    ring
  have hpre : exp ⁻¹' V = strip A k := by
    ext w
    change a < ‖exp w‖ ∧ ‖exp w‖ < b ↔ A < w.re ∧ w.re < A + k * Real.pi
    rw [norm_exp, ← Real.exp_log ha, ← Real.exp_log hb, Real.exp_lt_exp, Real.exp_lt_exp, hlog]
  have hcov : PlaneCover (strip A k) V exp := hpre ▸ exp_cover
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (fun w hw => by exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (ha.trans hw.1)))
  let w := log z
  have hw : w ∈ strip A k := by
    change A < (log z).re ∧ (log z).re < A + k * Real.pi
    rw [log_re, hlog]
    exact ⟨Real.log_lt_log ha haz, Real.log_lt_log hz hzb⟩
  let v := exp (stripAngle A k w)
  obtain ⟨hlo, hhi⟩ := stripAngle_bounds hk hw
  have hv : v ∈ upperHalfPlane := by
    change 0 < (exp (stripAngle A k w)).im
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hlo hhi)
  have hstrip := halfPlaneToStrip_cover (A := A) hk
  have hwv : halfPlaneToStrip A k v = w := halfPlaneToStrip_right hk hw
  have hzw : exp w = z := exp_log (norm_pos_iff.mp hz)
  let f := exp ∘ halfPlaneToStrip A k ∘ diskToHalfPlane v
  have hf : PlaneCover unitDisk V f :=
    Lift.holomorphic_cover_comp (Lift.holomorphic_cover_comp (diskToHalfPlane_cover hv) hstrip) hcov
  have hf0 : f 0 = z := by simp [f, diskToHalfPlane_zero, hwv, hzw]
  refine ⟨f, hf, hf0, ?_⟩
  have hderiv : ‖deriv f 0‖ = ‖z‖ * k * (‖v‖⁻¹ * (2 * v.im)) := by
    have h := (exp_comp_deriv ((halfPlaneToStrip_deriv A k hv).comp_of_eq 0
      (diskToHalfPlane_deriv v) (diskToHalfPlane_zero v).symm)).deriv
    change deriv f 0 = f 0 * ((k : ℂ) * (-I) * v⁻¹ * (v - conj v)) at h
    rw [h, hf0, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_neg, norm_I, mul_one,
      Complex.norm_of_nonneg hk.le, diskToHalfPlane_derivNorm hv]
    ring
  rw [hderiv]
  have hratio : ‖v‖⁻¹ * (2 * v.im) = 2 * Real.sin ((stripAngle A k w).im) := by
    dsimp [v]
    rw [norm_exp, exp_im]
    field_simp
  rw [hratio, stripAngle_im]
  have harg : (w.re - A) / k = Real.pi * Real.log (‖z‖ / a) / Real.log (b / a) := by
    dsimp [w, A, k]
    rw [log_re, Real.log_div hz.ne' ha.ne', div_div_eq_mul_div, mul_comm]
  rw [harg]
  dsimp [k]
  ring

theorem annulus_isPlaneHyperbolic {a b : ℝ} (ha : 0 < a) :
    CoverdefsSpec.IsPlaneHyperbolic {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const), fun z hz => ?_⟩
  obtain ⟨f, hf, hf0, _⟩ := annulus_disk_cover ha hz.1 hz.2
  exact ⟨f, hf0 ▸ pointed_of_disk_cover hf⟩

theorem annulusHyperbolicDensity : annulusHyperbolicDensity_type := by
  intro a b z ha haz hzb
  obtain ⟨f, hf, hf0, hd⟩ := annulus_disk_cover ha haz hzb
  have hp := (pointedDiskCover_radius (pointed_of_disk_cover hf)).1
  rw [hf0] at hp
  change CoverdefsSpec.planeCoveringRadius {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} z = ‖deriv f 0‖ at hp
  rw [CoverdefsSpec.planeHyperbolicDensity, hp, hd]
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr (haz.trans hzb))
  have hangle₀ : 0 < Real.pi * Real.log (‖z‖ / a) / Real.log (b / a) :=
    div_pos (mul_pos Real.pi_pos (Real.log_pos ((one_lt_div ha).mpr haz))) hL
  have hangleπ : Real.pi * Real.log (‖z‖ / a) / Real.log (b / a) < Real.pi := by
    apply (div_lt_iff₀ hL).mpr
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos (ha.trans haz) ha) (div_lt_div_of_pos_right hzb ha)) Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi hangle₀ hangleπ
  have hn := (ha.trans haz).ne'
  field_simp

theorem annulusMiddleHyperbolicDensity : annulusMiddleHyperbolicDensity_type := by
  intro a b z ha hab hz
  have hb : 0 < b := ha.trans hab
  have habpos : 0 < a * b := mul_pos ha hb
  have hsq := Real.sq_sqrt habpos.le
  have has : a < ‖z‖ := by
    rw [hz]
    nlinarith [mul_pos ha (sub_pos.mpr hab), Real.sqrt_nonneg (a * b)]
  have hsb : ‖z‖ < b := by
    rw [hz]
    nlinarith [mul_pos hb (sub_pos.mpr hab), Real.sqrt_nonneg (a * b)]
  rw [annulusHyperbolicDensity ha has hsb]
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have he : Real.log (‖z‖ / a) = Real.log (b / a) / 2 := by
    rw [hz, Real.log_div (Real.sqrt_pos.mpr habpos).ne' ha.ne',
      Real.log_sqrt habpos.le, Real.log_mul ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
    ring
  rw [he, show Real.pi * (Real.log (b / a) / 2) / Real.log (b / a) = Real.pi / 2 by
    field_simp, Real.sin_pi_div_two, mul_one]

private theorem halfPlane_affine_cover (B : ℝ) :
    PlaneCover upperHalfPlane {w : ℂ | w.re < B} (fun t => (B : ℂ) + I * t) := by
  refine inverse_pair_cover (M := .plane) (N := .plane) (g := fun w => -I * (w - (B : ℂ))) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨upperHalfPlane_open, fun _ _ => by fun_prop⟩
  · exact ⟨isOpen_lt continuous_re continuous_const, fun _ _ => by fun_prop⟩
  · intro t ht
    change ((B : ℂ) + I * t).re < B
    have ht' : 0 < t.im := ht
    simpa [add_re, mul_re] using sub_lt_self B ht'
  · intro w hw
    change 0 < (-I * (w - (B : ℂ))).im
    simpa [mul_im, sub_re] using sub_pos.mpr (show w.re < B from hw)
  · intro t ht
    change -I * ((B : ℂ) + I * t - (B : ℂ)) = t
    linear_combination -t * I_mul_I
  · intro w hw
    change (B : ℂ) + I * (-I * (w - (B : ℂ))) = w
    linear_combination (-(w - (B : ℂ))) * I_mul_I

private theorem puncturedDisk_disk_cover {c z : ℂ} {b : ℝ}
    (hz : 0 < ‖z - c‖) (hzb : ‖z - c‖ < b) :
    ∃ f : ℂ → ℂ, PlaneCover unitDisk {w : ℂ | 0 < ‖w - c‖ ∧ ‖w - c‖ < b} f ∧ f 0 = z ∧
      ‖deriv f 0‖ = 2 * ‖z - c‖ * Real.log (b / ‖z - c‖) := by
  let V : Set ℂ := {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < b}
  let U : Set ℂ := {w : ℂ | 0 < ‖w - c‖ ∧ ‖w - c‖ < b}
  let B := Real.log b
  let w := log (z - c)
  let v := -I * (w - (B : ℂ))
  have hb : 0 < b := hz.trans hzb
  have hw : w.re < B := by
    dsimp [w, B]
    rw [log_re]
    exact Real.log_lt_log hz hzb
  have hv : v ∈ upperHalfPlane := by
    change 0 < (-I * (w - (B : ℂ))).im
    simpa [mul_im, sub_re] using sub_pos.mpr (show w.re < B from hw)
  have hwv : (B : ℂ) + I * v = w := by
    dsimp [v]
    linear_combination (-(w - (B : ℂ))) * I_mul_I
  have hzw : exp w = z - c := exp_log (norm_pos_iff.mp hz)
  have hpre : exp ⁻¹' V = {w : ℂ | w.re < B} := by
    ext t
    change 0 < ‖exp t‖ ∧ ‖exp t‖ < b ↔ t.re < B
    rw [norm_exp, and_iff_right (Real.exp_pos _), ← Real.exp_log hb, Real.exp_lt_exp]
  have hcov : PlaneCover {w : ℂ | w.re < B} V exp := hpre ▸ exp_cover
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (fun y hy => mem_compl_singleton_iff.mpr (norm_pos_iff.mp hy.1))
  have htrans : PlaneCover V U (fun y => y + c) := by
    refine inverse_pair_cover (M := .plane) (N := .plane) (g := fun y => y - c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨hcov.2.1, fun _ _ => by fun_prop⟩
    · exact ⟨(isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const),
        fun _ _ => by fun_prop⟩
    · intro y hy
      change 0 < ‖y + c - c‖ ∧ ‖y + c - c‖ < b
      simpa only [add_sub_cancel_right] using (show 0 < ‖y‖ ∧ ‖y‖ < b from hy)
    · exact fun _ hy => hy
    · intro y _
      exact add_sub_cancel_right y c
    · intro y _
      exact sub_add_cancel y c
  let f : ℂ → ℂ := fun t => exp ((B : ℂ) + I * diskToHalfPlane v t) + c
  have hf : PlaneCover unitDisk U f := Lift.holomorphic_cover_comp
    (Lift.holomorphic_cover_comp
      (Lift.holomorphic_cover_comp (diskToHalfPlane_cover hv) (halfPlane_affine_cover B)) hcov) htrans
  have hf0 : f 0 = z := by simp [f, diskToHalfPlane_zero, hwv, hzw]
  have hlin := ((diskToHalfPlane_deriv v).const_mul I).const_add (B : ℂ)
  have hd := ((exp_comp_deriv hlin).add_const c).deriv
  change deriv f 0 = _ at hd
  refine ⟨f, hf, hf0, ?_⟩
  rw [hd, diskToHalfPlane_zero, hwv, hzw, norm_mul, norm_mul,
    norm_I, one_mul, diskToHalfPlane_derivNorm hv]
  have him : v.im = Real.log (b / ‖z - c‖) := by
    simp [v, w, B, mul_im, sub_re, log_re, Real.log_div hb.ne' hz.ne']
  rw [him]
  ring

theorem puncturedDisk_isPlaneHyperbolic (c : ℂ) (b : ℝ) :
    CoverdefsSpec.IsPlaneHyperbolic {w : ℂ | 0 < ‖w - c‖ ∧ ‖w - c‖ < b} := by
  have hnorm : Continuous (fun w : ℂ => ‖w - c‖) := by fun_prop
  refine ⟨(isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const), fun z hz => ?_⟩
  obtain ⟨f, hf, hf0, _⟩ := puncturedDisk_disk_cover hz.1 hz.2
  exact ⟨f, hf0 ▸ pointed_of_disk_cover hf⟩

theorem puncturedDiskCoveringRadius : puncturedDiskCoveringRadius_type := by
  intro c z b hz hzb
  obtain ⟨f, hf, hf0, hd⟩ := puncturedDisk_disk_cover hz hzb
  have hp := (pointedDiskCover_radius (pointed_of_disk_cover hf)).1
  rw [hf0] at hp
  exact hp.trans hd

end YeChenII
