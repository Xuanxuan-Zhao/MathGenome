import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CVertical
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

private theorem logarithmic_derivative_bound {U : Set ℂ} {Q : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hQ : UnivalentOn U Q) (hQ' : DifferentiableOn ℂ (deriv Q) U)
    (hr : 0 < r) (hball : ball z r ⊆ U) :
    ‖deriv (deriv Q) z / deriv Q z‖ ≤ 4 / r := by
  let T : ℂ → ℂ := fun w => z + (r : ℂ) * w
  let f : ℂ → ℂ := Q ∘ T
  have hT : MapsTo T unitDisk (ball z r) := by
    intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [mem_ball, dist_eq_norm]
    simpa [T, norm_mul, abs_of_pos hr] using (mul_lt_mul_of_pos_left hw' hr)
  have ht (w : ℂ) : HasDerivAt T (r : ℂ) w := by
    simpa [T] using (((hasDerivAt_id w).const_mul (r : ℂ)).const_add z)
  have hf (w : ℂ) (hw : w ∈ unitDisk) :
      HasDerivAt f (deriv Q (T w) * (r : ℂ)) w :=
    (hQ.1.2 _ (hball (hT hw))).hasDerivAt.comp w (ht w)
  have hfu : UnivalentOn unitDisk f := by
    refine ⟨⟨isOpen_ball, fun w hw => (hf w hw).differentiableAt⟩, ?_⟩
    intro x hx y hy hxy
    have h := hQ.2 (hball (hT hx)) (hball (hT hy)) hxy
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel h)
  have hz := hball (mem_ball_self hr)
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hf0 : deriv f 0 = deriv Q z * (r : ℂ) := by simpa [T] using (hf 0 h0).deriv
  have hf'' : HasDerivAt (deriv f)
      ((deriv (deriv Q) z * (r : ℂ)) * (r : ℂ)) 0 := by
    have hd : HasDerivAt (deriv Q) (deriv (deriv Q) z) (T 0) := by
      simpa only [T, mul_zero, add_zero] using
        (hQ'.differentiableAt (hQ.1.1.mem_nhds hz)).hasDerivAt
    have hd' : HasDerivAt (fun w => deriv Q (T w)) (deriv (deriv Q) z * (r : ℂ)) 0 :=
      hd.comp 0 (ht 0)
    exact (hd'.mul_const (r : ℂ)).congr_of_eventuallyEq
      (Set.EqOn.eventuallyEq_of_mem (fun w hw => (hf w hw).deriv) (isOpen_ball.mem_nhds h0))
  have hb := koebe_preSchwarzian f hfu 0 h0
  simp only [norm_zero, ofReal_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul,
    map_zero, hf0, hf''.deriv] at hb
  have he : deriv (deriv Q) z * (r : ℂ) * (r : ℂ) / (2 * (deriv Q z * (r : ℂ))) =
      ((r : ℂ) / 2) * (deriv (deriv Q) z / deriv Q z) := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [show 2 * (deriv Q z * (r : ℂ)) = (2 * deriv Q z) * (r : ℂ) by ring,
      mul_div_mul_right _ _ hr', div_mul_div_comm]
    congr 1
    ring
  rw [he, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_two] at hb
  apply (le_div_iff₀ hr).mpr
  linarith

private theorem constant_of_vertical_periods {H : Set ℂ} {p : ℂ → ℂ}
    {G : AddSubgroup ℝ} (hG : Dense (G : Set ℝ))
    (hopen : IsOpen H) (hconn : IsPreconnected H) {z₀ : ℂ} (hz₀ : z₀ ∈ H)
    (hshift : ∀ {z : ℂ}, z ∈ H → ∀ t : ℝ, z + (t : ℂ) * I ∈ H)
    (hp : DifferentiableOn ℂ p H)
    (hperiod : ∀ t ∈ G, ∀ z ∈ H, p (z + (t : ℂ) * I) = p z) :
    ∀ z ∈ H, p z = p z₀ := by
  have hall (z : ℂ) (hz : z ∈ H) (t : ℝ) : p (z + (t : ℂ) * I) = p z := by
    have hcont : Continuous (fun t : ℝ => p (z + (t : ℂ) * I)) := by
      apply hp.continuousOn.comp_continuous (by fun_prop)
      exact hshift hz
    have hc : IsClosed {t : ℝ | p (z + (t : ℂ) * I) = p z} :=
      isClosed_eq hcont continuous_const
    exact (closure_minimal (fun s hs => hperiod s hs z hz) hc) (hG t)
  have hzero (z : ℂ) (hz : z ∈ H) : deriv p z = 0 := by
    let T : ℂ → ℂ := fun w => z + w * I
    have hT : HasDerivAt T I 0 := by
      simpa [T] using (((hasDerivAt_id (0 : ℂ)).mul_const I).const_add z)
    have hd := (hp.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hh : HasDerivAt (p ∘ T) (deriv p z * I) 0 :=
      HasDerivAt.comp 0 (by simpa [T] using hd) hT
    have hr := hh.comp_ofReal (z := (0 : ℝ))
    have he : (fun t : ℝ => (p ∘ T) (t : ℂ)) = (fun _ : ℝ => p z) :=
      funext (hall z hz)
    rw [he] at hr
    exact (mul_eq_zero.mp (hr.unique (hasDerivAt_const (0 : ℝ) (p z)))).resolve_right I_ne_zero
  exact hopen.eqOn_of_deriv_eq hconn hp (differentiableOn_const _)
    (fun z hz => by simpa only [deriv_const] using hzero z hz) hz₀ rfl

/-- A univalent map on a vertical half-plane is affine when its pulled-back
constant line field is invariant under a dense subgroup of vertical translations. -/
theorem affine_of_vertical_translation_invariance :
    Specs.YeChenExp.CVertical.affine_of_vertical_translation_invariance_type := by
  intro σ hσ H Q ω G hQ hω hG hinv
  change UnivalentOn H Q at hQ
  have hopen : IsOpen H := hQ.1.1
  have hconv : Convex ℝ H := by
    change Convex ℝ {z : ℂ | 0 < σ * z.re}
    exact convex_halfSpace_gt ((σ • reCLM).isLinear) 0
  have hpre := hconv.isPreconnected
  have hbase : (σ : ℂ) ∈ H := by
    change 0 < σ * ((σ : ℂ).re)
    rcases hσ with rfl | rfl <;> norm_num
  have hconn : IsConnected H := ⟨⟨_, hbase⟩, hpre⟩
  let T (t : ℝ) (z : ℂ) : ℂ := z + (t : ℂ) * I
  have hshift {z : ℂ} (hz : z ∈ H) (t : ℝ) : T t z ∈ H := by
    change 0 < σ * (T t z).re
    change 0 < σ * z.re at hz
    simpa [T, add_re, mul_re] using hz
  have ht (t : ℝ) (z : ℂ) : HasDerivAt (T t) 1 z := by
    simpa [T] using (hasDerivAt_id z).add_const ((t : ℂ) * I)
  have hQdiff : DifferentiableOn ℂ Q H := fun z hz => (hQ.1.2 z hz).differentiableWithinAt
  have hd := hQdiff.deriv hopen
  have hdd := hd.deriv hopen
  have hD (z : ℂ) (hz : z ∈ H) : HasDerivAt (deriv Q) (deriv (deriv Q) z) z :=
    (hd.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hn (z : ℂ) (hz : z ∈ H) : deriv Q z ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      H Q ⟨⟨_, hbase⟩, hopen, hpre⟩ hQ.1 hQ.2 z hz
  have hω' : ω ≠ 0 := by
    intro he
    simp [he] at hω
  let p : ℂ → ℂ := fun z => deriv (deriv Q) z / deriv Q z
  have hp : DifferentiableOn ℂ p H := hdd.div hd hn
  have hperiod (t : ℝ) (hmem : t ∈ G) (z : ℂ) (hz : z ∈ H) : p (T t z) = p z := by
    let ν : ℂ → ℂ := fun z => ω * ((starRingEnd ℂ) (deriv Q z) / deriv Q z)
    have hν : ContinuousOn ν H :=
      continuousOn_const.mul ((continuous_conj.comp_continuousOn hd.continuousOn).div
        hd.continuousOn hn)
    have hae : (ν ∘ T t) =ᵐ[planeArea.restrict H] ν := by
      filter_upwards [hinv t hmem] with w hw
      change ν (T t w) * ((starRingEnd ℂ) (deriv (T t) w) / deriv (T t) w) = ν w at hw
      simpa only [(ht t w).deriv, map_one, div_one, mul_one, Function.comp_apply] using hw
    have hνeq := Measure.eqOn_open_of_ae_eq hae hopen
      (hν.comp (by fun_prop : Continuous (T t)).continuousOn (fun w hw => hshift hw t)) hν
    let g : ℂ → ℂ := fun w => deriv Q (T t w) / deriv Q w
    have hgd : DifferentiableOn ℂ g H :=
      (hd.comp (fun w hw => (ht t w).differentiableAt.differentiableWithinAt)
        (fun w hw => hshift hw t)).div hd hn
    have hreal (w : ℂ) (hw : w ∈ H) : (g w).im = 0 := by
      have he := mul_left_cancel₀ hω' (hνeq hw)
      have hc := (div_eq_div_iff (hn _ (hshift hw t)) (hn w hw)).mp he
      apply Complex.conj_eq_iff_im.mp
      change (starRingEnd ℂ) (deriv Q (T t w) / deriv Q w) = deriv Q (T t w) / deriv Q w
      rw [map_div₀]
      exact (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr (hn w hw)) (hn w hw)).mpr
        (hc.trans (mul_comm _ _))
    obtain ⟨c, hc⟩ := (hgd.analyticOnNhd hopen).eq_const_of_im_eq_const
      hreal hopen hconn
    have heq : EqOn (fun w => deriv Q (T t w)) (fun w => c * deriv Q w) H :=
      fun w hw => (div_eq_iff (hn w hw)).mp (hc w hw)
    have hleft : HasDerivAt (fun w => deriv Q (T t w)) (deriv (deriv Q) (T t z)) z := by
      simpa only [mul_one, Function.comp_def] using (hD _ (hshift hz t)).comp z (ht t z)
    have heq' := hleft.unique (((hD z hz).const_mul c).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (hopen.mem_nhds hz)))
    change deriv (deriv Q) (T t z) / deriv Q (T t z) = deriv (deriv Q) z / deriv Q z
    have heqz : deriv Q (T t z) = c * deriv Q z := heq hz
    exact (div_eq_div_iff (hn _ (hshift hz t)) (hn z hz)).mpr (by rw [heq', heqz]; ring)
  have hpconst := constant_of_vertical_periods hG hopen hpre hbase hshift hp hperiod
  have hpzero : p (σ : ℂ) = 0 := by
    by_contra hne
    let R := 4 / ‖p (σ : ℂ)‖ + 1
    have hpos : 0 < ‖p (σ : ℂ)‖ := norm_pos_iff.mpr hne
    have hR : 0 < R := by dsimp [R]; positivity
    let z : ℂ := ((σ * R : ℝ) : ℂ)
    have hz : z ∈ H := by
      change 0 < σ * z.re
      rcases hσ with rfl | rfl <;> simpa [z] using hR
    have hball : ball z R ⊆ H := by
      intro w hw
      have hw' : |(w - z).re| < R := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hw)
      change 0 < σ * w.re
      rcases hσ with rfl | rfl <;>
        simp only [sub_re, z, ofReal_re, one_mul, neg_one_mul] at hw' ⊢ <;>
        rcases abs_lt.mp hw' with ⟨hl, hu⟩ <;> linarith
    have hb : ‖p z‖ ≤ 4 / R := logarithmic_derivative_bound hQ hd hR hball
    rw [hpconst z hz] at hb
    have hc := (le_div_iff₀ hR).mp hb
    have he : ‖p (σ : ℂ)‖ * R = 4 + ‖p (σ : ℂ)‖ := by
      dsimp [R]
      field_simp
    linarith
  have hsecond (z : ℂ) (hz : z ∈ H) : deriv (deriv Q) z = 0 :=
    (div_eq_zero_iff.mp ((hpconst z hz).trans hpzero)).resolve_right (hn z hz)
  have hfirst : EqOn (deriv Q) (fun _ => deriv Q (σ : ℂ)) H :=
    hopen.eqOn_of_deriv_eq hpre hd (differentiableOn_const _)
      (fun z hz => by simpa only [deriv_const] using hsecond z hz) hbase rfl
  let a := deriv Q (σ : ℂ)
  let b := Q (σ : ℂ) - a * (σ : ℂ)
  have ha (z : ℂ) : HasDerivAt (fun w => a * w + b) a z := by
    simpa using (((hasDerivAt_id z).const_mul a).add_const b)
  exact ⟨a, b, hopen.eqOn_of_deriv_eq hpre hQdiff
    (fun z _ => (ha z).differentiableAt.differentiableWithinAt)
    (fun z hz => (hfirst hz).trans (ha z).deriv.symm) hbase (by dsimp [b]; ring)⟩

end YeChenExp
