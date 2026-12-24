import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionQC
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionSobolev
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionAtInfinity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HomeomorphismDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Winding
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff unitInterval

namespace YeChenExp
open Specs.YeChenExp.MotionQC
open Specs.YeChenExp.Winding (ComplexCurve)

def HasAnalyticDistortion : HasAnalyticDistortion_type :=
  Specs.YeChenExp.MotionQC.HasAnalyticDistortion

open private realLinear_apply realLinear_det unitLoop continuous_unitLoop
  norm_unitLoop unitLoop_zero unitLoop_one winding_of_logLift
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HomeomorphismDerivative

open private gradient_mono gradient_congr_function inv_holomorphic punctured_open
  inv_fderiv inversion from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionAtInfinity
open private holomorphic_smooth_complex wirtinger_mul_left wirtingerBar_mul_left
  wirtinger_source wirtingerBar_source from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
open private ae_inv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

private def CircleBound (f : ℂ → ℂ) (K : ℝ) : Prop :=
  ∀ (x : ℂ) (r : ℝ), 0 < r → ∀ u ∈ sphere x r, ∀ v ∈ sphere x r,
    dist (f u) (f x) ≤ K * dist (f v) (f x)

private theorem derivative_circleBound {f : ℂ → ℂ} {K : ℝ} (h : CircleBound f K)
    {x : ℂ} {A : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt f A x)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖A u‖ ≤ K * ‖A v‖ := by
  apply le_of_tendsto_of_tendsto (hd.hasLineDerivAt u).tendsto_slope_zero_right.norm
    ((hd.hasLineDerivAt v).tendsto_slope_zero_right.norm.const_mul K)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have mem (w : ℂ) (hw : ‖w‖ = 1) : x + t • w ∈ sphere x t := by
    simp [Real.norm_of_nonneg ht.le, hw]
  have hh := h x t ht _ (mem u hu) _ (mem v hv)
  simp only [dist_eq_norm] at hh
  simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    _ ≤ t⁻¹ * (K * ‖f (x + t • v) - f x‖) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht.le)
    _ = _ := by ring

/-- The two stretch directions align the linear and antilinear terms or put
them in opposition. -/
private theorem wirtinger_bound_of_stretch {A : ℂ →L[ℝ] ℂ} {K : ℝ}
    (hK : 1 ≤ K) (hdet : 0 ≤ A.det)
    (hst : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖A u‖ ≤ K * ‖A v‖) :
    ‖wirtingerBar (A 1) (A Complex.I)‖ ≤
      (K - 1) / (K + 1) * ‖wirtinger (A 1) (A Complex.I)‖ := by
  let p := wirtinger (A 1) (A Complex.I)
  let q := wirtingerBar (A 1) (A Complex.I)
  change ‖q‖ ≤ (K - 1) / (K + 1) * ‖p‖
  have hqp : ‖q‖ ≤ ‖p‖ := by
    rw [realLinear_det] at hdet
    change 0 ≤ ‖p‖ ^ 2 - ‖q‖ ^ 2 at hdet
    nlinarith [norm_nonneg q, norm_nonneg p]
  by_cases hq : q = 0
  · rw [hq, norm_zero]
    positivity
  have hp : p ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hq).trans_le hqp)
  let b : ℂ := (‖p‖ : ℂ) * q / ((‖q‖ : ℂ) * p)
  have hb : ‖b‖ = 1 := by
    simp only [b, norm_div, norm_mul, norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [mul_comm ‖p‖, div_self (mul_ne_zero (norm_ne_zero_iff.mpr hq) (norm_ne_zero_iff.mpr hp))]
  let w := exp (((arg b / 2 : ℝ) : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
  have hw2 : w ^ 2 = b := by
    dsimp only [w]
    rw [pow_two, ← exp_add]
    have hc := norm_mul_exp_arg_mul_I b
    rw [hb, ofReal_one, one_mul] at hc
    calc
      _ = exp ((arg b : ℂ) * Complex.I) := by push_cast; congr 1; ring
      _ = b := hc
  have hwstar : w * star w = 1 := by
    change w * (starRingEnd ℂ) w = 1
    rw [Complex.mul_conj, normSq_eq_norm_sq, hw]
    norm_num
  have hw' : ‖w * Complex.I‖ = 1 := by simp [hw]
  have hqform : q * star w = ((‖q‖ / ‖p‖ : ℝ) : ℂ) * (p * w) := by
    have hpb : ((‖q‖ : ℂ) * p) * (w * w) = (‖p‖ : ℂ) * q := by
      rw [← pow_two, hw2]
      dsimp [b]
      field_simp [hp, ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)]
    have hh := congrArg (fun z : ℂ => z * star w) hpb
    have he : ((‖q‖ : ℂ) * p) * (w * w) * star w = (‖q‖ : ℂ) * (p * w) := by
      calc
        _ = (‖q‖ : ℂ) * p * w * (w * star w) := by ring
        _ = _ := by rw [hwstar, mul_one, mul_assoc]
    change _ * star w = _ * star w at hh
    rw [he, mul_assoc] at hh
    push_cast
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp))).2
    linear_combination -hh
  have hplus : ‖A w‖ = ‖p‖ + ‖q‖ := by
    rw [realLinear_apply]
    change ‖p * w + q * star w‖ = _
    rw [hqform, ← one_add_mul, norm_mul, norm_mul, hw, mul_one]
    rw [show (1 + ((‖q‖ / ‖p‖ : ℝ) : ℂ)) = ((1 + ‖q‖ / ‖p‖ : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [norm_ne_zero_iff.mpr hp]
  have hminus : ‖A (w * Complex.I)‖ = ‖p‖ - ‖q‖ := by
    rw [realLinear_apply]
    change ‖p * (w * Complex.I) + q * star (w * Complex.I)‖ = _
    rw [star_mul, show star Complex.I = -Complex.I from conj_I]
    rw [show p * (w * Complex.I) + q * (-Complex.I * star w) =
      (p * w - q * star w) * Complex.I by ring, hqform, ← one_sub_mul,
      norm_mul, norm_I, mul_one, norm_mul, norm_mul, hw, mul_one]
    rw [show (1 - ((‖q‖ / ‖p‖ : ℝ) : ℂ)) = ((1 - ‖q‖ / ‖p‖ : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (norm_pos_iff.mpr hp)).2 hqp))]
    field_simp [norm_ne_zero_iff.mpr hp]
  have hh := hst w (w * Complex.I) hw hw'
  rw [hplus, hminus] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < K + 1)]
  nlinarith only [hh]

private def circlePoint (x : ℂ) (r : ℝ) (t : I) : ℂ :=
  x + (r : ℂ) * unitLoop t

private theorem continuous_circlePoint (x : ℂ) (r : ℝ) : Continuous (circlePoint x r) :=
  continuous_const.add (continuous_const.mul continuous_unitLoop)

private theorem circlePoint_dist (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    dist (circlePoint x r t) x = r := by
  simp [circlePoint, dist_eq_norm, norm_unitLoop, abs_of_nonneg hr]

private theorem circlePoint_end (x : ℂ) (r : ℝ) : circlePoint x r 1 = circlePoint x r 0 := by
  simp [circlePoint, unitLoop_zero, unitLoop_one]

private theorem positive_of_winding {f : ℝ → ℂ} (γ : ComplexCurve)
    (hf : ∀ t : I, γ t = f t) (hγ : γ 1 = γ 0)
    (hn : ∀ t, γ t ≠ 0) (hw : winding γ 0 = 1) :
    HasPositiveUnitWinding f := by
  obtain ⟨θ, he, ht⟩ := winding_argument γ 0 hγ hn
  refine ⟨fun t ht => hf ⟨t, ht⟩ ▸ hn ⟨t, ht⟩, fun t => θ (projIcc 0 1 zero_le_one t),
    (θ.continuous.comp continuous_projIcc).continuousOn, ?_, ?_⟩
  · rw [hw] at ht
    have hj : θ 1 - θ 0 = 2 * Real.pi := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      exact ((div_eq_iff hpi).mp (by simpa using ht.symm)).trans (one_mul _)
    simpa using hj
  · intro t ht'
    have ht'' := he ⟨t, ht'⟩
    rw [sub_zero, hf] at ht''
    change f t / (‖f t‖ : ℂ) = exp ((θ (projIcc 0 1 zero_le_one t) : ℂ) * Complex.I)
    rw [show projIcc 0 1 zero_le_one t = (⟨t, ht'⟩ : I) from projIcc_of_mem zero_le_one ht']
    apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      (hf ⟨t, ht'⟩ ▸ hn ⟨t, ht'⟩)))).2
    simpa [mul_comm] using ht''

/-- The greatest displacement from the image of the center on a closed disk
is attained on the circle, by openness of the homeomorphism. -/
private theorem exists_circle_ge (e : ℂ ≃ₜ ℂ) {x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hy : y ∈ closedBall x r) :
    ∃ v ∈ sphere x r, dist (e y) (e x) ≤ dist (e v) (e x) := by
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨y, hy⟩ (e.continuous.dist continuous_const).continuousOn
  have hv' : v ∈ sphere x r := by
    apply mem_sphere.mpr
    apply le_antisymm (mem_closedBall.mp hv)
    by_contra! h
    have hb : v ∈ ball x r := h
    have hne : e v - e x ≠ 0 := by
      have hc : circlePoint x r 0 ∈ closedBall x r := by
        rw [mem_closedBall, circlePoint_dist x hr.le]
      have hcx : circlePoint x r 0 ≠ x := by
        intro he
        have he' := circlePoint_dist x hr.le 0
        rw [he, dist_self] at he'
        linarith
      have hn := (dist_pos.mpr (e.injective.ne hcx)).trans_le (hm hc)
      exact sub_ne_zero.mpr (dist_pos.mp hn)
    let f : ℝ → ℂ := fun s => e v + s • (e v - e x)
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hmem : f 0 ∈ e '' ball x r := ⟨v, hb, by simp [f]⟩
    have hn : ∀ᶠ s in 𝓝 (0 : ℝ), f s ∈ e '' ball x r :=
      hf.continuousAt.eventually_mem ((e.isOpenMap _ isOpen_ball).mem_nhds hmem)
    obtain ⟨s, ⟨w, hw, hwe⟩, hs⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0)).exists
    have hle := hm (ball_subset_closedBall hw)
    change dist (e w) (e x) ≤ dist (e v) (e x) at hle
    rw [hwe, dist_eq_norm, dist_eq_norm, show f s - e x = (1 + s) • (e v - e x) by
      simp only [f, add_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by
        have : 0 < s := hs
        linarith)] at hle
    nlinarith [mul_pos (show 0 < s from hs) (norm_pos_iff.mpr hne)]
  exact ⟨v, hv', hm hy⟩

private theorem motion_continuousAt {a : ℂ} {R : ℝ} {t₀ : ℂ} {h H : ℂ → ℂ → ℂ}
    (hm : Specs.YeChenExp.MotionExtension.IsMotionExtension (ball a R) t₀ h H)
    {t : ℂ} (ht : t ∈ ball a R) (x : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ => H p.1 p.2) (t, x) := by
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds ht)
  have hC : closedBall t (δ / 2) ⊆ ball a R := fun v hv =>
    hδsub (mem_ball.mpr ((mem_closedBall.mp hv).trans_lt (half_lt_self hδ)))
  obtain ⟨K, hK, hbound⟩ := hm.2.2.2 _ (isCompact_closedBall _ _) hC
  have hCmem : closedBall t (δ / 2) ∈ 𝓝 t := closedBall_mem_nhds _ (by positivity)
  have hc (z : ℂ) : ContinuousAt (fun v => H v z) t := ((hm.2.1 z).2 t ht).continuousAt
  have hslice (v : ℂ) (hv : v ∈ ball a R) : ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = H v z := by
    obtain ⟨e, _, he, _, _⟩ := (hm.2.2.1 v hv).2.2.1
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hslice t ht
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hsmall : 0 < ε / (2 * K) := by positivity
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.mp (by
    simpa only [he] using (e.continuous.continuousAt : ContinuousAt (e : ℂ → ℂ) x)) _ (half_pos hsmall)
  let r := ρ / 2
  have hr : 0 < r := by positivity
  let z := circlePoint x r 0
  have hzdist : dist z x = r := circlePoint_dist x hr.le 0
  have hzt := hnear (x := z) (by rw [hzdist]; exact half_lt_self hρ)
  have hAB : ∀ᶠ v in 𝓝 t, dist (H v z) (H v x) < ε / (2 * K) :=
    ((hc z).dist (hc x)).eventually_lt continuousAt_const (by simpa only [he] using hzt.trans (half_lt_self hsmall))
  have hAx : ∀ᶠ v in 𝓝 t, dist (H v x) (H t x) < ε / 2 :=
    (hc x).eventually (ball_mem_nhds _ (half_pos hε))
  have ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (t, x),
      p.1 ∈ closedBall t (δ / 2) ∧ dist (H p.1 z) (H p.1 x) < ε / (2 * K) ∧
        dist (H p.1 x) (H t x) < ε / 2 ∧ p.2 ∈ ball x r := by
    have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 (t, x)) (𝓝 t) :=
      continuous_fst.continuousAt
    have hsnd : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (t, x)) (𝓝 x) :=
      continuous_snd.continuousAt
    filter_upwards [hfst hCmem, hfst.eventually hAB, hfst.eventually hAx,
      hsnd (ball_mem_nhds x hr)] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [ev] with p ⟨hp, hz, hx, hy⟩
  obtain ⟨E, hE⟩ := hslice p.1 (hC hp)
  obtain ⟨v, hv, hh⟩ := exists_circle_ge E hr (ball_subset_closedBall hy)
  simp only [hE] at hh
  have hupper := hh.trans (hbound p.1 hp x r hr v hv z (mem_sphere.mpr hzdist))
  calc
    dist _ _ ≤ dist (H p.1 p.2) (H p.1 x) + dist (H p.1 x) (H t x) := dist_triangle .. 
    _ < K * (ε / (2 * K)) + ε / 2 :=
      add_lt_add (hupper.trans_lt (mul_lt_mul_of_pos_left hz (by linarith))) hx
    _ = ε := by field_simp; ring

private def motionChart (c : SphereChart) : OpenPartialHomeomorph Sphere ℂ := by
  have hc : IsOpen (sphereChart c).source ∧ IsOpen (sphereChart c).target ∧
      ∃ e : PartialHomeomorph Sphere ℂ, e.toPartialEquiv = sphereChart c := by
    cases c
    · exact D12Complex.finiteChart_homeomorph
    · exact D12Complex.infinityChart_homeomorph
  let e := hc.2.2.choose
  have he := hc.2.2.choose_spec
  exact { toPartialEquiv := sphereChart c
          open_source := hc.1
          open_target := hc.2.1
          continuousOn_toFun := by rw [← he]; exact e.continuousOn
          continuousOn_invFun := by rw [← he]; exact e.continuousOn_symm }

private theorem motionChart_target (c : SphereChart) : (motionChart c).target = univ := by
  cases c <;> rfl

private theorem continuous_motionChart_symm (c : SphereChart) :
    Continuous ((motionChart c).symm : ℂ → Sphere) :=
  continuousOn_univ.mp ((motionChart_target c) ▸ (motionChart c).continuousOn_symm)

private def motionChartMap (E : Sphere ≃ₜ Sphere) (c d : SphereChart) :
    OpenPartialHomeomorph ℂ ℂ :=
  (motionChart c).symm.trans (E.toOpenPartialHomeomorph.trans (motionChart d))

private theorem motionChartMap_source (E : Sphere ≃ₜ Sphere) (c d : SphereChart) :
    (motionChartMap E c d).source = chartMapDomain E c d := by
  dsimp only [motionChartMap]
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  change (motionChart c).target ∩ (motionChart c).symm ⁻¹'
    (univ ∩ E ⁻¹' (motionChart d).source) = _
  rw [univ_inter]
  rfl

private theorem analytic_distortion_in_charts (e : ℂ ≃ₜ ℂ) {k : ℝ} {X Y : ℂ → ℂ}
    (hk : k < 1) (hg : HasWeakGradientOn univ e X Y)
    (hb : ∀ᵐ z ∂planeArea, ‖wirtingerBar (X z) (Y z)‖ ≤ k * ‖wirtinger (X z) (Y z)‖) :
    HasAnalyticDistortion e.onePointCongr k := by
  let E := e.onePointCongr
  intro c d x hx
  let D := chartMapDomain E c d
  have hD : IsOpen D := by
    change IsOpen (chartMapDomain E c d)
    rw [← motionChartMap_source]
    exact (motionChartMap E c d).open_source
  by_cases hinfty : c = .reciprocal ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := hinfty
    cases d with
    | finite => exact False.elim (by
        have hh := hx.2
        change E (D12Complex.infinityParametrization 0) ≠ D12Complex.sphereInfty at hh
        apply hh
        simp [E, D12Complex.infinityParametrization, D12Complex.sphereInfty])
    | reciprocal => exact motion_at_infinity e k X Y hk hg hb
  let S : Set ℂ := if c = .finite then univ else ({0}ᶜ : Set ℂ)
  have hS : IsOpen S := by cases c <;> simp [S]
  have hxS : x ∈ S := by cases c <;> simp [S] at hinfty ⊢; exact hinfty
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp ((hD.inter hS).mem_nhds ⟨hx, hxS⟩)
  let B := ball x r
  have hBD : B ⊆ D := hB.trans inter_subset_left
  have hBS : B ⊆ S := hB.trans inter_subset_right
  let g (z : ℂ) := if c = .finite then z else z⁻¹
  let u := (e : ℂ → ℂ) ∘ g
  have hu (z : ℂ) (hz : z ∈ B) :
      E ((sphereChart c).symm z) = D12Complex.sphereFinite (u z) := by
    cases c with
    | finite => rfl
    | reciprocal =>
      have hne : z ≠ 0 := by simpa [S] using hBS hz
      change E (D12Complex.infinityParametrization z) = _
      simp [D12Complex.infinityParametrization, hne, u, g, E]
      rfl
  have huc : ContinuousOn u B := by
    cases c with
    | finite => exact e.continuous.continuousOn
    | reciprocal =>
      exact e.continuous.comp_continuousOn (continuousOn_inv₀.mono (by simpa [S] using hBS))
  have hgrad : ∃ P Q : ℂ → ℂ, HasWeakGradientOn B u P Q ∧
      ∀ᵐ z ∂planeArea.restrict B,
        ‖wirtingerBar (P z) (Q z)‖ ≤ k * ‖wirtinger (P z) (Q z)‖ := by
    cases c with
    | finite =>
      exact ⟨X, Y, gradient_mono hg isOpen_ball (subset_univ _),
        hb.filter_mono (ae_mono Measure.restrict_le_self)⟩
    | reciprocal =>
      have hsub : B ⊆ ({0}ᶜ : Set ℂ) := by simpa [S] using hBS
      let P z := WeakCoordinates.columns (X z⁻¹) (Y z⁻¹) (fderiv ℝ (fun w : ℂ => w⁻¹) z 1)
      let Q z := WeakCoordinates.columns (X z⁻¹) (Y z⁻¹) (fderiv ℝ (fun w : ℂ => w⁻¹) z Complex.I)
      have hs := WeakCoordinates.weak_source_chain inversion
        ((holomorphic_smooth_complex inv_holomorphic).restrict_scalars ℝ)
        ((holomorphic_smooth_complex inv_holomorphic).restrict_scalars ℝ)
        e.continuous.continuousOn (gradient_mono hg punctured_open (subset_univ _))
      refine ⟨P, Q, gradient_mono hs isOpen_ball hsub, ?_⟩
      filter_upwards [(ae_inv hb).filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (μ := planeArea) (measurableSet_ball : MeasurableSet B)] with z hz hzB
      have hne : z ≠ 0 := hsub hzB
      simp only [P, Q, inv_fderiv hne, mul_one, wirtinger_source, wirtingerBar_source,
        norm_mul, Complex.norm_conj]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  obtain ⟨P, Q, hp, hq⟩ := hgrad
  refine ⟨r, hr, hBD, ?_⟩
  cases d with
  | finite =>
    refine ⟨P, Q, gradient_congr_function hp isOpen_ball ?_, hq⟩
    intro z hz
    change u z = D12Complex.finiteCoordinate (E ((sphereChart c).symm z))
    rw [hu z hz]
    rfl
  | reciprocal =>
    have ht : MapsTo u B ({0}ᶜ : Set ℂ) := by
      intro z hz
      have hT := (hBD hz).2
      change E ((sphereChart c).symm z) ≠ D12Complex.sphereFinite 0 at hT
      rw [hu z hz] at hT
      exact fun he => hT (congrArg D12Complex.sphereFinite he)
    have ht' := WeakCoordinates.weak_target_chain punctured_open
      ((holomorphic_smooth_complex inv_holomorphic).restrict_scalars ℝ) ht huc hp
    refine ⟨_, _, gradient_congr_function ht' isOpen_ball ?_, ?_⟩
    · intro z hz
      change (u z)⁻¹ = D12Complex.infinityCoordinate (E ((sphereChart c).symm z))
      rw [hu z hz]
      rfl
    · filter_upwards [hq, ae_restrict_mem (μ := planeArea)
        (measurableSet_ball : MeasurableSet B)] with z hz hzB
      have hz0 : u z ≠ 0 := ht hzB
      simp only [inv_fderiv hz0, wirtinger_mul_left, wirtingerBar_mul_left, norm_mul]
      rw [mul_left_comm k]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

open private ball_subset_image_ball from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionSobolev

private theorem motion_sphere_continuous {a : ℂ} {R : ℝ} {t₀ : ℂ} {h H : ℂ → ℂ → ℂ}
    (hm : Specs.YeChenExp.MotionExtension.IsMotionExtension (ball a R) t₀ h H)
    (e : ℂ → (ℂ ≃ₜ ℂ)) (he : ∀ t ∈ ball a R, ∀ z, e t z = H t z) :
    ContinuousOn (fun p : ℂ × Sphere => (e p.1).onePointCongr p.2) (ball a R ×ˢ univ) := by
  intro p hp
  obtain ⟨t, y⟩ := p
  have ht : t ∈ ball a R := hp.1
  apply ContinuousAt.continuousWithinAt
  induction y using OnePoint.rec with
  | coe x =>
    have hs : Tendsto (fun p : ℂ × Sphere => (p.1, D12Complex.finiteCoordinate p.2))
        (𝓝 (t, (x : Sphere))) (𝓝 (t, x)) := by
      apply continuous_fst.continuousAt.prodMk
      have hf : ContinuousAt D12Complex.finiteCoordinate (x : Sphere) :=
        D12Complex.continuousOn_finiteCoordinate.continuousAt
          (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty x))
      have hsnd : Tendsto (Prod.snd : ℂ × Sphere → Sphere)
          (𝓝 (t, (x : Sphere))) (𝓝 (x : Sphere)) := continuous_snd.continuousAt
      exact hf.tendsto.comp hsnd
    change Tendsto _ _ (𝓝 (D12Complex.sphereFinite (e t x)))
    rw [he t ht]
    apply ((D12Complex.continuous_sphereFinite.continuousAt.comp
      (motion_continuousAt hm ht x)).tendsto.comp hs).congr'
    have hf : Tendsto (Prod.fst : ℂ × Sphere → ℂ) (𝓝 (t, (x : Sphere))) (𝓝 t) :=
      continuous_fst.continuousAt
    have ha : ∀ᶠ p : ℂ × Sphere in 𝓝 (t, (x : Sphere)), p.1 ∈ ball a R :=
      hf (isOpen_ball.mem_nhds ht)
    have hb : ∀ᶠ p : ℂ × Sphere in 𝓝 (t, (x : Sphere)), p.2 ≠ OnePoint.infty :=
      (show Tendsto (Prod.snd : ℂ × Sphere → Sphere) (𝓝 (t, (x : Sphere)))
        (𝓝 (x : Sphere)) from continuous_snd.continuousAt)
        (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty x))
    filter_upwards [ha, hb] with p hp hp'
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hp'
    change D12Complex.sphereFinite (H p.1 (D12Complex.finiteCoordinate p.2)) =
      (e p.1).onePointCongr p.2
    rw [← hz]
    rw [Homeomorph.onePointCongr_apply, OnePoint.map_some]
    change D12Complex.sphereFinite (H p.1 z) = D12Complex.sphereFinite (e p.1 z)
    rw [he p.1 hp]
  | infty =>
    change Tendsto _ _ (𝓝 (OnePoint.infty : Sphere))
    apply OnePoint.le_nhds_infty.mpr
    intro S hSc hSk
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds ht)
    have hC : closedBall t (δ / 2) ⊆ ball a R := fun v hv =>
      hδsub (mem_ball.mpr ((mem_closedBall.mp hv).trans_lt (half_lt_self hδ)))
    obtain ⟨K, hK, hbound⟩ := hm.2.2.2 _ (isCompact_closedBall _ _) hC
    obtain ⟨M, hM⟩ := hSk.bddAbove_image
      (continuous_id.dist (continuous_const (y := H t 0))).continuousOn
    let L := max M 0 + 2
    have hL : 0 < L := by dsimp [L]; positivity
    let y := (e t).symm (H t 0 + ((K * L + 1 : ℝ) : ℂ))
    have hyy : H t y = H t 0 + ((K * L + 1 : ℝ) : ℂ) := by
      rw [← he t ht]; exact (e t).apply_symm_apply _
    have hyd : K * L < dist (H t y) (H t 0) := by
      rw [hyy, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hy0 : y ≠ 0 := by
      intro heq
      rw [heq, dist_self] at hyd
      exact (not_lt_of_ge (by positivity : 0 ≤ K * L)) hyd
    let r := ‖y‖
    have hr : 0 < r := norm_pos_iff.mpr hy0
    have hz (z : ℂ) : ContinuousAt (fun v => H v z) t := ((hm.2.1 z).2 t ht).continuousAt
    have hp : ∀ᶠ v in 𝓝 t, v ∈ closedBall t (δ / 2) ∧
        K * L < dist (H v y) (H v 0) ∧ dist (H v 0) (H t 0) < 1 :=
      (show ∀ᶠ v in 𝓝 t, v ∈ closedBall t (δ / 2) from
        closedBall_mem_nhds _ (by positivity)).and
        ((continuousAt_const.eventually_lt ((hz y).dist (hz 0)) hyd).and
          ((hz 0).eventually (ball_mem_nhds _ zero_lt_one)))
    have hrad : (((↑) : ℂ → Sphere) '' (closedBall 0 r)ᶜ ∪ {OnePoint.infty}) ∈
        𝓝 (OnePoint.infty : Sphere) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    apply mem_of_superset (prod_mem_nhds hp hrad)
    rintro ⟨v, z⟩ ⟨⟨hv, hyv, h0v⟩, hz'⟩
    rcases hz' with ⟨w, hw, rfl⟩ | hz'
    · apply Or.inl
      refine ⟨e v w, ?_, rfl⟩
      intro hwS
      have hvU := hC hv
      have hball : S ⊆ ball (e v 0) L := by
        intro z hzS
        rw [mem_ball, he v hvU]
        have hM' := hM (mem_image_of_mem (fun z => dist z (H t 0)) hzS)
        have hle := dist_triangle z (H t 0) (H v 0)
        rw [dist_comm (H t 0)] at hle
        dsimp [L]
        linarith [le_max_left M (0 : ℝ)]
      have hsub := ball_subset_image_ball (e v) hr (d := L) (by
        intro z hz
        have hh := hbound v hv 0 r hr y (by simp [r]) z hz
        rw [← he v hvU y, ← he v hvU 0] at hyv
        rw [← he v hvU y, ← he v hvU 0, ← he v hvU z] at hh
        exact (lt_of_mul_lt_mul_left (hyv.trans_le hh) (by linarith : 0 ≤ K)).le)
      obtain ⟨w', hw', hew⟩ := hsub (hball hwS)
      exact hw (ball_subset_closedBall ((e v).injective hew ▸ hw'))
    · have hzz : z = OnePoint.infty := hz'
      subst z
      exact Or.inr rfl

private def WindingDisk (D : Set (ℂ × ℂ)) (p : ℂ × ℂ) (r : ℝ) : Prop :=
  0 < r ∧ {p.1} ×ˢ closedBall p.2 r ⊆ D

private theorem windingDisk_center {D : Set (ℂ × ℂ)} {p : ℂ × ℂ} {r : ℝ}
    (h : WindingDisk D p r) : p ∈ D :=
  h.2 ⟨rfl, mem_closedBall_self h.1.le⟩

private def windingDiskLoop {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F D) (p : ℂ × ℂ) (r : ℝ) (hr : WindingDisk D p r) : ComplexCurve :=
  ⟨fun t => F (p.1, circlePoint p.2 r t) - F p,
    (hF.comp_continuous (continuous_const.prodMk (continuous_circlePoint _ _)) fun t =>
      hr.2 ⟨rfl, by rw [mem_closedBall, circlePoint_dist _ hr.1.le]⟩).sub continuous_const⟩

private theorem windingDiskLoop_closed {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F D) (p : ℂ × ℂ) (r : ℝ) (hr : WindingDisk D p r) :
    windingDiskLoop hF p r hr 1 = windingDiskLoop hF p r hr 0 := by
  simp [windingDiskLoop, circlePoint_end]

private theorem windingDiskLoop_nonzero {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F D) (hi : ∀ t, InjOn (fun z => F (t, z)) {z | (t, z) ∈ D})
    (p : ℂ × ℂ) (r : ℝ) (hr : WindingDisk D p r) (t : I) :
    windingDiskLoop hF p r hr t ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hmem : (p.1, circlePoint p.2 r t) ∈ D :=
    hr.2 ⟨rfl, by rw [mem_closedBall, circlePoint_dist _ hr.1.le]⟩
  have h := hi p.1 hmem (windingDisk_center hr) he
  have hdist := circlePoint_dist p.2 hr.1.le t
  rw [h, dist_self] at hdist
  linarith [hr.1]

private theorem windingDisk_homotopy {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F D) (hi : ∀ t, InjOn (fun z => F (t, z)) {z | (t, z) ∈ D})
    (p : C(I, ℂ × ℂ)) (r : C(I, ℝ)) (hr : ∀ s, WindingDisk D (p s) (r s)) :
    winding (windingDiskLoop hF (p 0) (r 0) (hr 0)) 0 =
      winding (windingDiskLoop hF (p 1) (r 1) (hr 1)) 0 := by
  let q : I × I → ℂ × ℂ := fun s => ((p s.2).1, circlePoint (p s.2).2 (r s.2) s.1)
  have hq : Continuous q := by
    have h := p.continuous
    have hr' := r.continuous
    have hu := continuous_unitLoop
    unfold q circlePoint
    fun_prop
  let G : C(I × I, ℂ) := ⟨fun s => F (q s) - F (p s.2),
    (hF.comp_continuous hq fun s => (hr s.2).2 ⟨rfl, by
      change dist (circlePoint (p s.2).2 (r s.2) s.1) (p s.2).2 ≤ r s.2
      rw [circlePoint_dist _ (hr s.2).1.le]⟩).sub
      (hF.comp_continuous (p.continuous.comp continuous_snd) fun s =>
        windingDisk_center (hr s.2))⟩
  exact winding_homotopy _ _ 0 G
    (fun s => windingDiskLoop_nonzero hF hi _ _ (hr s.2) s.1)
    (fun s => windingDiskLoop_closed hF _ _ (hr s)) (fun _ => rfl) (fun _ => rfl)

private theorem windingDisk_radius {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F D) (hi : ∀ t, InjOn (fun z => F (t, z)) {z | (t, z) ∈ D})
    (p : ℂ × ℂ) {r s : ℝ} (hr : WindingDisk D p r) (hs : WindingDisk D p s) :
    winding (windingDiskLoop hF p r hr) 0 = winding (windingDiskLoop hF p s hs) 0 := by
  let v : C(I, ℝ) := ⟨fun t => AffineMap.lineMap r s (t : ℝ), by fun_prop⟩
  have hv (t : I) : WindingDisk D p (v t) := by
    have hv' : v t ∈ Icc (min r s) (max r s) :=
      (convex_Icc _ _).lineMap_mem ⟨min_le_left .., le_max_left ..⟩
        ⟨min_le_right .., le_max_right ..⟩ t.2
    refine ⟨(lt_min hr.1 hs.1).trans_le hv'.1, ?_⟩
    rcases le_total r s with h | h
    · rw [max_eq_right h] at hv'
      exact fun _ hz => hs.2 ⟨hz.1, (closedBall_subset_closedBall hv'.2) hz.2⟩
    · rw [max_eq_left h] at hv'
      exact fun _ hz => hr.2 ⟨hz.1, (closedBall_subset_closedBall hv'.2) hz.2⟩
  simpa [v] using windingDisk_homotopy hF hi (ContinuousMap.const I p) v hv

private theorem exists_windingDisk {D : Set (ℂ × ℂ)} (hD : IsOpen D) (p : D) :
    ∃ r, WindingDisk D p r := by
  obtain ⟨R, hR, hRD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds p.2)
  refine ⟨R / 2, half_pos hR, ?_⟩
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  have htp : t = p.1.1 := ht
  subst t
  apply hRD
  rw [mem_ball, dist_prod_same_left]
  exact (mem_closedBall.mp hz).trans_lt (half_lt_self hR)

private def localIndex {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hD : IsOpen D) (hF : ContinuousOn F D) (p : D) : ℤ :=
  winding (windingDiskLoop hF p (exists_windingDisk hD p).choose
    (exists_windingDisk hD p).choose_spec) 0

private theorem localIndex_eq {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hD : IsOpen D) (hF : ContinuousOn F D)
    (hi : ∀ t, InjOn (fun z => F (t, z)) {z | (t, z) ∈ D})
    (p : D) (r : ℝ) (hr : WindingDisk D p r) :
    localIndex hD hF p = winding (windingDiskLoop hF p r hr) 0 :=
  windingDisk_radius hF hi p (exists_windingDisk hD p).choose_spec hr

private theorem localIndex_locallyConstant {D : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hD : IsOpen D) (hF : ContinuousOn F D)
    (hi : ∀ t, InjOn (fun z => F (t, z)) {z | (t, z) ∈ D}) :
    IsLocallyConstant (localIndex hD hF) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro p
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds p.2)
  let r := R / 3
  have hr : 0 < r := by positivity
  refine ⟨Subtype.val ⁻¹' ball (p : ℂ × ℂ) r, isOpen_ball.preimage continuous_subtype_val,
    mem_ball_self hr, ?_⟩
  intro q hq
  let P : C(I, ℂ × ℂ) := ⟨fun s => AffineMap.lineMap (p : ℂ × ℂ) (q : ℂ × ℂ) (s : ℝ), by fun_prop⟩
  have hnear (s : I) : P s ∈ ball (p : ℂ × ℂ) r :=
    (convex_ball (p : ℂ × ℂ) r).lineMap_mem (mem_ball_self hr) hq s.2
  have hdisk {z : ℂ × ℂ} (hz : z ∈ ball (p : ℂ × ℂ) r) : WindingDisk D z r := by
    refine ⟨hr, ?_⟩
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have ht' : t = z.1 := ht
    subst t
    apply hsub
    have hd := dist_triangle (z.1, w) z (p : ℂ × ℂ)
    rw [show z = (z.1, z.2) from rfl, dist_prod_same_left] at hd
    have hn := mem_ball.mp hz
    have hl := mem_closedBall.mp hw
    exact mem_ball.mpr (by dsimp [r] at *; linarith)
  rw [localIndex_eq hD hF hi q r (hdisk hq),
    localIndex_eq hD hF hi p r (hdisk (mem_ball_self hr))]
  simpa [P] using (windingDisk_homotopy hF hi P (ContinuousMap.const I r)
    (fun s => hdisk (hnear s))).symm

/-- A locally constant index on the open domain of a family with connected
nonempty fibers is constant over a connected parameter set. -/
private theorem index_constant_over_ball {D : Set (ℂ × ℂ)} (hD : IsOpen D)
    {a : ℂ} {R : ℝ} (J : D → ℤ) (hJ : IsLocallyConstant J)
    (hfib : ∀ t ∈ ball a R, IsConnected {z | (t, z) ∈ D}) :
    ∀ p q : D, p.1.1 ∈ ball a R → q.1.1 ∈ ball a R → J p = J q := by
  let T := ball a R
  have hwithin (t : T) (x y : ℂ) (hx : (t.1, x) ∈ D) (hy : (t.1, y) ∈ D) :
      J ⟨(t.1, x), hx⟩ = J ⟨(t.1, y), hy⟩ := by
    let S := {z | (t.1, z) ∈ D}
    let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (hfib t t.2).isPreconnected
    let f : S → D := fun z => ⟨(t.1, z.1), z.2⟩
    have hc : Continuous f :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact (hJ.comp_continuous hc).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  let z (t : T) := (hfib t t.2).nonempty.choose
  have hz (t : T) : (t.1, z t) ∈ D := (hfib t t.2).nonempty.choose_spec
  let V (t : T) := J ⟨(t.1, z t), hz t⟩
  have hV : IsLocallyConstant V := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro t
    obtain ⟨N, hNo, htN, hN⟩ := hJ.exists_open ⟨(t.1, z t), hz t⟩
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hNo
    let O : Set T := (fun s : T => (s.1, z t)) ⁻¹' (D ∩ W)
    refine ⟨O, (hD.inter hWo).preimage (continuous_subtype_val.prodMk continuous_const),
      ⟨hz t, htN⟩, ?_⟩
    intro s hs
    exact (hwithin s _ _ (hz s) hs.1).trans (hN _ hs.2)
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
  intro p q hp hq
  exact (hwithin ⟨p.1.1, hp⟩ _ _ p.2 (hz ⟨p.1.1, hp⟩)).trans
    ((hV.apply_eq_of_preconnectedSpace ⟨p.1.1, hp⟩ ⟨q.1.1, hq⟩).trans
      (hwithin ⟨q.1.1, hq⟩ _ _ (hz ⟨q.1.1, hq⟩) q.2))


private theorem winding_scaled_unitLoop (b : ℂ) (hb : b ≠ 0) :
    winding (⟨fun t => b * unitLoop t, continuous_const.mul continuous_unitLoop⟩ : ComplexCurve) 0 = 1 := by
  let L : ComplexCurve := ⟨fun t => log b + (t : ℝ) * Specs.YeChenExp.Winding.turn, by fun_prop⟩
  refine winding_of_logLift _ L (by simp [unitLoop_one, unitLoop_zero]) ?_ 1 ?_
  · intro t
    change exp (log b + (t : ℝ) * Specs.YeChenExp.Winding.turn) = b * unitLoop t - 0
    rw [exp_add, exp_log hb, sub_zero]
    congr 2
    change ((t : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I
    push_cast
    ring
  · change log b + ((1 : ℝ) : ℂ) * Specs.YeChenExp.Winding.turn -
      (log b + ((0 : ℝ) : ℂ) * Specs.YeChenExp.Winding.turn) =
      ((1 : ℤ) : ℂ) * Specs.YeChenExp.Winding.turn
    simp

private theorem winding_inverse_circle {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    winding (⟨fun t => (circlePoint 1 r t)⁻¹ - 1, by
      apply Continuous.sub _ continuous_const
      apply (continuous_circlePoint 1 r).inv₀
      intro t h
      have hd := circlePoint_dist 1 hr.le t
      rw [h, dist_eq_norm] at hd
      norm_num at hd
      linarith⟩ : ComplexCurve) 0 = 1 := by
  let γ : ComplexCurve := ⟨fun t => (circlePoint 1 r t)⁻¹ - 1, by
    apply Continuous.sub _ continuous_const
    apply (continuous_circlePoint 1 r).inv₀
    intro t h
    have hd := circlePoint_dist 1 hr.le t
    rw [h, dist_eq_norm] at hd
    norm_num at hd
    linarith⟩
  let η : ComplexCurve := ⟨fun t => -(r : ℂ) * unitLoop t, continuous_const.mul continuous_unitLoop⟩
  let g (s : I × I) := ((s.2 : ℝ) : ℂ) * (r : ℂ) * unitLoop s.1
  have hg : Continuous g := by
    have := continuous_unitLoop
    dsimp [g]
    fun_prop
  have hgn (s : I × I) : 1 + g s ≠ 0 := by
    intro hh
    have hnorm : ‖g s‖ ≤ r := by
      simp only [g, norm_mul, norm_unitLoop, mul_one, norm_real,
        Real.norm_of_nonneg s.2.2.1, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_left hr.le s.2.2.2
    have hg' : g s = -1 := eq_neg_of_add_eq_zero_right hh
    rw [hg', norm_neg, norm_one] at hnorm
    linarith
  let G : C(I × I, ℂ) := ⟨fun s => η s.1 / (1 + g s),
    (η.continuous.comp continuous_fst).div (continuous_const.add hg) hgn⟩
  have hb : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr hr.ne')
  have he : winding η 0 = 1 := winding_scaled_unitLoop _ hb
  rw [← he]
  symm
  refine winding_homotopy η γ 0 G (fun t => div_ne_zero (mul_ne_zero hb ?_) (hgn t))
    (fun s => by simp [G, η, g, unitLoop_one, unitLoop_zero])
    (fun t => by simp [G, g]) (fun t => ?_)
  · exact norm_pos_iff.mp (by rw [norm_unitLoop]; positivity)
  · have hh := hgn (t, 1)
    change 1 + ((1 : ℝ) : ℂ) * (r : ℂ) * unitLoop t ≠ 0 at hh
    simp only [ofReal_one, one_mul] at hh
    change -(r : ℂ) * unitLoop t / (1 + ((1 : ℝ) : ℂ) * (r : ℂ) * unitLoop t) =
      (1 + (r : ℂ) * unitLoop t)⁻¹ - 1
    simp only [ofReal_one, one_mul]
    field_simp
    ring

private theorem chart_fiber_connected (E : Sphere ≃ₜ Sphere) (c d : SphereChart) :
    IsConnected (chartMapDomain E c d) := by
  have hh : (chartMapDomain E c d)ᶜ =
      (motionChart c).symm ⁻¹' (E ⁻¹' (motionChart d).sourceᶜ) := by
    ext z
    change (z ∉ (motionChart c).target ∩ ((motionChart c).symm ⁻¹' (E ⁻¹' (motionChart d).source))) ↔ _
    rw [motionChart_target, univ_inter]
    rfl
  have hd : ((motionChart d).sourceᶜ).Subsingleton := by
    cases d with
    | finite =>
      change ({D12Complex.sphereInfty}ᶜ : Set Sphere)ᶜ.Subsingleton
      simpa only [compl_compl] using (Set.subsingleton_singleton (a := D12Complex.sphereInfty))
    | reciprocal =>
      change ({D12Complex.sphereFinite 0}ᶜ : Set Sphere)ᶜ.Subsingleton
      simpa only [compl_compl] using (Set.subsingleton_singleton (a := D12Complex.sphereFinite 0))
  have he : (E ⁻¹' (motionChart d).sourceᶜ).Subsingleton := hd.preimage E.injective
  have hj : Injective ((motionChart c).symm : ℂ → Sphere) := by
    have hi := (motionChart c).symm.injOn
    change InjOn ((motionChart c).symm : ℂ → Sphere) (motionChart c).target at hi
    rwa [motionChart_target, injOn_univ] at hi
  have hc : (chartMapDomain E c d)ᶜ.Countable := hh ▸ (he.preimage hj).countable
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  simpa using (hc.isPathConnected_compl_of_one_lt_rank hr).isConnected

private theorem motion_orientation {a : ℂ} {R : ℝ} {t₀ : ℂ} {h H : ℂ → ℂ → ℂ}
    (ht₀ : t₀ ∈ ball a R)
    (hm : Specs.YeChenExp.MotionExtension.IsMotionExtension (ball a R) t₀ h H)
    (e : ℂ → (ℂ ≃ₜ ℂ)) (he : ∀ t ∈ ball a R, ∀ z, e t z = H t z)
    (t : ℂ) (ht : t ∈ ball a R) :
    OrientationPreserving (e t).onePointCongr := by
  intro c d x hx
  let E (t : ℂ) := (e t).onePointCongr
  let Q (p : ℂ × ℂ) := E p.1 ((motionChart c).symm p.2)
  let D := (ball a R ×ˢ univ) ∩ Q ⁻¹' (motionChart d).source
  let F (p : ℂ × ℂ) := chartMap (E p.1) c d p.2
  have hQ : ContinuousOn Q (ball a R ×ˢ univ) :=
    (motion_sphere_continuous hm e he).comp
      (continuous_fst.prodMk ((continuous_motionChart_symm c).comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hD : IsOpen D := hQ.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ)
    (motionChart d).open_source
  have hF : ContinuousOn F D :=
    (motionChart d).continuousOn.comp (hQ.mono inter_subset_left) (fun _ hp => hp.2)
  have hfib (s : ℂ) (hs : s ∈ ball a R) :
      {z | (s, z) ∈ D} = chartMapDomain (E s) c d := by
    ext z
    change (s ∈ ball a R ∧ z ∈ univ) ∧ Q (s, z) ∈ (motionChart d).source ↔ _
    change (_ ∧ _) ∧ _ ↔ z ∈ (motionChart c).target ∧ _
    rw [motionChart_target]
    exact and_iff_right_of_imp (fun _ => ⟨hs, mem_univ _⟩) |>.trans
      (show _ ↔ _ from (and_iff_right (mem_univ z)).symm)
  have hI (s : ℂ) : InjOn (fun z => F (s, z)) {z | (s, z) ∈ D} := by
    by_cases hs : s ∈ ball a R
    · rw [hfib s hs, ← motionChartMap_source]
      exact (motionChartMap (E s) c d).injOn
    · exact fun _ hz => (hs hz.1.1).elim
  have hb : E t₀ = Homeomorph.refl Sphere := by
    ext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y =>
      change D12Complex.sphereFinite (e t₀ y) = D12Complex.sphereFinite y
      rw [he t₀ ht₀, hm.1]; rfl
  have hbaseDisk : WindingDisk D (t₀, 1) (1 / 2) := by
    refine ⟨by norm_num, ?_⟩
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hs' : s = t₀ := hs
    subst s
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, mem_closedBall, dist_eq_norm] at hz
      norm_num at hz
    refine ⟨⟨ht₀, mem_univ _⟩, ?_⟩
    change E t₀ ((sphereChart c).symm z) ∈ (sphereChart d).source
    rw [hb]
    change (sphereChart c).symm z ∈ (sphereChart d).source
    cases c <;> cases d
    · exact OnePoint.coe_ne_infty z
    · exact fun h => hz0 (OnePoint.coe_injective h)
    · change D12Complex.infinityParametrization z ≠ D12Complex.sphereInfty
      rw [show D12Complex.infinityParametrization z = D12Complex.sphereFinite z⁻¹ by
        simp [D12Complex.infinityParametrization, hz0]]
      exact OnePoint.coe_ne_infty _
    · exact (sphereChart .reciprocal).map_target (mem_univ _)
  have hbase : winding (windingDiskLoop hF (t₀, 1) (1 / 2) hbaseDisk) 0 = 1 := by
    have hchart (z : ℂ) (hz : z ≠ 0) :
        chartMap (E t₀) c d z = if c = d then z else z⁻¹ := by
      rw [hb]
      cases c <;> cases d
      · rfl
      · rfl
      · change D12Complex.finiteCoordinate (D12Complex.infinityParametrization z) = z⁻¹
        simp [D12Complex.infinityParametrization, hz, D12Complex.finiteCoordinate, D12Complex.sphereFinite]
      · exact (sphereChart .reciprocal).right_inv (mem_univ _)
    have hh (s : I) : circlePoint 1 (1 / 2) s ≠ 0 := by
      intro e
      have hd := circlePoint_dist 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) s
      rw [e, dist_eq_norm] at hd
      norm_num at hd
    by_cases hcd : c = d
    · convert winding_scaled_unitLoop ((1 / 2 : ℝ) : ℂ) (by norm_num) using 2
      ext s
      change chartMap (E t₀) c d (circlePoint 1 (1 / 2) s) - chartMap (E t₀) c d 1 = _
      rw [hchart _ (hh s), hchart 1 one_ne_zero, ite_eq_left hcd, ite_eq_left hcd]
      simp [circlePoint]
    · convert winding_inverse_circle (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) using 2
      ext s
      change chartMap (E t₀) c d (circlePoint 1 (1 / 2) s) - chartMap (E t₀) c d 1 = _
      rw [hchart _ (hh s), hchart 1 one_ne_zero, ite_eq_right hcd, ite_eq_right hcd, inv_one]
      rfl
  let p : D := ⟨(t, x), show x ∈ {z | (t, z) ∈ D} from (hfib t ht).symm ▸ hx⟩
  let q : D := ⟨(t₀, 1), windingDisk_center hbaseDisk⟩
  have hindex : localIndex hD hF p = 1 :=
    (index_constant_over_ball hD _ (localIndex_locallyConstant hD hF hI)
      (fun s hs => (hfib s hs).symm ▸ chart_fiber_connected (E s) c d) p q ht ht₀).trans
      ((localIndex_eq hD hF hI q _ hbaseDisk).trans hbase)
  obtain ⟨r, hr⟩ := exists_windingDisk hD p
  refine ⟨r, hr.1, ?_, ?_⟩
  · intro z hz
    change z ∈ chartMapDomain (E t) c d
    rw [← hfib t ht]
    exact hr.2 ⟨rfl, hz⟩
  · intro R hR hRr
    have hdisk : WindingDisk D p R :=
      ⟨hR, fun _ hz => hr.2 ⟨hz.1, closedBall_subset_closedBall hRr hz.2⟩⟩
    refine positive_of_winding (windingDiskLoop hF p R hdisk) (fun _ => rfl)
      (windingDiskLoop_closed hF p R hdisk) (windingDiskLoop_nonzero hF hI p R hdisk) ?_
    exact (localIndex_eq hD hF hI p R hdisk).symm.trans hindex

theorem motion_quasiconformal : motion_quasiconformal_type := by
  classical
  intro a R t₀ h H
  dsimp only
  intro ht₀ hm C hC hCU
  obtain ⟨K, hK, hbound⟩ := hm.2.2.2 C hC hCU
  let k := (K - 1) / (K + 1)
  have hk : k < 1 := by dsimp [k]; rw [div_lt_one (by positivity)]; linarith
  have hs (t : ℂ) (ht : t ∈ ball a R) : ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = H t z := by
    obtain ⟨e, _, he, _, _⟩ := (hm.2.2.1 t ht).2.2.1
    exact ⟨e, he⟩
  let e (t : ℂ) := if ht : t ∈ ball a R then (hs t ht).choose else Homeomorph.refl ℂ
  have he (t : ℂ) (ht : t ∈ ball a R) : ∀ z, e t z = H t z := by
    simp only [e, dite_eq_left ht]
    exact (hs t ht).choose_spec
  refine ⟨K, hK, hk, ?_⟩
  intro t ht
  have htU := hCU ht
  have hor := motion_orientation ht₀ hm e he t htU
  have hc : CircleBound (e t) K := by
    unfold CircleBound
    simpa only [he t htU] using hbound t ht
  obtain ⟨X, Y, hg⟩ := metricDistortion_sobolev (e t) K hK
    (fun S _ => ⟨1, zero_lt_one, fun x _ r hr _ => hc x r hr⟩)
  have hopen : IsOpenEmbedding (fun z : (univ : Set ℂ) => e t z) :=
    (e t).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have ha := ae_homeomorphism_hasFDerivAt hopen hg
  rw [Measure.restrict_univ] at ha
  have hb : ∀ᵐ x ∂planeArea, ‖wirtingerBar (X x) (Y x)‖ ≤ k * ‖wirtinger (X x) (Y x)‖ := by
    filter_upwards [ha] with x hd
    let A := Complex.reCLM.smulRight (X x) + Complex.imCLM.smulRight (Y x)
    change HasFDerivAt (e t) A x at hd
    have hW : chartMapDomain (e t).onePointCongr .finite .finite = univ := by
      ext z
      exact iff_of_true ⟨mem_univ _ , OnePoint.coe_ne_infty _⟩ (mem_univ _)
    have hF : chartMap (e t).onePointCongr .finite .finite = (e t : ℂ → ℂ) := rfl
    have hx : x ∈ chartMapDomain (e t).onePointCongr .finite .finite := by rw [hW]; trivial
    have hh := hor .finite .finite x hx
    change ∃ R > (0 : ℝ), closedBall x R ⊆ chartMapDomain (e t).onePointCongr .finite .finite ∧
      ∀ r : ℝ, 0 < r → r ≤ R → HasPositiveUnitWinding (fun s =>
        chartMap (e t).onePointCongr .finite .finite
          (x + (r : ℂ) * exp ((2 * Real.pi * s : ℝ) * Complex.I)) -
        chartMap (e t).onePointCongr .finite .finite x) at hh
    rw [hW, hF] at hh
    have hd' : 0 ≤ Jac (e t) x :=
      jac_nonneg_of_positive_winding isOpen_univ (mem_univ x) (e t).continuous.continuousOn
        hd.differentiableAt hh
    change 0 ≤ (fderiv ℝ (e t) x).det at hd'
    rw [hd.fderiv] at hd'
    have hA1 : A 1 = X x := by simp [A]
    have hAI : A Complex.I = Y x := by simp [A]
    simpa only [hA1, hAI] using
      wirtinger_bound_of_stretch hK hd' (fun _ _ => derivative_circleBound hc hd)
  refine ⟨e t, he t htU, hor, analytic_distortion_in_charts (e t) hk hg hb, X, Y, ?_, hb⟩
  rw [← funext (he t htU)]
  exact hg

end YeChenExp
