import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.AddSlab
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CauchyTransform
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open MeasureTheory Set Complex Filter Metric
open scoped Topology Real ContDiff
namespace FourVolumes.AN05.Slab

lemma radial {r M : ℝ} (hr : 0 ≤ r) :
    let g := fun w : ℂ => (Iic r).indicator (fun t => M / t) ‖w‖
    Integrable g volume ∧ (∫ w, g w) = 2 * Real.pi * r * M := by
  let h := (Iic r).indicator (fun t => M / t)
  have eq : (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • h y) =ᵐ[volume.restrict (Ioi 0)]
      (Iic r).indicator (fun _ => M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hn : y ≠ 0 := ne_of_gt hy
    by_cases e : y ≤ r <;> simp [h, indicator, e, finrank_real_complex]
    field_simp
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := h)).mpr
    apply Integrable.congr _ eq.symm
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  · rw [integral_fun_norm_addHaar (volume : Measure ℂ) h, integral_congr_ae eq,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc, sub_zero, max_eq_left hr]
    simp [finrank_real_complex, Measure.real, Complex.volume_ball, smul_eq_mul]
    ring

theorem estimate : Estimate := by
  intro D hD f M hM hf hB hs z hz
  let g := fun w : ℂ => (Iic (diam D)).indicator (fun t => M / t) ‖w‖
  obtain ⟨hi, he⟩ := radial (M := M) (diam_nonneg (s := D))
  have hi' := (integrable_comp_sub_left g z).mpr hi
  have hl : ∀ w, ‖f w / (z - w)‖ ≤ g (z - w) := by
    intro w
    rw [norm_div]
    by_cases hw : ‖z - w‖ ≤ diam D
    · simp only [g, indicator_of_mem (show ‖z-w‖ ∈ Iic (diam D) from hw)]
      exact div_le_div_of_nonneg_right (hB w) (norm_nonneg _)
    · have hn : w ∉ D := fun h => hw (by rw [← dist_eq_norm]; exact dist_le_diam_of_mem hD hz h)
      simp [hs w hn, g, indicator, hw]
  have hi'' := hi'.mono' (f := fun w => f w / (z - w))
    ((hf.div (measurable_const.sub measurable_id)).aestronglyMeasurable) (Eventually.of_forall hl)
  refine ⟨hi'', ?_⟩
  have ht := norm_integral_le_of_norm_le hi' (Eventually.of_forall hl)
  rw [integral_sub_left_eq_self g volume z, he] at ht
  rw [cauchyTransform, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 / Real.pi)).trans_eq ?_
  field_simp

variable {n : ℕ} {S : Set ℂ} {U : Set (Cn n)} {E : Space n → ℂ} {M : ℝ}

lemma integralDiff {V : Set (Space n)} {G : Space n × ℂ → ℂ} {k : ℂ → ℂ}
    (hV : IsOpen V) (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hg : DifferentiableOn ℂ G (V ×ˢ S)) (hk : Continuous k)
    (hB : ∀ x ∈ V, ∀ w ∈ S, ‖k w * G (x,w)‖ ≤ M) {x : Space n} (hx : x ∈ V) :
    DifferentiableAt ℂ (fun y => ∫ w in S, k w * G (y,w)) x := by
  let F := fun y w => k w * G (y,w)
  let D := fun y w => fderiv ℂ (F · w) y
  have hd (y) (hy : y ∈ V) (w) (hw : w ∈ S) :
      HasFDerivAt (F · w) (D y w) y := by
    exact ((hg.differentiableAt ((hV.prod hS).mem_nhds ⟨hy,hw⟩) |>.comp y
      (differentiableAt_id.prodMk (differentiableAt_const w))).const_mul (k w) |>.hasFDerivAt)
  have hc (y) (hy : y ∈ V) : ContinuousOn (F y) S :=
    hk.continuousOn.mul (hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw => ⟨hy,hw⟩))
  have hD : ContinuousOn (D x) S := by
    have H := (ParamCircle.continuousDerivative (hV.prod hS) hg).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun w => (x,w)) S (V ×ˢ S) from fun w hw => ⟨hx,hw⟩)
    refine (hk.continuousOn.smul (H.clm_comp (continuousOn_const
      (c := (ContinuousLinearMap.id ℂ (Space n)).prod (0 : Space n →L[ℂ] ℂ))))).congr ?_
    intro w hw
    exact (((hg.differentiableAt ((hV.prod hS).mem_nhds ⟨hx,hw⟩)).hasFDerivAt.comp x
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const w x))).const_mul (k w)).fderiv
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  have hp : 0 < r/2 := by positivity
  have hi (c : ℝ) : Integrable (fun _ : ℂ => c) (volume.restrict S) :=
    integrableOn_const (hs := hb.measure_lt_top.ne)
  apply HasFDerivAt.differentiableAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (bound := fun _ => (M+M)/(r/2)) (ball_mem_nhds x hp) ?_ ?_ ?_ ?_ (hi _) ?_
  · filter_upwards [hV.mem_nhds hx] with y hy
    exact (hc y hy).aestronglyMeasurable hS.measurableSet
  · exact (hi M).mono' ((hc x hx).aestronglyMeasurable hS.measurableSet)
      ((ae_restrict_mem hS.measurableSet).mono (hB x hx))
  · exact hD.aestronglyMeasurable hS.measurableSet
  · filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
    intro y hy
    have hsub : ball y (r/2) ⊆ V := by
      intro z hz
      apply hs
      rw [mem_ball] at *
      linarith [dist_triangle z y x]
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball
      (fun z hz => (hd z (hsub hz) w hw).differentiableAt.differentiableWithinAt) ?_ hp
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hB z (hsub hz) w hw)
      (hB y (hsub (mem_ball_self hp)) w hw))
  · filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
    exact fun y hy => hd y (hs (ball_subset_ball (half_le_self hr.le) hy)) w hw

def data (S : Set ℂ) (k : ℂ → ℂ) (E : Space n → ℂ) (y : Cn n) :=
  S.indicator (fun w => k w * E (w,y))

def T (S : Set ℂ) (k : ℂ → ℂ) (E : Space n → ℂ) (x : Space n) :=
  cauchyTransform (data S k E x.2) x.1

lemma far {k : ℂ → ℂ} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hu : IsOpen U) (he : DifferentiableOn ℂ E (S ×ˢ U))
    (hm : ∀ x ∈ S ×ˢ U, ‖E x‖ ≤ M) (hk : Continuous k)
    {x : Space n} (hx : x.2 ∈ U) (hz : k =ᶠ[𝓝 x.1] 0) :
    DifferentiableAt ℂ (T S k E) x := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hz
  let A := S ∩ (closedBall x.1 r)ᶜ
  let V := ball x.1 (r/2) ×ˢ U
  have ha : IsOpen A := hS.sdiff isClosed_closedBall
  have hv : IsOpen V := isOpen_ball.prod hu
  have hp : 0 < r/2 := by positivity
  let G := fun p : Space n × ℂ => E (p.2,p.1.2) / (p.1.1 - p.2)
  have hd (y : Space n) (hy : y ∈ V) (w) (hw : w ∈ A) : r/2 ≤ ‖y.1 - w‖ := by
    have h1 := mem_ball.mp hy.1
    have h2 := not_le.mp (mt mem_closedBall.mpr hw.2)
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle w y.1 x.1]
  have hg : DifferentiableOn ℂ G (V ×ˢ A) := by
    intro p h
    have hl := he.differentiableAt ((hS.prod hu).mem_nhds
      (show (p.2,p.1.2) ∈ S ×ˢ U from ⟨h.2.1,h.1.2⟩))
    have hn := norm_pos_iff.mp (hp.trans_le (hd p.1 h.1 p.2 h.2))
    have H := hl.comp p (show DifferentiableAt ℂ (fun q : Space n × ℂ => (q.2,q.1.2)) p by fun_prop)
    have J : DifferentiableAt ℂ (fun q : Space n × ℂ => q.1.1-q.2) p := by fun_prop
    simp only [G, div_eq_mul_inv]
    exact (H.mul (J.inv hn)).differentiableWithinAt
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hk.continuousOn
  have hi := integralDiff (G := G) (M := B * M / (r/2)) hv ha
    (hb.subset sdiff_subset) hg hk (by
      intro y hy w hw
      simp only [G, norm_mul, norm_div, ← mul_div_assoc]
      have hk' := hB w (subset_closure hw.1)
      exact div_le_div₀ (by
          exact mul_nonneg ((norm_nonneg _).trans hk')
            ((norm_nonneg _).trans (hm (w,y.2) ⟨hw.1,hy.2⟩))) (mul_le_mul hk' (hm (w,y.2) ⟨hw.1,hy.2⟩) (norm_nonneg _)
        ((norm_nonneg _).trans hk'))  hp (hd y hy w hw))
    (show x ∈ V from ⟨mem_ball_self hp,hx⟩)
  apply (hi.const_mul (1 / (Real.pi : ℂ))).congr_of_eventuallyEq
  filter_upwards with y
  unfold T cauchyTransform
  congr 1
  rw [← integral_indicator ha.measurableSet]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hs : w ∈ S
  · by_cases hw : w ∈ closedBall x.1 r
    · have hh : k w = 0 := hr' hw
      simp [data,hs,hh,A,hw,indicator]
    · simp [data,hs,G,A,hw,indicator,mul_div_assoc]
  · simp [data,hs,A,indicator]

lemma dcont {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) : Continuous (planeDbar k) := by
  have h := hk.continuous_fderiv (by simp)
  unfold planeDbar
  exact ((h.clm_apply continuous_const).add
    ((h.clm_apply continuous_const).const_mul I)).div_const _

lemma near {k : ℂ → ℂ} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (he : DifferentiableOn ℂ E (S ×ˢ U)) (hk : ContDiff ℝ ∞ k)
    (hs : tsupport k ⊆ S) {x : Space n} (hx : x.2 ∈ U) :
    T S (planeDbar k) E x = k x.1 * E x := by
  let f := fun w => E (w,x.2)
  have hd : DifferentiableOn ℂ f S :=
    he.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
      (fun _ hw => ⟨hw,hx⟩)
  have off (w) (hw : w ∉ S) : k * f =ᶠ[𝓝 w] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs w) hw)] with u hu
    simp [hu]
  have smooth : ContDiff ℝ ∞ (k * f) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ S
    · exact hk.contDiffAt.mul (((hd.contDiffOn hS).restrict_scalars ℝ).contDiffAt
        (hS.mem_nhds hw))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (off w hw)
  have hc : HasCompactSupport (k * f) := by
    apply HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
    exact (subset_tsupport _).trans (tsupport_mul_subset_left.trans (hs.trans subset_closure))
  have eq : data S (planeDbar k) E x.2 = planeDbar (k * f) := by
    funext w
    unfold data planeDbar
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      have hh := (hd.differentiableAt (hS.mem_nhds hw)).hasDerivAt.complexToReal_fderiv
      rw [fderiv_mul (hk.differentiable (by simp) w) hh.differentiableAt, hh.fderiv]
      simp [f, smul_eq_mul]
      linear_combination - (k w * deriv (fun u => E (u,x.2)) w / 2) * I_sq
    · rw [indicator_of_notMem hw, (off w hw).fderiv_eq]
      simp
  unfold T
  rw [eq, (CauchyTransform.transformSolution _ smooth hc).2.2.1]
  rfl

lemma control {D : Set ℂ} (hD : Bornology.IsBounded D) (hS : IsOpen S)
    (hs : S ⊆ D) (he : DifferentiableOn ℂ E (S ×ˢ U))
    (hm : ∀ x ∈ S ×ˢ U, ‖E x‖ ≤ M) (hp : 0 ≤ M)
    {k : ℂ → ℂ} (hk : Continuous k) {B : ℝ} (hB : ∀ w ∈ S, ‖k w‖ ≤ B) (h0 : 0 ≤ B)
    {x : Space n} (hx : x ∈ D ×ˢ U) :
    Integrable (fun w => data S k E x.2 w / (x.1 - w)) volume ∧
      ‖T S k E x‖ ≤ 2 * diam D * (B * M) := by
  classical
  apply estimate D hD _ _ (mul_nonneg h0 hp) _ _ _ _ hx.1
  · exact (hk.continuousOn.mul (he.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun w => (w,x.2)) S (S ×ˢ U) from fun w hw => ⟨hw,hx.2⟩))).measurable_piecewise
        continuous_zero.continuousOn hS.measurableSet
  · intro w
    by_cases hw : w ∈ S
    · rw [data, indicator_of_mem hw, norm_mul]
      exact mul_le_mul (hB w hw) (hm _ ⟨hw,hx.2⟩) (norm_nonneg _) h0
    · rw [data, indicator_of_notMem hw, norm_zero]
      exact mul_nonneg h0 hp
  · exact fun w hw => indicator_of_notMem (mt (@hs w) hw) _

lemma localize {z : ℂ} {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k)
    (hz : z ∈ S ∨ k =ᶠ[𝓝 z] 0) (hS : IsOpen S) :
    ∃ l : ℂ → ℂ, ContDiff ℝ ∞ l ∧ tsupport l ⊆ S ∧ l =ᶠ[𝓝 z] k := by
  rcases hz with h|h
  · obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds h)
    let b : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨fun w => (b w : ℂ) * k w, (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hk, ?_, ?_⟩
    · intro w hw
      apply hs
      change w ∈ closedBall z b.rOut
      rw [← b.tsupport_eq]
      contrapose! hw
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with u hu
      simp [hu]
    · filter_upwards [b.eventuallyEq_one] with w hw
      simp [hw]
  · exact ⟨0,contDiff_const,by simp,h.symm⟩

def side (S : Set ℂ) (k : ℂ → ℂ) (E : Space n → ℂ) (x : Space n) :=
  k x.1 * E x - T S (planeDbar k) E x

lemma sideDiff {D : Set ℂ} (hD : Bornology.IsBounded D) (hS : IsOpen S)
    (hs : S ⊆ D) (hu : IsOpen U) (he : DifferentiableOn ℂ E (S ×ˢ U))
    (hm : ∀ x ∈ S ×ˢ U, ‖E x‖ ≤ M) (hp : 0 ≤ M)
    {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) {x : Space n} (hx : x ∈ D ×ˢ U)
    (hz : x.1 ∈ S ∨ k =ᶠ[𝓝 x.1] 0) (ho : IsOpen D) :
    DifferentiableAt ℂ (side S k E) x := by
  obtain ⟨l,hl,hs',heq⟩ := localize hk hz hS
  have hb := hD.subset hs
  have h0 : planeDbar l - planeDbar k =ᶠ[𝓝 x.1] 0 := by
    filter_upwards [heq.eventuallyEq_nhds] with w hw
    simp [planeDbar, hw.fderiv_eq]
  apply (far hS hb hu he hm ((dcont hl).sub (dcont hk)) hx.2 h0).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.continuousAt (x := x)).eventually heq,
    (ho.prod hu).mem_nhds hx] with y hy hy'
  have hi (g : ℂ → ℂ) (hg : Continuous g) :
      Integrable (fun w => data S g E y.2 w / (y.1 - w)) volume := by
    obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
    exact (control hD hS hs he hm hp hg
      (fun w hw => (hB w (subset_closure hw)).trans (le_max_left B 0)) (le_max_right _ _) hy').1
  change l y.1 = k y.1 at hy
  rw [side, ← hy, ← near hS hb he hl hs' hy'.2]
  unfold T cauchyTransform
  rw [← mul_sub, ← integral_sub (hi _ (dcont hl)) (hi _ (dcont hk))]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ S <;> simp [data,indicator,hw,sub_mul,sub_div]

lemma shift {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) :
    planeDbar (fun w => k w - 1) = planeDbar k := by
  funext w
  unfold planeDbar
  rw [((hk.differentiable (by simp) w).hasFDerivAt.sub_const 1).fderiv]

lemma cutoff {a b : ℝ} (hab : a < b) :
    ∃ k : ℂ → ℂ, ContDiff ℝ ∞ k ∧ (∀ w, ‖k w‖ ≤ 1) ∧ (∀ w, ‖k w - 1‖ ≤ 1) ∧
    (∀ w, w.re ≤ a → k =ᶠ[𝓝 w] 0) ∧ (∀ w, b ≤ w.re → k =ᶠ[𝓝 w] 1) := by
  let t := fun w : ℂ => (w.re - (2*a+b)/3) / ((b-a)/3)
  have ht : ContDiff ℝ ∞ t :=
    (Complex.reCLM.contDiff.sub contDiff_const).div_const _
  have hp : 0 < (b-a)/3 := by linarith
  refine ⟨fun w => (Real.smoothTransition (t w) : ℂ),
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp ht), ?_, ?_, ?_, ?_⟩
  · intro w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · intro w
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg (t w)]
  · intro w hw
    have h : t w < 0 := div_neg_of_neg_of_pos (by linarith) hp
    filter_upwards [ht.continuous.continuousAt.eventually (gt_mem_nhds h)] with u hu
    simp [Real.smoothTransition.zero_of_nonpos (le_of_lt hu)]
  · intro w hw
    have h : 1 < t w := (lt_div_iff₀ hp).mpr (by linarith)
    filter_upwards [ht.continuous.continuousAt.eventually (lt_mem_nhds h)] with u hu
    simp [Real.smoothTransition.one_of_one_le (le_of_lt hu)]

lemma sideBound {D : Set ℂ} (hD : Bornology.IsBounded D) (hS : IsOpen S)
    (hs : S ⊆ D) (he : DifferentiableOn ℂ E (S ×ˢ U))
    (hm : ∀ x ∈ S ×ˢ U, ‖E x‖ ≤ M) (hp : 0 ≤ M)
    {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) {B : ℝ} (h0 : 0 ≤ B)
    (hk1 : ∀ w, ‖k w‖ ≤ 1) (hB : ∀ w ∈ S, ‖planeDbar k w‖ ≤ B)
    {x : Space n} (hx : x ∈ D ×ˢ U) (hz : x.1 ∈ S ∨ k =ᶠ[𝓝 x.1] 0) :
    ‖side S k E x‖ ≤ (1 + 2 * diam D * B) * M := by
  have ht := (control hD hS hs he hm hp (dcont hk) hB h0 hx).2
  have h : ‖k x.1 * E x‖ ≤ M := by
    rcases hz with h|h
    · rw [norm_mul]
      exact (mul_le_mul (hk1 _) (hm x ⟨h,hx.2⟩) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa [h.eq_of_nhds] using hp
  exact (norm_sub_le _ _).trans ((add_le_add h ht).trans_eq (by ring))

theorem splitting : Splitting := by
  intro n D U a b ho hb _ hu hab
  let S := left D b ∩ right D a
  have hs : S ⊆ D := fun w hw => hw.1.1
  have hS : IsOpen S := (ho.inter (isOpen_lt continuous_re continuous_const)).inter
    (ho.inter (isOpen_lt continuous_const continuous_re))
  obtain ⟨k,hk,h1,h2,hL,hR⟩ := cutoff hab
  let l := fun w => k w - 1
  have hl : ContDiff ℝ ∞ l := hk.sub contDiff_const
  obtain ⟨A,hA⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (dcont hk).continuousOn
  let B := max A 0
  have h0 : 0 ≤ B := le_max_right _ _
  have hB (w) (hw : w ∈ S) : ‖planeDbar k w‖ ≤ B :=
    (hA w (subset_closure (hs hw))).trans (le_max_left _ _)
  have hB' (w) (hw : w ∈ S) : ‖planeDbar l w‖ ≤ B := by
    rw [show planeDbar l = planeDbar k from shift hk]
    exact hB w hw
  have leftZ (w) (hw : w ∈ left D b) : w ∈ S ∨ k =ᶠ[𝓝 w] 0 := by
    rcases lt_or_ge a w.re with h|h
    · exact Or.inl ⟨hw,hw.1,h⟩
    · exact Or.inr (hL w h)
  have rightZ (w) (hw : w ∈ right D a) : w ∈ S ∨ l =ᶠ[𝓝 w] 0 := by
    rcases lt_or_ge w.re b with h|h
    · exact Or.inl ⟨⟨hw.1,h⟩,hw⟩
    · right
      filter_upwards [hR w h] with z hz
      simp [l,hz]
  refine ⟨1 + 2 * diam D * B, by have := diam_nonneg (s := D); positivity, ?_⟩
  intro p q E M hp he
  let e := fun i j x => E x i j
  refine ⟨fun x => Matrix.of fun i j => side S k (e i j) x,
    fun x => Matrix.of fun i j => -side S l (e i j) x, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨hd,hm⟩ := he i j
    constructor
    · intro x hx
      exact (sideDiff hb hS hs hu hd hm hp hk (x := x) ⟨hx.1.1,hx.2⟩
        (leftZ _ hx.1) ho).differentiableWithinAt
    · intro x hx
      exact sideBound hb hS hs hd hm hp hk h0 h1 hB (x := x) ⟨hx.1.1,hx.2⟩ (leftZ _ hx.1)
  · intro i j
    obtain ⟨hd,hm⟩ := he i j
    constructor
    · intro x hx
      exact (sideDiff hb hS hs hu hd hm hp hl (x := x) ⟨hx.1.1,hx.2⟩
        (rightZ _ hx.1) ho).neg.differentiableWithinAt
    · intro x hx
      change ‖-side S l (e i j) x‖ ≤ _
      rw [norm_neg]
      exact sideBound hb hS hs hd hm hp hl h0 h2 hB' (x := x) ⟨hx.1.1,hx.2⟩ (rightZ _ hx.1)
  · intro x _
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,side,l,shift hk,e]
    ring

/-- Convert an entry on the split product to the power-series convention. -/
lemma inCoordinates {V : Set (Space n)} (hv : IsOpen V) (f : Space n → ℂ) :
    let e : Space n ≃L[ℂ] Cn (n+1) := Fin.consEquivL ℂ (fun _ : Fin (n+1) => ℂ)
    DifferentiableOn ℂ f V ↔ HolomorphicOn (f ∘ e.symm) (e.symm ⁻¹' V) := by
  intro e
  rw [holomorphicIff (hv.preimage e.symm.continuous)]
  constructor
  · exact fun h => h.comp e.symm.differentiable.differentiableOn (fun _ h => h)
  · intro h
    have H := h.comp e.differentiable.differentiableOn
      (show MapsTo e V (e.symm ⁻¹' V) from fun x hx => by simpa using hx)
    simpa [Function.comp_def] using H

end FourVolumes.AN05.Slab
