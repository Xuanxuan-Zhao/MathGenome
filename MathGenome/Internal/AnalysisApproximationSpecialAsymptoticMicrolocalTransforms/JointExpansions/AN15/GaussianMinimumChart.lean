import Mathlib.Analysis.Calculus.Deriv.Shift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianMinimumChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Metric Topology Filter MeasureTheory
namespace AN15.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def shrink (a : ℝ) : ℝ × E →L[ℝ] ℝ × E :=
  (a • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private lemma contract {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    ‖shrink (E := E) a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖(a * z.1, z.2)‖ ≤ _
  rw [Prod.norm_def, Prod.norm_def, one_mul, norm_mul, Real.norm_eq_abs, abs_of_pos ha.1]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ha.2) le_rfl

private def average (f : ℝ × E → ℝ) (z : ℝ × E) :=
  ∫ a in (0 : ℝ)..1, f (shrink a z)

-- Integrate the multilinear coefficients after contracting only the real variable.
-- Their norms do not increase, so the original convergence radius still works.
set_option maxHeartbeats 350000 in
open ContinuousMultilinearMap in
private lemma analytic_average {f : ℝ × E → ℝ} {s : E} (h : AnalyticAt ℝ f (0,s)) :
    AnalyticAt ℝ (average f) (0,s) := by
  obtain ⟨p,r,hp⟩ := h
  let A := fun (n : ℕ) (a : ℝ) => (p n).compContinuousLinearMap (fun _ => shrink (E := E) a)
  have Ac (n : ℕ) : Continuous (A n) := by
    have hc : Continuous (shrink (E := E)) := by
      have eq : shrink (E := E) = fun a => a • ((ContinuousLinearMap.fst ℝ ℝ E).prod (0 : ℝ × E →L[ℝ] E)) + (0 : ℝ × E →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E) := by
        ext a z <;> simp [shrink]
      rw [eq]; fun_prop
    change Continuous (fun a => compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin n => ℝ × E) (fun _ => ℝ × E) ℝ (fun _ => shrink a) (p n))
    fun_prop
  have Ab (n : ℕ) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) : ‖A n a‖ ≤ ‖p n‖ := by
    refine (norm_compContinuousLinearMap_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => contract ha)
  let q : FormalMultilinearSeries ℝ (ℝ × E) ℝ := fun n => ∫ a in (0 : ℝ)..1, A n a
  refine ⟨q,r,hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le ?_), hp.r_pos, ?_⟩
  · intro n
    simpa [q] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := A n) (C := ‖p n‖) (by simpa using Ab n)
  intro y hy
  have hy' : (↑‖y‖₊ : ENNReal) < r := by simpa [mem_eball, edist_zero_right] using! hy
  let L (n : ℕ) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × E) ℝ (fun _ => y)
  have eq (n : ℕ) : q n (fun _ => y) = ∫ a in Ioc (0 : ℝ) 1, L n (A n a) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      (L n).intervalIntegral_comp_comm ((Ac n).intervalIntegrable 0 1)]
    rfl
  simp_rw [eq]
  unfold average
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply hasSum_integral_of_dominated_convergence (fun n _ => ‖p n‖ * ‖y‖ ^ n)
  · exact fun n => ((L n).continuous.comp (Ac n)).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact ((A n a).le_opNorm (fun _ => y)).trans (by
      simpa using mul_le_mul_of_nonneg_right (Ab n a ha) (pow_nonneg (norm_nonneg y) n))
  · exact Eventually.of_forall fun _ => p.summable_norm_mul_pow (r := ‖y‖₊) (hy'.trans_le hp.r_le)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [map_add, show shrink a (0,s) = (0,s) by ext <;> simp [shrink]]
    apply hp.hasSum (y := shrink a y)
    rw [mem_eball, edist_zero_right]
    have hb : ‖shrink a y‖ ≤ ‖y‖ := ((shrink (E := E) a).le_of_opNorm_le (contract ha) y).trans_eq (one_mul _)
    exact lt_of_le_of_lt (enorm_le_iff_norm_le.mpr hb) hy'

private def dx (f : ℝ × E → ℝ) (z : ℝ × E) := fderiv ℝ f z (1,0)

private lemma adx {f : ℝ × E → ℝ} {z} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (dx f) z :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).analyticAt _).comp h.fderiv

private lemma slice {f : ℝ × E → ℝ} {x : ℝ} {s : E} (h : AnalyticAt ℝ f (x,s)) :
    HasDerivAt (fun y => f (y,s)) (dx f (x,s)) x :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x s))

private lemma divide {f : ℝ × E → ℝ} {s : E} (h : AnalyticAt ℝ f (0,s)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),s), f z - f (0,z.2) = z.1 * average (dx f) z := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  filter_upwards [ball_mem_nhds ((0 : ℝ),s) hr] with z hz
  have ha (a : ℝ) (ha : a ∈ uIcc (0 : ℝ) 1) : AnalyticAt ℝ f (shrink a z) := by
    apply hb
    rw [uIcc_of_le zero_le_one] at ha
    change dist (a * z.1,z.2) (0,s) < r
    rw [Prod.dist_eq, dist_zero_right, norm_mul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    rw [mem_ball, Prod.dist_eq, dist_zero_right] at hz
    exact lt_of_le_of_lt (max_le_max (mul_le_of_le_one_left (norm_nonneg _) ha.2) le_rfl) hz
  have hc : Continuous (fun a : ℝ => shrink a z) := by
    change Continuous (fun a : ℝ => (a * z.1,z.2))
    fun_prop
  have hi : ContinuousOn (fun a : ℝ => dx f (shrink a z)) (uIcc 0 1) :=
    fun a ha' => ((adx (ha a ha')).continuousAt.comp (f := fun a => shrink a z) hc.continuousAt).continuousWithinAt
  unfold average
  rw [← intervalIntegral.integral_const_mul]
  have hd (a : ℝ) (ha' : a ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => f (u*z.1,z.2)) (z.1 * dx f (shrink a z)) a := by
    rw [mul_comm]
    exact (slice (x := a*z.1) (s := z.2) (ha a ha')).comp a (by
      simpa using (hasDerivAt_id' a).mul_const z.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.mul hi).intervalIntegrable)]
  simp

private lemma second {f g : ℝ → ℝ} {a : ℝ}
    (hg : AnalyticAt ℝ g a)
    (he : ∀ᶠ x in 𝓝 a, f x - f a = (x-a)^2 * g x / 2) :
    g a = deriv (deriv f) a := by
  have hd : deriv f =ᶠ[𝓝 a] fun x =>
      ((x-a) * g x + (x-a)^2 * deriv g x / 2) := by
    filter_upwards [he.eventually_nhds, hg.eventually_analyticAt] with x hx hxg
    have H : f =ᶠ[𝓝 x] fun y => (y-a)^2 * g y / 2 + f a :=
      hx.mono fun y hy => sub_eq_iff_eq_add.mp hy
    erw [H.deriv_eq, (((((hasDerivAt_id' x).sub_const a).pow 2).mul
      hxg.differentiableAt.hasDerivAt).div_const 2 |>.add_const (f a)).deriv]
    simp only [Pi.pow_apply]
    ring
  have ha := (hasDerivAt_id' a).sub_const a
  erw [hd.deriv_eq, ((ha.mul hg.differentiableAt.hasDerivAt).add
    (((ha.pow 2).mul hg.deriv.differentiableAt.hasDerivAt).div_const 2)).deriv]
  simp

private def shifted (p : ℝ × E → ℝ) (m : E → ℝ) (z : ℝ × E) := p (z.1 + m z.2,z.2)
private def quotient (p : ℝ × E → ℝ) (m : E → ℝ) (z : ℝ × E) :=
  2 * average (dx (average (dx (shifted p m)))) (z.1 - m z.2,z.2)

-- In translated coordinates the first average vanishes at zero for every
-- nearby parameter. A second division then supplies the quadratic factor.
private lemma division_near {p : ℝ × E → ℝ} {m : E → ℝ} {s : E}
    (hm : AnalyticAt ℝ m s) (hp : AnalyticAt ℝ p (m s,s))
    (hc : ∀ᶠ a in 𝓝 s, deriv (fun x => p (x,a)) (m a) = 0) :
    AnalyticAt ℝ (quotient p m) (m s,s) ∧
    ∀ᶠ z in 𝓝 (m s,s), p z - p (m z.2,z.2) = (z.1-m z.2)^2 * quotient p m z / 2 := by
  let f := shifted p m
  have hf : AnalyticAt ℝ f (0,s) := by
    have h : AnalyticAt ℝ (fun z : ℝ × E => (z.1 + m z.2,z.2)) (0,s) :=
      (analyticAt_fst.add (hm.comp analyticAt_snd)).prod analyticAt_snd
    exact AnalyticAt.comp (by simpa using hp : AnalyticAt ℝ p (0 + m s,s)) h
  let g := average (dx f)
  have hg : AnalyticAt ℝ g (0,s) := analytic_average (adx hf)
  let u := fun z : ℝ × E => (z.1 - m z.2,z.2)
  have hu : AnalyticAt ℝ u (m s,s) :=
    (analyticAt_fst.sub (hm.comp analyticAt_snd)).prod analyticAt_snd
  have he : u (m s,s) = (0,s) := by simp [u]
  constructor
  · have hh := analytic_average (adx hg)
    rw [← he] at hh
    exact analyticAt_const.mul (hh.comp hu)
  have hz : ∀ᶠ a in 𝓝 s, g (0,a) = 0 := by
    have ht : Tendsto (fun a : E => ((0 : ℝ),a)) (𝓝 s) (𝓝 (0,s)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hc, ht.eventually hf.eventually_analyticAt] with a hca hfa
    have hd := (slice (x := 0) (s := a) hfa).deriv
    change deriv (fun y => p (y + m a,a)) 0 = dx f (0,a) at hd
    rw [deriv_comp_add_const (fun y => p (y,a)), zero_add, hca] at hd
    simpa [g, average, shrink] using hd.symm
  have ht : Tendsto u (𝓝 (m s,s)) (𝓝 (0,s)) := he ▸ hu.continuousAt
  filter_upwards [ht.eventually (divide hf), ht.eventually (divide hg),
    continuousAt_snd.eventually hz] with z h1 h2 h3
  simp only [u, f, shifted, sub_add_cancel, zero_add, Prod.mk.eta] at h1
  change p z - p (m z.2,z.2) = _ at h1
  change g (u z) - g (0,z.2) = _ at h2
  rw [h3, sub_zero] at h2
  change _ = (z.1 - m z.2) * g (u z) at h1
  rw [h1, h2]
  change (z.1-m z.2) * ((z.1-m z.2) * average (dx g) (u z)) =
    (z.1-m z.2)^2 * (2 * average (dx g) (u z)) / 2
  ring

omit [NormedSpace ℝ E] in
private lemma tube {K : Set E} (hk : IsCompact K) {P : ℝ × E → Prop}
    (h : ∀ s ∈ K, ∀ᶠ z in 𝓝 ((0 : ℝ),s), P z) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ U, ∀ x ∈ ball (0 : ℝ) r, P (x,s) := by
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ interior {z | P z} := by
    rintro ⟨x,s⟩ ⟨(rfl : x = 0), hs⟩
    exact mem_interior_iff_mem_nhds.mpr (h s hs)
  obtain ⟨V,U,hv,hu,h0,hK,hsub⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h0 (mem_singleton _)))
  exact ⟨U,hu,hK,r,hr,fun s hs x hx => interior_subset (hsub (show (x,s) ∈ V ×ˢ U from ⟨hb hx,hs⟩))⟩

private lemma triangular (L : ℝ × E →L[ℝ] ℝ) (h : L (1,0) ≠ 0) :
    ∃ i : (ℝ × E) ≃L[ℝ] (ℝ × E),
      i.toContinuousLinearMap = L.prod (ContinuousLinearMap.snd ℝ ℝ E) := by
  have eq (x : ℝ) (s : E) : L (x,s) = x * L (1,0) + L (0,s) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  let i : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    { (L.prod (ContinuousLinearMap.snd ℝ ℝ E)).toLinearMap with
      invFun := fun z => ((z.1 - L (0,z.2)) / L (1,0),z.2)
      left_inv := by
        rintro ⟨x,s⟩
        change ((L (x,s) - L (0,s)) / L (1,0),s) = (x,s)
        rw [eq x, add_sub_cancel_right, mul_div_cancel_right₀ _ h]
      right_inv := by
        rintro ⟨x,s⟩
        change (L ((x - L (0,s)) / L (1,0),s),s) = (x,s)
        rw [eq, div_mul_cancel₀ _ h, sub_add_cancel]
      continuous_toFun := (L.prod (ContinuousLinearMap.snd ℝ ℝ E)).continuous
      continuous_invFun := by fun_prop }
  exact ⟨i,rfl⟩

-- The map preserving the parameter has triangular derivative. Any left
-- inverse on a neighborhood agrees with the analytic inverse there.
private lemma local_inverse [CompleteSpace E] {t g : ℝ × E → ℝ} {z : ℝ × E}
    (ht : AnalyticAt ℝ t z) (hj : 0 < dx t z)
    (hl : ∀ᶠ w in 𝓝 z, g (t w,w.2) = w.1) :
    AnalyticAt ℝ g (t z,z.2) ∧
    map (fun w => (t w,w.2)) (𝓝 z) = 𝓝 (t z,z.2) := by
  let F := fun w : ℝ × E => (t w,w.2)
  obtain ⟨i,hi⟩ := triangular (fderiv ℝ t z) hj.ne'
  have hd : HasStrictFDerivAt F i.toContinuousLinearMap z := by
    rw [hi]
    exact ht.hasStrictFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ E).hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph F
  have hz : z ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have hmap : map F (𝓝 z) = 𝓝 (F z) := R.map_nhds_eq hz
  refine ⟨?_,hmap⟩
  obtain ⟨p,hp⟩ : AnalyticAt ℝ F z := ht.prod analyticAt_snd
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℝ (ℝ × E) (ℝ × E)).symm i.toContinuousLinearMap := by
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × E) (ℝ × E)).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hd.hasFDerivAt)
  have ha : AnalyticAt ℝ R.symm (F z) := (R.hasFPowerSeriesAt_symm hz hp h1).analyticAt
  change AnalyticAt ℝ g (F z)
  apply (analyticAt_fst.comp ha).congr
  rw [← hmap]
  apply eventually_map.mpr
  filter_upwards [hl, R.open_source.mem_nhds hz] with w hw hw'
  change (R.symm (R w)).1 = g (t w,w.2)
  rw [R.left_inv hw', hw]

private lemma root_analytic {q : ℝ × E → ℝ} {z} (hq : AnalyticAt ℝ q z) (h : 0 < q z) :
    AnalyticAt ℝ (fun w => Real.sqrt (q w)) z := by
  apply (((analyticAt_log h).comp hq).mul (analyticAt_const (v := (1/2 : ℝ)))).rexp.congr
  filter_upwards [hq.continuousAt.eventually (lt_mem_nhds h)] with w hw
  simp [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (show 0 < q w from hw)]

private def coordFn (m : E → ℝ) (q : ℝ × E → ℝ) (z : ℝ × E) :=
  (z.1 - m z.2) * Real.sqrt (q z)

private lemma near_center {p : ℝ × E → ℝ} {m : E → ℝ} {s : E}
    (hm : AnalyticAt ℝ m s) (hp : AnalyticAt ℝ p (m s,s))
    (hc : ∀ᶠ a in 𝓝 s, deriv (fun x => p (x,a)) (m a) = 0)
    (hd : 0 < deriv (deriv (fun x => p (x,s))) (m s)) :
    let q := quotient p m
    let t := coordFn m q
    ∀ᶠ z in 𝓝 (m s,s), AnalyticAt ℝ m z.2 ∧ AnalyticAt ℝ q z ∧ 0 < q z ∧
      p z - p (m z.2,z.2) = (z.1-m z.2)^2 * q z / 2 ∧ AnalyticAt ℝ t z ∧ 0 < dx t z := by
  intro q t
  obtain ⟨hq,he⟩ := division_near hm hp hc
  have hs : AnalyticAt ℝ (fun x : ℝ => (x,s)) (m s) := analyticAt_id.prod analyticAt_const
  have hpos : 0 < q (m s,s) := by
    rw [second (f := fun x => p (x,s)) (g := fun x => q (x,s)) (hq.comp (f := fun x => (x,s)) hs)
      (hs.continuousAt.eventually he)]
    exact hd
  have hr := root_analytic hq hpos
  have ht : AnalyticAt ℝ t (m s,s) :=
    (analyticAt_fst.sub (hm.comp analyticAt_snd)).mul hr
  have hj : 0 < dx t (m s,s) := by
    have hh := (((hasDerivAt_id' (m s)).sub_const (m s)).mul
      (slice hr)).unique (slice ht)
    rw [← hh]
    simpa using Real.sqrt_pos.2 hpos
  filter_upwards [continuousAt_snd.eventually hm.eventually_analyticAt,
    hq.eventually_analyticAt, hq.continuousAt.eventually (lt_mem_nhds hpos), he,
    ht.eventually_analyticAt, (adx ht).continuousAt.eventually (lt_mem_nhds hj)]
    with z ha hb hc' he' ht' hj'
  exact ⟨ha,hb,hc',he',ht',hj'⟩

private lemma inverse_positive {t g : ℝ × E → ℝ} {s : E} {x : ℝ}
    (ht : AnalyticAt ℝ t (x,s)) (hg : AnalyticAt ℝ g (t (x,s),s))
    (hj : 0 < dx t (x,s))
    (hl : ∀ᶠ y in 𝓝 x, g (t (y,s),s) = y) :
    0 < deriv (fun y => g (y,s)) (t (x,s)) := by
  have hd := (slice hg).comp x (slice ht)
  have he : dx g (t (x,s),s) * dx t (x,s) = 1 :=
    hd.unique ((hasDerivAt_id' x).congr_of_eventuallyEq hl)
  rw [(slice hg).deriv]
  exact pos_of_mul_pos_left (he.symm ▸ zero_lt_one : 0 < dx g (t (x,s),s) * dx t (x,s)) hj.le

theorem gaussianMinimumChart.{u} : GaussianMinimumChart.{u} := by
  intro F _ _ _ p m K hk hm hp hc hd
  let q := quotient p m
  let t := coordFn m q
  let P := fun z : ℝ × F => AnalyticAt ℝ m z.2 ∧ AnalyticAt ℝ q z ∧ 0 < q z ∧
    p z - p (m z.2,z.2) = (z.1-m z.2)^2 * q z / 2 ∧ AnalyticAt ℝ t z ∧ 0 < dx t z
  let shift := fun z : ℝ × F => (z.1 + m z.2,z.2)
  have hn (s : F) (hs : s ∈ K) : ∀ᶠ z in 𝓝 ((0 : ℝ),s), P (shift z) := by
    have h : ContinuousAt shift (0,s) :=
      (continuousAt_fst.add ((hm s hs).continuousAt.comp continuousAt_snd)).prodMk continuousAt_snd
    have he : shift (0,s) = (m s,s) := by simp [shift]
    have ht : Tendsto shift (𝓝 (0,s)) (𝓝 (m s,s)) := he ▸ h
    exact ht.eventually (near_center (hm s hs) (hp s hs) (hc s hs) (hd s hs))
  obtain ⟨U,hu,hK,r,hr,hb⟩ := tube hk hn
  have good (s : F) (hs : s ∈ U) (x : ℝ) (hx : x ∈ ball (m s) r) : P (x,s) := by
    have hy : x - m s ∈ ball (0 : ℝ) r := by
      simpa [mem_ball, dist_eq_norm] using hx
    simpa only [shift,sub_add_cancel] using hb s hs _ hy
  have atT (s : F) (hs : s ∈ U) (x : ℝ) (hx : x ∈ ball (m s) r) :
      AnalyticAt ℝ t (x,s) ∧ 0 < dx t (x,s) := (good s hs x hx).2.2.2.2
  have jac (s : F) (hs : s ∈ U) (x : ℝ) (hx : x ∈ ball (m s) r) :
      0 < deriv (fun y => t (y,s)) x := by
    rw [(slice (atT s hs x hx).1).deriv]
    exact (atT s hs x hx).2
  have mono (s : F) (hs : s ∈ U) :
      StrictMonoOn (fun x => t (x,s)) (ball (m s) r) :=
    strictMonoOn_of_deriv_pos (convex_ball _ _)
      (fun x hx => (slice (atT s hs x hx).1).continuousAt.continuousWithinAt)
      (fun x hx => jac s hs x (interior_subset hx))
  let g := fun z : ℝ × F => Function.invFunOn (fun x => t (x,z.2)) (ball (m z.2) r) z.1
  have left (s : F) (hs : s ∈ U) (x : ℝ) (hx : x ∈ ball (m s) r) :
      g (t (x,s),s) = x := (mono s hs).injOn.leftInvOn_invFunOn hx
  have inside (s : F) (hs : s ∈ U) (x : ℝ) (hx : x ∈ ball (m s) r) :
      ∀ᶠ w : ℝ × F in 𝓝 (x,s), w.2 ∈ U ∧ w.1 ∈ ball (m w.2) r := by
    have h : ContinuousAt (fun w : ℝ × F => dist w.1 (m w.2)) (x,s) :=
      continuousAt_fst.dist ((good s hs x hx).1.continuousAt.comp continuousAt_snd)
    exact Eventually.and (continuousAt_snd (p := (x,s)) (hu.mem_nhds hs) : ∀ᶠ w in 𝓝 (x,s), w.2 ∈ U)
      (h.eventually (gt_mem_nhds (mem_ball.mp hx)))
  have inv (s : F) (hs : s ∈ U) (x : ℝ) (hx : x ∈ ball (m s) r) :=
    local_inverse (g := g) (atT s hs x hx).1 (atT s hs x hx).2
      ((inside s hs x hx).mono fun w hw => left _ hw.1 _ hw.2)
  let Q := fun z : ℝ × F => z.1 ∈ (fun x => t (x,z.2)) '' ball (m z.2) r
  have image_near (s : F) (hs : s ∈ K) : ∀ᶠ z in 𝓝 ((0 : ℝ),s), Q z := by
    have he := (inv s (hK hs) (m s) (mem_ball_self hr)).2
    have ht : t (m s,s) = 0 := by simp [t,coordFn]
    change map _ _ = 𝓝 (t (m s,s),s) at he
    rw [ht] at he
    rw [← he]
    exact eventually_map.mpr ((inside s (hK hs) _ (mem_ball_self hr)).mono
      fun w hw => ⟨w.1,hw.2,rfl⟩)
  -- Apply compactness again in the image to get the common inner radius.
  obtain ⟨V,hv,hV,d,hd',hi⟩ := tube hk image_near
  refine ⟨⟨U ∩ V,hu.inter hv,subset_inter hK hV,r,hr,d,hd',q,t,g,?_,
    fun s hs x hx => (good s hs.1 x hx).2.1,
    fun s hs x hx => (good s hs.1 x hx).2.2.1,
    fun s hs x hx => (good s hs.1 x hx).2.2.2.1,
    fun _ _ => rfl, fun s hs x hx => (atT s hs.1 x hx).1,
    fun s hs => mono s hs.1, fun s hs => jac s hs.1, fun s hs => left s hs.1,
    fun s hs x hx => (inv s hs.1 x hx).1, ?_, fun s hs _ hx => hi s hs.2 _ hx⟩⟩
  · intro s hs
    have hq : AnalyticAt ℝ (fun x => q (x,s)) (m s) :=
      (good s hs.1 _ (mem_ball_self hr)).2.1.comp (f := fun x => (x,s))
        (analyticAt_id.prod analyticAt_const)
    exact second hq (Eventually.mono (ball_mem_nhds (m s) hr : ∀ᶠ x in 𝓝 (m s), x ∈ ball (m s) r)
      fun x hx => (good s hs.1 x hx).2.2.2.1)
  · intro s hs x hx
    exact inverse_positive (atT s hs.1 x hx).1 (inv s hs.1 x hx).1 (atT s hs.1 x hx).2
      (Eventually.mono (isOpen_ball.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ ball (m s) r) (left s hs.1))

end AN15.Gaussian
