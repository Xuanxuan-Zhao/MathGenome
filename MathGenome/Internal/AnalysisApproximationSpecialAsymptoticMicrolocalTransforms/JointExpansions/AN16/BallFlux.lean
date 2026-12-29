import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PolarVolume
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.BallFlux
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
For a test function g supported below R, use the radial weight
  u(x) = ∫ s in ‖x‖²..R², g (√s).
Its i-th derivative is -2 xᵢ g(‖x‖), including at the origin. Integration by
parts in space gives the weak identity in `ibp`. In `identify`, integration
by parts in radius gives the same pairing with the primitive of the radial
density of the partial derivative. The two continuous quantities thus agree
after multiplication by -2r, which cancels at every positive radius.
-/
noncomputable section
open MeasureTheory JointExpansions.AN19 Set Metric
open scoped Topology
namespace JointExpansions.AN16
variable {n : ℕ} [NeZero n]

private lemma polarInt (g : E n → ℂ) (hg : Integrable g) :
    (∫ x, g x) = ∫ t in Ioi (0 : ℝ), t ^ (n-1) •
      ∫ w : Direction n, g (t • w.val) ∂surfaceMeasure n := by
  have := (PolarVolume.sphere n).1
  let H := homeomorphUnitSphereProd (E n)
  let G := fun p : Direction n × Ioi (0 : ℝ) => g (H.symm p).val
  have he : G ∘ H = g ∘ Subtype.val := by ext x; simp [G]
  have hp := PolarVolume.polar n
  have hi := (hp.integrable_comp_emb H.measurableEmbedding (g := G)).mp (by
    rw [he, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn)
  have h := hp.integral_comp H.measurableEmbedding G
  change (∫ x, (G ∘ H) x ∂(volume : Measure (E n)).comap Subtype.val) = _ at h
  rw [he] at h
  simp only [Function.comp_apply] at h
  rw [integral_subtype_comap (measurableSet_singleton _).compl g,
    restrict_compl_singleton, integral_prod_symm G hi] at h
  rw [h]
  simp only [G, H, homeomorphUnitSphereProd_symm_apply_coe, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun t : ℝ => Real.toNNReal (t ^ (n-1)) •
      ∫ w : Direction n, g (t • w.val) ∂surfaceMeasure n)]
  · exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma stopAt {R : ℝ} (hR : 0 < R) (g : ℝ → ℂ) (hg : ∀ t, R < t → g t = 0) :
    (∫ t in Ioi (0 : ℝ), g t) = ∫ t in (0 : ℝ)..R, g t := by
  rw [intervalIntegral.integral_of_le hR.le,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Ioi 0))
      (s := Iic R) (f := g) (fun t ht => hg t (lt_of_not_ge ht)),
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]

private lemma sphereCont (g : ℝ → Direction n → ℂ) (hg : Continuous g.uncurry) :
    Continuous (fun t => t ^ (n-1) • ∫ w, g t w ∂surfaceMeasure n) := by
  have := (PolarVolume.sphere n).1
  have h := continuous_parametric_integral_of_continuous (μ := surfaceMeasure n) hg isCompact_univ
  rw [Measure.restrict_univ] at h
  exact (continuous_id.pow _).smul h

private def tail (g : ℝ → ℝ) (R u : ℝ) := ∫ s in u..R^2, g (Real.sqrt s)

private lemma tailDeriv {g : ℝ → ℝ} (hg : Continuous g) (R u : ℝ) :
    HasDerivAt (tail g R) (-g (Real.sqrt u)) u := by
  have hc := hg.comp Real.continuous_sqrt
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma tailZero {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hz : ∀ t, R ≤ t → g t = 0) (t : ℝ) (ht : R ≤ t) : tail g R (t^2) = 0 := by
  unfold tail
  rw [intervalIntegral.integral_symm]
  have he : EqOn (fun s => g (Real.sqrt s)) (fun _ => (0 : ℝ)) (uIcc (R^2) (t^2)) := by
    rw [uIcc_of_le (by gcongr)]
    intro s hs
    exact hz _ (by rw [← Real.sqrt_sq hR.le]; exact Real.sqrt_le_sqrt hs.1)
  rw [intervalIntegral.integral_congr he]
  simp

private lemma identify (A B : ℝ → ℂ) (ha : Continuous A) (hb : Continuous B)
    (weak : ∀ (g : ℝ → ℝ), Continuous g → ∀ R : ℝ, 0 < R →
      (∀ t, R ≤ t → g t = 0) →
      (∫ t in Ioi (0 : ℝ), tail g R (t^2) • A t) =
        -∫ t in Ioi (0 : ℝ), (-g t * (2*t)) • B t)
    (r : ℝ) (hr : 0 < r) : (∫ t in (0 : ℝ)..r, A t) = B r := by
  let V := fun t : ℝ => ∫ s in (0 : ℝ)..t, A s
  have hv (t : ℝ) : HasDerivAt V (A t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have cv : Continuous V := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have ce : Continuous (fun t : ℝ => (-(2*t)) • V t) := by fun_prop
  have cf : Continuous (fun t : ℝ => (-(2*t)) • B t) := by fun_prop
  suffices h : (fun t : ℝ => (-(2*t)) • V t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (-(2*t)) • B t) by
    exact smul_right_injective ℂ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hr.ne'))
      (Measure.eqOn_open_of_ae_eq h isOpen_Ioi ce.continuousOn cf.continuousOn hr)
  apply ae_eq_of_integral_contDiff_smul_eq ce.locallyIntegrable cf.locallyIntegrable
  intro g hg hk
  obtain ⟨M,hM⟩ := hk.bddAbove
  let R := max M 0 + 1
  have hR : 0 < R := by unfold R; positivity
  have hz (t : ℝ) (ht : R ≤ t) : g t = 0 := by
    by_contra hn
    have hm : t ≤ M := hM (subset_tsupport g hn)
    unfold R at ht
    linarith [le_max_left M (0:ℝ)]
  have hu (t : ℝ) (ht : t ∈ uIcc 0 R) :
      HasDerivAt (fun x : ℝ => tail g R (x^2)) (-g t * (2*t)) t := by
    rw [uIcc_of_le hR.le] at ht
    have hd := tailDeriv hg.continuous R (t^2)
    rw [Real.sqrt_sq (show 0 ≤ t from ht.1)] at hd
    simpa [Function.comp_def] using hd.comp (h := fun x : ℝ => x^2) t ((hasDerivAt_id' t).pow 2)
  have hw := weak g hg.continuous R hR hz
  rw [stopAt hR _ (fun t ht => by rw [tailZero hR hz t ht.le, zero_smul]),
    intervalIntegral.integral_smul_deriv_eq_deriv_smul hu (fun t _ => hv t)
      (Continuous.intervalIntegrable (by have := hg.continuous; fun_prop) _ _)
      (ha.intervalIntegrable _ _), tailZero hR hz R le_rfl,
      show V 0 = 0 by simp [V], zero_smul, smul_zero, sub_zero, zero_sub,
      neg_inj, ← stopAt hR _ (fun t ht => by simp [hz t ht.le])] at hw
  simpa only [smul_smul, mul_neg, neg_mul] using hw

omit [NeZero n] in
private lemma normRay (w : Direction n) {t : ℝ} (ht : 0 < t) : ‖t • w.val‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mem_sphere_zero_iff_norm.mp w.property, mul_one]

private lemma ballInt (g : E n → ℂ) (hg : Continuous g) (z : E n) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball z r, g x) = ∫ t in (0 : ℝ)..r, t ^ (n-1) •
      ∫ w : Direction n, g (z + t • w.val) ∂surfaceMeasure n := by
  let G := fun x : E n => g (z+x)
  have hc : Continuous G := by unfold G; fun_prop
  have hi := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : E n) r)).mono_set
    ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ z]
  have he : (fun x => (ball z r).indicator g (z+x)) = (ball 0 r).indicator G := by
    ext x
    simp [indicator, mem_ball, dist_eq_norm, G]
  rw [he, polarInt _ ((integrable_indicator_iff measurableSet_ball).mpr hi), intervalIntegral.integral_of_le hr.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Iio_inter_Ioi,
    ← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  by_cases h : t < r
  · simp [indicator, mem_ball, normRay _ (show 0 < t from ht), h, G]
  · simp [indicator, mem_ball, normRay _ (show 0 < t from ht), h]

omit [NeZero n] in
private lemma testDeriv (g : ℝ → ℝ) (hg : Continuous g) (R : ℝ) (x : E n) (i : Fin n) :
    DifferentiableAt ℝ (fun y : E n => tail g R (‖y‖^2)) x ∧
    fderiv ℝ (fun y : E n => tail g R (‖y‖^2)) x (EuclideanSpace.single i 1) =
      -g ‖x‖ * (2*x i) := by
  have h := (tailDeriv hg R (‖x‖^2)).comp_hasFDerivAt x (hasFDerivAt_id x).norm_sq
  refine ⟨h.differentiableAt, ?_⟩
  change fderiv ℝ (tail g R ∘ (fun y : E n => ‖id y‖ ^ 2)) x _ = _
  rw [h.fderiv]
  simp [Real.sqrt_sq (norm_nonneg x), innerSL_apply_apply, EuclideanSpace.inner_single_right,
    two_smul, two_mul, mul_add]

private lemma ibp (f : E n → ℂ) (hf : ContDiff ℝ 1 f) (i : Fin n)
    (g : ℝ → ℝ) (hg : Continuous g) (R : ℝ) (hR : 0 < R) (hz : ∀ t, R ≤ t → g t = 0) :
    (∫ t in Ioi (0 : ℝ), tail g R (t^2) • (t^(n-1) •
      ∫ w : Direction n, fderiv ℝ f (t • w.val) (EuclideanSpace.single i 1) ∂surfaceMeasure n)) =
    -∫ t in Ioi (0 : ℝ), (-g t * (2*t)) • (t^(n-1) •
      ∫ w : Direction n, w.val i • f (t • w.val) ∂surfaceMeasure n) := by
  let u := fun x : E n => tail g R (‖x‖^2)
  let v : E n := EuclideanSpace.single i 1
  have du (x : E n) : DifferentiableAt ℝ u x := (testDeriv g hg R x i).1
  have de : (fun x => fderiv ℝ u x v) = fun x : E n => -g ‖x‖ * (2*x i) :=
    funext fun x => (testDeriv g hg R x i).2
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have cf := hf.continuous
  have cd := hf.continuous_fderiv one_ne_zero
  have ku : HasCompactSupport u := HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun x hx => tailZero hR hz _ (le_of_not_ge (by simpa [mem_closedBall] using hx)))
  have kd : HasCompactSupport (fun x => fderiv ℝ u x v) := by
    rw [de]
    apply HasCompactSupport.intro (isCompact_closedBall 0 R)
    intro x hx
    simp [hz _ (show R ≤ ‖x‖ from le_of_not_ge (by simpa [mem_closedBall] using hx))]
  have h1 : Integrable (fun x => fderiv ℝ u x v • f x) := by
    have c : Continuous (fun x => fderiv ℝ u x v) := by rw [de]; fun_prop
    exact (c.smul cf).integrable_of_hasCompactSupport kd.smul_right
  have h2 : Integrable (fun x => u x • fderiv ℝ f x v) :=
    (cu.smul (cd.clm_apply continuous_const)).integrable_of_hasCompactSupport ku.smul_right
  have h3 : Integrable (fun x => u x • f x) :=
    (cu.smul cf).integrable_of_hasCompactSupport ku.smul_right
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3
    (fun x _ => du x) (fun x _ => hf.differentiable one_ne_zero x)
  rw [polarInt _ h2, polarInt _ h1] at he
  refine Eq.trans ?_ (he.trans (congrArg Neg.neg ?_))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [u, v, normRay _ (show 0 < t from ht), integral_smul]
    rw [smul_comm]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [smul_comm (-g t * (2*t)), ← integral_smul (-g t * (2*t))]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    rw [congrFun de (t • w.val), normRay w ht, PiLp.smul_apply, smul_eq_mul, smul_smul]
    ring_nf

theorem ballFlux : Expected.ballFlux := by
  intro n f hf z r hr i
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  let F := fun x : E n => f (z+x)
  have hF : ContDiff ℝ 1 F := hf.comp (contDiff_const.add contDiff_id)
  have hd (x : E n) : fderiv ℝ F x = fderiv ℝ f (z+x) := by
    have h := ((hf.differentiable one_ne_zero (z+x)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_add z)
    simpa [F, Function.comp_def] using h.fderiv
  have cd := hf.continuous_fderiv one_ne_zero
  unfold euclideanVolume
  rw [ballInt _ (cd.clm_apply continuous_const) z hr]
  apply identify
  · apply sphereCont
    unfold Function.uncurry
    fun_prop
  · apply sphereCont
    have := hf.continuous
    unfold Function.uncurry
    fun_prop
  · intro g hg R hR hz
    have h := ibp F hF i g hg R hR hz
    simp only [hd] at h
    exact h
  · exact hr

end JointExpansions.AN16
