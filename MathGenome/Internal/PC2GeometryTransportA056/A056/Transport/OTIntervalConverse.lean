import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalConverse
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalEntropy
import Mathlib.Analysis.Convex.Deriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter A056.OT
open scoped ENNReal Topology
attribute [local instance] Measure.Subtype.measureSpace
namespace A056.Transport
open IntervalSpec
open private recover from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalGeodesic
attribute [local instance] uniform01_probability
namespace Converse
attribute [local instance] IntervalEntropy.finiteInterval
variable {a b : ℝ}
/-- Quantile of the uniform law on the interval obtained by contracting [a,b]
by a factor r towards x. This works for x at either endpoint too. -/

def line (a b x r u : ℝ) := ((1-r)*x + r*a) + (r*(b-a))*u

lemma law (hab : a < b) {x r : ℝ} (hx : x ∈ Icc a b) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ μ : Laws a b, intervalLaw μ.law.toMeasure = uniform01.map (line a b x r) := by
  let f := line a b x r
  let g := projIcc a b hab.le
  have mf : Continuous f := by unfold f line; fun_prop
  have mg : Continuous g := continuous_projIcc
  let σ := ProbabilityMeasure.map (⟨uniform01, uniform01_probability⟩ : ProbabilityMeasure ℝ) (g ∘ f)
  refine ⟨⟨σ,(wpInterval a b hab.le).1 σ⟩, ?_⟩
  change (uniform01.map (g ∘ f)).map Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe (mg.comp mf).measurable]
  apply Measure.map_congr
  filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioo] with u hu
  have h : f u ∈ Icc a b := by
    have h₁ := convex_Icc a b (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
      (sub_nonneg.mpr hu.2.le) hu.1.le (sub_add_cancel _ _)
    convert convex_Icc a b hx h₁ (sub_nonneg.mpr hr.2.le) hr.1.le (sub_add_cancel _ _) using 1
    simp only [f, line, smul_eq_mul]
    ring
  exact congrArg Subtype.val (projIcc_of_mem hab.le h)

lemma quant {x r : ℝ} (hab : a < b) (hr : 0 < r) (μ : Laws a b)
    (e : intervalLaw μ.law.toMeasure = uniform01.map (line a b x r))
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Q μ u = line a b x r u := by
  have hc : Continuous (line a b x r) := by unfold line; fun_prop
  rw [Q, e]
  exact recover hc.measurable (fun _ _ _ _ h => add_le_add_right
    (mul_le_mul_of_nonneg_left h (mul_pos hr (sub_pos.mpr hab)).le) _) hu
    hc.continuousWithinAt

lemma ac {x r : ℝ} (hab : a < b) (hr : 0 < r) (μ : Laws a b)
    (e : intervalLaw μ.law.toMeasure = uniform01.map (line a b x r)) :
    μ.law.toMeasure ≪ volume := by
  have hf : Measurable (line a b x r) := by unfold line; fun_prop
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h
  apply measure_mono_null (subset_preimage_image Subtype.val s)
  apply Measure.preimage_null_of_map_null measurable_subtype_coe.aemeasurable
  change intervalLaw μ.law.toMeasure _ = 0
  rw [e, Measure.map_apply hf (measurableSet_Icc.subtype_image hs)]
  apply (Measure.restrict_le_self (s := Ioo (0:ℝ) 1) (μ := volume)).absolutelyContinuous
  change volume ((fun u => (r*(b-a))*u) ⁻¹' ((fun z => ((1-r)*x+r*a)+z) ⁻¹'
    (Subtype.val '' s))) = 0
  rw [Real.volume_preimage_mul_left (mul_pos hr (sub_pos.mpr hab)).ne',
    measure_preimage_add, volume_image_subtype_coe measurableSet_Icc, h, mul_zero]

def avg (a b : ℝ) (V : ℝ → ℝ) (x r : ℝ) := ∫ u, V (line a b x r u) ∂uniform01

lemma limitAvg {V : ℝ → ℝ} (hv : Continuous V) (x : ℝ) :
    Tendsto (avg a b V x) (𝓝[>] 0) (𝓝 (V x)) := by
  have hc : Continuous (avg a b V x) := by
    unfold avg uniform01
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    unfold Function.uncurry line
    fun_prop
  have e : avg a b V x 0 = V x := by simp [avg, line]
  exact e ▸ hc.continuousWithinAt (x := 0) (s := Ioi 0)

lemma entropy {V : ℝ → ℝ} (hv : Continuous V) {m : ProbabilityMeasure (Icc a b)}
    (hm : m.toMeasure = weightedVolume (fun x : Icc a b => V x))
    {x r : ℝ} (hab : a < b) (hr : 0 < r) (μ : Laws a b)
    (e : intervalLaw μ.law.toMeasure = uniform01.map (line a b x r)) :
    relativeEntropy μ.law m =
      ((-Real.log (r*(b-a)) + avg a b V x r +
        Real.log (partition (fun z : Icc a b => V z)) : ℝ) : EReal) := by
  let W : Icc a b → ℝ := fun z => V z
  have hw : Continuous W := hv.comp continuous_subtype_val
  have ha := ac hab hr μ e
  obtain ⟨hp, hn, he⟩ := OTEntropy.densityLaw μ.law volume ha
  have split := (IntervalEntropy.entropySplit hab W hw m μ.law hm _ hp hn he).2.2.2
  have hi : avg a b V x r = ∫ z, W z * entropyDensity μ.law volume z := by
    have hf : Measurable (line a b x r) := by unfold line; fun_prop
    unfold avg
    rw [← integral_map hf.aemeasurable hv.aestronglyMeasurable, ← e, intervalLaw,
      integral_map measurable_subtype_coe.aemeasurable hv.aestronglyMeasurable,
      density_real_integral hp.ennreal_ofReal.aemeasurable he]
    simp only [W, ENNReal.toReal_ofReal (hn _), mul_comm]
  have hq : entropyAgainst μ.law volume = ((-Real.log (r*(b-a)) : ℝ) : EReal) := by
    rw [(IntervalEntropy.quantileEntropy hab μ ha).2]
    have eq : (fun u => (↑(-Real.log (deriv (Q μ) u)) : EReal)) =ᵐ[uniform01]
        fun _ => ↑(-Real.log (r*(b-a))) := by
      filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from
        ae_restrict_mem measurableSet_Ioo] with u hu
      have el : Q μ =ᶠ[𝓝 u] line a b x r := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv' using quant hab hr μ e hv'
      rw [el.deriv_eq]
      have hd : HasDerivAt (line a b x r) (r*(b-a)) u := by
        have hh := (((hasDerivAt_id' u).const_mul (r*(b-a))).const_add ((1-r)*x+r*a))
        rw [mul_one] at hh
        exact hh
      rw [hd.deriv]
    rw [OT.integral_congr_ae eq, OT.integral_real (integrable_const _)]
    simp
  rw [split, hq, hi, EReal.coe_add, EReal.coe_add]

/-- Equal widths give the same Lebesgue entropy along the unique geodesic. -/
lemma chordAvg {V : ℝ → ℝ} (hv : Continuous V) {m : ProbabilityMeasure (Icc a b)}
    (hm : m.toMeasure = weightedVolume (fun x : Icc a b => V x))
    {K : ℝ} (cd : WeakCDInfinity K m) (hab : a < b)
    {x y r : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hr : r ∈ Ioo (0:ℝ) 1)
    (t : unitInterval) :
    avg a b V ((1-t.val)*x + t.val*y) r ≤
      (1-t.val)*avg a b V x r + t.val*avg a b V y r -
      K/2*t.val*(1-t.val)*((1-r)*(x-y))^2 := by
  obtain ⟨μ, em⟩ := law hab hx hr
  obtain ⟨ν, en⟩ := law hab hy hr
  have hm' := entropy hv hm hab hr.1 μ em
  have hn' := entropy hv hm hab hr.1 ν en
  obtain ⟨γ,hg,ineq⟩ := cd.2.2 μ ν (by rw [hm']; exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩) (by rw [hn']; exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩)
  obtain ⟨δ,_,hu,_,hi⟩ := (A056.Transport.intervalGeodesic a b hab.le).2.2.2 μ ν
  have eq : intervalLaw (γ t).law.toMeasure =
      uniform01.map (line a b ((1-t.val)*x+t.val*y) r) := by
    rw [hu γ hg, (hi t).1]
    apply Measure.map_congr
    filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with u h
    rw [quant hab hr.1 μ em h, quant hab hr.1 ν en h]
    unfold line
    ring
  have dist : Wp μ ν ^ 2 = ((1-r)*(x-y))^2 := by
    obtain ⟨_,_,_,hj⟩ := (A056.Transport.intervalGeodesic a b hab.le).2.2.1
    rw [(hj μ ν).2]
    calc
      _ = ∫ _u, ((1-r)*(x-y))^2 ∂uniform01 := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from
          ae_restrict_mem measurableSet_Ioo] with u h
        rw [quant hab hr.1 μ em h, quant hab hr.1 ν en h, sq_abs]
        unfold line
        ring
      _ = _ := by simp
  have h := ineq t
  rw [hm', hn', entropy hv hm hab hr.1 _ eq, dist, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  linarith only [h]

lemma chord {V : ℝ → ℝ} (hv : Continuous V) {m : ProbabilityMeasure (Icc a b)}
    (hm : m.toMeasure = weightedVolume (fun x : Icc a b => V x))
    {K : ℝ} (cd : WeakCDInfinity K m) (hab : a < b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (t : unitInterval) :
    V ((1-t.val)*x+t.val*y) ≤ (1-t.val)*V x+t.val*V y -
      K/2*t.val*(1-t.val)*(x-y)^2 := by
  have h : Tendsto (fun r : ℝ => ((1-r)*(x-y))^2) (𝓝[>] 0) (𝓝 ((x-y)^2)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => ((1-r)*(x-y))^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)
  apply le_of_tendsto_of_tendsto (limitAvg (a := a) (b := b) hv _)
    (((tendsto_const_nhds.mul (limitAvg (a := a) (b := b) hv x)).add
      (tendsto_const_nhds.mul (limitAvg (a := a) (b := b) hv y))).sub
      (tendsto_const_nhds.mul h))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
  exact chordAvg hv hm cd hab hx hy hr t

/-- Monotonicity of the derivative of the convex correction also controls
the one-sided derivatives at the endpoints. -/
lemma curvature {V : ℝ → ℝ} (hab : a < b) (hv : ContDiffOn ℝ 2 V (Icc a b))
    {K : ℝ} (hc : ConvexOn ℝ (Icc a b) (fun x => V x - K/2*x^2)) :
    ∀ x ∈ Icc a b, K ≤ derivWithin (derivWithin V (Icc a b)) (Icc a b) x := by
  have ud := uniqueDiffOn_Icc hab
  have dv := hv.differentiableOn (by norm_num)
  have dh (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => V y - K/2*y^2)
        (derivWithin V (Icc a b) x - K*x) (Icc a b) x := by
    convert (dv x hx).hasDerivWithinAt.sub
      ((((hasDerivAt_id' x).pow 2).const_mul (K/2)).hasDerivWithinAt) using 1
    <;> simp <;> ring
  have mono := hc.monotoneOn_derivWithin (fun x hx => (dh x hx).differentiableWithinAt)
  have mono' : MonotoneOn (fun x => derivWithin V (Icc a b) x - K*x) (Icc a b) := by
    intro x hx y hy hxy
    dsimp only
    rw [← (dh x hx).derivWithin (ud x hx), ← (dh y hy).derivWithin (ud y hy)]
    exact mono hx hy hxy
  intro x hx
  have hv' : ContDiffOn ℝ 1 (derivWithin V (Icc a b)) (Icc a b) :=
    hv.derivWithin ud (by norm_num)
  have d := ((hv'.differentiableOn one_ne_zero x hx).hasDerivWithinAt.sub
    ((hasDerivAt_id' x).const_mul K).hasDerivWithinAt).derivWithin (ud x hx)
  have h := mono'.derivWithin_nonneg (x := x)
  erw [d, mul_one] at h
  exact sub_nonneg.mp h

end Converse

theorem intervalConverse : IntervalSpec.intervalConverse := by
  intro a b hab V hv K m hm cd
  apply Converse.curvature hab hv
  let W : ℝ → ℝ := fun x => V (projIcc a b hab.le x)
  have hw : Continuous W :=
    (hv.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)).comp
      continuous_projIcc
  have he (x : ℝ) (hx : x ∈ Icc a b) : W x = V x := by
    simp [W, projIcc_of_mem hab.le hx]
  have hm' : m.toMeasure = weightedVolume (fun z : Icc a b => W z) := by
    rw [hm]
    congr 1
    funext z
    exact (he z z.property).symm
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy s t hs ht hst
  have h := Converse.chord hw hm' cd hab hx hy ⟨t, ht, by linarith⟩
  change W ((1-t)*x+t*y) ≤ (1-t)*W x+t*W y - K/2*t*(1-t)*(x-y)^2 at h
  have hz : s*x+t*y ∈ Icc a b := convex_Icc a b hx hy hs ht hst
  rw [show 1-t = s by linarith, he _ hz, he _ hx, he _ hy] at h
  simp only [smul_eq_mul]
  rw [show s = 1-t by linarith] at h ⊢
  linarith only [h]

end A056.Transport
