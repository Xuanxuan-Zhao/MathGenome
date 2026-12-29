import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C06_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C06_01

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ENNReal
namespace JointExpansions.AN16.C06_03
set_option maxHeartbeats 600000
variable {n : ℕ}

private lemma data_eq (a : Mask n) (f : SchwartzTests n) :
    data a f = fun p => a p.1 * FilteredExtension.radonSpectrum f p := by
  funext p
  unfold data FilteredExtension.radonSpectrum OffsetFilter.Expected.weighted
  simp only [mul_left_comm _ (a p.1), integral_const_mul]

private lemma finite (hn : 2 ≤ n) (s : ℝ) (f : SchwartzTests n) (a : Mask n) :
    MemLp (data a f) 2 (radonSobolevMeasure n s) := by
  obtain ⟨_,e,T,_,hs,_⟩ := FilteredExtension.radon hn s
  obtain ⟨u,_,hu,_⟩ := hs f
  have h := (Lp.memLp (T (e.symm u))).ae_eq hu
  have ha : MemLp (⇑a ∘ (Prod.fst : Direction n × ℝ → Direction n)) ∞ (radonSobolevMeasure n s) := by
    have hm := (Lp.stronglyMeasurable a).measurable
    rw [memLp_iff, eLpNorm_exponent_top (hm.comp measurable_fst).aestronglyMeasurable]
    have hb := (Lp.memLp a).eLpNorm_lt_top
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable] at hb
    apply lt_of_le_of_lt _ hb
    apply eLpNormEssSup_le_of_ae_enorm_bound
    refine Filter.Eventually.filter_mono (Measure.AbsolutelyContinuous.ae_le
      (withDensity_absolutelyContinuous _ _)) ?_
    let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
    exact Measure.quasiMeasurePreserving_fst.ae (ae_le_eLpNormEssSup (f := ⇑a))
  rw [data_eq]
  exact ha.mul h

private def g (s : ℝ) (f : SchwartzTests n) (a : Mask n) (w : Direction n) (r : ℝ) :=
  ‖a w‖ₑ ^ 2 * density s f (r • w.val)

private lemma mg (s : ℝ) (f : SchwartzTests n) (a : Mask n) :
    Measurable (Function.uncurry (g s f a)) := by
  have ma := (Lp.stronglyMeasurable a).measurable
  have mf := (FourierScale.l1 f f.integrable).1.measurable
  unfold Function.uncurry g density offsetDensity
  fun_prop

private lemma constants (hn : 2 ≤ n) (s r : ℝ) :
    offsetDensity 1 s r = scale n * offsetDensity n s r := by
  unfold offsetDensity scale
  rw [← ENNReal.ofReal_mul (by positivity), pow_one, ← mul_assoc]
  congr 2
  have h : (2*Real.pi)^n = (2*Real.pi)^(n-1) * (2*Real.pi) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h]
  field_simp

private lemma point (hn : 2 ≤ n) (s : ℝ) (f : SchwartzTests n) (a : Mask n)
    (p : Direction n × ℝ) :
    offsetDensity 1 s ‖p.2‖ * ‖data a f p‖ₑ ^ 2 =
      scale n * (ENNReal.ofReal (|p.2| ^ (n-1)) * g s f a p.1 p.2) := by
  have hk : (‖p.2‖ ^ (((n-1 : ℕ) : ℝ)/2))^2 = ‖p.2‖ ^ (n-1) := by
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  rw [data_eq]
  unfold FilteredExtension.radonSpectrum OffsetFilter.Expected.weighted g density
  simp only [C05_02.slice hn]
  rw [constants hn, norm_smul, norm_eq_of_mem_sphere, mul_one,
    enorm_mul, mul_pow, ← Complex.real_smul, enorm_smul, mul_pow,
    Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity), hk,
    Real.norm_eq_abs]
  ac_rfl

private lemma radial (x : Punctured n) :
    ‖x.val‖ • (dir x).val = x.val := by
  rw [dir, homeomorphUnitSphereProd_apply_fst_coe]
  simpa using smul_inv_smul₀ (norm_ne_zero_iff.mpr (show x.val ≠ 0 from x.property)) x.val

private lemma formula (hn : 2 ≤ n) (s : ℝ) (f : SchwartzTests n) (a : Mask n) :
    eLpNorm (data a f) 2 (radonSobolevMeasure n s) ^ 2 =
      scale n * ∫⁻ x, W a (dir x) * density s f x.val ∂dx n := by
  have : NeZero n := ⟨by omega⟩
  let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
  have md : Measurable (data a f) := by
    have ma := (Lp.stronglyMeasurable a).measurable
    have mf := (FourierScale.l1 f f.integrable).1.measurable
    rw [data_eq]
    unfold FilteredExtension.radonSpectrum OffsetFilter.Expected.weighted
    simp_rw [C05_02.slice hn]
    fun_prop
  let q := fun p : Direction n × ℝ => ENNReal.ofReal (|p.2| ^ (n-1)) * g s f a p.1 p.2
  have mq : Measurable q := Measurable.mul (by fun_prop) (mg s f a)
  rw [FiberHilbert.square md.aestronglyMeasurable, radonSobolevMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold offsetDensity; fun_prop)
      (md.enorm.pow_const 2)]
  simp only [Pi.mul_apply, point hn]
  change (∫⁻ p, scale n * q p ∂(surfaceMeasure n).prod offsetVolume) = _
  rw [lintegral_const_mul _ mq, lintegral_prod q mq.aemeasurable]
  unfold q
  rw [PolarVolume.signedPolar n _ (mg s f a)]
  congr 1
  apply lintegral_congr
  intro x
  change g s f a (dir x) ‖x.val‖ + g s f a (antipodal (dir x)) (-‖x.val‖) = _
  unfold g W antipodal
  rw [neg_smul, smul_neg, neg_neg, radial, add_mul]

private lemma angular [NeZero n] {P : Direction n → Prop}
    (h : ∀ᵐ w ∂surfaceMeasure n, P w) : ∀ᵐ x ∂dx n, P (dir x) := by
  exact (PolarVolume.polar n).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae h)

private lemma bound (hn : 2 ≤ n) (s : ℝ) (f : SchwartzTests n) (a : Mask n)
    (U : Set (Direction n)) (hU : MeasurableSet U) (b : ℝ)
    (hb : ∀ᵐ w ∂(surfaceMeasure n).restrict U, ENNReal.ofReal b ≤ W a w) :
    scale n * ENNReal.ofReal b *
        (∫⁻ x in dir ⁻¹' U, density s f x.val ∂dx n) ≤
      eLpNorm (data a f) 2 (radonSobolevMeasure n s) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [formula hn, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_  (setLIntegral_le_lintegral (dir ⁻¹' U) _)
  · apply lintegral_mono_ae
    have m : Measurable (dir (n := n)) := (homeomorphUnitSphereProd (E n)).continuous.fst.measurable
    rw [ae_restrict_iff' (m hU)]
    filter_upwards [angular ((ae_restrict_iff' hU).mp hb)] with x hx hmem
    exact mul_le_mul_of_nonneg_right (hx hmem) (by positivity)

private lemma continuous_offset (hn : 2 ≤ n) (f : SchwartzTests n) (w : Direction n) :
    Continuous (R f w) := by
  obtain ⟨t,U,cover,reg⟩ := (C05_01.uniformData hn f).1
  obtain ⟨c,hc,hw⟩ := cover w
  obtain ⟨_,_,hnot,h⟩ := reg c hc
  let e := stereographic (norm_eq_of_mem_sphere c)
  have he : angularParam c (e w) = w :=
    e.left_inv (show w ≠ c from fun hwc => hnot (by have hh : w ∈ closure (U c) := subset_closure hw; exact hwc ▸ hh))
  have hm : e w ∈ angularParam c ⁻¹' closure (U c) := by
    rw [Set.mem_preimage, he]
    exact subset_closure hw
  apply continuous_iff_continuousAt.mpr
  intro y
  have hcont := (h.1 _ hm y).continuousAt.comp
    (show ContinuousAt (fun z : ℝ => (e w,z)) y by fun_prop)
  simpa only [Function.comp_def,hyperplaneChart,he] using hcont

private lemma zero_offset (hn : 2 ≤ n) (f : SchwartzTests n) (w : Direction n)
    (h : ∀ r : ℝ, fourier f (r • w.val) = 0) (y : ℝ) : R f w y = 0 := by
  have hi : Integrable (R f w) := by
    have ha := (FiberVolume.directionSplit w).1
    unfold offsetVolume subspaceVolume euclideanVolume at ha
    exact (ha.integrable_comp_of_integrable f.integrable).integral_prod_left
  have hs : OffsetFilter.Expected.fiberFourier (R f w) = 0 := by
    funext r
    simpa [OffsetFilter.Expected.fiberFourier, Real.inner_apply, mul_comm, offsetVolume]
      using (C05_02.slice hn f w r).trans (h r)
  obtain ⟨e⟩ := (OffsetFilter.coordinates (H := ℝ)).1
  have hf := (((OffsetFilter.coordinates (H := ℝ)).2 e).2.1 (R f w)).1
  rw [hs] at hf
  have hz : fourier (R f w ∘ e) = 0 := hf
  have hj : Integrable (fourier (R f w ∘ e)) := by rw [hz]; exact integrable_zero _ _ _
  have hy := ((FourierScale.l1 _ (e.measurePreserving.integrable_comp_of_integrable hi)).2.2.2 hj).2
    (e.symm y) ((continuous_offset hn f w).comp e.continuous).continuousAt
  simpa [hz, inverseFourier] using hy

private lemma rayDir (x : Punctured n) (w : Direction n) (r : ℝ)
    (h : x.val = r • w.val) : dir x = w ∨ dir x = antipodal w := by
  have hr : r ≠ 0 := by
    intro he
    exact (show x.val ≠ 0 from x.property) (by rw [h, he, zero_smul])
  have hd : (dir x).val = |r|⁻¹ • r • w.val := by
    simp [dir,homeomorphUnitSphereProd_apply_fst_coe,h,norm_smul]
  rcases hr.lt_or_gt with hn|hp
  · right
    apply Subtype.ext
    rw [hd, abs_of_neg hn, inv_neg, neg_smul, inv_smul_smul₀ hr]
    rfl
  · left
    apply Subtype.ext
    rw [hd, abs_of_pos hp, inv_smul_smul₀ hr]

private lemma spatial (hn : 2 ≤ n) (f : SchwartzTests n) (a : Mask n)
    (U : Set (Direction n)) (hu : ∀ᵐ w ∂surfaceMeasure n, w ∈ U → W a w = 0)
    (hs : tsupport (fourier f) ⊆ Subtype.val '' (dir ⁻¹' U : Set (Punctured n))) :
    (fun p : Direction n × ℝ => a p.1 * R f p.1 p.2)
      =ᵐ[(surfaceMeasure n).prod offsetVolume] 0 := by
  have : NeZero n := ⟨by omega⟩
  let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
  have hh : ∀ᵐ w ∂surfaceMeasure n, ∀ y, a w * R f w y = 0 := by
    filter_upwards [hu,(antipodal_preserving n).quasiMeasurePreserving.ae hu] with w hw hw' y
    by_cases ha : a w = 0
    · rw [ha, zero_mul]
    suffices ∀ r : ℝ, fourier f (r • w.val) = 0 by
      rw [zero_offset hn f w this y, mul_zero]
    intro r
    by_contra h
    obtain ⟨x,hx,he⟩ := hs (subset_closure (show r • w.val ∈ Function.support (fourier f) from h))
    change dir x ∈ U at hx
    rcases rayDir x w r he with hdir|hdir
    · rw [hdir] at hx
      have hz := hw hx
      simp [W,ha] at hz
    · rw [hdir] at hx
      have hz := hw' hx
      have he' : antipodal (antipodal w) = w := Subtype.ext (neg_neg _)
      simp [W,he',ha] at hz
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := offsetVolume)).ae hh] with p hp
  exact hp p.2

theorem result : Expected.result := by
  intro n hn s f a D
  have : NeZero n := ⟨by omega⟩
  refine ⟨finite hn s f a, formula hn s f a, fun U hU b _ => bound hn s f a U hU b, ?_⟩
  intro U hU hzero _ hs
  have hu := (ae_restrict_iff' hU.measurableSet).mp hzero
  refine ⟨?_, spatial hn f a U hu hs⟩
  unfold D
  rw [formula hn]
  suffices (∫⁻ x, W a (dir x) * density s f x.val ∂dx n) = 0 by rw [this,mul_zero]
  rw [← lintegral_zero (μ := dx n)]
  apply lintegral_congr_ae
  filter_upwards [angular hu] with x hx
  by_cases h : fourier f x.val = 0
  · simp [density,h]
  obtain ⟨y,hy,he⟩ := hs (subset_closure (show x.val ∈ Function.support (fourier f) from h))
  have ey : y = x := Subtype.ext he
  subst y
  rw [hx hy, zero_mul]

end JointExpansions.AN16.C06_03
