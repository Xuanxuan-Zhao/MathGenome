import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Null
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set MeasureTheory Filter Function
open scoped ENNReal Topology

namespace YeChenII.Null

open GermSpec ChangeSpec NullSpec

open private chartBorel areaNoAtoms density_pos null_image_of_areaFormula
  fiberMultiplicity_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
open private homeChart homeChart_equiv holomorphic_id transition_deriv_ne_zero
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

local instance (M : Model) : BorelSpace M.Point := chartBorel M
local instance (M : Model) : NullSingletonClass (area M) := areaNoAtoms M

theorem image_null : image_null_type := by
  intro M N U s f hf hn hs hnull
  have hU := ((Germs.holomorphic_iff U f).mp hf).1.measurableSet
  let t := U ∩ toMeasurable (area M) s
  have ht : MeasurableSet t := hU.inter (measurableSet_toMeasurable _ _)
  have hst : s ⊆ t := fun x hx => ⟨hs hx, subset_toMeasurable _ _ hx⟩
  have ht0 : area M t = 0 := measure_mono_null inter_subset_right
    ((measure_toMeasurable _).trans hnull)
  exact measure_mono_null (image_mono hst)
    (null_image_of_areaFormula (Change.holomorphic_area hf hn ht inter_subset_left) ht0)

private theorem density_continuous (M : Model) : Continuous (density M) := by
  cases M with
  | plane => exact continuous_const
  | sphere =>
    change Continuous (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹)
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun z => ne_of_gt (by positivity : 0 < (1 : ℝ) + ‖z‖ ^ 2))

private theorem derivativeNorm_continuousOn {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) :
    ContinuousOn (derivativeNorm f) U := by
  intro x hx
  have h := (Germs.holomorphic_iff U f).mp hf
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc : x ∈ (chart c).source := Germs.chart_valid M x
  have hd : f x ∈ (chart d).source := Germs.chart_valid N (f x)
  have hcHome : x ∈ (homeChart c).source := by simpa only [← homeChart_equiv c] using hc
  have hdHome : f x ∈ (homeChart d).source := by simpa only [← homeChart_equiv d] using hd
  have hcx : ContinuousAt (chart c) x := by
    rw [← homeChart_equiv]
    exact (homeChart c).continuousAt hcHome
  have hdx : ContinuousAt (chart d) (f x) := by
    rw [← homeChart_equiv]
    exact (homeChart d).continuousAt hdHome
  have hfx := (h.2 x hx).1
  have hg := ((h.2 x hx).2 c d hc hd).analyticAt.deriv.continuousAt
  have h₁ := hg.norm.comp hcx
  have h₂ := (density_continuous N).continuousAt.comp (hdx.comp hfx)
  have h₃ := (density_continuous M).continuousAt.comp hcx
  refine (((h₁.mul h₂).div h₃ (density_pos M _).ne').congr ?_).continuousWithinAt
  have hc' : ∀ᶠ y in 𝓝 x, y ∈ (chart c).source := by
    rw [← homeChart_equiv]
    exact (homeChart c).open_source.mem_nhds hcHome
  have hd' : ∀ᶠ y in 𝓝 x, f y ∈ (chart d).source := by
    rw [← homeChart_equiv]
    exact hfx.tendsto ((homeChart d).open_source.mem_nhds hdHome)
  filter_upwards [h.1.mem_nhds hx, hc', hd'] with y hy hyc hyd
  exact (Germs.derivative_norm_in_charts c d hf hy hyc hyd).symm

private theorem derivativeNorm_pos {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f)
    {x : M.Point} (hx : x ∈ U) (hc : x ∉ criticalPoints U f) : 0 < derivativeNorm f x := by
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hv := Germs.chart_valid M x
  have hw := Germs.chart_valid N (f x)
  rw [Germs.derivative_norm_in_charts c d hf hx hv hw]
  have hnz := mt (Germs.derivative_order c d hf hn hx hv hw).2.mpr hc
  exact div_pos (mul_pos (norm_pos_iff.mpr hnz) (density_pos N _)) (density_pos M _)

theorem preimage_null : preimage_null_type := by
  classical
  intro M N U t f hf hn ht
  have h := (Germs.holomorphic_iff U f).mp hf
  let T := toMeasurable (area N) t
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : area N T = 0 := (measure_toMeasurable _).trans ht
  let s := U ∩ f ⁻¹' T
  have hsu : s ⊆ U := inter_subset_left
  have hs : MeasurableSet s := by
    have hfU : ContinuousOn f U := fun x hx => (h.2 x hx).1.continuousWithinAt
    have hm := (continuousOn_iff_continuous_domRestrict.mp hfU).measurable hT
    convert MeasurableSet.subtype_image h.1.measurableSet hm using 1
    ext x
    simp [s, and_comm, Set.domRestrict_apply]
  suffices hs0 : area M s = 0 from
    measure_mono_null (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable _ _))) hs0
  have hA := Change.holomorphic_area hf hn hs hsu
  have hi := hA.2 (T.indicator fun _ => 1) (measurable_const.indicator hT)
  have hz : (∫⁻ x in s, ENNReal.ofReal (derivativeNorm f x ^ 2) ∂area M) = 0 := by
    rw [← setLIntegral_congr_fun hs (f := fun x =>
      ENNReal.ofReal (derivativeNorm f x ^ 2) * (T.indicator (fun _ => 1) (f x)))
      (fun x hx => by
        have hh : f x ∈ T := hx.2
        simp [indicator_of_mem hh]), hi]
    have he (y : N.Point) : fiberMultiplicity s f y * T.indicator (fun _ => 1) y =
        T.indicator (fiberMultiplicity s f) y := by
      by_cases hy : y ∈ T <;> simp [hy]
    simp_rw [he]
    rw [lintegral_indicator hT]
    exact setLIntegral_measure_zero _ _ hT0
  let J : M.Point → ℝ≥0∞ := fun x => ENNReal.ofReal (derivativeNorm f x ^ 2)
  have hJ : AEMeasurable J ((area M).restrict s) := by
    have hc : ContinuousOn J U := (ENNReal.continuous_ofReal.comp_continuousOn
      ((derivativeNorm_continuousOn hf).pow 2))
    exact ((hc.mono hsu).measurable_piecewise (g := fun _ => 0) continuous_const.continuousOn hs).aemeasurable.congr
      (by filter_upwards [ae_restrict_mem hs] with x hx; exact piecewise_eq_of_mem _ _ _ hx)
  have hj0 : J =ᵐ[(area M).restrict s] 0 := (lintegral_eq_zero_iff' hJ).mp hz
  have hc0 : area M (criticalPoints U f) = 0 :=
    (Germs.discrete_critical hf hn).2.measure_zero _
  have hcs : ∀ᵐ x ∂(area M).restrict s, x ∉ criticalPoints U f := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (Measure.restrict_le_self (μ := area M) (s := s)).absolutelyContinuous hc0
  have hfalse : ∀ᵐ x ∂(area M).restrict s, False := by
    filter_upwards [ae_restrict_mem hs, hj0, hcs] with x hx hz hxc
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (derivativeNorm_pos hf hn (hsu hx) hxc))).ne' hz
  simpa [ae_iff] using hfalse

theorem pullback_area : pullback_area_type := by
  classical
  intro M N U f hf hn y
  have h := (Germs.holomorphic_iff U f).mp hf
  have hfU : ContinuousOn f U := fun x hx => (h.2 x hx).1.continuousWithinAt
  have hm := hfU.measurable_piecewise (g := fun _ => y) continuous_const.continuousOn
    h.1.measurableSet
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun t ht ht0 => ?_⟩
  rw [Measure.map_apply hm ht, Measure.restrict_apply' h.1.measurableSet]
  have he : (U.piecewise f (fun _ => y)) ⁻¹' t ∩ U = U ∩ f ⁻¹' t := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he]
  exact preimage_null hf hn ht0

theorem exceptional_null : exceptional_null_type := by
  constructor
  · intro M N U f hf hn
    have hc := (Germs.discrete_critical hf hn).2
    exact ⟨hc.measure_zero _, (hc.image f).measure_zero _⟩
  · intro M U f hf hn
    exact preimage_null hf hn YeChenII.sphericalArea_infty

abbrev compactL1 := @NullSpec.compactL1


private theorem standard_conformal {M : Model} (c : M.Chart) {x : M.Point}
    (hx : x ∈ (homeChart c).source) : ConformalChartAt (M := M) (homeChart c) x := by
  let d := chosenChart M x
  have hdx : x ∈ (chart d).source := Germs.chart_valid M x
  have hcx : x ∈ (chart c).source := by simpa only [← homeChart_equiv c] using hx
  have h := ((Germs.holomorphic_iff univ (id : M.Point → M.Point)).mp holomorphic_id).2 x trivial
  refine ⟨hx, ?_, ?_⟩
  · have H := h.2 c d hcx hdx
    change D12Complex.HolomorphicGermAt (fun z => chart d ((chart c).symm z)) (chart c x) at H
    rw [← homeChart_equiv c] at H
    exact H
  · have H := h.2 d c hdx hcx
    change D12Complex.HolomorphicGermAt (fun z => chart c ((chart d).symm z)) (chart d x) at H
    rw [← homeChart_equiv c] at H
    exact H

private theorem inverse_chart_holomorphic {M : Model} (e : OpenPartialHomeomorph M.Point ℂ)
    (he : ∀ x ∈ e.source, ConformalChartAt (M := M) e x) :
    Holomorphic (M := .plane) e.target e.symm := by
  apply (Germs.holomorphic_iff (M := .plane) (N := M) e.target e.symm).mpr
  refine ⟨e.open_target, fun z hz => ⟨e.continuousAt_symm hz, ?_⟩⟩
  intro c d _ hd
  cases c
  have hi : e.symm z ∈ e.source := e.map_target hz
  have hd' : e.symm z ∈ (homeChart d).source := by simpa only [← homeChart_equiv d] using hd
  have H := (Germs.conformal_chart_change e (homeChart d) holomorphic_id
    (mem_univ (e.symm z)) (he _ hi) (standard_conformal d hd')).1
  rw [e.right_inv hz] at H
  change D12Complex.HolomorphicGermAt (fun z => chart d (e.symm z)) z
  rw [← homeChart_equiv d]
  exact H

private theorem inverse_chart_nonconstant {M : Model} (e : OpenPartialHomeomorph M.Point ℂ) :
    ComponentwiseNonconstant e.target e.symm := by
  intro z hz h
  have ho := e.open_target.connectedComponentIn (x := z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z (mem_connectedComponentIn hz)
  let w : ℂ := z + (r / 2 : ℝ)
  have hw : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have heq := e.symm.injOn (connectedComponentIn_subset _ _ (hball hw)) hz (h (hball hw))
  have hn : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [w] using heq
  exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp hn)

private theorem inverse_chart_image_image {M : Model}
    (e : OpenPartialHomeomorph M.Point ℂ) {s : Set M.Point} (hs : s ⊆ e.source) :
    e.symm '' (e '' s) = s := by
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, h⟩
    rw [e.left_inv (hs hy)] at h
    exact h ▸ hy
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv (hs hx)⟩

private theorem chart_image_null_iff {M : Model} (e : OpenPartialHomeomorph M.Point ℂ)
    (he : ∀ x ∈ e.source, ConformalChartAt (M := M) e x)
    {s : Set M.Point} (hs : s ⊆ e.source) :
    DiskSpec.planeArea (e '' s) = 0 ↔ area M s = 0 := by
  have hf := inverse_chart_holomorphic e he
  have hn := inverse_chart_nonconstant e
  constructor
  · intro h
    have ha := image_null hf hn (show e '' s ⊆ e.target from image_subset_iff.mpr
      (fun x hx => e.map_source (hs hx))) h
    change area M (e.symm '' (e '' s)) = 0 at ha
    rwa [inverse_chart_image_image e hs] at ha
  · intro h
    have ha := preimage_null hf hn h
    have hh : e.target ∩ e.symm ⁻¹' s = e '' s := by
      ext z
      constructor
      · rintro ⟨hz, hzs⟩
        exact ⟨e.symm z, hzs, e.right_inv hz⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e.map_source (hs hx), by rw [mem_preimage, e.left_inv (hs hx)]; exact hx⟩
    rwa [hh] at ha

theorem null_in_charts : null_in_charts_type := by
  intro M s
  constructor
  · intro hs e he
    exact (chart_image_null_iff e he inter_subset_right).mpr
      (measure_mono_null inter_subset_left hs)
  · intro h
    let : Countable M.Chart := by
      cases M
      · exact inferInstanceAs (Countable Unit)
      · exact Function.Injective.countable (f := fun
          | D12Complex.SphereCoordinate.finite => false
          | D12Complex.SphereCoordinate.reciprocal => true)
          (by intro a b h; cases a <;> cases b <;> simp_all)
    have hcover : s ⊆ ⋃ c : M.Chart, s ∩ (homeChart c).source := by
      intro x hx
      refine mem_iUnion.mpr ⟨chosenChart M x, hx, ?_⟩
      rw [homeChart_equiv]
      exact Germs.chart_valid M x
    apply measure_mono_null hcover
    apply measure_iUnion_null
    intro c
    exact (chart_image_null_iff (homeChart c) (fun _ hx => standard_conformal c hx)
      inter_subset_right).mp (h (homeChart c) (fun _ hx => standard_conformal c hx))


private theorem inverse_chart_derivative_pos {M : Model}
    (e : OpenPartialHomeomorph M.Point ℂ)
    (he : ∀ x ∈ e.source, ConformalChartAt (M := M) e x)
    {z : ℂ} (hz : z ∈ e.target) :
    0 < derivativeNorm (M := .plane) (N := M) e.symm z := by
  let x := e.symm z
  let c := chosenChart M x
  have hx : x ∈ e.source := e.map_target hz
  have hc : x ∈ (chart c).source := Germs.chart_valid M x
  have hc' : x ∈ (homeChart c).source := by simpa only [← homeChart_equiv c] using hc
  obtain ⟨_, h₁, h₂⟩ := he x hx
  change D12Complex.HolomorphicGermAt (fun z => chart c (e.symm z)) (e x) at h₁
  change D12Complex.HolomorphicGermAt (fun z => e ((chart c).symm z)) (chart c x) at h₂
  rw [← homeChart_equiv c] at h₁ h₂
  have hg := transition_deriv_ne_zero (a := e) (b := homeChart c) hx hc' h₁ h₂
  rw [Germs.derivative_norm_in_charts () c (inverse_chart_holomorphic e he) hz
    (show z ∈ (chart (M := .plane) ()).source from trivial) hc]
  have hz' : e x = z := e.right_inv hz
  rw [hz'] at hg
  change 0 < ‖deriv (fun y => chart c (e.symm y)) z‖ * density M (chart c x) / 1
  rw [← homeChart_equiv c, div_one]
  exact mul_pos (norm_pos_iff.mpr hg) (density_pos M _)

private theorem inverse_chart_lintegral {M : Model}
    (e : OpenPartialHomeomorph M.Point ℂ)
    (he : ∀ x ∈ e.source, ConformalChartAt (M := M) e x)
    {K : Set ℂ} (hm : MeasurableSet K) (hK : K ⊆ e.target)
    (g : M.Point → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in e.symm '' K, g x ∂area M) =
      ∫⁻ z in K, ENNReal.ofReal (derivativeNorm (M := .plane) e.symm z ^ 2) *
        g (e.symm z) ∂DiskSpec.planeArea := by
  classical
  have ha := Change.holomorphic_area (inverse_chart_holomorphic e he)
    (inverse_chart_nonconstant e) hm hK
  change (∫⁻ x in e.symm '' K, g x ∂area M) =
    ∫⁻ z in K, ENNReal.ofReal (derivativeNorm (M := .plane) e.symm z ^ 2) *
      g (e.symm z) ∂area .plane
  rw [ha.2 g hg, ← lintegral_indicator (Change.measurable_image ha)]
  apply lintegral_congr
  intro x
  change (e.symm '' K).indicator g x =
    Change.fiberMultiplicity K (e.symm : ℂ → M.Point) x * g x
  rw [fiberMultiplicity_injOn (e.symm.injOn.mono hK)]
  by_cases hx : x ∈ e.symm '' K <;> simp [hx]

private theorem tendsTo_zero_of_mul_bound {a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ n, a n ≤ C * b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have hmul : Tendsto (fun n => C * b n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => bot_le) h

private theorem compact_chart_L1 {M : Model}
    (e : OpenPartialHomeomorph M.Point ℂ)
    (he : ∀ x ∈ e.source, ConformalChartAt (M := M) e x)
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ e.target)
    (v : ℕ → M.Point → ℂ) (g : M.Point → ℂ) :
    ((∀ n, IntegrableOn (v n) (e.symm '' K) (area M)) ∧
      IntegrableOn g (e.symm '' K) (area M) ∧
      Tendsto (fun n => ∫⁻ x in e.symm '' K, ‖v n x - g x‖ₑ ∂area M) atTop (𝓝 0)) ↔
    ((∀ n, IntegrableOn (v n ∘ e.symm) K DiskSpec.planeArea) ∧
      IntegrableOn (g ∘ e.symm) K DiskSpec.planeArea ∧
      Tendsto (fun n => ∫⁻ z in K, ‖v n (e.symm z) - g (e.symm z)‖ₑ ∂DiskSpec.planeArea)
        atTop (𝓝 0)) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hm := hK.isClosed.measurableSet
  let F : K → M.Point := K.domRestrict e.symm
  have hF : MeasurableEmbedding F :=
    (e.symm.continuousOn.mono hs).measurableEmbedding hm (e.symm.injOn.mono hs)
  let μ := DiskSpec.planeArea.comap (Subtype.val : K → ℂ)
  have hμ := map_comap_subtype_coe (μ := DiskSpec.planeArea) hm
  let w (z : ℂ) := derivativeNorm (M := .plane) (N := M) e.symm z ^ 2
  let W (z : K) := ENNReal.ofReal (w z)
  let ν := μ.withDensity W
  have hw : ContinuousOn w K :=
    ((derivativeNorm_continuousOn (inverse_chart_holomorphic e he)).pow 2).mono hs
  have hW : Measurable W := ENNReal.continuous_ofReal.measurable.comp
    (continuousOn_iff_continuous_domRestrict.mp hw).measurable
  have hwpos (z : ℂ) (hz : z ∈ K) : 0 < w z :=
    sq_pos_of_pos (inverse_chart_derivative_pos e he (hs hz))
  have hνμ := withDensity_absolutelyContinuous μ W
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hW.aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hwpos z z.property)).ne')
  have hI (k : M.Point → ℝ≥0∞) :
      (∫⁻ x, k x ∂Measure.map F ν) = ∫⁻ z in K, ENNReal.ofReal (w z) * k (e.symm z)
        ∂DiskSpec.planeArea := by
    rw [hF.lintegral_map, lintegral_withDensity_eq_lintegral_mul_non_measurable μ hW
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← lintegral_subtype_comap hm]
    rfl
  have hmap : (area M).restrict (e.symm '' K) = Measure.map F ν := by
    ext t ht
    rw [← lintegral_indicator_one ht, ← lintegral_indicator_one ht, hI]
    exact inverse_chart_lintegral e he hm hs _ (measurable_const.indicator ht)
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hw
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne hw
  let A := ENNReal.ofReal (w a)
  let B := ENNReal.ofReal (w b)
  have hAi : A⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hwpos a ha)).ne'
  have hB : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcompar (k : M.Point → ℝ≥0∞) :
      (∫⁻ z in K, k (e.symm z) ∂DiskSpec.planeArea) ≤
        A⁻¹ * (∫⁻ x in e.symm '' K, k x ∂area M) ∧
      (∫⁻ x in e.symm '' K, k x ∂area M) ≤
        B * (∫⁻ z in K, k (e.symm z) ∂DiskSpec.planeArea) := by
    rw [hmap, hI, ← lintegral_const_mul' _ _ hAi, ← lintegral_const_mul' _ _ hB]
    constructor
    · apply setLIntegral_mono' hm
      intro z hz
      have hle : A ≤ ENNReal.ofReal (w z) := ENNReal.ofReal_le_ofReal (hmin hz)
      calc
        k (e.symm z) = A⁻¹ * (A * k (e.symm z)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel
            (ENNReal.ofReal_pos.mpr (hwpos a ha)).ne' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right (mul_le_mul_left hle _) _
    · exact setLIntegral_mono' hm fun z hz =>
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmax hz)) _
  have hInt (k : M.Point → ℂ) :
      IntegrableOn k (e.symm '' K) (area M) ↔
        IntegrableOn (k ∘ e.symm) K DiskSpec.planeArea := by
    have hmeas :
        AEStronglyMeasurable k ((area M).restrict (e.symm '' K)) ↔
          AEStronglyMeasurable (k ∘ e.symm) (DiskSpec.planeArea.restrict K) := by
      rw [hmap, hF.aestronglyMeasurable_map_iff, ← hμ,
        (MeasurableEmbedding.subtype_coe hm).aestronglyMeasurable_map_iff]
      exact ⟨fun h => h.mono_ac hμν, fun h => h.mono_ac hνμ⟩
    have hc := hcompar (fun x => ‖k x‖ₑ)
    simp only [IntegrableOn, Integrable, hasFiniteIntegral_iff_enorm, hmeas]
    exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_lt hc.1
      (ENNReal.mul_lt_top hAi.lt_top h), fun h => lt_of_le_of_lt hc.2
      (ENNReal.mul_lt_top hB.lt_top h)⟩
  simp only [hInt]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨tendsTo_zero_of_mul_bound hAi (fun n => (hcompar (fun x => ‖v n x - g x‖ₑ)).1),
    tendsTo_zero_of_mul_bound hB (fun n => (hcompar (fun x => ‖v n x - g x‖ₑ)).2)⟩

theorem compactL1_in_chart : compactL1_in_chart_type := by
  intro M U e v g he
  constructor
  · intro h K hK hcomp
    apply (compact_chart_L1 e he hcomp (hK.trans inter_subset_left) v g).mp
    apply h (e.symm '' K) _ (hcomp.image_of_continuousOn
      (e.symm.continuousOn.mono (hK.trans inter_subset_left)))
    rintro x ⟨z, hz, rfl⟩
    exact ⟨(hK hz).2, e.map_target (hK hz).1⟩
  · intro h K hK hcomp
    have ht : e '' K ⊆ e.target ∩ e.symm ⁻¹' U := by
      rintro z ⟨x, hx, rfl⟩
      exact ⟨e.map_source (hK hx).2, by rw [mem_preimage, e.left_inv (hK hx).2]; exact (hK hx).1⟩
    have hcompact : IsCompact (e '' K) :=
      hcomp.image_of_continuousOn (e.continuousOn.mono (hK.trans inter_subset_right))
    have H := (compact_chart_L1 e he hcompact (ht.trans inter_subset_left) v g).mpr
      (h (e '' K) ht hcompact)
    rwa [inverse_chart_image_image e (hK.trans inter_subset_right)] at H

end YeChenII.Null
