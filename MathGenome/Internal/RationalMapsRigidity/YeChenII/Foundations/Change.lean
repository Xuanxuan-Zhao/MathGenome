import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Change
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal Topology

namespace YeChenII.Change

open GermSpec ChangeSpec
open private homeChart homeChart_equiv holomorphic_id transition_metric eventually_comp_coordinates from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private complex_derivative_det from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

abbrev area := ChangeSpec.area
abbrev chartJacobian := @ChangeSpec.chartJacobian
abbrev fiberMultiplicity := @ChangeSpec.fiberMultiplicity
abbrev AreaFormula := @ChangeSpec.AreaFormula
abbrev jacobian := @ChangeSpec.jacobian

theorem volume_coordinates : volume_coordinates_type :=
  Complex.orthonormalBasisOneI.measurePreserving_repr

theorem abs_det_complex : abs_det_complex_type := by
  intro f z hz
  rw [((hz.hasDerivAt.hasFDerivAt).restrictScalars ℝ).fderiv,
    complex_derivative_det, abs_of_nonneg (sq_nonneg _)]

theorem plane_change : plane_change_type := by
  intro f s D hs hi hD
  exact ⟨measurable_image_of_fderivWithin hs hD hi,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD hi,
    fun g => integral_image_eq_integral_abs_det_fderiv_smul volume hs hD hi g⟩

private theorem density_pos (M : Model) (z : ℂ) : 0 < density M z := by
  cases M with
  | plane => exact zero_lt_one
  | sphere =>
    change 0 < (1 + ‖z‖ ^ 2)⁻¹
    positivity

private theorem density_measurable (M : Model) : Measurable (density M) := by
  cases M with
  | plane => exact measurable_const
  | sphere =>
    exact (continuous_const.add (continuous_norm.pow 2)).measurable.inv

private theorem holomorphic_coord_diff {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} {x : M.Point} (c : M.Chart) (d : N.Chart)
    (hf : Holomorphic U f) (hx : x ∈ U) (hc : x ∈ (chart c).source)
    (hd : f x ∈ (chart d).source) :
    DifferentiableAt ℂ (coordinateMap c d f) (chart c x) := by
  obtain ⟨V, hxV, hV, hdiff⟩ := ((Germs.holomorphic_iff U f).mp hf).2 x hx |>.2 c d hc hd
  exact hdiff _ hxV

theorem holomorphic_jacobian : holomorphic_jacobian_type := by
  intro M N U f x c d hf hx hc hd
  rw [ChangeSpec.chartJacobian, abs_det_complex _ _ (holomorphic_coord_diff c d hf hx hc hd),
    Germs.derivative_norm_in_charts c d hf hx hc hd]
  ring

private theorem coordinate_fderiv_comp {M N P : Model}
    {c : M.Chart} {d : N.Chart} {e : P.Chart} {f : M.Point → N.Point}
    {g : N.Point → P.Point} {x : M.Point}
    (hc : x ∈ (chart c).source) (hd : f x ∈ (chart d).source)
    (hf : ContinuousAt f x)
    (hF : DifferentiableAt ℝ (coordinateMap c d f) (chart c x))
    (hG : DifferentiableAt ℝ (coordinateMap d e g) (chart d (f x))) :
    HasFDerivAt (coordinateMap c e (g ∘ f))
      ((fderiv ℝ (coordinateMap d e g) (chart d (f x))).comp
        (fderiv ℝ (coordinateMap c d f) (chart c x))) (chart c x) := by
  have hp : coordinateMap c d f (chart c x) = chart d (f x) := by
    simp [coordinateMap, (chart c).left_inv hc]
  have hg : HasFDerivAt (coordinateMap d e g)
      (fderiv ℝ (coordinateMap d e g) (chart d (f x))) (coordinateMap c d f (chart c x)) := by
    rw [hp]
    exact hG.hasFDerivAt
  exact (hg.comp _ hF.hasFDerivAt).congr_of_eventuallyEq
    (eventually_comp_coordinates hf hc hd)

private theorem transition_fderiv {M : Model} (c d : M.Chart) {x : M.Point}
    (hc : x ∈ (chart c).source) (hd : x ∈ (chart d).source) :
    DifferentiableAt ℂ (coordinateMap c d id) (chart c x) :=
  holomorphic_coord_diff c d holomorphic_id (mem_univ x) hc hd

private theorem transition_abs_det {M : Model} (c d : M.Chart) {x : M.Point}
    (hc : x ∈ (chart c).source) (hd : x ∈ (chart d).source) :
    |(fderiv ℝ (coordinateMap c d id) (chart c x)).det| =
      (density M (chart c x) / density M (chart d x)) ^ 2 := by
  rw [abs_det_complex _ _ (transition_fderiv c d hc hd)]
  congr 1
  exact (eq_div_iff (density_pos M _).ne').mpr (transition_metric hc hd)

private theorem abs_det_comp (A B : ℂ →L[ℝ] ℂ) :
    |(A.comp B).det| = |A.det| * |B.det| := by
  simp [ContinuousLinearMap.det, LinearMap.det_comp, abs_mul]

theorem chartJacobian_eq : chartJacobian_eq_type := by
  intro M N f x c c' d d' hc hc' hd hd' hf hF
  have h₁ := coordinate_fderiv_comp (c := c') (d := c) (e := d)
      (f := id) (g := f) hc' hc continuousAt_id
      ((transition_fderiv c' c hc' hc).restrictScalars ℝ) hF
  have h₂ := coordinate_fderiv_comp (c := c') (d := d) (e := d')
      (f := f) (g := id) hc' hd hf h₁.differentiableAt
      ((transition_fderiv d d' hd hd').restrictScalars ℝ)
  refine ⟨h₂.differentiableAt, ?_⟩
  unfold ChangeSpec.chartJacobian
  have h₁' := h₁.fderiv
  have h₂' := h₂.fderiv
  rw [Function.comp_id, id_eq] at h₁'
  rw [Function.id_comp] at h₂'
  rw [h₂', h₁', abs_det_comp, abs_det_comp, transition_abs_det d d' hd hd',
    transition_abs_det c' c hc' hc]
  have hp := density_pos M (chart c x)
  have hp' := density_pos M (chart c' x)
  have hq := density_pos N (chart d' (f x))
  field_simp

private def areaWeight (M : Model) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (density M z ^ 2)

private theorem areaWeight_measurable (M : Model) : Measurable (areaWeight M) :=
  ((density_measurable M).pow_const 2).ennreal_ofReal

private theorem chart_target_univ {M : Model} (c : M.Chart) : (chart c).target = univ := by
  cases M with
  | plane => rfl
  | sphere => cases c <;> rfl

private theorem chart_symm_embedding {M : Model} (c : M.Chart) :
    MeasurableEmbedding ((chart c).symm : ℂ → M.Point) := by
  cases M with
  | plane => exact MeasurableEmbedding.id
  | sphere =>
    cases c with
    | finite => exact OnePoint.isOpenEmbedding_coe.measurableEmbedding
    | reciprocal =>
      rw [← homeChart_equiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
      apply Topology.IsOpenEmbedding.measurableEmbedding
      apply OpenPartialHomeomorph.isOpenEmbedding
      rw [OpenPartialHomeomorph.symm_source]
      change (homeChart (M := .sphere) D12Complex.SphereCoordinate.reciprocal).toPartialEquiv.target = univ
      rw [homeChart_equiv, chart_target_univ]

private theorem finite_area_lintegral (s : Set ℂ) (hs : MeasurableSet s)
    (g : DiskSpec.S → ℝ≥0∞) :
    (∫⁻ x in DiskSpec.sphereFinite '' s, g x ∂DiskSpec.sphericalArea) =
      ∫⁻ z in s, areaWeight .sphere z * g (DiskSpec.sphereFinite z) ∂DiskSpec.planeArea := by
  have he : MeasurableEmbedding DiskSpec.sphereFinite :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  change (∫⁻ x in DiskSpec.sphereFinite '' s, g x ∂
    Measure.map DiskSpec.sphereFinite (DiskSpec.planeArea.withDensity (areaWeight .sphere))) = _
  rw [he.restrict_map, he.lintegral_map, preimage_image_eq _ he.injective]
  exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
    (areaWeight_measurable .sphere).aemeasurable
    (fun z => g (DiskSpec.sphereFinite z)) hs (by simp [areaWeight])

private theorem reciprocal_area_lintegral (s : Set ℂ) (hs : MeasurableSet s)
    (g : DiskSpec.S → ℝ≥0∞) :
    (∫⁻ x in D12Complex.infinityParametrization '' s, g x ∂DiskSpec.sphericalArea) =
      ∫⁻ z in s, areaWeight .sphere z * g (D12Complex.infinityParametrization z)
        ∂DiskSpec.planeArea := by
  let t := s \ {0}
  have ht : MeasurableSet t := hs.diff (measurableSet_singleton _)
  have ht0 : ∀ z ∈ t, z ≠ 0 := fun _ hz => hz.2
  have hnull : ∀ᵐ z ∂DiskSpec.planeArea, z ∉ ({0} : Set ℂ) := by
    rw [ae_iff]
    simp [DiskSpec.planeArea]
  have hae : t =ᵐ[DiskSpec.planeArea] s := by
    filter_upwards [hnull] with z hz
    exact propext (and_iff_left_of_imp fun _ => hz)
  have hnullInf : ∀ᵐ x ∂DiskSpec.sphericalArea, x ∉ ({DiskSpec.sphereInfty} : Set DiskSpec.S) := by
    rw [ae_iff]
    simpa using (show DiskSpec.sphericalArea {DiskSpec.sphereInfty} = 0 from sphericalArea_infty)
  have hbe : D12Complex.infinityParametrization '' t =ᵐ[DiskSpec.sphericalArea]
      D12Complex.infinityParametrization '' s := by
    filter_upwards [hnullInf] with x hx
    apply propext
    constructor
    · exact fun h => image_mono sdiff_subset h
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      intro hz0
      have : z = 0 := hz0
      subst z
      exact hx (by simp [D12Complex.infinityParametrization, DiskSpec.sphereInfty])
  have he : D12Complex.infinityParametrization '' t =
      DiskSpec.sphereFinite '' ((fun z : ℂ => z⁻¹) '' t) := by
    rw [image_image]
    exact image_congr fun z hz => ite_eq_right (ht0 z hz)
  have hdiff (z : ℂ) (hz : z ∈ t) : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z :=
    (differentiableAt_id.inv (ht0 z hz))
  have hD (z : ℂ) (hz : z ∈ t) :
      HasFDerivWithinAt (fun z : ℂ => z⁻¹) (fderiv ℝ (fun z : ℂ => z⁻¹) z) t z :=
    ((hdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun z : ℂ => z⁻¹) t := inv_injective.injOn
  rw [← setLIntegral_congr hbe, he, finite_area_lintegral _ (measurable_image_of_fderivWithin ht hD hinj),
    ← setLIntegral_congr hae]
  unfold DiskSpec.planeArea
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hD hinj]
  apply setLIntegral_congr_fun ht
  intro z hz
  dsimp only
  rw [abs_det_complex _ _ (hdiff z hz), ← mul_assoc, areaWeight, areaWeight,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hd : deriv (fun w : ℂ => w⁻¹) z = -(z ^ 2)⁻¹ :=
    (hasDerivAt_inv (ht0 z hz)).deriv
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (ht0 z hz)
  rw [hd, norm_neg, norm_inv, norm_pow]
  rw [show D12Complex.infinityParametrization z = DiskSpec.sphereFinite z⁻¹ from ite_eq_right (ht0 z hz)]
  congr 2
  change (‖z‖ ^ 2)⁻¹ ^ 2 * (1 + ‖z⁻¹‖ ^ 2)⁻¹ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ ^ 2
  rw [norm_inv]
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  field_simp
  ring

private theorem chart_lintegral {M : Model} (c : M.Chart) (s : Set ℂ)
    (hs : MeasurableSet s) (g : M.Point → ℝ≥0∞) :
    (∫⁻ x in (chart c).symm '' s, g x ∂area M) =
      ∫⁻ z in s, areaWeight M z * g ((chart c).symm z) ∂DiskSpec.planeArea := by
  cases M with
  | plane => simp [chart, ChangeSpec.area, areaWeight, density]
  | sphere =>
    cases c with
    | finite => exact finite_area_lintegral s hs g
    | reciprocal => exact reciprocal_area_lintegral s hs g

theorem chart_area : chart_area_type := by
  intro M c s hs _
  exact ⟨(chart_symm_embedding c).measurableSet_image.mpr hs, fun g _ => chart_lintegral c s hs g⟩

private theorem chart_integral {M : Model} (c : M.Chart) (s : Set ℂ)
    (hs : MeasurableSet s) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : M.Point → F) :
    (∫ x in (chart c).symm '' s, g x ∂area M) =
      ∫ z in s, density M z ^ 2 • g ((chart c).symm z) ∂DiskSpec.planeArea := by
  have he := chart_symm_embedding c
  have hm : (area M).restrict ((chart c).symm '' s) =
      Measure.map (chart c).symm ((DiskSpec.planeArea.restrict s).withDensity (areaWeight M)) := by
    ext t ht
    rw [← lintegral_indicator_one ht, ← lintegral_indicator_one ht, he.lintegral_map,
      chart_lintegral c s hs]
    exact (lintegral_withDensity_eq_lintegral_mul _ (areaWeight_measurable M)
      ((measurable_const.indicator ht).comp he.measurable)).symm
  rw [hm, he.integral_map, integral_withDensity_eq_integral_toReal_smul
    (areaWeight_measurable M) (by simp [areaWeight])]
  simp [areaWeight, ENNReal.toReal_ofReal, sq_nonneg]

private theorem fiberMultiplicity_injOn {X Y : Type} {s : Set X} {f : X → Y}
    (hi : InjOn f s) (y : Y) :
    fiberMultiplicity s f y = (f '' s).indicator (fun _ => 1) y := by
  classical
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hx, hxy⟩ := hy
    have h : s ∩ f ⁻¹' {y} = {x} := by
      ext z
      constructor
      · intro hz
        exact mem_singleton_iff.mpr (hi hz.1 hx ((mem_singleton_iff.mp hz.2).trans hxy.symm))
      · rintro rfl
        exact ⟨hx, hxy⟩
    simp [ChangeSpec.fiberMultiplicity, h, indicator_of_mem (show y ∈ f '' s from ⟨x, hx, hxy⟩)]
  · have h : s ∩ f ⁻¹' {y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz => hy ⟨z, hz.1, hz.2⟩
    simp [ChangeSpec.fiberMultiplicity, h, indicator_of_notMem hy]

theorem chart_change : chart_change_type := by
  intro M N c d s f hs hc hd hi hD
  let t := chart c '' s
  let F := coordinateMap c d f
  have hct : (chart c).symm '' t = s := (chart c).symm_image_image_of_subset_source hc
  have ht : MeasurableSet t := (chart_symm_embedding c).measurableSet_image.mp (hct ▸ hs)
  have hfs : (chart d).symm '' (F '' t) = f '' s := by
    rw [image_image, image_image]
    exact image_congr fun x hx => by
      change (chart d).symm (chart d (f ((chart c).symm (chart c x)))) = f x
      rw [(chart c).left_inv (hc hx), (chart d).left_inv (hd hx)]
  have hFt : InjOn F t := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    change chart d (f ((chart c).symm (chart c x))) =
      chart d (f ((chart c).symm (chart c y))) at he
    rw [(chart c).left_inv (hc hx), (chart c).left_inv (hc hy)] at he
    rw [hi hx hy ((chart d).injOn (hd hx) (hd hy) he)]
  have hDt : ∀ z ∈ t, HasFDerivWithinAt F (fderiv ℝ F z) t z := by
    rintro z ⟨x, hx, rfl⟩
    exact (hD x hx).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨hm, hL, hI⟩ := plane_change F t (fderiv ℝ F) ht hFt hDt
  have him : MeasurableSet (f '' s) := hfs ▸ (chart_symm_embedding d).measurableSet_image.mpr hm
  have hw (z : ℂ) (hz : z ∈ t) :
      density M z ^ 2 * chartJacobian c d f ((chart c).symm z) =
        |(fderiv ℝ F z).det| * density N (F z) ^ 2 := by
    have hcz : chart c ((chart c).symm z) = z :=
      (chart c).right_inv (chart_target_univ c ▸ mem_univ z)
    simp only [chartJacobian, ChangeSpec.chartJacobian]
    rw [hcz]
    change density M z ^ 2 *
      (|(fderiv ℝ F z).det| * (density N (F z) / density M z) ^ 2) = _
    have hpos := density_pos M z
    field_simp
  have hmap (z : ℂ) (hz : z ∈ t) :
      (chart d).symm (F z) = f ((chart c).symm z) := by
    obtain ⟨x, hx, rfl⟩ := hz
    change (chart d).symm (chart d (f ((chart c).symm (chart c x)))) = _
    rw [(chart c).left_inv (hc hx), (chart d).left_inv (hd hx)]
  constructor
  · have hcount : ChangeSpec.fiberMultiplicity s f = (f '' s).indicator (fun _ => 1) :=
      funext (fiberMultiplicity_injOn hi)
    simp only [ChangeSpec.AreaFormula, hcount]
    refine ⟨measurable_const.indicator him, fun g _ => ?_⟩
    have hg : (fun y => (f '' s).indicator (fun _ => 1) y * g y) = (f '' s).indicator g := by
      ext y
      by_cases hy : y ∈ f '' s <;> simp [hy]
    rw [hg, lintegral_indicator him]
    conv_lhs => rw [← hct, chart_lintegral c t ht]
    rw [← hfs, chart_lintegral d (F '' t) hm, hL]
    apply setLIntegral_congr_fun ht
    intro z hz
    simp only
    rw [hmap z hz, ← mul_assoc, ← mul_assoc, areaWeight, areaWeight,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _), hw z hz]
  · intro G _ _ g
    rw [← hfs, chart_integral d (F '' t) hm, hI]
    conv_rhs => rw [← hct, chart_integral c t ht]
    apply setIntegral_congr_fun ht
    intro z hz
    simp only [smul_smul, hmap z hz, hw z hz]

private theorem fiberMultiplicity_partition {X Y : Type} {s : Set X} {f : X → Y}
    (p : ℕ → Set X) (hp : (⋃ i, p i) = s)
    (hdisj : Pairwise (Disjoint on p)) (hi : ∀ i, InjOn f (p i)) (y : Y) :
    fiberMultiplicity s f y = ∑' i, (f '' p i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let a := s ∩ f ⁻¹' {y}
  let b := {i : ℕ | y ∈ f '' p i}
  have hx (x : a) : ∃ i, x.val ∈ p i := mem_iUnion.mp (hp.symm ▸ x.property.1)
  let φ : a → b := fun x => ⟨(hx x).choose, ⟨x.val, (hx x).choose_spec, x.property.2⟩⟩
  have hφ : Bijective φ := by
    constructor
    · intro x z h
      have he : (hx x).choose = (hx z).choose := congrArg Subtype.val h
      apply Subtype.ext
      exact hi _ (hx x).choose_spec (he ▸ (hx z).choose_spec)
        ((mem_singleton_iff.mp x.property.2).trans (mem_singleton_iff.mp z.property.2).symm)
    · rintro ⟨i, x, hx', rfl⟩
      let z : a := ⟨x, ⟨hp ▸ mem_iUnion.mpr ⟨i, hx'⟩, rfl⟩⟩
      refine ⟨z, Subtype.ext ?_⟩
      change (hx z).choose = i
      by_contra h
      exact Set.disjoint_left.mp (hdisj h) (hx z).choose_spec hx'
  change (a.encard : ℝ≥0∞) = _
  rw [encard_congr (Equiv.ofBijective φ hφ), ← ENNReal.tsum_set_one]
  change (∑' i : b, (fun _ : ℕ => (1 : ℝ≥0∞)) i.val) = _
  rw [tsum_subtype b (fun _ : ℕ => (1 : ℝ≥0∞))]
  apply tsum_congr
  intro i
  by_cases h : y ∈ f '' p i
  · have hb : i ∈ b := h
    rw [indicator_of_mem hb, indicator_of_mem h]
  · have hb : i ∉ b := h
    rw [indicator_of_notMem hb, indicator_of_notMem h]

private theorem area_partition {M N : Model} {s : Set M.Point} {f : M.Point → N.Point}
    {J : M.Point → ℝ} (p : ℕ → Set M.Point) (hp : (⋃ i, p i) = s)
    (hm : ∀ i, MeasurableSet (p i)) (hdisj : Pairwise (Disjoint on p))
    (hi : ∀ i, InjOn f (p i)) (hA : ∀ i, AreaFormula (p i) f J) :
    AreaFormula s f J := by
  have hsum : fiberMultiplicity s f =
      fun y => ∑' i, (f '' p i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (fiberMultiplicity_partition p hp hdisj hi)
  have he (i : ℕ) : fiberMultiplicity (p i) f =
      (f '' p i).indicator (fun _ => (1 : ℝ≥0∞)) :=
    funext (fiberMultiplicity_injOn (hi i))
  have hm' (i : ℕ) : Measurable ((f '' p i).indicator (fun _ => (1 : ℝ≥0∞))) :=
    he i ▸ (hA i).1
  refine ⟨?_, ?_⟩
  · change Measurable (fiberMultiplicity s f)
    rw [hsum]
    exact Measurable.tsum hm'
  · intro g hg
    change (∫⁻ x in s, ENNReal.ofReal (J x) * g (f x) ∂area M) =
      ∫⁻ y, fiberMultiplicity s f y * g y ∂area N
    rw [hsum, ← hp, lintegral_iUnion hm hdisj]
    simp_rw [fun i => (hA i).2 g hg, he]
    rw [← lintegral_tsum (μ := area N)
      (f := fun i y => (f '' p i).indicator (fun _ => 1) y * g y)
      (fun i => ((hm' i).mul hg).aemeasurable)]
    apply lintegral_congr
    intro y
    exact ENNReal.tsum_mul_right

private instance chartBorel (M : Model) : BorelSpace M.Point := by
  cases M
  · exact inferInstanceAs (BorelSpace ℂ)
  · exact inferInstanceAs (BorelSpace DiskSpec.S)

private instance chartSecondCountable (M : Model) : SecondCountableTopology M.Point := by
  cases M
  · exact inferInstanceAs (SecondCountableTopology ℂ)
  · let : Countable D12Complex.SphereCoordinate :=
      Function.Injective.countable (f := fun
        | D12Complex.SphereCoordinate.finite => false
        | D12Complex.SphereCoordinate.reciprocal => true)
        (by intro a b h; cases a <;> cases b <;> simp_all)
    let (c : D12Complex.SphereCoordinate) : SecondCountableTopology (homeChart (M := .sphere) c).source :=
      (homeChart (M := .sphere) c).secondCountableTopology_source
    apply TopologicalSpace.secondCountableTopology_of_countable_cover
      (fun c : D12Complex.SphereCoordinate => (homeChart (M := .sphere) c).open_source)
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨chosenChart .sphere x, ?_⟩
    rw [homeChart_equiv]
    exact Germs.chart_valid .sphere x

private theorem area_empty {M N : Model} (f : M.Point → N.Point) (J : M.Point → ℝ) :
    AreaFormula ∅ f J := by
  have h : fiberMultiplicity ∅ f = fun _ => 0 := by
    funext y
    simp [fiberMultiplicity, ChangeSpec.fiberMultiplicity]
  constructor
  · change Measurable (fiberMultiplicity ∅ f)
    rw [h]
    exact measurable_const
  · intro g _
    change _ = ∫⁻ y, fiberMultiplicity ∅ f y * g y ∂area N
    simp [h]

private theorem local_area_aux {M N : Model} (s : Set M.Point)
    (f : M.Point → N.Point) (J : M.Point → ℝ) (hs : MeasurableSet s)
    (hl : ∀ x ∈ s, ∃ (V : Set M.Point) (c : M.Chart) (d : N.Chart),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (chart c).source ∧
      MapsTo f V (chart d).source ∧ InjOn f V ∧
      ∀ z ∈ V, DifferentiableAt ℝ (coordinateMap c d f) (chart c z) ∧
        J z = chartJacobian c d f z) : AreaFormula s f J := by
  classical
  let Good (V : Set M.Point) : Prop := IsOpen V ∧ InjOn f V ∧
    ∀ t ⊆ V, MeasurableSet t → AreaFormula t f J
  have hempty : Good ∅ := by
    refine ⟨isOpen_empty, injOn_empty _, fun t ht _ => ?_⟩
    rw [subset_empty_iff.mp ht]
    exact area_empty f J
  have hcover (x : s) : ∃ V : {V // Good V}, x.val ∈ V.val := by
    obtain ⟨V, c, d, hV, hx, hc, hd, hi, hD⟩ := hl x x.property
    refine ⟨⟨V, hV, hi, fun t ht hmt => ?_⟩, hx⟩
    have hAt := (chart_change c d t f hmt (ht.trans hc) (hd.mono_left ht) (hi.mono ht)
      (fun z hz => (hD z (ht hz)).1)).1
    refine ⟨hAt.1, fun g hg => ?_⟩
    rw [← hAt.2 g hg]
    exact setLIntegral_congr_fun hmt (fun z hz => by rw [(hD z (ht hz)).2])
  let V (x : s) := (hcover x).choose.val
  have hV (x : s) : Good (V x) := (hcover x).choose.property
  obtain ⟨I, hI, hVI⟩ := TopologicalSpace.isOpen_iUnion_countable V (fun x => (hV x).1)
  let W (n : ℕ) := enumerateCountable (hI.image V) ∅ n
  have hW (n : ℕ) : Good (W n) := by
    have h : W n ∈ insert ∅ (V '' I) :=
      range_enumerateCountable_subset (hI.image V) ∅ ⟨n, rfl⟩
    rcases mem_insert_iff.mp h with h | h
    · exact h.symm ▸ hempty
    · obtain ⟨x, _, hx⟩ := h
      exact hx ▸ hV x
  have hWs : s ⊆ ⋃ n, W n := by
    intro x hx
    have hu : x ∈ ⋃ i, V i := mem_iUnion.mpr ⟨⟨x, hx⟩, (hcover ⟨x, hx⟩).choose_spec⟩
    rw [← hVI, mem_iUnion] at hu
    obtain ⟨i, hi⟩ := hu
    obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨n, hn⟩ := subset_range_enumerate (hI.image V) ∅ ⟨i, hiI, rfl⟩
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change x ∈ enumerateCountable (hI.image V) ∅ n
    rw [hn]
    exact hxi
  let p := disjointed (fun i => s ∩ W i)
  have hp : (⋃ i, p i) = s := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left hWs]
  have hpW (i : ℕ) : p i ⊆ W i := (disjointed_le _ i).trans inter_subset_right
  have hpm (i : ℕ) : MeasurableSet (p i) := MeasurableSet.disjointed
    (fun i => hs.inter (hW i).1.measurableSet) i
  exact area_partition p hp hpm (disjoint_disjointed _) (fun i => (hW i).2.1.mono (hpW i))
    (fun i => (hW i).2.2 _ (hpW i) (hpm i))

theorem local_change : local_change_type := by
  intro M N U s f J _ hs hsu hl
  refine local_area_aux s f J hs fun x hx => ?_
  obtain ⟨V, c, d, ho, hxV, hV, hfd, hi, hD⟩ := hl x (hsu hx)
  exact ⟨V, c, d, ho, hxV, hV.trans inter_subset_right, hfd, hi, hD⟩

theorem smooth_area : smooth_area_type := by
  intro M N U s f ho hs hsu hf hl
  apply local_change U s f (jacobian f) ho hs hsu
  intro x hx
  obtain ⟨V, c, d, hV, hxV, hVU, hfd, hi, hD⟩ := hl x hx
  refine ⟨V, c, d, hV, hxV, hVU, hfd, hi, fun z hz => ⟨hD z hz, ?_⟩⟩
  have hzU := (hVU hz).1
  exact (chartJacobian_eq c (chosenChart M z) d (chosenChart N (f z))
    (hVU hz).2 (Germs.chart_valid M z) (hfd hz) (Germs.chart_valid N (f z))
    ((hf z hzU).continuousAt (ho.mem_nhds hzU)) (hD z hz)).2

private instance areaNoAtoms (M : Model) : NullSingletonClass (area M) := by
  constructor
  intro x
  let c := chosenChart M x
  have hc := Germs.chart_valid M x
  have he : (chart c).symm '' {chart c x} = {x} := by
    rw [image_singleton, (chart c).left_inv hc]
  have h := chart_lintegral c {chart c x} (measurableSet_singleton _) (fun _ => 1)
  rw [he, setLIntegral_const, one_mul] at h
  exact h.trans (setLIntegral_measure_zero _ _ (by simp [DiskSpec.planeArea]))

theorem holomorphic_area : holomorphic_area_type := by
  intro M N U s f hf hn hs hsu
  let C := criticalPoints U f
  let t := s \ C
  let J : M.Point → ℝ := fun x => derivativeNorm f x ^ 2
  have hC := (Germs.discrete_critical hf hn).2
  have ht : MeasurableSet t := hs.diff hC.measurableSet
  have hA : AreaFormula t f J := by
    apply local_area_aux t f J ht
    intro x hx
    have hxU := hsu hx.1
    let c := chosenChart M x
    let d := chosenChart N (f x)
    have hc := Germs.chart_valid M x
    have hd := Germs.chart_valid N (f x)
    obtain ⟨r, B, φ, ψ, hr, hdegree, _⟩ := Germs.power_normal_form c d hf hn hxU hc hd
    have he : degree f x = 1 := by
      have hcrit : ¬ 1 < degree f x := fun h => hx.2 ⟨hxU, h⟩
      omega
    obtain ⟨W, V, g, hxW, _, hWU, hWf, _, _, _, hg, _⟩ := Germs.local_inverse hf hxU he
    have hW := (Germs.holomorphic_iff W f).mp hWf
    have hco : IsOpen (chart c).source := by
      rw [← homeChart_equiv]
      exact (homeChart c).open_source
    have hdo : IsOpen (chart d).source := by
      rw [← homeChart_equiv]
      exact (homeChart d).open_source
    let P := W ∩ f ⁻¹' (chart d).source
    have hcont : ContinuousOn f W := fun y hy => (hW.2 y hy).1.continuousWithinAt
    have hP : IsOpen P := hcont.isOpen_inter_preimage hW.1 hdo
    refine ⟨P ∩ (chart c).source, c, d, hP.inter hco, ⟨⟨hxW, hd⟩, hc⟩,
      inter_subset_right, fun z hz => hz.1.2,
      hg.injOn.mono (inter_subset_left.trans inter_subset_left), ?_⟩
    intro z hz
    refine ⟨(holomorphic_coord_diff c d hf (hWU hz.1.1) hz.2 hz.1.2).restrictScalars ℝ, ?_⟩
    exact (holomorphic_jacobian c d hf (hWU hz.1.1) hz.2 hz.1.2).symm
  have ht_ae : t =ᵐ[area M] s := by
    have hnot : ∀ᵐ x ∂area M, x ∉ C := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hC.measure_zero (area M)
    filter_upwards [hnot] with x hx
    exact propext (and_iff_left_of_imp fun _ => hx)
  have hcf := hC.image f
  have heq (y : N.Point) (hy : y ∉ f '' C) :
      fiberMultiplicity t f y = fiberMultiplicity s f y := by
    have h : t ∩ f ⁻¹' {y} = s ∩ f ⁻¹' {y} := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1.1, hx.2⟩
      · exact fun hx => ⟨⟨hx.1, fun hxc => hy ⟨x, hxc, hx.2⟩⟩, hx.2⟩
    simp [fiberMultiplicity, ChangeSpec.fiberMultiplicity, h]
  have hne : {y | fiberMultiplicity t f y ≠ fiberMultiplicity s f y} ⊆ f '' C := by
    intro y hy
    by_contra h
    exact hy (heq y h)
  refine ⟨hA.1.measurable_of_countable_ne (hcf.mono hne), ?_⟩
  intro g hg
  rw [← setLIntegral_congr ht_ae, hA.2 g hg]
  apply lintegral_congr_ae
  have hnot : ∀ᵐ y ∂area N, y ∉ f '' C := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hcf.measure_zero (area N)
  filter_upwards [hnot] with y hy
  exact congrArg (· * g y) (heq y hy)

theorem measurable_image {M N : Model} {s : Set M.Point} {f : M.Point → N.Point}
    {J : M.Point → ℝ} (h : AreaFormula s f J) : MeasurableSet (f '' s) := by
  have he : f '' s = {y | fiberMultiplicity s f y ≠ 0} := by
    ext y
    change y ∈ f '' s ↔ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ≠ 0
    rw [ne_eq, ENat.toENNReal_eq_zero, encard_eq_zero]
    change y ∈ f '' s ↔ s ∩ f ⁻¹' {y} ≠ ∅
    rw [← nonempty_iff_ne_empty]
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
  have hm : Measurable (fiberMultiplicity s f) := h.1
  rw [he]
  exact (hm (measurableSet_singleton 0)).compl

theorem multiplicity_bound : multiplicity_bound_type := by
  intro M N s f J h n hn g hg
  have him := measurable_image h
  rw [h.2 g hg, ← lintegral_indicator him, ← lintegral_const_mul _ (hg.indicator him)]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ f '' s
  · simp only [indicator_of_mem hy]
    exact mul_le_mul_left (ENat.toENNReal_le_natCast.mpr (hn y)) _
  · have he : s ∩ f ⁻¹' {y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨x, hx.1, hx.2⟩
    simp [hy, ChangeSpec.fiberMultiplicity, he]

private def mainChart : (M : Model) → M.Chart
  | .plane => ()
  | .sphere => D12Complex.SphereCoordinate.finite

private theorem mainChart_exception_countable (M : Model) :
    ((chart (mainChart M)).sourceᶜ).Countable := by
  cases M with
  | plane => simp [chart]
  | sphere =>
    change ({D12Complex.sphereInfty}ᶜ : Set DiskSpec.S)ᶜ.Countable
    simp

private theorem countable_sdiff_ae_eq {M : Model} {t s : Set M.Point}
    (hts : t ⊆ s) (h : (s \ t).Countable) : t =ᵐ[area M] s := by
  have hn : ∀ᵐ x ∂area M, x ∉ s \ t := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using h.measure_zero (area M)
  filter_upwards [hn] with x hx
  exact propext ⟨fun ht => hts ht, fun hs => by by_contra ht; exact hx ⟨hs, ht⟩⟩

theorem smooth_integral : smooth_integral_type := by
  intro M N U s f ho hs hsu hcont hi hD
  let c := mainChart M
  let d := mainChart N
  let t := (s ∩ (chart c).source) ∩ (U ∩ f ⁻¹' (chart d).source)
  have hcOpen : IsOpen (chart c).source := by
    rw [← homeChart_equiv]
    exact (homeChart c).open_source
  have hdOpen : IsOpen (chart d).source := by
    rw [← homeChart_equiv]
    exact (homeChart d).open_source
  have ht : MeasurableSet t :=
    (hs.inter hcOpen.measurableSet).inter (hcont.isOpen_inter_preimage ho hdOpen).measurableSet
  have hts : t ⊆ s := fun _ hx => hx.1.1
  have hsmall : (s \ t).Countable := by
    have h₁ := mainChart_exception_countable M
    have h₂ : (s ∩ f ⁻¹' (chart d).sourceᶜ).Countable :=
      MapsTo.countable_of_injOn (f := f)
        (s := s ∩ f ⁻¹' (chart d).sourceᶜ) (fun _ hx => hx.2)
        (hi.mono inter_subset_left) (mainChart_exception_countable N)
    apply (h₁.union h₂).mono
    intro x hx
    by_cases hc : x ∈ (chart c).source
    · exact Or.inr ⟨hx.1, fun hd => hx.2 ⟨⟨hx.1, hc⟩, hsu hx.1, hd⟩⟩
    · exact Or.inl hc
  have hEq (x : M.Point) (hx : x ∈ t) :=
    chartJacobian_eq (chosenChart M x) c (chosenChart N (f x)) d
      (Germs.chart_valid M x) hx.1.2 (Germs.chart_valid N (f x)) hx.2.2
      ((hcont x hx.2.1).continuousAt (ho.mem_nhds hx.2.1)) (hD x hx.2.1)
  obtain ⟨hA, hI⟩ := chart_change c d t f ht (fun _ hx => hx.1.2) (fun _ hx => hx.2.2)
    (hi.mono hts) (fun x hx => (hEq x hx).1)
  have him : f '' t ⊆ f '' s := image_mono hts
  have him_small : (f '' s \ f '' t).Countable := (hsmall.image f).mono (by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun hxt => hy ⟨x, hxt, rfl⟩⟩, rfl⟩)
  have hmeas : MeasurableSet (f '' s) := by
    rw [← union_sdiff_cancel him]
    exact (measurable_image hA).union him_small.measurableSet
  refine ⟨hmeas, fun g => ?_⟩
  rw [← Measure.restrict_congr_set (countable_sdiff_ae_eq him him_small),
    ← Measure.restrict_congr_set (countable_sdiff_ae_eq hts hsmall), hI]
  apply setIntegral_congr_fun ht
  intro x hx
  dsimp only
  rw [(hEq x hx).2]
  rfl

private theorem null_image_of_areaFormula {M N : Model} {s : Set M.Point}
    {f : M.Point → N.Point} {J : M.Point → ℝ} (h : AreaFormula s f J)
    (hs : area M s = 0) : area N (f '' s) = 0 := by
  have hzero := (h.2 (fun _ => 1) measurable_const).symm.trans
    (setLIntegral_measure_zero s _ hs)
  rw [← lintegral_indicator_one (measurable_image h)]
  refine le_antisymm ((lintegral_mono ?_).trans_eq hzero) bot_le
  intro y
  simp only [mul_one]
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hx, hxy⟩ := hy
    rw [indicator_of_mem (show y ∈ f '' s from ⟨x, hx, hxy⟩)]
    change (1 : ℝ≥0∞) ≤ (s ∩ f ⁻¹' {y}).encard
    have hne : (s ∩ f ⁻¹' {y}).Nonempty := ⟨x, hx, hxy⟩
    have hone : (1 : ℕ∞) ≤ (s ∩ f ⁻¹' {y}).encard := one_le_encard_iff_nonempty.mpr hne
    exact_mod_cast hone
  · rw [indicator_of_notMem hy]
    exact bot_le

theorem area_completion : area_completion_type := by
  intro M N U s f J hU hsu hs hA
  obtain ⟨t, hts, ht, htsae⟩ := hs.exists_measurable_subset_ae_eq
  let Z := U ∩ toMeasurable (area M) (s \ t)
  have hZsub : Z ⊆ U := inter_subset_left
  have hZm : MeasurableSet Z := hU.inter (measurableSet_toMeasurable _ _)
  have hZnull : area M Z = 0 := by
    apply le_antisymm ((measure_mono inter_subset_right).trans_eq _) bot_le
    rw [measure_toMeasurable]
    exact ae_le_set.mp htsae.symm.le
  have hIZ := null_image_of_areaFormula (hA Z hZsub hZm) hZnull
  have hdiff : s \ t ⊆ Z := fun x hx =>
    ⟨hsu hx.1, subset_toMeasurable (area M) _ hx⟩
  have hne : ∀ᵐ y ∂area N, y ∉ f '' Z := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hIZ
  have himage : f '' t =ᵐ[area N] f '' s := by
    filter_upwards [hne] with y hy
    apply propext
    constructor
    · exact fun h => image_mono hts h
    · rintro ⟨x, hx, rfl⟩
      by_cases hxt : x ∈ t
      · exact ⟨x, hxt, rfl⟩
      · exact False.elim (hy ⟨x, hdiff ⟨hx, hxt⟩, rfl⟩)
  have hcount : fiberMultiplicity t f =ᵐ[area N] fiberMultiplicity s f := by
    filter_upwards [hne] with y hy
    have he : t ∩ f ⁻¹' {y} = s ∩ f ⁻¹' {y} := by
      ext x
      constructor
      · exact fun h => ⟨hts h.1, h.2⟩
      · exact fun h => ⟨by by_contra hx; exact hy ⟨x, hdiff ⟨h.1, hx⟩, h.2⟩, h.2⟩
    change ((t ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = (s ∩ f ⁻¹' {y}).encard
    rw [he]
  have hAt := hA t (hts.trans hsu) ht
  refine ⟨⟨f '' t, measurable_image hAt, himage.symm⟩,
    hAt.1.aemeasurable.congr hcount, ?_⟩
  intro g hg
  rw [← setLIntegral_congr htsae, hAt.2 g hg]
  apply lintegral_congr_ae
  exact hcount.mono fun y hy => congrArg (· * g y) hy

end YeChenII.Change
