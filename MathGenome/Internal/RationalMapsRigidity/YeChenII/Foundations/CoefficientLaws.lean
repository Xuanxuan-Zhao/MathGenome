import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CoefficientLaws
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Coefficient
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace YeChenII

open GermSpec ChangeSpec CoefficientLawsSpec
open private chartBorel areaNoAtoms from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
open private homeChart homeChart_equiv holomorphic_id coordinate_deriv_comp chart_open
  analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private mainChart_exception_countable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

local instance (M : Model) : BorelSpace M.Point := chartBorel M
local instance (M : Model) : NullSingletonClass (area M) := areaNoAtoms M

abbrev coefficientChart := CoefficientLawsSpec.coefficientChart
abbrev coefficientDeriv := @CoefficientLawsSpec.coefficientDeriv
abbrev coefficientPull := @CoefficientLawsSpec.coefficientPull

private theorem coefficientDeriv_of_mem {M N : Model} {f : M.Point → N.Point} {x : M.Point}
    (hx : x ∈ (chart (coefficientChart M)).source)
    (hy : f x ∈ (chart (coefficientChart N)).source) :
    coefficientDeriv f x = deriv (coordinateMap (coefficientChart M) (coefficientChart N) f)
      (chart (coefficientChart M) x) := by
  classical
  exact ite_eq_left ⟨hx, hy⟩

private theorem coefficientDeriv_of_not_mem {M N : Model} {f : M.Point → N.Point} {x : M.Point}
    (h : ¬(x ∈ (chart (coefficientChart M)).source ∧
      f x ∈ (chart (coefficientChart N)).source)) :
    coefficientDeriv f x = 0 := by
  classical
  exact ite_eq_right h

theorem coefficientPull_coordinates : coefficientPull_coordinates_type := by
  classical
  have hp : ∀ (z : ℂ), z ∈ (chart (coefficientChart .plane)).source := fun _ => trivial
  have hs : ∀ (p : DiskSpec.S), p ∈ (chart (coefficientChart .sphere)).source ↔
      p ≠ sphereInfty := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro f v
    funext z
    change beltramiPullValue (coefficientDeriv f z) (v (f z)) = _
    rw [coefficientDeriv_of_mem (hp z) (hp (f z))]
    rfl
  · intro f v
    funext z
    change beltramiPullValue (coefficientDeriv f z) (v (f z)) = _
    by_cases h : f z = sphereInfty
    · rw [coefficientDeriv_of_not_mem (fun he => (hs _).mp he.2 h)]
      simp [CoefficientSpec.beltramiPullValue, CoefficientSpec.planeSphereBeltramiPull,
        CoefficientSpec.planeSphereBeltramiFactor, h]
    · rw [coefficientDeriv_of_mem (hp z) ((hs _).mpr h)]
      simp [CoefficientSpec.beltramiPullValue, CoefficientSpec.planeSphereBeltramiPull,
        CoefficientSpec.planeSphereBeltramiFactor, h]
      exact Or.inl rfl
  · intro f v
    funext p
    induction p using OnePoint.rec with
    | infty =>
      change beltramiPullValue (coefficientDeriv f sphereInfty) (v (f sphereInfty)) = _
      rw [coefficientDeriv_of_not_mem (fun he => (hs _).mp he.1 rfl)]
      simp [CoefficientSpec.beltramiPullValue, CoefficientSpec.sphereBeltramiPull,
        CoefficientSpec.sphereBeltramiFactor, sphereInfty, DiskSpec.sphereInfty]
    | coe z =>
      change beltramiPullValue (coefficientDeriv f (sphereFinite z)) (v (f (sphereFinite z))) = _
      have hz := (hs (sphereFinite z)).mpr (OnePoint.coe_ne_infty z)
      by_cases h : f (z : OnePoint ℂ) = DiskSpec.sphereInfty
      · rw [coefficientDeriv_of_not_mem (fun he => (hs _).mp he.2 h)]
        simp [CoefficientSpec.beltramiPullValue, CoefficientSpec.sphereBeltramiPull,
          CoefficientSpec.sphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor,
          D12Complex.sphereFinite, Function.comp_def, h]
      · rw [coefficientDeriv_of_mem hz ((hs _).mpr h)]
        simp [CoefficientSpec.beltramiPullValue, CoefficientSpec.sphereBeltramiPull,
          CoefficientSpec.sphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor,
          D12Complex.sphereFinite, Function.comp_def, h]
        exact Or.inl rfl

private theorem chart_deriv_id {M : Model} (c : M.Chart) {x : M.Point}
    (hx : x ∈ (chart c).source) :
    deriv (coordinateMap c c id) (chart c x) = 1 := by
  have ht : IsOpen (chart c).target := by rw [← homeChart_equiv c]; exact (homeChart c).open_target
  have he : coordinateMap c c id =ᶠ[𝓝 (chart c x)] (id : ℂ → ℂ) := by
    filter_upwards [ht.mem_nhds ((chart c).map_source hx)] with z hz
    exact (chart c).right_inv hz
  rw [he.deriv_eq, deriv_id]

private theorem transition_deriv_nonzero {M : Model} {x : M.Point} {c d : M.Chart}
    (hc : x ∈ (chart c).source) (hd : x ∈ (chart d).source) :
    deriv (coordinateMap c d id) (chart c x) ≠ 0 := by
  have h := ((Germs.holomorphic_iff univ id).mp (holomorphic_id (M := M))).2 x trivial
  have hprod := coordinate_deriv_comp (g := id) (e := c) h.1 hc hd
    (h.2 c d hc hd) (h.2 d c hd hc)
  rw [id_comp, chart_deriv_id c hc] at hprod
  exact fun hn => by simp [hn] at hprod

theorem pull_coordinate_change : pull_coordinate_change_type := by
  intro M N U f x c c' d d' v hf hx hc hc' hd hd' a b D D'
  have ha : a ≠ 0 := transition_deriv_nonzero hc hc'
  have hb : b ≠ 0 := transition_deriv_nonzero hd hd'
  have h := ((Germs.holomorphic_iff U f).mp hf).2 x hx
  have hM := ((Germs.holomorphic_iff univ id).mp (holomorphic_id (M := M))).2 x trivial
  have hN := ((Germs.holomorphic_iff univ id).mp (holomorphic_id (M := N))).2 (f x) trivial
  have hsrc := coordinate_deriv_comp (g := f) (e := d') hM.1 hc hc'
    (hM.2 c c' hc hc') (h.2 c' d' hc' hd')
  have htgt := coordinate_deriv_comp (g := id) (e := d') h.1 hc hd
    (h.2 c d hc hd) (hN.2 d d' hd hd')
  rw [comp_id] at hsrc
  rw [id_comp] at htgt
  have he : D' * a = b * D := hsrc.symm.trans htgt
  have he' : D' = b * D / a := (eq_div_iff ha).mpr he
  refine ⟨ha, hb, ?_, ?_⟩
  · unfold CoefficientSpec.beltramiPullValue
      CoefficientSpec.beltramiChange
    rw [he']
    simp only [star_div₀, star_mul]
    by_cases hD : D = 0
    · simp [hD]
    · have hsa : star a ≠ 0 := star_ne_zero.mpr ha
      have hsb : star b ≠ 0 := star_ne_zero.mpr hb
      field_simp
  · unfold CoefficientSpec.vectorPullValue
    rw [he']
    by_cases hD : D = 0
    · simp [hD]
    · field_simp

private theorem coefficientChart_compl_countable (M : Model) :
    ((chart (coefficientChart M)).sourceᶜ).Countable :=
  mainChart_exception_countable M

private theorem ae_coefficientChart (M : Model) :
    ∀ᵐ x ∂area M, x ∈ (chart (coefficientChart M)).source :=
  (coefficientChart_compl_countable M).measure_zero _

private theorem local_measurable_map {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) : AEMeasurable f ((area M).restrict U) := by
  classical
  have h := (Germs.holomorphic_iff U f).mp hf
  obtain ⟨y⟩ : Nonempty N.Point := by cases N <;> infer_instance
  have hfU : ContinuousOn f U := fun x hx => (h.2 x hx).1.continuousWithinAt
  have hm : Measurable (U.piecewise f (fun _ => y)) :=
    hfU.measurable_piecewise continuous_const.continuousOn h.1.measurableSet
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem h.1.measurableSet] with x hx
  exact piecewise_eq_of_mem U f _ hx

private theorem coefficientChart_measurable (M : Model) :
    Measurable (chart (coefficientChart M) : M.Point → ℂ) := by
  have hc := (homeChart (coefficientChart M)).continuousOn
  change ContinuousOn (homeChart (coefficientChart M)).toPartialEquiv _ at hc
  rw [homeChart_equiv] at hc
  exact hc.measurable_of_countable_compl (coefficientChart_compl_countable M)

theorem coefficientPull_measurable : coefficientPull_measurable_type := by
  classical
  intro M N U f hf
  have hm := local_measurable_map hf
  refine ⟨hm, ?_⟩
  let c := coefficientChart M
  let d := coefficientChart N
  have hguard : NullMeasurableSet ((chart c).source ∩ f ⁻¹' (chart d).source)
      ((area M).restrict U) :=
    (chart_open c).measurableSet.nullMeasurableSet.inter (hm.nullMeasurableSet_preimage (chart_open d).measurableSet)
  have ha : AEMeasurable (coefficientDeriv f) ((area M).restrict U) := by
    refine (((measurable_deriv (coordinateMap c d f)).comp (coefficientChart_measurable M)).aemeasurable.indicator₀
      hguard).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ (chart c).source ∩ f ⁻¹' (chart d).source
    · rw [indicator_of_mem hx, coefficientDeriv_of_mem hx.1 hx.2]
      rfl
    · rw [indicator_of_notMem hx, coefficientDeriv_of_not_mem hx]
  change AEMeasurable (fun x => 1 * (star (coefficientDeriv f x) / coefficientDeriv f x)) _
  exact aemeasurable_const.mul ((Complex.continuous_conj.measurable.comp_aemeasurable ha).div ha)

private theorem ae_apply {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {Q : N.Point → Prop}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f)
    (hV : IsOpen V) (hfV : MapsTo f U V) (hQ : ∀ᵐ y ∂(area N).restrict V, Q y) :
    ∀ᵐ x ∂(area M).restrict U, Q (f x) := by
  classical
  have hU := ((Germs.holomorphic_iff U f).mp hf).1.measurableSet
  obtain ⟨y⟩ : Nonempty N.Point := by cases N <;> infer_instance
  have hQ' : ∀ᵐ y ∂area N, y ∈ V → Q y := (ae_restrict_iff' hV.measurableSet).mp hQ
  have h := (Null.pullback_area hf hn y).tendsto_ae.eventually hQ'
  filter_upwards [ae_restrict_mem hU, h] with x hx hp
  rw [piecewise_eq_of_mem U f _ hx] at hp
  exact hp (hfV hx)

theorem coefficientPull_ae : coefficientPull_ae_type := by
  intro M N U V f v w hf hn hV hm hv
  filter_upwards [ae_apply hf hn hV hm hv] with x hx
  change beltramiPullValue _ (v (f x)) = beltramiPullValue _ (w (f x))
  rw [hx]

private theorem ae_target_chart {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f) :
    ∀ᵐ x ∂(area M).restrict U, f x ∈ (chart (coefficientChart N)).source :=
  ae_apply hf hn isOpen_univ (mapsTo_univ _ _) (ae_restrict_of_ae (ae_coefficientChart N))

theorem coefficientClassPull_ae : coefficientClassPull_ae_type := by
  intro M N U V f hm ha ν v hf hn hV hmaps hv
  refine (AEEqFun.coeFn_mk _ _).trans ?_
  change (fun x => ν (f x) * (1 * (star (coefficientDeriv f x) / coefficientDeriv f x)))
    =ᵐ[(area M).restrict U] coefficientPull f v
  simp only [one_mul]
  exact coefficientPull_ae hf hn hV hmaps hv

theorem coefficientPull_norm : coefficientPull_norm_type := by
  intro M N U V f v hf hn hV hm
  have hU := ((Germs.holomorphic_iff U f).mp hf).1.measurableSet
  have hcrit := (show ∀ᵐ x ∂area M, x ∉ criticalPoints U f from
    by simpa [ae_iff] using (Null.exceptional_null.1 hf hn).1)
  have hnrm : ∀ᵐ x ∂(area M).restrict U, ‖coefficientPull f v x‖ = ‖v (f x)‖ := by
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hcrit,
      ae_restrict_of_ae (ae_coefficientChart M), ae_target_chart hf hn] with x hx hncrit hc hd
    have hne := mt (Germs.derivative_order (coefficientChart M) (coefficientChart N)
      hf hn hx hc hd).2.mpr hncrit
    change ‖v (f x) * (star (coefficientDeriv f x) / coefficientDeriv f x)‖ = _
    rw [coefficientDeriv_of_mem hc hd, norm_mul, norm_div, norm_star,
      div_self (norm_ne_zero_iff.mpr hne), mul_one]
  refine ⟨hnrm, fun C hC => ?_⟩
  filter_upwards [hnrm, ae_apply hf hn hV hm hC] with x hx hxC
  exact hx.trans_le hxC

theorem coefficientPull_normalize : coefficientPull_normalize_type := by
  intro M N f v x
  let a := coefficientDeriv f x
  let b := v (f x)
  change (b / (‖b‖ : ℂ)) * (star a / a) =
    (b * (star a / a)) / (‖b * (star a / a)‖ : ℂ)
  by_cases ha : a = 0
  · simp [ha]
  · have hphase : ‖star a / a‖ = 1 := by
      rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr ha)]
    rw [norm_mul, hphase, mul_one, div_eq_mul_inv b, div_eq_mul_inv (b * _)]
    ring

theorem coefficientPull_linear : coefficientPull_linear_type := by
  intro M N f u v a b x
  change (a * u (f x) + b * v (f x)) * _ = a * (u (f x) * _) + b * (v (f x) * _)
  ring

private theorem beltramiPullValue_mul (a b v : ℂ) :
    beltramiPullValue (b * a) v = beltramiPullValue a (beltramiPullValue b v) := by
  change v * (star (b * a) / (b * a)) = (v * (star b / b)) * (star a / a)
  rw [star_mul, mul_comm (star a), ← div_mul_div_comm, ← mul_assoc]

private theorem coefficientPull_comp_of_ae_chart {M N P : Model} {U : Set M.Point}
    {V : Set N.Point} {f : M.Point → N.Point} {g : N.Point → P.Point} (v : P.Point → ℂ)
    (hf : Holomorphic U f) (hg : Holomorphic V g) (hm : MapsTo f U V)
    (hchart : ∀ᵐ x ∂(area M).restrict U, f x ∈ (chart (coefficientChart N)).source) :
    coefficientPull (g ∘ f) v =ᵐ[(area M).restrict U] coefficientPull f (coefficientPull g v) := by
  have h := (Germs.holomorphic_iff U f).mp hf
  have k := (Germs.holomorphic_iff V g).mp hg
  filter_upwards [ae_restrict_mem h.1.measurableSet, ae_restrict_of_ae (ae_coefficientChart M),
    hchart] with x hx hc hd
  change beltramiPullValue (coefficientDeriv (g ∘ f) x) (v (g (f x))) =
    beltramiPullValue (coefficientDeriv f x) (beltramiPullValue (coefficientDeriv g (f x)) (v (g (f x))))
  by_cases he : g (f x) ∈ (chart (coefficientChart P)).source
  · rw [coefficientDeriv_of_mem hc he, coefficientDeriv_of_mem hc hd,
      coefficientDeriv_of_mem hd he,
      coordinate_deriv_comp (h.2 x hx).1 hc hd ((h.2 x hx).2 _ _ hc hd)
        ((k.2 (f x) (hm hx)).2 _ _ hd he), beltramiPullValue_mul]
  · rw [coefficientDeriv_of_not_mem (f := g ∘ f) (fun H => he H.2),
      coefficientDeriv_of_not_mem (f := g) (fun H => he H.2)]
    simp [beltramiPullValue, CoefficientSpec.beltramiPullValue]

theorem coefficientPull_comp : coefficientPull_comp_type := by
  intro M N P U V f g v hf hn hg hm
  exact coefficientPull_comp_of_ae_chart v hf hg hm (ae_target_chart hf hn)

theorem vectorPull_comp : vectorPull_comp_type := by
  intro f g X x hf hg
  change X (g (f x)) / deriv (g ∘ f) x = (X (g (f x)) / deriv g (f x)) / deriv f x
  rw [deriv_comp x hg hf, div_div]

theorem vectorPull_in_charts_comp : vectorPull_in_charts_comp_type := by
  intro M N P U V f g x c d e v hf hg hx hy hc hd he
  have h := ((Germs.holomorphic_iff U f).mp hf).2 x hx
  have k := ((Germs.holomorphic_iff V g).mp hg).2 (f x) hy
  rw [coordinate_deriv_comp h.1 hc hd (h.2 c d hc hd) (k.2 d e hd he)]
  simp only [CoefficientSpec.vectorPullValue, div_div]

private theorem coefficientPull_local_id {M : Model} {U : Set M.Point} {f : M.Point → M.Point}
    (hU : IsOpen U) (h : EqOn f id U) (v : M.Point → ℂ) :
    coefficientPull f v =ᵐ[(area M).restrict U] v := by
  filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae (ae_coefficientChart M)] with x hx hc
  have hf : f x = x := h hx
  have hd : f x ∈ (chart (coefficientChart M)).source := hf.symm ▸ hc
  let c := coefficientChart M
  have hcont := (homeChart c).continuousAt_symm (by
    exact (homeChart c).map_source (by
      rw [homeChart_equiv]; exact hc))
  have he : coordinateMap c c f =ᶠ[𝓝 (chart c x)] coordinateMap c c id := by
    have hsource : ∀ᶠ z in 𝓝 (chart c x), (chart c).symm z ∈ U := by
      have hcx : x ∈ (homeChart c).source := by
        rw [homeChart_equiv]; exact hc
      rw [← homeChart_equiv c]
      change ∀ᶠ z in 𝓝 ((homeChart c) x), (homeChart c).symm z ∈ U
      have hcenter : U ∈ 𝓝 ((homeChart c).symm ((homeChart c) x)) := by
        rw [(homeChart c).left_inv hcx]
        exact hU.mem_nhds hx
      exact hcont hcenter
    filter_upwards [hsource] with z hz
    exact congrArg (chart c) (h hz)
  change beltramiPullValue (coefficientDeriv f x) (v (f x)) = v x
  rw [coefficientDeriv_of_mem hc hd, hf, he.deriv_eq, chart_deriv_id c hc]
  simp [beltramiPullValue, CoefficientSpec.beltramiPullValue]

theorem coefficientPull_iterate : coefficientPull_iterate_type := by
  intro M U f v hf hn hm hv
  have ho := ((Germs.holomorphic_iff U f).mp hf).1
  have hi : ∀ n : ℕ, Holomorphic U (f^[n]) := by
    intro n
    induction n with
    | zero => exact (Germs.holomorphic_iff U id).mpr ⟨ho,
        fun x _ => ((Germs.holomorphic_iff univ id).mp (holomorphic_id (M := M))).2 x trivial⟩
    | succ n ih => rw [iterate_succ]; exact Germs.holomorphic_comp hf ih hm
  intro n
  induction n with
  | zero => exact coefficientPull_local_id ho (fun _ _ => rfl) v
  | succ n ih =>
    rw [iterate_succ]
    exact (coefficientPull_comp v hf hn (hi n) hm).trans
      ((coefficientPull_ae hf hn ho hm ih).trans hv)

theorem coefficientPull_inverse : coefficientPull_inverse_type := by
  intro M N U V f g v hf hg hm hi
  have ho := ((Germs.holomorphic_iff V g).mp hg).1
  let s := (chart (coefficientChart M)).source
  have hinj : InjOn g V := fun x hx y hy hxy =>
    (hi hx).symm.trans ((congrArg f hxy).trans (hi hy))
  have hs : MapsTo g (V ∩ g ⁻¹' sᶜ) sᶜ := fun _ hx => hx.2
  have ht := hs.countable_of_injOn (hinj.mono inter_subset_left) (coefficientChart_compl_countable M)
  have hchart : ∀ᵐ x ∂(area N).restrict V, g x ∈ s := by
    rw [ae_restrict_iff' ho.measurableSet, ae_iff]
    have he : {x | ¬(x ∈ V → g x ∈ s)} = V ∩ g ⁻¹' sᶜ := by
      ext x
      simp
    rw [he]
    exact ht.measure_zero _
  exact (coefficientPull_comp_of_ae_chart v hg hf hm hchart).symm.trans
    (coefficientPull_local_id ho hi v)


abbrev vectorDbar := CoefficientLawsSpec.vectorDbar

private theorem fderiv_real_of_complex {g : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ g z) (u : ℂ) :
    fderiv ℝ g z u = deriv g z * u := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact mul_comm _ _

private theorem real_linear_antiholomorphic (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a + Complex.I * L (a * Complex.I) = star a * (L 1 + Complex.I * L Complex.I) := by
  have h₁ : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp [Complex.real_smul]
  have h₂ : a * Complex.I = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
  conv_lhs =>
    arg 1
    rw [h₁]
  rw [h₂, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  rw [show star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]]
  calc
    _ = ((a.re : ℂ) - (a.im : ℂ) * Complex.I) * (L 1 + Complex.I * L Complex.I) +
        (a.im : ℂ) * L Complex.I * (Complex.I ^ 2 + 1) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem vectorDbar_coordinate_change : vectorDbar_coordinate_change_type := by
  intro g X Y z hg hne hX hY he
  let a := deriv g z
  let L := fderiv ℝ Y (g z)
  have hgℂ := hg.differentiableAt
  have hgℝ := hgℂ.restrictScalars (𝕜 := ℝ)
  have hDℂ := hg.deriv.differentiableAt
  have hDℝ := hDℂ.restrictScalars (𝕜 := ℝ)
  have hchain (u : ℂ) : fderiv ℝ (fun w => Y (g w)) z u = L (a * u) := by
    change fderiv ℝ (Y ∘ g) z u = _
    rw [fderiv_comp z hY hgℝ]
    change L (fderiv ℝ g z u) = _
    rw [fderiv_real_of_complex hgℂ]
  have hprod (u : ℂ) : fderiv ℝ (fun w => deriv g w * X w) z u =
      a * fderiv ℝ X z u + X z * (deriv (deriv g) z * u) := by
    rw [fderiv_fun_mul hDℝ hX]
    simp [fderiv_real_of_complex hDℂ, a]
  have hprodbar :
      fderiv ℝ (fun w => deriv g w * X w) z 1 +
        Complex.I * fderiv ℝ (fun w => deriv g w * X w) z Complex.I =
      a * (fderiv ℝ X z 1 + Complex.I * fderiv ℝ X z Complex.I) := by
    rw [hprod, hprod]
    calc
      _ = a * (fderiv ℝ X z 1 + Complex.I * fderiv ℝ X z Complex.I) +
          X z * deriv (deriv g) z * (Complex.I ^ 2 + 1) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hbar : star a * (L 1 + Complex.I * L Complex.I) =
      a * (fderiv ℝ X z 1 + Complex.I * fderiv ℝ X z Complex.I) := by
    have hchain1 : fderiv ℝ (fun w => Y (g w)) z 1 = L a := by simpa using hchain 1
    rw [← real_linear_antiholomorphic, ← hchain Complex.I, ← hchain1, he.fderiv_eq]
    exact hprodbar
  change (L 1 + Complex.I * L Complex.I) / 2 =
    ((fderiv ℝ X z 1 + Complex.I * fderiv ℝ X z Complex.I) / 2) * (a / star a)
  have hstar : star a ≠ 0 := star_ne_zero.mpr hne
  rw [← mul_div_assoc]
  apply (eq_div_iff hstar).mpr
  rw [div_mul_eq_mul_div, mul_comm _ (star a), hbar, div_mul_eq_mul_div]
  ring

private theorem phase_ratio (z : ℂ) (hz : z ≠ 0) :
    z / star z = z ^ 2 / (‖z ^ 2‖ : ℂ) := by
  have hsz : star z ≠ 0 := star_ne_zero.mpr hz
  have hnorm : (‖z ^ 2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (pow_ne_zero _ hz))
  rw [div_eq_div_iff hsz hnorm, norm_pow, Complex.ofReal_pow, ← Complex.mul_conj']
  change z * (z * star z) = z ^ 2 * star z
  ring

private theorem phase_arg (z : ℂ) (hz : z ≠ 0) :
    z / star z = (Circle.exp (2 * z.arg) : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h' : z / (‖z‖ : ℂ) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    symm
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  rw [phase_ratio z hz, norm_pow, Complex.ofReal_pow, ← div_pow, h', pow_two, ← Complex.exp_add,
    Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem lineAngle : lineAngle_type := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ φ
    rw [Circle.exp_eq_exp]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  · intro u
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
    exact ⟨θ / 2, by change Circle.exp (2 * (θ / 2)) = u; rwa [show 2 * (θ / 2) = θ by ring]⟩
  · intro a θ ha
    change (Circle.exp (2 * θ) : ℂ) * (a / star a) = _
    rw [phase_arg a ha, ← Circle.coe_mul, ← Circle.exp_add, mul_add]

theorem squareLine : squareLine_type := by
  constructor
  · intro z hz
    have hd : deriv (fun u : ℂ => u ^ 2) z = 2 * z := by
      simp
    have hstar : star z ≠ 0 := star_ne_zero.mpr hz
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    have h : (2 * z) / star (2 * z) = z / star z := by
      rw [star_mul, star_ofNat, mul_comm (star z), mul_div_mul_left _ _ htwo]
    refine ⟨?_, ?_⟩
    · change 1 * (deriv (fun u : ℂ => u ^ 2) z / star (deriv (fun u : ℂ => u ^ 2) z)) = _
      rw [one_mul, hd, h, phase_ratio z hz]
    · change (z ^ 2 / (‖z ^ 2‖ : ℂ)) *
        (star (deriv (fun u : ℂ => u ^ 2) z) / deriv (fun u : ℂ => u ^ 2) z) = 1
      rw [← phase_ratio z hz, hd, ← h]
      have hD := mul_ne_zero htwo hz
      rw [div_mul_div_cancel₀ (star_ne_zero.mpr hD), div_self hD]
  · intro w hw
    let z := w ^ ((2 : ℂ)⁻¹)
    have h : z ^ 2 = w := Complex.cpow_nat_inv_pow w (n := 2) (by decide)
    exact ⟨z, fun hz => hw (by simpa [hz] using h.symm), h⟩

theorem realAffine_of_constantField : realAffine_of_constantField_type := by
  classical
  intro U f v hconn hf hn hv hinv
  have h := (Germs.holomorphic_iff (M := .plane) (N := .plane) U f).mp hf
  have ho := h.1
  have han : ∀ z ∈ U, AnalyticAt ℂ f z :=
    fun z hz => analytic_germ.mp ((h.2 z hz).2 () () trivial trivial)
  have hd : ∀ z ∈ U, AnalyticAt ℂ (deriv f) z := fun z hz => (han z hz).deriv
  have himAE : (fun z => (deriv f z).im) =ᵐ[planeArea.restrict U] fun _ => 0 := by
    filter_upwards [hinv] with z hz
    change v * (star (deriv f z) / deriv f z) = v at hz
    have hrat : star (deriv f z) / deriv f z = 1 :=
      mul_left_cancel₀ hv (hz.trans (mul_one v).symm)
    have hne : deriv f z ≠ 0 := fun he => by simp [he] at hrat
    apply Complex.conj_eq_iff_im.mp
    simpa using (div_eq_iff hne).mp hrat
  change (fun z => (deriv f z).im) =ᵐ[(volume : Measure ℂ).restrict U] fun _ => 0 at himAE
  have him : ∀ z ∈ U, (deriv f z).im = 0 :=
    Measure.eqOn_open_of_ae_eq himAE ho
      (Complex.continuous_im.continuousOn.comp
        (fun z hz => (hd z hz).continuousAt.continuousWithinAt) (mapsTo_univ _ _))
      continuousOn_const
  obtain ⟨z₀, hz₀⟩ := hconn.1
  have hconstant : EqOn (deriv f) (fun _ => deriv f z₀) U := by
    by_contra hnc
    have hn' : ComponentwiseNonconstant U (deriv f) := by
      intro x hx H
      rw [hconn.2.connectedComponentIn hx] at H
      exact hnc (fun y hy => (H hy).trans (H hz₀).symm)
    have hh : Holomorphic (M := .plane) (N := .plane) U (deriv f) := by
      change D12Complex.HolomorphicOn U (deriv f)
      exact ⟨ho, fun z hz => (hd z hz).differentiableAt⟩
    have hio := Germs.open_image hh hn' ho Subset.rfl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hio _ (mem_image_of_mem _ hz₀)
    let w := deriv f z₀ + ((r / 2 : ℝ) : ℂ) * Complex.I
    have hwb : w ∈ Metric.ball (deriv f z₀) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖deriv f z₀ + ((r / 2 : ℝ) : ℂ) * Complex.I - deriv f z₀‖ < r
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨y, hy, hyw⟩ := hball hwb
    have hw : w.im = r / 2 := by simp [w, Complex.mul_im, him z₀ hz₀]
    rw [← hyw, him y hy] at hw
    linarith
  let a := (deriv f z₀).re
  have ha : (a : ℂ) = deriv f z₀ := Complex.ext rfl (by simpa using (him z₀ hz₀).symm)
  have hfD : DifferentiableOn ℂ f U := fun z hz =>
    (han z hz).differentiableAt.differentiableWithinAt
  have hlin (z : ℂ) : HasDerivAt (fun x : ℂ => (a : ℂ) * x) (a : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (a : ℂ)
  have heq : EqOn (deriv f) (deriv (fun x : ℂ => (a : ℂ) * x)) U := by
    intro z hz
    exact (hconstant hz).trans (ha.symm.trans (hlin z).deriv.symm)
  obtain ⟨b, hb⟩ := ho.exists_eq_add_of_deriv_eq hconn.2 hfD
    (fun z _ => (hlin z).differentiableAt.differentiableWithinAt) heq
  refine ⟨a, b, ?_, hb⟩
  intro hzero
  apply hn z₀ hz₀
  intro z hz
  have hl := hb (connectedComponentIn_subset U z₀ hz)
  have hl₀ := hb hz₀
  simpa [hzero, hl₀] using hl

end YeChenII
