import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GInverseMass
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace A056.Geometry

theorem inverseMass : InverseMassSpec := by
  classical
  intro I f F ho hc _ hf hp hi hmass hF
  let C := cumulativeMass I f F
  let u := I.indicator f
  have hu : Integrable u := hi.integrable_indicator ho.measurableSet
  have huc : ContinuousOn u I := hf.congr (fun y hy => indicator_of_mem hy f)
  have hd (y : ℝ) (hy : y ∈ I) : HasDerivAt C (f y / F) y := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable (a := y) (b := y))
      (huc.stronglyMeasurableAtFilter ho y hy)
      (huc.continuousAt (ho.mem_nhds hy))
    have e : u y = f y := indicator_of_mem hy f
    rw [e] at h
    apply ((h.add_const (∫ z in Iic y, u z)).div_const F).congr_of_eventuallyEq
    filter_upwards with b
    change (∫ z in Iic b, u z) / F = ((∫ z in y..b, u z) + _) / F
    rw [← intervalIntegral.integral_Iic_sub_Iic hu.integrableOn hu.integrableOn, sub_add_cancel]
  have hcont : ContinuousOn C I := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hpos (y : ℝ) (hy : y ∈ I) := div_pos (hp y hy) hF
  have hm : StrictMonoOn C I := strictMonoOn_of_deriv_pos hc.convex hcont fun y hy => by
    rw [(hd y (interior_subset hy)).deriv]
    exact hpos y (interior_subset hy)
  have bounds (y : ℝ) : C y ∈ Icc 0 1 := by
    have hn : ∀ z, 0 ≤ u z := fun z => indicator_nonneg (fun w hw => (hp w hw).le) z
    refine ⟨div_nonneg (integral_nonneg hn) hF.le, (div_le_iff₀ hF).mpr ?_⟩
    rw [one_mul, ← hmass, ← integral_indicator ho.measurableSet]
    exact setIntegral_le_integral hu (Eventually.of_forall hn)
  let J := Ioo (0 : ℝ) 1
  have hC : MapsTo C I J := by
    intro y hy
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hy)
    obtain ⟨l,hl,hl'⟩ := exists_between ha
    obtain ⟨r,hr,hr'⟩ := exists_between hb
    exact ⟨(bounds l).1.trans_lt (hm (hs ⟨hl,hl'.trans hb⟩) hy hl'),
      (hm hy (hs ⟨ha.trans hr,hr'⟩) hr).trans_le (bounds r).2⟩
  have hw (y : ℝ) (hy : y ∈ I) :
      HasDerivWithinAt C ((fun z => f z / F) y) I y := (hd y hy).hasDerivWithinAt
  have size : volume.real (C '' I) = 1 := by
    have h := integral_image_eq_integral_abs_deriv_smul ho.measurableSet hw hm.injOn
      (fun _ => (1 : ℝ))
    rw [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [h]
    calc
      _ = ∫ y in I, f y / F := by
        apply setIntegral_congr_fun ho.measurableSet
        intro y hy
        simp [smul_eq_mul, abs_of_pos (hpos y hy)]
      _ = 1 := by rw [integral_div, hmass, div_self hF.ne']
  have sur : SurjOn C I J := by
    intro t ht
    obtain ⟨a,ha,ha'⟩ : ∃ a ∈ I, C a ≤ t := by
      by_contra! h
      have sub : C '' I ⊆ Icc t 1 := by
        rintro _ ⟨y,hy,rfl⟩
        exact ⟨(h y hy).le,(bounds y).2⟩
      have v := measureReal_mono (μ := volume) sub isCompact_Icc.measure_ne_top
      rw [size, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ht.2.le)] at v
      linarith [ht.1]
    obtain ⟨b,hb,hb'⟩ : ∃ b ∈ I, t ≤ C b := by
      by_contra! h
      have sub : C '' I ⊆ Icc 0 t := by
        rintro _ ⟨y,hy,rfl⟩
        exact ⟨(bounds y).1,(h y hy).le⟩
      have v := measureReal_mono (μ := volume) sub isCompact_Icc.measure_ne_top
      rw [size, Real.volume_real_Icc, sub_zero, max_eq_left ht.1.le] at v
      exact ht.2.not_ge v
    exact hc.convex.isPreconnected.intermediate_value ha hb hcont ⟨ha',hb'⟩
  let x := J.piecewise (Function.invFunOn C I) (fun _ => (0 : ℝ))
  have hx (t : ℝ) (ht : t ∈ J) : x t = Function.invFunOn C I t :=
    piecewise_eq_of_mem _ _ _ ht
  have xm : MapsTo x J I := fun t ht => (hx t ht).symm ▸ sur.mapsTo_invFunOn ht
  have xr : RightInvOn x C J := by
    intro t ht
    rw [hx t ht]
    exact sur.rightInvOn_invFunOn ht
  have xl : LeftInvOn x C I := by
    intro y hy
    exact hm.injOn (xm (hC hy)) hy (xr (hC hy))
  have xs : StrictMonoOn x J := by
    intro t ht v hv h
    rw [← hm.lt_iff_lt (xm ht) (xm hv), xr ht, xr hv]
    exact h
  have xi : x '' J = I := Subset.antisymm xm.image_subset
    (fun y hy => ⟨C y, hC hy, xl hy⟩)
  have jo : IsOpen J := isOpen_Ioo
  have xc (t : ℝ) (ht : t ∈ J) : ContinuousAt x t :=
    xs.continuousAt_of_image_mem_nhds (jo.mem_nhds ht) (xi.symm ▸ ho.mem_nhds (xm ht))
  have xcon : ContinuousOn x J := fun t ht => (xc t ht).continuousWithinAt
  have xd (t : ℝ) (ht : t ∈ J) : HasDerivAt x (F / f (x t)) t := by
    rw [← inv_div]
    apply HasDerivAt.of_local_left_inverse (xc t ht) (hd _ (xm ht)) (hpos _ (xm ht)).ne'
    filter_upwards [jo.mem_nhds ht] with v hv using xr hv
  have xcd : ContDiffOn ℝ 1 x J := by
    apply (contDiffOn_one_iff_derivWithin jo.uniqueDiffOn).mpr
    refine ⟨fun t ht => (xd t ht).differentiableAt.differentiableWithinAt, ?_⟩
    apply (continuousOn_const.div (hf.comp xcon xm) (fun t ht => (hp _ (xm ht)).ne')
      (f := fun _ => F)).congr
    intro t ht
    exact (xd t ht).hasDerivWithinAt.derivWithin (jo.uniqueDiffOn t ht)
  have meas : Measurable x := by
    apply ContinuousOn.measurable_piecewise _ continuousOn_const jo.measurableSet
    exact xcon.congr (fun t ht => (hx t ht).symm)
  have lsub (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ t in J, g (x t)) = ∫⁻ y, g y ∂normalizedMass I f F := by
    have e := lintegral_image_eq_lintegral_abs_deriv_mul ho.measurableSet hw hm.injOn
      (fun t => g (x t))
    rw [show C '' I = J from Subset.antisymm hC.image_subset sur] at e
    have ha : AEMeasurable (fun y => ENNReal.ofReal (f y / F)) (volume.restrict I) :=
      (hi.aestronglyMeasurable.aemeasurable.div_const F).ennreal_ofReal
    rw [e, normalizedMass, lintegral_withDensity_eq_lintegral_mul₀ ha hg.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    simp only [abs_of_pos (hpos y hy), xl hy, Pi.mul_apply]
  have map : Measure.map x (volume.restrict J) = normalizedMass I f F := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg meas, lsub g hg]
  refine ⟨x, hC, xm, xl, xr, xs, xi, xcd, xd, ?_, ?_, ⟨meas, map⟩, ?_, lsub⟩
  · intro y hy
    filter_upwards [Ioo_mem_nhdsGT (hC hy).1] with t ht
    exact (xs (show t ∈ J from ⟨ht.1, ht.2.trans (hC hy).2⟩) (hC hy) ht.2).trans_eq (xl hy)
  · intro y hy
    filter_upwards [Ioo_mem_nhdsLT (hC hy).2] with t ht
    exact (xl hy).symm.trans_lt (xs (hC hy) (show t ∈ J from ⟨(hC hy).1.trans ht.1,ht.2⟩) ht.1)
  · intro g hg
    rw [← map] at hg ⊢
    exact (integral_map meas.aemeasurable hg.aestronglyMeasurable).symm

end A056.Geometry
