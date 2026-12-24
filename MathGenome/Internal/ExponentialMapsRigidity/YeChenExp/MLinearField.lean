import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLinearField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Function Filter MeasureTheory

namespace YeChenExp

open private chart_nonzero component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

theorem realAffine_of_constantField :
    Specs.YeChenExp.MLinearField.realAffine_of_constantField_type := by
  intro U f ω hU hf hω hinv
  have hω₀ : ω ≠ 0 := norm_ne_zero_iff.mp (hω.symm ▸ one_ne_zero)
  have hfD : DifferentiableOn ℂ f U :=
    fun z hz => (hf.1.2 z hz).differentiableWithinAt
  have hda : AnalyticOnNhd ℂ (deriv f) U := (hfD.analyticOnNhd hU.2.1).deriv
  have himAE : (fun z => (deriv f z).im) =ᵐ[planeArea.restrict U] fun _ => 0 := by
    filter_upwards [hinv, ae_restrict_mem hU.2.1.measurableSet] with z hz hzU
    change ω * (starRingEnd ℂ (deriv f z) / deriv f z) = ω at hz
    have hphase : starRingEnd ℂ (deriv f z) / deriv f z = 1 :=
      mul_left_cancel₀ hω₀ (hz.trans (mul_one ω).symm)
    apply Complex.conj_eq_iff_im.mp
    simpa only [one_mul] using (div_eq_iff (hf.2 z hzU)).mp hphase
  have him : ∀ z ∈ U, (deriv f z).im = 0 :=
    Measure.eqOn_open_of_ae_eq himAE hU.2.1
      (Complex.continuous_im.comp_continuousOn hda.continuousOn) continuousOn_const
  obtain ⟨c, hc⟩ := hda.eq_const_of_im_eq_const him hU.2.1 ⟨hU.1, hU.2.2⟩
  obtain ⟨z₀, hz₀⟩ := hU.1
  have hc₀ : c ≠ 0 := (hc z₀ hz₀) ▸ hf.2 z₀ hz₀
  have hcim : c.im = 0 := (hc z₀ hz₀) ▸ him z₀ hz₀
  have hreal : (c.re : ℂ) = c := Complex.ext rfl (by simpa using hcim.symm)
  have hlin (z : ℂ) : HasDerivAt (fun x : ℂ => (c.re : ℂ) * x) c z := by
    simpa only [hreal, id, mul_one] using (hasDerivAt_id z).const_mul (c.re : ℂ)
  obtain ⟨b, hb⟩ := hU.2.1.exists_eq_add_of_deriv_eq hU.2.2 hfD
    (fun z _ => (hlin z).differentiableAt.differentiableWithinAt)
    (fun z hz => (hc z hz).trans (hlin z).deriv.symm)
  refine ⟨c.re, b, ?_, hb⟩
  intro ha
  exact hc₀ (by simpa [ha] using hreal.symm)

theorem realAffine_in_field_coordinates :
    Specs.YeChenExp.MLinearField.realAffine_in_field_coordinates_type := by
  intro U V U' V' f h k h' k' ω hU hh hh' hf hmap hω hinv
  have hhU := hh.1
  have hkU' := hh.2.1
  have hmaph := hh.2.2.1
  have hmapk := hh.2.2.2.1
  have hl := hh.2.2.2.2.1
  have hr := hh.2.2.2.2.2
  have hh'V := hh'.1
  have hrev : D12Complex.BiholomorphicPair U' U k h :=
    ⟨hkU', hhU, hmapk, hmaph, hr, hl⟩
  have himage : h '' U = U' := by
    refine subset_antisymm hmaph.image_subset ?_
    intro w hw
    exact ⟨k w, hmapk hw, hr hw⟩
  have hU' : D12Complex.IsDomain U' := by
    rw [← himage]
    refine ⟨hU.1.image h, himage ▸ hkU'.1, hU.2.2.image h ?_⟩
    exact fun z hz => (hhU.2 z hz).continuousAt.continuousWithinAt
  have hmid : D12Complex.HolomorphicOn U' (f ∘ k) :=
    ⟨hkU'.1, fun z hz => (hf.1.2 _ (hmapk hz)).comp z (hkU'.2 _ hz)⟩
  have hmidmap : MapsTo (f ∘ k) U' V := hmap.comp hmapk
  have hconf : D12Complex.ConformalOn U' (h' ∘ f ∘ k) := by
    refine ⟨⟨hkU'.1, fun z hz => (hh'V.2 _ (hmidmap hz)).comp z (hmid.2 _ hz)⟩, ?_⟩
    intro z hz
    rw [deriv_comp z (hh'V.2 _ (hmidmap hz)) (hmid.2 _ hz),
      deriv_comp z (hf.1.2 _ (hmapk hz)) (hkU'.2 _ hz)]
    exact mul_ne_zero (chart_nonzero hh' (hmidmap hz))
      (mul_ne_zero (hf.2 _ (hmapk hz)) (chart_nonzero hrev hz))
  let ν : ℂ → ℂ := fun _ => ω
  have htransport := pullback_congr_ae U' U k _ _ hkU'
    (component_nonconstant hkU'.1 fun _ hz => chart_nonzero hrev hz)
    hU.2.1.measurableSet.nullMeasurableSet hmapk hinv
  apply realAffine_of_constantField U' (h' ∘ f ∘ k) ω hU' hconf hω
  filter_upwards [htransport, ae_restrict_mem hkU'.1.measurableSet] with z hz hzU'
  have hchain :=
    (pullback_comp U' V (f ∘ k) h' ν hmid hh'V hmidmap hzU').trans
      (pullback_comp U' U k f (pullback h' ν) hkU' hf.1 hmapk hzU')
  exact hchain.trans (hz.trans ((pullback_inverse U U' h k ν ν hh).2 hzU'))

end YeChenExp
