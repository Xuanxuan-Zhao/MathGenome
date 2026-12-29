import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_COAREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RegularCoarea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CriticalSlices
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal
namespace A056
open private surj_borel from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RowCharts

namespace Coarea
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {m : Y → Measure X}

private def Tests (μ : Measure X) (ν : Measure Y) (m : Y → Measure X) : Prop :=
  ∀ s, MeasurableSet s → AEMeasurable (fun y => m y s) ν ∧
    μ s = ∫⁻ y, m y s ∂ν

private lemma borel (h : Tests μ ν m) {g : X → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun y => ∫⁻ x, g x ∂m y) ν ∧
    (∫⁻ x, g x ∂μ) = ∫⁻ y, ∫⁻ x, g x ∂m y ∂ν := by
  refine Measurable.ennreal_induction (motive := fun g =>
    AEMeasurable (fun y => ∫⁻ x, g x ∂m y) ν ∧
    (∫⁻ x, g x ∂μ) = ∫⁻ y, ∫⁻ x, g x ∂m y ∂ν) ?_ ?_ ?_ hg
  · intro c s hs
    simp only [lintegral_indicator_const hs]
    exact ⟨aemeasurable_const.mul (h s hs).1, by
      rw [lintegral_const_mul'' c (h s hs).1, (h s hs).2]⟩
  · intro f g _ hf _ ih jh
    simp only [Pi.add_apply, lintegral_add_left hf]
    exact ⟨ih.1.add jh.1, by rw [lintegral_add_left' ih.1, ih.2, jh.2]⟩
  · intro f hf mono ih
    simp only [lintegral_iSup hf mono]
    have hm := fun i => (ih i).1
    refine ⟨.iSup hm, ?_⟩
    rw [lintegral_iSup' hm (Eventually.of_forall fun y i j hij =>
      lintegral_mono (mono hij))]
    exact iSup_congr fun i => (ih i).2

private lemma transfer (h : Tests μ ν m) {Z : Type} [MeasurableSpace Z]
    {g : X → Z} (hg : AEMeasurable g μ) :
    ∀ᵐ y ∂ν, g =ᵐ[m y] hg.mk g := by
  let s := {x | g x ≠ hg.mk g x}
  obtain ⟨hm,he⟩ := h _ (measurableSet_toMeasurable μ s)
  rw [measure_toMeasurable, show μ s = 0 from ae_iff.mp hg.ae_eq_mk] at he
  filter_upwards [(lintegral_eq_zero_iff' hm).mp he.symm] with y hy
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable μ s) hy)

private lemma nonneg (h : Tests μ ν m) (g : X → ℝ≥0∞) (hg : AEMeasurable g μ) :
    (∀ᵐ y ∂ν, AEMeasurable g (m y)) ∧
    AEMeasurable (fun y => ∫⁻ x, g x ∂m y) ν ∧
    (∫⁻ x, g x ∂μ) = ∫⁻ y, ∫⁻ x, g x ∂m y ∂ν := by
  have e := transfer h hg
  have a : (fun y => ∫⁻ x, g x ∂m y) =ᵐ[ν] fun y => ∫⁻ x, hg.mk g x ∂m y :=
    e.mono fun _ hy => lintegral_congr_ae hy
  obtain ⟨hm,hi⟩ := borel h hg.measurable_mk
  exact ⟨e.mono fun _ hy => hg.measurable_mk.aemeasurable.congr hy.symm,
    hm.congr a.symm, (lintegral_congr_ae hg.ae_eq_mk).trans
      (hi.trans (lintegral_congr_ae a.symm))⟩

private lemma positive (h : Tests μ ν m) {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun y => (∫⁻ x, ENNReal.ofReal (g x) ∂m y).toReal) ν ∧
    (∫ y, (∫⁻ x, ENNReal.ofReal (g x) ∂m y).toReal ∂ν) =
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal := by
  obtain ⟨_,hm,he⟩ := nonneg h _ hg.aemeasurable.ennreal_ofReal
  have fin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ∞ := by
    refine (lt_of_le_of_lt (lintegral_mono ?_) hg.hasFiniteIntegral).ne
    intro x
    simp only [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [he] at fin ⊢
  exact ⟨integrable_toReal_of_lintegral_ne_top hm fin, integral_toReal hm (ae_lt_top' hm fin)⟩

private lemma signed (h : Tests μ ν m) (g : X → ℝ) (hg : Integrable g μ) :
    (∀ᵐ y ∂ν, Integrable g (m y)) ∧
    Integrable (fun y => ∫ x, g x ∂m y) ν ∧
    (∫ x, g x ∂μ) = ∫ y, ∫ x, g x ∂m y ∂ν := by
  obtain ⟨_,hm,he⟩ := nonneg h _ hg.aemeasurable.enorm
  have fin : (∫⁻ x, ‖g x‖ₑ ∂μ) ≠ ∞ := hg.hasFiniteIntegral.ne
  rw [he] at fin
  have hi : ∀ᵐ y ∂ν, Integrable g (m y) := by
    filter_upwards [ae_lt_top' hm fin, transfer h hg.aemeasurable] with y hy ey
    exact ⟨(hg.aemeasurable.measurable_mk.aemeasurable.congr ey.symm).aestronglyMeasurable, hy⟩
  obtain ⟨hp,ep⟩ := positive h hg
  obtain ⟨hn,en⟩ := positive h hg.neg
  have eq := hi.mono fun y hy => integral_eq_lintegral_pos_part_sub_lintegral_neg_part hy
  refine ⟨hi, (hp.sub hn).congr (EventuallyEq.symm eq), ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg,
    integral_congr_ae (show (fun y => ∫ x, g x ∂m y) =ᵐ[ν]
      fun y => (∫⁻ x, ENNReal.ofReal (g x) ∂m y).toReal -
        (∫⁻ x, ENNReal.ofReal ((-g) x) ∂m y).toReal from eq),
    integral_sub hp hn, ep, en]
  rfl

end Coarea

private lemma row_zero {n k : ℕ} (A : E n →L[ℝ] E k) (ha : ¬ Function.Surjective A) :
    rowJacobian A = 0 := by
  let B := A.toLinearMap.comp (LinearMap.adjoint A.toLinearMap)
  have hz : LinearMap.det B = 0 := by
    by_contra h
    apply ha
    intro y
    obtain ⟨x,hx⟩ := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h)).surjective y
    rw [LinearMap.equivOfIsUnitDet_apply] at hx
    exact ⟨LinearMap.adjoint A.toLinearMap x, hx⟩
  change Real.sqrt (LinearMap.det B) = 0
  rw [hz, Real.sqrt_zero]

theorem coarea : CoareaSpec.statement := by
  intro n k hk hkn U f ho hf
  let R := (U ∩ {x | DifferentiableAt ℝ f x}) ∩
    {x | Function.Surjective (fderiv ℝ f x)}
  let d : ℝ := ↑(n-k)
  let M : Measure (E n) := H d
  let m := fun y => M.restrict (fiber U f y)
  obtain ⟨hd,hm⟩ := borel_derivative ho hf
  have hr : MeasurableSet R := hd.inter (surj_borel.preimage hm)
  have sub : R ⊆ U := fun _ hx => hx.1.1
  have fs (y) : fiber R f y ⊆ fiber U f y := fun _ hx => ⟨sub hx.1,hx.2⟩
  have null : ∀ᵐ y ∂euclideanVolume k, M (fiber U f y \ fiber R f y) = 0 := by
    filter_upwards [criticalSlices hk hkn ho hf] with y hy
    apply measure_mono_null _ (measure_union_null hy.1 hy.2)
    rintro x ⟨⟨hu,he⟩,hx⟩
    by_cases h : DifferentiableAt ℝ f x
    · exact Or.inl ⟨⟨hu,h,fun hs => hx ⟨⟨⟨hu,h⟩,hs⟩,he⟩⟩,he⟩
    · exact Or.inr ⟨⟨hu,h⟩,he⟩
  have tests : Coarea.Tests
      (((euclideanVolume n).restrict U).withDensity (rowJacobianAtENNReal f))
      (euclideanVolume k) m := by
    intro s hs
    have hS := hs.inter hr
    have e : (fun y => m y s) =ᵐ[euclideanVolume k]
        fun y => M (fiber (s ∩ R) f y) := by
      filter_upwards [null] with y hy
      have eq : fiber U f y =ᵐ[M] fiber R f y :=
        EventuallyLE.antisymm (ae_le_set.mpr hy) (Eventually.of_forall fun _ => @fs y _)
      change M.restrict (fiber U f y) s = _
      rw [Measure.restrict_congr_set eq, Measure.restrict_apply hs]
      congr 1
      ext x
      simp only [fiber, mem_inter_iff, mem_setOf_eq, and_assoc]
    refine ⟨(fiber_measurability hk hkn hf (inter_subset_right.trans sub)
      hS.nullMeasurableSet).2.congr e.symm, ?_⟩
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, lintegral_congr_ae e,
      ← (regular_coarea hk hkn ho hf inter_subset_right hS.nullMeasurableSet).1]
    have id : R ∩ (s ∩ U) = s ∩ R := by
      exact Set.ext fun x => ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,sub h.2⟩⟩
    rw [← id, ← setLIntegral_indicator hr]
    apply setLIntegral_congr_fun (hs.inter ho.measurableSet)
    intro x hx
    by_cases h : x ∈ R
    · exact (indicator_of_mem h _).symm
    rw [indicator_of_notMem h, rowJacobianAtENNReal, rowJacobianAt]
    split
    next hd =>
      rw [row_zero _ (fun hs => h ⟨⟨hx.2,hd⟩,hs⟩), ENNReal.ofReal_zero]
    next => exact ENNReal.ofReal_zero
  refine ⟨Coarea.nonneg tests, ?_, Coarea.signed tests⟩
  filter_upwards [null] with y hy
  obtain ⟨D,p,hp,he⟩ := (regular_coarea hk hkn ho hf (Subset.refl R)
    hr.nullMeasurableSet).2 y
  exact ⟨D,p,hp,he ▸ fs y, by rw [← he]; exact hy⟩

/-- Product form for weights measurable for completed volume on U. -/
theorem coarea_lintegral {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {U : Set (E n)} {f : E n → E k} (ho : IsOpen U) (hf : LocallyLipschitzOn U f)
    {g : E n → ℝ≥0∞} (hg : AEMeasurable g ((euclideanVolume n).restrict U)) :
    (∫⁻ x in U, g x * rowJacobianAtENNReal f x ∂euclideanVolume n) =
      ∫⁻ y, sliceLIntegral (↑(n-k) : ℝ) U f g y ∂euclideanVolume k := by
  obtain ⟨hs,hd⟩ := borel_derivative ho hf
  have hc : Continuous (rowJacobian (V := E n) (W := E k)) := by
    have ha : Continuous (fun A : E n →L[ℝ] E k => A.comp (ContinuousLinearMap.adjoint A)) :=
      continuous_id.clm_comp ContinuousLinearMap.adjoint.continuous
    exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp ha)
  have hm : AEMeasurable (rowJacobianAtENNReal f) ((euclideanVolume n).restrict U) := by
    apply (((hc.measurable.comp hd).ennreal_ofReal.indicator hs).aemeasurable).congr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    by_cases h : DifferentiableAt ℝ f x <;>
      simp [indicator, hx, h, rowJacobianAtENNReal, rowJacobianAt]
  have eq := ((coarea hk hkn ho hf).1 g
    (hg.mono_ac (withDensity_absolutelyContinuous _ _))).2.2
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm hg, mul_comm] at eq
  exact eq

end A056
