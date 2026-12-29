import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LayerVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace A056
namespace Layer
variable {n : ℕ} {Ω U : Set (E n)} {u v : E n → ℝ} {X : E n → E n}

def step (a t : ℝ) : ℝ := if t < a then 1 else 0

lemma step_le (a t : ℝ) : ‖step a t‖ ≤ 1 := by unfold step; split <;> simp

lemma step_meas {α : Type*} [MeasurableSpace α] {a t : α → ℝ}
    (ha : Measurable a) (ht : Measurable t) : Measurable fun x => step (a x) (t x) :=
  Measurable.ite (measurableSet_lt ht ha) measurable_const measurable_const

lemma ordered {a b : ℝ} (h : b ≤ a) :
    (fun t => step a t - step b t) = (Ico b a).indicator (fun _ => (1 : ℝ)) := by
  ext t
  simp only [step, indicator, mem_Ico]
  split_ifs <;> first | norm_num; done | grind

lemma scalar (a b : ℝ) :
    Integrable (fun t => step a t - step b t) ∧
    (∫ t, step a t - step b t) = a - b ∧
    (∫ t, ‖step a t - step b t‖) = ‖a - b‖ := by
  have aux : ∀ a b : ℝ, b ≤ a →
      Integrable (fun t => step a t - step b t) ∧
      (∫ t, step a t - step b t) = a - b ∧
      (∫ t, ‖step a t - step b t‖) = ‖a - b‖ := by
    intro a b h
    have e := ordered h
    simp_rw [show ∀ t, step a t - step b t = _ from fun t => congrFun e t]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by simp)), ?_, ?_⟩
    · simp [integral_indicator measurableSet_Ico, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h)]
    · simp_rw [norm_indicator_eq_indicator_norm]
      simp [integral_indicator measurableSet_Ico,
        Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total b a with h|h
  · exact aux a b h
  obtain ⟨hi, he, hn⟩ := aux b a h
  refine ⟨hi.neg.congr (ae_of_all _ fun t => neg_sub _ _), ?_, ?_⟩
  · simpa [← integral_neg] using congrArg Neg.neg he
  · simpa only [norm_sub_rev (step b _) (step a _), norm_sub_rev b a] using hn

lemma level_ae (hU : MeasurableSet U) (hs : U ⊆ Ω)
    (hu : AEMeasurable u (volume.restrict U)) (t : ℝ) :
    characteristic (superlevel Ω u t) =ᵐ[volume.restrict U] fun x => step (hu.mk u x) t := by
  filter_upwards [ae_restrict_mem hU, hu.ae_eq_mk] with x hx he
  simp [characteristic, superlevel, indicator, hs hx, step, he]

end Layer
open Layer

theorem layerDistance : layerDistanceSpec := by
  intro n Ω U u v hU hs hu hv
  let f := hu.mk u
  let g := hv.mk v
  have hm : Measurable (fun p : ℝ × E n => ‖step (f p.2) p.1 - step (g p.2) p.1‖ₑ) :=
    ((step_meas (hu.measurable_mk.comp measurable_snd) measurable_fst).sub
      (step_meas (hv.measurable_mk.comp measurable_snd) measurable_fst)).enorm
  trans ∫⁻ t : ℝ, ∫⁻ x in U, ‖step (f x) t - step (g x) t‖ₑ
  · apply lintegral_congr
    intro t
    apply lintegral_congr_ae
    filter_upwards [level_ae hU hs hu t, level_ae hU hs hv t] with x e d
    rw [e,d]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hu.ae_eq_mk,hv.ae_eq_mk] with x e d
  rw [← ofReal_integral_norm_eq_lintegral_enorm (scalar (f x) (g x)).1,
    (scalar (f x) (g x)).2.2, e, d, ofReal_norm]

namespace Layer
variable {n : ℕ} {Ω U : Set (E n)} {u : E n → ℝ} {X : E n → E n}

lemma div_integral (h : IsBVTest U X) : (∫ x in U, divergence X x) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => BV.divZero (mt (@h.2.2 x) hx))]
  have hi : Integrable (fderiv ℝ X) :=
    (h.1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (h.2.1.fderiv ℝ)
  have he : (∫ x, fderiv ℝ X x) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.integral_apply hi]
    simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := X) (v := v)
      (by simp) (by simpa using hi.apply_continuousLinearMap v)
      (by simpa using h.1.continuous.integrable_of_hasCompactSupport (μ := volume) h.2.1)
      (fun _ _ => differentiableAt_const _) (fun x _ => h.1.differentiable one_ne_zero x)
  let T : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ (E n)).comp (ContinuousLinearMap.coeLM ℝ)
  exact (T.toContinuousLinearMap.integral_comp_comm hi).trans (by rw [he,map_zero])

lemma level_action (hU : MeasurableSet U) (hs : U ⊆ Ω)
    (hu : AEMeasurable u (volume.restrict U)) (t : ℝ) (X : E n → E n) :
    (∫ x in U, characteristic (superlevel Ω u t) x * divergence X x) =
    ∫ x in U, step (hu.mk u x) t * divergence X x := by
  apply integral_congr_ae
  filter_upwards [level_ae hU hs hu t] with x hx
  rw [hx]

-- Only the divergence enters the pairing. Select tests by uniform density of
-- their restricted divergences, retaining the unit bound on the fields.
lemma perimeter_meas (hU : MeasurableSet U) (hc : IsCompact (closure U)) (hs : U ⊆ Ω)
    (hu : AEMeasurable u (volume.restrict U)) :
    Measurable (fun t => perimeter (superlevel Ω u t) U) := by
  haveI : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hc
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top⟩
  let T := {X : E n → E n // IsBVTest U X ∧ ∀ x, ‖X x‖ ≤ 1}
  let D : T → C(closure U, ℝ) := fun X =>
    ⟨fun x => divergence X.val x.val, (BV.divCont X.property.1.1).comp continuous_subtype_val⟩
  let S := Set.range D
  choose r hr using (fun y : S => (show ∃ X : T, D X = y.val from y.property))
  obtain ⟨s, hcount, hd⟩ := TopologicalSpace.exists_countable_dense S
  haveI := hcount.to_subtype
  let F (t : ℝ) (y : S) (x : E n) := step (hu.mk u x) t * divergence (r y).val x
  let A (t : ℝ) (y : S) := ENNReal.ofReal (∫ x in U, F t y x)
  have hm (y : S) : Measurable (fun p : ℝ × E n => F p.1 y p.2) :=
    (step_meas (hu.measurable_mk.comp measurable_snd) measurable_fst).mul
      ((BV.divCont (r y).property.1.1).measurable.comp measurable_snd)
  have hA (t : ℝ) : Continuous (A t) := by
    apply ENNReal.continuous_ofReal.comp
    refine continuous_iff_continuousAt.mpr fun y =>
      continuousAt_of_dominated (F := F t) (μ := volume.restrict U)
        (bound := fun _ => ‖y.val‖ + 1) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun z =>
        ((hm z).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [(continuous_subtype_val.norm.continuousAt (x := y)).eventually
        (gt_mem_nhds (lt_add_one ‖y.val‖))] with z hz
      filter_upwards [ae_restrict_mem hU] with x hx
      unfold F
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (step_le _ _)).trans ?_
      change ‖D (r z) ⟨x, subset_closure hx⟩‖ ≤ _
      rw [hr z]
      exact (z.val.norm_coe_le_norm _).trans (le_of_lt hz)
    · filter_upwards [ae_restrict_mem hU] with x hx
      have he (z : S) : divergence (r z).val x = z.val ⟨x, subset_closure hx⟩ :=
        congrArg (fun w : C(closure U, ℝ) => w ⟨x, subset_closure hx⟩) (hr z)
      simp only [F, he]
      exact (continuous_const.mul (continuous_subtype_val.eval continuous_const)).continuousAt
  have eq (t : ℝ) : perimeter (superlevel Ω u t) U = ⨆ i : s, A t i.val := by
    unfold perimeter bvVariation
    simp_rw [level_action hU hs hu]
    apply le_antisymm
    · refine iSup_le fun X => iSup_le fun hX => iSup_le fun hb => ?_
      let y : S := ⟨D ⟨X,hX,hb⟩, ⟨⟨X,hX,hb⟩,rfl⟩⟩
      have hle : A t y ≤ ⨆ i : s, A t i.val :=
        hd.denseRange_val.induction_on (p := fun z => A t z ≤ ⨆ i : s, A t i.val) y
          (isClosed_le (hA t) continuous_const) (fun i => le_iSup (fun j : s => A t j.val) i)
      refine le_of_eq_of_le (congrArg ENNReal.ofReal (integral_congr_ae ?_)) hle
      filter_upwards [ae_restrict_mem hU] with x hx
      exact congrArg (fun w : C(closure U, ℝ) => step (hu.mk u x) t * w ⟨x, subset_closure hx⟩)
        (hr y).symm
    · exact iSup_le fun i => le_iSup_of_le (r i.val).val
        (le_iSup_of_le (r i.val).property.1 (le_iSup_of_le (r i.val).property.2 le_rfl))
  simp_rw [eq]
  exact Measurable.iSup fun i =>
    ENNReal.continuous_ofReal.measurable.comp
      ((hm i.val).stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable

lemma positive_bound {g : ℝ → ℝ} (hg : Integrable g) :
    ENNReal.ofReal (∫ t, g t) ≤ ∫⁻ t, ENNReal.ofReal (g t) := by
  refine (ENNReal.ofReal_le_ofReal (integral_mono hg hg.pos_part
    (fun t => le_max_left (g t) 0))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg.pos_part
    (ae_of_all _ fun t => le_max_right _ _)]
  exact lintegral_mono fun t => by simp

-- Subtraction at level zero gives an integrable function on the product,
-- and its contribution vanishes after integration against the divergence.
lemma test_bound (hU : MeasurableSet U) (hc : IsCompact (closure U)) (hs : U ⊆ Ω)
    (hu : Integrable u (volume.restrict U)) (hX : IsBVTest U X) (hb : ∀ x, ‖X x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in U, u x * divergence X x) ≤
      ∫⁻ t, perimeter (superlevel Ω u t) U := by
  let f := hu.aemeasurable.mk u
  let F (x : E n) (t : ℝ) := (step (f x) t - step 0 t) * divergence X x
  have hm : Measurable (Function.uncurry F) :=
    ((step_meas (hu.aemeasurable.measurable_mk.comp measurable_fst) measurable_snd).sub
      (step_meas measurable_const measurable_snd)).mul ((BV.divCont hX.1).measurable.comp measurable_fst)
  have hd := BV.divCont hX.1
  have hi : Integrable (Function.uncurry F) ((volume.restrict U).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x =>
      (scalar (f x) 0).1.mul_const (divergence X x), ?_⟩
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
    apply (hu.mul_bdd hd.aestronglyMeasurable (c := C)
      ((ae_restrict_mem hU).mono fun x hx => hC x (subset_closure hx))).norm.congr
    filter_upwards [hu.aemeasurable.ae_eq_mk] with x hx
    simp only [Function.uncurry, F, norm_mul, integral_mul_const, (scalar (f x) 0).2.2,
      sub_zero, hx, f]
  have he : (∫ x in U, u x * divergence X x) = ∫ t, ∫ x in U, F x t := by
    rw [← integral_integral_swap (f := F) hi]
    apply integral_congr_ae
    filter_upwards [hu.aemeasurable.ae_eq_mk] with x hx
    unfold F
    rw [integral_mul_const, (scalar (f x) 0).2.1, sub_zero, hx]
  rw [he]
  refine (positive_bound (g := fun t => ∫ x in U, F x t) hi.integral_prod_right).trans ?_
  apply lintegral_mono
  intro t
  have hiD : Integrable (divergence X) (volume.restrict U) :=
    (hd.continuousOn.integrableOn_compact hc).mono_set subset_closure
  have hstep : Integrable (fun x => step (f x) t * divergence X x) (volume.restrict U) :=
    hiD.bdd_mul (step_meas hu.aemeasurable.measurable_mk measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x => step_le _ _)
  unfold perimeter bvVariation
  refine le_iSup_of_le X (le_iSup_of_le hX (le_iSup_of_le hb ?_))
  rw [level_action hU hs hu.aemeasurable]
  simp only [F, sub_mul, integral_sub hstep (hiD.const_mul (step 0 t)),
    integral_const_mul, div_integral hX, mul_zero, sub_zero, f, le_refl]

end Layer

theorem layerVariation : layerVariationSpec := by
  intro n Ω U u _ hu ho hc hs
  have hsub : U ⊆ Ω := subset_closure.trans hs
  have hi : Integrable u (volume.restrict U) := (hu.1 _ hc hs).mono_set subset_closure
  refine ⟨perimeter_meas ho.measurableSet hc hsub hi.aemeasurable, ?_⟩
  unfold bvVariation
  exact iSup_le fun _ => iSup_le fun h => iSup_le fun hb =>
    test_bound ho.measurableSet hc hsub hi h hb

end A056
