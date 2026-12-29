import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_AREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CriticalImage
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter Function
open scoped ENNReal
namespace A056.Area
open private A056.Critical.jac_cont from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CriticalImage
variable {m n : ℕ} {U S : Set (E m)} {f : E m → E n}

theorem exceptional : AreaSpec.exceptional := criticalImage

theorem weighted_tsum (U : Set (E m)) (f : E m → E n) (g : E m → ℝ≥0∞) (y : E n) :
    weightedMultiplicity U f g y = ∑' x : fiber U f y, g x :=
  ENNReal.tsum_eq_iSup_sum.symm

private theorem constant_indicator (U S : Set (E m)) (f : E m → E n) (y : E n) (a : ℝ≥0∞) :
    weightedMultiplicity U f (S.indicator (fun _ => a)) y =
      a * ((fiber (U ∩ S) f y).encard : ℝ≥0∞) := by
  rw [weighted_tsum, tsum_subtype (fiber U f y) (S.indicator (fun _ => a)),
    mul_comm, ← ENNReal.tsum_set_const, tsum_subtype (fiber (U ∩ S) f y) (fun _ => a)]
  apply tsum_congr
  intro x
  by_cases h : x ∈ fiber U f y
  · rw [indicator_of_mem h]
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs, indicator_of_mem (show x ∈ fiber (U ∩ S) f y from
        ⟨⟨h.1,hs⟩,h.2⟩)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (show x ∉ fiber (U ∩ S) f y from
        fun hx => hs hx.1.2)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ fiber (U ∩ S) f y from
      fun hx => h ⟨hx.1.1,hx.2⟩)]

theorem indicator : AreaSpec.indicator := by
  intro m n U S f y
  simpa using constant_indicator U S f y 1

private theorem wm_mono (U : Set (E m)) (f : E m → E n) :
    Monotone (weightedMultiplicity U f) := by
  intro g h gh y
  rw [weighted_tsum, weighted_tsum]
  exact ENNReal.tsum_le_tsum fun x => gh x

private theorem wm_sup (U : Set (E m)) (f : E m → E n) {g : ℕ → E m → ℝ≥0∞}
    (hg : Monotone g) :
    weightedMultiplicity U f (fun x => ⨆ i, g i x) =
      fun y => ⨆ i, weightedMultiplicity U f (g i) y := by
  funext y
  apply le_antisymm
  · apply iSup_le
    intro s
    apply le_of_tendsto (tendsto_finsetSum s (fun x _ =>
      tendsto_atTop_iSup (show Monotone (fun i => g i x.val) from fun _ _ h => hg h x)))
    exact Eventually.of_forall fun i => le_trans (le_iSup (fun t : Finset (fiber U f y) =>
      ∑ x ∈ t, g i x) s) (le_iSup (fun j => weightedMultiplicity U f (g j) y) i)
  · exact iSup_le fun i => wm_mono U f (show g i ≤ fun x => ⨆ j, g j x from
      fun x => le_iSup (fun j => g j x) i) y

private theorem jac_meas (hU : IsOpen U) (hf : LocallyLipschitzOn U f) :
    AEMeasurable (columnJacobianAt f) ((euclideanVolume m).restrict U) := by
  obtain ⟨hb,hd⟩ := borel_derivative hU hf
  apply ((((A056.Critical.jac_cont (m := m) (n := n)).measurable.comp hd).indicator hb).aemeasurable).congr
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  by_cases h : DifferentiableAt ℝ f x
  · rw [indicator_of_mem (show x ∈ U ∩ {z | DifferentiableAt ℝ f z} from ⟨hx,h⟩),
      columnJacobianAt, ite_eq_left h]
    rfl
  · rw [indicator_of_notMem (show x ∉ U ∩ {z | DifferentiableAt ℝ f z} from fun he => h he.2),
      columnJacobianAt, ite_eq_right h]

private theorem counts (hm : 1 ≤ m) (hn : m ≤ n) (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) (hS : MeasurableSet S) :
    AEMeasurable (fun y => ((fiber (U ∩ S) f y).encard : ℝ≥0∞)) (H m) ∧
    (∫⁻ x in U ∩ S, columnJacobianAtENNReal f x ∂euclideanVolume m) =
      ∫⁻ y, ((fiber (U ∩ S) f y).encard : ℝ≥0∞) ∂H m := by
  let R := (U ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Injective (fderiv ℝ f x)}
  obtain ⟨hb,hd⟩ := borel_derivative hU hf
  have hr : MeasurableSet R :=
    hb.inter (ContinuousLinearMap.isOpen_injective.measurableSet.preimage hd)
  obtain ⟨hc,he⟩ := fullColumnArea hm hn hU hf
    (hr.inter (hU.measurableSet.inter hS)).nullMeasurableSet inter_subset_left
  have eq : (fun y => ((fiber (R ∩ (U ∩ S)) f y).encard : ℝ≥0∞)) =ᵐ[H m]
      (fun y => ((fiber (U ∩ S) f y).encard : ℝ≥0∞)) := by
    filter_upwards [ae_iff.mpr (show H m {y | ¬ y ∉ f '' (U \ ({x | DifferentiableAt ℝ f x} ∩
      {x | Injective (fderiv ℝ f x)}))} = 0 by simpa only [not_not, ofPred_mem_eq] using criticalImage hm hn hU hf)] with y hy
    have e : fiber (R ∩ (U ∩ S)) f y = fiber (U ∩ S) f y := by
      ext x
      refine ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
      have hx : DifferentiableAt ℝ f x ∧ Injective (fderiv ℝ f x) :=
        Classical.byContradiction fun hn' => hy ⟨x,⟨h.1.1,hn'⟩,h.2⟩
      exact ⟨⟨h.1.1,hx.1⟩,hx.2⟩
    rw [e]
  refine ⟨hc.congr eq, ?_⟩
  rw [← lintegral_congr_ae eq, ← he, ← Measure.restrict_restrict hr, ← lintegral_indicator hr]
  apply setLIntegral_congr_fun (hU.measurableSet.inter hS)
  intro x hx
  by_cases h : x ∈ R
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h, columnJacobianAtENNReal, columnJacobianAt]
  split
  · next hd =>
      have hz : (fderiv ℝ f x).toLinearMap.normDet = 0 := by
        apply ((fderiv ℝ f x).toLinearMap.normDet_eq_zero_tfae.out 1 6).mpr
        exact fun hi => h ⟨⟨hx.1, hd⟩,hi⟩
      rw [GramVolumes.column_eq, hz, ENNReal.ofReal_zero]
  · exact ENNReal.ofReal_zero

private theorem measurable_area (hm : 1 ≤ m) (hn : m ≤ n) (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) {g : E m → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (weightedMultiplicity U f g) (H m) ∧
    (∫⁻ x in U, g x * columnJacobianAtENNReal f x ∂euclideanVolume m) =
      ∫⁻ y, weightedMultiplicity U f g y ∂H m := by
  let J := columnJacobianAtENNReal f
  have hj : AEMeasurable J ((euclideanVolume m).restrict U) := (jac_meas hU hf).ennreal_ofReal
  refine Measurable.ennreal_induction (motive := fun w =>
    AEMeasurable (weightedMultiplicity U f w) (H m) ∧
    (∫⁻ x in U, w x * columnJacobianAtENNReal f x ∂euclideanVolume m) =
      ∫⁻ y, weightedMultiplicity U f w y ∂H m) ?_ ?_ ?_ hg
  · intro a S hs
    obtain ⟨hc,he⟩ := counts hm hn hU hf hs
    rw [show weightedMultiplicity U f (S.indicator (fun _ => a)) = _ from
      funext (fun y => constant_indicator U S f y a)]
    refine ⟨aemeasurable_const.mul hc, ?_⟩
    simp_rw [← indicator_mul_left]
    rw [lintegral_indicator hs, Measure.restrict_restrict hs, inter_comm S U,
      lintegral_const_mul'' a hc, ← he]
    apply lintegral_const_mul''
    exact hj.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  · intro a b _ ha hb ia ib
    have e : weightedMultiplicity U f (a + b) =
        fun y => weightedMultiplicity U f a y + weightedMultiplicity U f b y := by
      funext y
      simp only [weighted_tsum, Pi.add_apply, ENNReal.tsum_add]
    rw [e]
    refine ⟨ia.1.add ib.1, ?_⟩
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left' (f := fun x => a x * columnJacobianAtENNReal f x) (ha.aemeasurable.mul hj), lintegral_add_left' ia.1, ia.2, ib.2]
  · intro a ha hmono ih
    rw [wm_sup U f hmono]
    refine ⟨AEMeasurable.iSup fun i => (ih i).1, ?_⟩
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup' (f := fun i x => a i x * columnJacobianAtENNReal f x) (fun i => (ha i).aemeasurable.mul hj)
      (Eventually.of_forall fun x _ _ h => mul_le_mul_left (hmono h x) _),
      lintegral_iSup' (fun i => (ih i).1)
      (Eventually.of_forall fun y _ _ h => wm_mono U f (hmono h) y)]
    exact iSup_congr fun i => (ih i).2

theorem area : AreaSpec.area := by
  intro m n hm hn U f hU hf g hg
  obtain ⟨ha,he⟩ := measurable_area hm hn hU hf hg.measurable_mk
  let B := {x ∈ U | g x ≠ hg.mk g x}
  have hz : euclideanVolume m B = 0 := by
    have h := (ae_restrict_iff' hU.measurableSet).mp hg.ae_eq_mk
    apply measure_mono_null _ (ae_iff.mp h)
    exact fun x hx h' => hx.2 (h' hx.1)
  have hi := H_image_eq_zero_of_locallyLipschitzOn hf (show B ⊆ U from fun _ hx => hx.1) hz
  have eq : weightedMultiplicity U f (hg.mk g) =ᵐ[H m] weightedMultiplicity U f g := by
    apply ae_iff.mpr
    apply measure_mono_null _ hi
    intro y hy
    by_contra h
    apply hy
    rw [weighted_tsum, weighted_tsum]
    apply tsum_congr
    intro x
    exact (Classical.byContradiction fun h' => h ⟨x,⟨x.property.1,h'⟩,x.property.2⟩ :
      g x = hg.mk g x).symm
  refine ⟨ha.congr eq, ?_⟩
  rw [← lintegral_congr_ae eq, ← he]
  exact lintegral_congr_ae (hg.ae_eq_mk.mul (EventuallyEq.refl _ _))

private theorem real_part (hm : 1 ≤ m) (hn : m ≤ n) (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) {g : E m → ℝ}
    (hg : AEMeasurable g ((euclideanVolume m).restrict U))
    (hi : Integrable (fun x => g x * columnJacobianAt f x) ((euclideanVolume m).restrict U)) :
    let W := weightedMultiplicity U f (fun x => ENNReal.ofReal (g x))
    (∀ᵐ y ∂H m, W y < ∞) ∧ Integrable (fun y => (W y).toReal) (H m) ∧
    (∫⁻ x in U, ENNReal.ofReal (g x * columnJacobianAt f x) ∂euclideanVolume m).toReal =
      ∫ y, (W y).toReal ∂H m := by
  obtain ⟨ha,he⟩ := area hm hn hU hf hg.ennreal_ofReal
  have eq : (fun x => ENNReal.ofReal (g x * columnJacobianAt f x)) =
      fun x => ENNReal.ofReal (g x) * columnJacobianAtENNReal f x :=
    funext fun x => ENNReal.ofReal_mul' (columnJacobianAt_nonneg f x)
  rw [← eq] at he
  have hfin := he ▸ hi.lintegral_lt_top
  have hlt := ae_lt_top' ha hfin.ne
  exact ⟨hlt, integrable_toReal_of_lintegral_ne_top ha hfin.ne,
    (congrArg ENNReal.toReal he).trans (integral_toReal ha hlt).symm⟩

theorem signed : AreaSpec.signed := by
  intro m n hm hn U f hU hf g hg h
  have hi : Integrable (fun x => g x * columnJacobianAt f x) ((euclideanVolume m).restrict U) := by
    apply h.mono' (hg.mul (jac_meas hU hf)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (columnJacobianAt_nonneg f x)]
  have ha := (real_part hm hn hU hf (show AEMeasurable (fun x => |g x|) _ from by simpa only [Real.norm_eq_abs] using hg.norm) h).1
  obtain ⟨_,hp,ep⟩ := real_part hm hn hU hf hg hi
  have hn' : Integrable (fun x => -g x * columnJacobianAt f x) ((euclideanVolume m).restrict U) := by
    simpa only [neg_mul, Pi.neg_def] using hi.neg
  obtain ⟨_,hq,eq⟩ := real_part hm hn hU hf hg.neg hn'
  let P := weightedMultiplicity U f (fun x => ENNReal.ofReal (g x))
  let Q := weightedMultiplicity U f (fun x => ENNReal.ofReal (-g x))
  have hs : signedMultiplicity U f g =ᵐ[H m] fun y => (P y).toReal - (Q y).toReal := by
    filter_upwards [ha] with y hy
    exact ite_eq_left hy
  refine ⟨ha, (hp.sub hq).congr hs.symm, ?_⟩
  rw [integral_congr_ae hs]
  unfold P Q
  simp only [Pi.neg_apply] at hq
  rw [integral_sub hp hq,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ep]
  simp only [Pi.neg_apply, neg_mul] at eq
  rw [eq]

end A056.Area
