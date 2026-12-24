import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlat
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace YeChenII

open RtEndChartSpec
open private isOpen_strip periodic_int_translations mem_chartDomain_iff
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart

abbrev fundamentalStrip := RtFlatSpec.fundamentalStrip
abbrev flatChartDensity := RtFlatSpec.flatChartDensity
abbrev flatRepresentatives := RtFlatSpec.flatRepresentatives

private theorem chart_add_int (upper : Bool) (z : ℂ) (j : ℤ) :
    chart upper (z + (j : ℂ)) = chart upper z :=
  ((stripExponential upper 0 none).2.2.2.2 z _ |>.mpr ⟨j, rfl⟩).symm

theorem flatFundamentalChart : RtFlatSpec.flatFundamentalChart_type := by
  intro upper a b
  obtain ⟨hm, hs, _, _, hfib⟩ := stripExponential upper a b
  have hmeas : MeasurableSet fundamentalStrip :=
    (isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
      (isOpen_lt Complex.continuous_re continuous_const).measurableSet
  refine ⟨hmeas.inter (isOpen_strip upper a b).measurableSet, ?_, ?_, ?_⟩
  · exact fun _ hz => hm hz.2
  · intro z hz w hw he
    obtain ⟨j, hj⟩ := (hfib z w).mp he
    have hre : w.re = z.re + (j : ℝ) := by
      rw [hj, Complex.add_re, Complex.intCast_re]
    have hz' : 0 ≤ z.re ∧ z.re < 1 := hz.1
    have hw' : 0 ≤ w.re ∧ w.re < 1 := hw.1
    have hjl : (-1 : ℝ) < (j : ℝ) := by linarith [hz'.2, hw'.1]
    have hjr : (j : ℝ) < 1 := by linarith [hw'.2, hz'.1]
    have hj' : j = 0 := by
      have hl : -1 < j := by exact_mod_cast hjl
      have hr : j < 1 := by exact_mod_cast hjr
      omega
    simp [hj, hj']
  · intro w hw
    obtain ⟨z, _, rfl⟩ := hs hw
    let j : ℤ := ⌊z.re⌋
    let v : ℂ := z + ((-j : ℤ) : ℂ)
    have hv : chart upper v = chart upper z := chart_add_int upper z (-j)
    refine ⟨v, ⟨?_, mem_chartDomain_iff.mp (hv.symm ▸ hw)⟩, hv⟩
    change 0 ≤ v.re ∧ v.re < 1
    simp only [v, Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
    exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩

private theorem flat_chart_change_borel (upper : Bool) (a : ℝ) (b : Option ℝ)
    (E : Set ℂ) (hE : MeasurableSet E) (hEV : E ⊆ chartDomain a b)
    (g : ℂ → ℝ≥0∞) :
    (∫⁻ w in E, g w ∂volume) =
    ∫⁻ z in flatRepresentatives upper a b E,
      ENNReal.ofReal (‖chart upper z * scale upper‖ ^ 2) * g (chart upper z) ∂volume := by
  obtain ⟨hS, _, hInj, hSurj⟩ := flatFundamentalChart upper a b
  have hd z := ((stripExponential upper a b).2.2.2.1 z).1.hasDerivAt
  have hc : Continuous (chart upper) :=
    continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  let S := flatRepresentatives upper a b E
  have hSm : MeasurableSet S := hS.inter (hc.measurable hE)
  have him : chart upper '' S = E := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hSurj (hEV hw)
      exact ⟨z, ⟨hz, hw⟩, rfl⟩
  let D (z : ℂ) := fderiv ℝ (chart upper) z
  have hD z : HasFDerivAt (chart upper) (D z) z :=
    ((hd z).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt
  have h := (Change.plane_change _ S D hSm (hInj.mono inter_subset_left)
    (fun z _ => (hD z).hasFDerivWithinAt)).2.1 g
  rw [him] at h
  simp only [DiskSpec.planeArea] at h
  rw [h]
  apply lintegral_congr
  intro z
  dsimp [D]
  rw [Change.abs_det_complex _ z (hd z).differentiableAt, (hd z).deriv]

theorem flatChartMetric : RtFlatSpec.flatChartMetric_type := by
  intro upper z v
  have hne : ‖chart upper z * scale upper‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((stripExponential upper 0 none).2.2.2.1 z).2
  unfold RtFlatSpec.flatChartDensity
  rw [norm_mul (chart upper z * scale upper) v, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem flat_chart_area_borel (upper : Bool) (a : ℝ) (b : Option ℝ)
    (E : Set ℂ) (hE : MeasurableSet E) (hEV : E ⊆ chartDomain a b)
    (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in flatRepresentatives upper a b E, g (chart upper z) ∂volume) =
      ∫⁻ w in E, ENNReal.ofReal (flatChartDensity upper w ^ 2) * g w ∂volume := by
  rw [flat_chart_change_borel upper a b E hE hEV
    (fun w => ENNReal.ofReal (flatChartDensity upper w ^ 2) * g w)]
  apply lintegral_congr
  intro z
  have hne : ‖chart upper z * scale upper‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((stripExponential upper a b).2.2.2.1 z).2
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  change g _ = ENNReal.ofReal (‖chart upper z * scale upper‖ ^ 2 * ‖chart upper z * scale upper‖⁻¹ ^ 2) * g _
  rw [← mul_pow, mul_inv_cancel₀ hne, one_pow, ENNReal.ofReal_one, one_mul]

private theorem measurable_chartDomain (a : ℝ) (b : Option ℝ) :
    MeasurableSet (chartDomain a b) :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

private theorem flat_chart_quasiMeasurePreserving (upper : Bool) (a : ℝ) (b : Option ℝ) :
    QuasiMeasurePreserving (chart upper)
      (volume.restrict (fundamentalStrip ∩ strip upper a b)) volume := by
  let S := fundamentalStrip ∩ strip upper a b
  let V := chartDomain a b
  obtain ⟨hS, hm, _, _⟩ := flatFundamentalChart upper a b
  have hq : Measurable (chart upper) := Continuous.measurable (by unfold chart; fun_prop)
  refine ⟨hq, Measure.AbsolutelyContinuous.mk fun N hN hzero => ?_⟩
  rw [Measure.map_apply hq hN, Measure.restrict_apply' hS]
  have he : chart upper ⁻¹' N ∩ S = flatRepresentatives upper a b (N ∩ V) := by
    ext z
    exact ⟨fun hz => ⟨hz.2, hz.1, hm hz.2⟩, fun hz => ⟨hz.2.1, hz.1⟩⟩
  rw [he]
  have hnull : volume (N ∩ V) = 0 := measure_mono_null inter_subset_left hzero
  have harea := flat_chart_area_borel upper a b (N ∩ V)
    (hN.inter (measurable_chartDomain a b)) inter_subset_right (fun _ => 1)
  rwa [setLIntegral_one, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure] at harea

private theorem flat_representatives_ae_eq (upper : Bool) (a : ℝ) (b : Option ℝ)
    {E T : Set ℂ} (hET : E =ᵐ[(volume : Measure ℂ)] T) :
    flatRepresentatives upper a b E =ᵐ[(volume : Measure ℂ)] flatRepresentatives upper a b T := by
  let h := (flat_chart_quasiMeasurePreserving upper a b).preimage_ae_eq hET
  have hh := (ae_restrict_iff' (flatFundamentalChart upper a b).1).mp h
  filter_upwards [hh] with z hz
  change ((z ∈ fundamentalStrip ∩ strip upper a b ∧ chart upper z ∈ E) =
    (z ∈ fundamentalStrip ∩ strip upper a b ∧ chart upper z ∈ T))
  by_cases hS : z ∈ fundamentalStrip ∩ strip upper a b
  · simpa only [hS, true_and, mem_preimage] using hz hS
  · simp [hS]

private theorem flat_borel_restriction (a : ℝ) (b : Option ℝ)
    (E : Set ℂ) (hE : NullMeasurableSet E (volume : Measure ℂ)) (hEV : E ⊆ chartDomain a b) :
    ∃ T : Set ℂ, MeasurableSet T ∧ T ⊆ chartDomain a b ∧ E =ᵐ[(volume : Measure ℂ)] T := by
  let T := toMeasurable (volume : Measure ℂ) E ∩ chartDomain a b
  have hT : MeasurableSet T :=
    (measurableSet_toMeasurable _ _).inter (measurable_chartDomain a b)
  have hET : E =ᵐ[(volume : Measure ℂ)] T := by
    filter_upwards [hE.toMeasurable_ae_eq] with z hz
    change (z ∈ E) = (z ∈ toMeasurable volume E ∧ z ∈ chartDomain a b)
    exact propext ⟨fun h => ⟨hz.symm ▸ h, hEV h⟩, fun h => hz ▸ h.1⟩
  exact ⟨T, hT, inter_subset_right, hET⟩

private theorem flat_chart_change (upper : Bool) (a : ℝ) (b : Option ℝ)
    (E : Set ℂ) (hE : NullMeasurableSet E (volume : Measure ℂ)) (hEV : E ⊆ chartDomain a b)
    (g : ℂ → ℝ≥0∞) :
    (∫⁻ w in E, g w ∂volume) =
    ∫⁻ z in flatRepresentatives upper a b E,
      ENNReal.ofReal (‖chart upper z * scale upper‖ ^ 2) * g (chart upper z) ∂volume := by
  obtain ⟨T, hT, hTV, hET⟩ := flat_borel_restriction a b E hE hEV
  rw [setLIntegral_congr hET, setLIntegral_congr (flat_representatives_ae_eq upper a b hET)]
  exact flat_chart_change_borel upper a b T hT hTV g

theorem flatChartArea : RtFlatSpec.flatChartArea_type := by
  intro upper a b E hE hEV g
  obtain ⟨T, hT, hTV, hET⟩ := flat_borel_restriction a b E hE hEV
  rw [setLIntegral_congr (flat_representatives_ae_eq upper a b hET), setLIntegral_congr hET]
  exact flat_chart_area_borel upper a b T hT hTV g

theorem flatFormDescent : RtFlatSpec.flatFormDescent_type := by
  classical
  intro upper a b f hf
  obtain ⟨hm, hs, _, hd, hfib⟩ := stripExponential upper a b
  let rep (w : ℂ) : ℂ := if hw : w ∈ chartDomain a b then (hs hw).choose else 0
  have hrep {w : ℂ} (hw : w ∈ chartDomain a b) :
      rep w ∈ strip upper a b ∧ chart upper (rep w) = w := by
    simpa [rep, hw] using (hs hw).choose_spec
  let h (w : ℂ) := f (rep w) / (w * scale upper)
  have hp z (hz : z ∈ strip upper a b) :
      h (chart upper z) * (chart upper z * scale upper) = f z := by
    dsimp [h]
    rw [div_mul_cancel₀ _ (hd z).2]
    obtain ⟨j, hj⟩ := (hfib z (rep (chart upper z))).mp (hrep (hm hz)).2.symm
    rw [hj, periodic_int_translations hf hz]
  refine ⟨h, hp, ?_⟩
  intro h' hh w hw
  obtain ⟨z, hz, rfl⟩ := hs hw
  exact mul_right_cancel₀ (hd z).2 ((hh z hz).trans (hp z hz).symm)

theorem flatFormArea : RtFlatSpec.flatFormArea_type := by
  intro upper a b E f h hE hEV hp
  rw [flat_chart_change upper a b E hE hEV (fun w => ENNReal.ofReal (‖h w‖ ^ 2))]
  apply lintegral_congr_ae
  have hs : flatRepresentatives upper a b E ⊆ fundamentalStrip ∩ strip upper a b :=
    inter_subset_left
  have ha := (ae_restrict_mem (μ := (volume : Measure ℂ)) (flatFundamentalChart upper a b).1).filter_mono
    (ae_mono (Measure.restrict_mono hs le_rfl))
  filter_upwards [ha] with z hz
  rw [← hp z hz.2, norm_mul, mul_pow, mul_comm,
    ENNReal.ofReal_mul (sq_nonneg _)]

theorem flatFormIntegral : RtFlatSpec.flatFormIntegral_type := by
  intro upper a b f h hp l r γ hlr hm hγ
  have he t (ht : t ∈ uIcc l r) :
      f (γ t) * derivWithin γ (Icc l r) t =
        h (chart upper (γ t)) * derivWithin (chart upper ∘ γ) (Icc l r) t := by
    rw [uIcc_of_le hlr.le] at ht
    have hd := ((stripExponential upper a b).2.2.2.1 (γ t)).1.hasDerivAt
    have hchain := hd.scomp_hasDerivWithinAt t (hγ t ht).hasDerivWithinAt
    rw [hchain.derivWithin (uniqueDiffOn_Icc hlr t ht), smul_eq_mul,
      mul_comm (derivWithin γ (Icc l r) t), ← mul_assoc, hp _ (hm ht)]
  exact ⟨intervalIntegral.integral_congr he,
    intervalIntegral.integral_congr (fun t ht => congrArg norm (he t ht))⟩

private theorem lift_differentiable {upper : Bool} {a : ℝ} {b : Option ℝ}
    {U : Set ℂ} {F g : ℂ → ℂ} (ho : IsOpen U) (hF : ContinuousOn F U)
    (hg : DifferentiableOn ℂ g U) (he : EqOn (chart upper ∘ F) g U) :
    DifferentiableOn ℂ F U := by
  intro z hz
  have hd := (stripExponential upper a b).2.2.2.1 (F z)
  let L := hd.1.localInverse (chart upper) _ (F z) hd.2
  have hinv : L ∘ chart upper =ᶠ[𝓝 (F z)] id :=
    (hd.1.hasStrictFDerivAt_equiv hd.2).eventually_left_inverse
  have hL : DifferentiableAt ℂ L (chart upper (F z)) :=
    (hd.1.to_localInverse hd.2).hasStrictFDerivAt.differentiableAt
  have hzu := ho.mem_nhds hz
  have hFc := hF.continuousAt hzu
  have heq : (L ∘ g) =ᶠ[𝓝 z] F := by
    filter_upwards [hFc.preimage_mem_nhds hinv, hzu] with w hw hwU
    have hgw := he hwU
    change chart upper (F w) = g w at hgw
    change L (chart upper (F w)) = F w at hw
    change L (g w) = F w
    rwa [hgw] at hw
  have hgz : chart upper (F z) = g z := he hz
  rw [hgz] at hL
  exact ((hL.comp z (hg.differentiableAt hzu)).congr_of_eventuallyEq
    heq.symm).differentiableWithinAt

theorem flatHolomorphicLift : RtFlatSpec.flatHolomorphicLift_type := by
  intro upper a b U g ho hc hg hm z₀ hz₀ p hp hpq
  obtain ⟨_, _, _, _, hfib⟩ := stripExponential upper a b
  have hV {w : ℂ} (hw : w ∈ chartDomain a b) : w ≠ 0 := by
    have hnonneg : 0 ≤ (b.map radius).getD 0 := by
      cases b <;> simp [radius, (Real.exp_pos _).le]
    intro he
    subst w
    exact (not_lt_of_ge hnonneg) (by simpa using hw.1)
  have := hc.contractibleSpace ⟨z₀, hz₀⟩
  obtain ⟨l, hl, hlog⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected U from (inferInstance : SimplyConnectedSpace U)) ho hg.continuousOn
    (by rintro ⟨z, hz, he⟩; exact hV (hm hz) he)
  have hs : scale upper ≠ 0 := by cases upper <;> simp [scale]
  let F₀ (z : ℂ) := l z / scale upper
  have hF₀ : EqOn (chart upper ∘ F₀) g U := by
    intro z hz
    change Complex.exp (scale upper * (l z / scale upper)) = g z
    rw [mul_comm, div_mul_cancel₀ _ hs]
    exact hlog hz
  obtain ⟨j₀, hj₀⟩ := (hfib (F₀ z₀) p).mp ((hF₀ hz₀).trans hpq.symm)
  let F (z : ℂ) := F₀ z + (j₀ : ℂ)
  have he : EqOn (chart upper ∘ F) g U := by
    intro z hz
    exact (chart_add_int upper (F₀ z) j₀).trans (hF₀ hz)
  have hFc : ContinuousOn F U := (hl.div_const _).add continuousOn_const
  refine ⟨F, lift_differentiable (a := a) (b := b) ho hFc hg he, ?_, he, hj₀.symm, ?_⟩
  · intro z hz
    apply mem_chartDomain_iff.mp
    show (chart upper ∘ F) z ∈ chartDomain a b
    rw [he hz]
    exact hm hz
  · intro G hGc hG
    have hdiff : MapsTo (fun z => G z - F z) U (range ((↑) : ℤ → ℂ)) := by
      intro z hz
      obtain ⟨j, hj⟩ := (hfib (F z) (G z)).mp ((he hz).trans (hG hz).symm)
      refine ⟨j, ?_⟩
      change (j : ℂ) = G z - F z
      rw [hj]
      ring
    obtain ⟨j, hj⟩ := hdiff hz₀
    refine ⟨j, ?_, ?_⟩
    · intro z hz
      have hd := hc.isPreconnected.constant_of_mapsTo
        Complex.isometry_intCast.isEmbedding.isInducing.isDiscrete_range
        (hGc.sub hFc) hdiff hz hz₀
      exact sub_eq_iff_eq_add.mp (hd.trans hj.symm) |>.trans (add_comm _ _)
    · intro k hk
      exact_mod_cast (add_left_cancel ((hk z₀ hz₀).symm.trans
        (sub_eq_iff_eq_add.mp hj.symm |>.trans (add_comm _ _))) : (k : ℂ) = (j : ℂ))

theorem flatRectangleLift : RtFlatSpec.flatRectangleLift_type := by
  intro upper a b l r d e g U hlr hde hg hm
  have ho : IsOpen U :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hc : Convex ℝ U :=
    ((convex_Ioo l r).linear_preimage Complex.reLm).inter
      ((convex_Ioo d e).linear_preimage Complex.imLm)
  let z₀ : ℂ := ⟨(l + r) / 2, (d + e) / 2⟩
  have hz₀ : z₀ ∈ U := by
    change (l < (l + r) / 2 ∧ (l + r) / 2 < r) ∧
      (d < (d + e) / 2 ∧ (d + e) / 2 < e)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p, hp, hqp⟩ := (stripExponential upper a b).2.1 (hm hz₀)
  obtain ⟨F, hF, hmaps, he, _, huniq⟩ :=
    flatHolomorphicLift upper a b U g ho hc hg hm z₀ hz₀ p hp hqp
  exact ⟨F, hF, hmaps, he, huniq⟩

end YeChenII
