import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PlaneLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_DENSITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_WEAK
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.StationaryPlane
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal
namespace A056
namespace PlaneLimit
open Varifold
variable {N m : ℕ}
abbrev disk (N : ℕ) := ball (0 : E N) 1
variable {P : G N m} {V : Varifold (disk N) m} {F : ↥(disk N) → E N} {a : ℝ}

lemma total (V : Varifold (disk N) m) : V.weight univ = V.ballMass 0 1 := by
  rw [ballMass, ambientWeight, Measure.map_apply measurable_subtype_coe measurableSet_ball]
  congr 1
  exact (eq_univ_of_forall fun x => x.property).symm

lemma wt (h : V.UnitScale P F a) : V.weight univ ≤ ω m + ENNReal.ofReal a :=
  (total V).le.trans h.2.2.2.2.2.2.1

lemma bound (h : V.UnitScale P F a) : ∀ᵐ x ∂V.weight, ‖F x‖ ≤ a := by
  have hb := h.2.2.2.2.2.2.2.1
  rw [curvatureBound,eLpNorm_exponent_top h.2.2.2.2.2.1.1.1.aestronglyMeasurable] at hb
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := V.weight)] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff h.2.2.1).mp (by rw [ofReal_norm]; exact hx.trans hb)

lemma lowerMass (h : V.UnitScale P F a) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (Real.exp (-(a*r))) * ω m * ENNReal.ofReal r ^ m ≤ V.ballMass 0 r := by
  obtain ⟨x,hx,h0⟩ := h.2.2.2.2.1
  obtain ⟨hi,ν,hν,hF⟩ := h.2.2.2.2.2.1.1
  let lam : LocalVectorMeasure (disk N) (E N) := ⟨fun W => -ν.val W,
    fun W => by simpa [VectorMeasure.variation_neg] using ν.property.1 W,
    fun W Z hw => by rw [VectorMeasure.restrict_neg, ν.property.2 W Z hw]⟩
  rw [← h0]
  refine ballMass_lower_of_integral V h.1 h.2.2.2.1 x hx r a hr
    (by rw [h0]; exact ball_subset_ball hr') lam ?_ F ?_ hi.aestronglyMeasurable.restrict
      (ae_restrict_of_ae (bound h))
  · intro X W hs
    simp [lam, VectorMeasure.integral_neg_vectorMeasure,hν X W hs]
  · intro W s hs _ hw
    simp [lam,hF W s hs,inter_eq_left.mpr hw]

open private compactField from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_WEAK

lemma variationBound (h : V.UnitScale P F a) (X : VariationTest (disk N))
    {C : ℝ} (hc : ∀ x, ‖X.val x‖ ≤ C) :
    ‖V.firstVariation X‖ₑ ≤ ENNReal.ofReal C * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ₑ *
      (ENNReal.ofReal a * (ω m + ENNReal.ofReal a)) := by
  have := V.property.1.locallyCompactSpace
  obtain ⟨s,hs,hsub,hk⟩ := exists_isOpen_superset_and_isCompact_closure (compactField X)
  let W : RCOpen (disk N) := ⟨s,hs,hk⟩
  obtain ⟨hi,ν,hν,hF⟩ := h.2.2.2.2.2.1.1
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure V.weight := ⟨(wt h).trans_lt (ENNReal.add_lt_top.mpr
    ⟨hw.lt_top,ENNReal.ofReal_lt_top⟩)⟩
  have hint := (Integrable.of_bound hi.aestronglyMeasurable a (bound h)).integrableOn (s := s)
  have he : ν.val W = -((V.weight.restrict s).withDensityᵥ F) := by
    ext1 t ht
    rw [hF W t ht,neg_apply,withDensityᵥ_apply hint ht,Measure.restrict_restrict ht]
  rw [hν X W hsub]
  refine (VectorMeasure.enorm_integral_le_of_enorm_le_const (C := ENNReal.ofReal C)
    (ae_of_all _ fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc _))).trans ?_
  apply mul_le_mul_right
  rw [he, VectorMeasure.variation_neg,Measure.variation_withDensityᵥ hint,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal a) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (bound h)] with x hx
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_mul_right ((measure_mono (subset_univ _)).trans (wt h)) _

variable {v : ℕ → Varifold (disk N) m} {H : ℕ → ↥(disk N) → E N} {e : ℕ → ℝ}
  (he : Tendsto e atTop (𝓝 0)) (h : ∀ i, (v i).UnitScale P (H i) (e i))
  (hv : WeaklyConverges atTop v V)
include he h hv

lemma stationary : V.Stationary := by
  intro X
  obtain ⟨C,hC⟩ := X.property.2.1.exists_bound_of_continuous X.property.1.continuous
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  have ha := ENNReal.tendsto_ofReal he
  rw [ENNReal.ofReal_zero] at ha
  have hb := ENNReal.Tendsto.mul ha (Or.inr (by simpa using hw : ω m + 0 ≠ ∞))
    (tendsto_const_nhds.add ha) (.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hb
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C *
    ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ₑ) hb
    (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top))
  rw [mul_zero] at ht
  apply tendsto_nhds_unique (firstVariation_tendsto hv X)
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => variationBound (h i) X hC)

lemma total_le : V.weight univ ≤ ω m := by
  have ht := tendsto_const_nhds (x := ω m) |>.add (ENNReal.tendsto_ofReal he)
  rw [ENNReal.ofReal_zero,add_zero] at ht
  refine ((WeightPortmanteau.fixed v V hv).2.1 univ isOpen_univ).trans ?_
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun i => wt (h i))

lemma mass_ge {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ω m * ENNReal.ofReal r ^ m ≤ V.ballMass 0 r := by
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  apply le_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio r) (a := r))))) (.inr hw))
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  let K := (Subtype.val : disk N → E N) ⁻¹' closedBall 0 s
  have hk : IsCompact K := by
    unfold K
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact isCompact_closedBall _ _
    rw [Subtype.range_val]; exact closedBall_subset_ball (hs.2.trans_le hr')
  have ht := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
    (he.mul_const s).neg.rexp) (.inr hw))
    (.inr (ENNReal.pow_ne_top (n := m) (ENNReal.ofReal_ne_top (r := s))))
  simp only [zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] at ht
  refine le_trans ?_ (show V.weight K ≤ V.ballMass 0 r by
    rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact measure_mono (preimage_mono (closedBall_subset_ball hs.2)))
  refine le_trans ?_ ((WeightPortmanteau.fixed v V hv).2.2.1 K hk)
  rw [id_eq,← ht.limsup_eq]
  refine limsup_le_limsup ?_
  refine Eventually.of_forall fun i => (lowerMass (h i) hs.1 (hs.2.le.trans hr')).trans ?_
  rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball]
  exact measure_mono (preimage_mono ball_subset_closedBall)

omit he h hv in
def zeroVar (N : ℕ) : LocalVectorMeasure (disk N) (E N) :=
  ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩

lemma negative : V.HasNegativeFirstVariation (zeroVar N) := by
  intro X W _
  simp [stationary he h hv X,zeroVar,VectorMeasure.integral_zero_vectorMeasure]

omit he h hv in
lemma adm (hm : 1 ≤ m) {R : ℝ} (hr : 0 < R) (hr' : R < 1) :
    V.admissibleRadius 0 R :=
  ⟨hm,mem_ball_self one_pos,hr,closedBall_subset_ball hr'⟩

lemma ratio {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    V.massRatio 0 r = ω m := by
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  have fin (s : ℝ) (hs : 0 < s) : V.massRatio 0 s ≠ ∞ :=
    (ENNReal.div_lt_top (ne_top_of_le_ne_top hw
      (show V.ballMass 0 s ≤ ω m by
        rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball]
        exact (measure_mono (subset_univ _)).trans (total_le he h hv)))
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne')).ne
  apply le_antisymm
  · have ht := ENNReal.Tendsto.pow (n := m) (ENNReal.tendsto_ofReal
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (a := 1))))
    simp only [ENNReal.ofReal_one,one_pow] at ht
    have hu := ENNReal.Tendsto.div (tendsto_const_nhds (x := ω m)) (.inr one_ne_zero) ht (.inr hw)
    rw [div_one] at hu
    apply ge_of_tendsto hu
    filter_upwards [Ioo_mem_nhdsLT hr'] with s hs
    obtain ⟨R,hR,hR'⟩ := exists_between hs.2
    have hm := radial_exponential V 0 R (adm (h 0).1 (hr.trans (hs.1.trans hR)) hR')
      (zeroVar N) (negative he h hv) 0 (by
        intro t _
        simp [zeroVar,LocalVectorMeasure.variation])
      (show r ∈ Ioo 0 R from ⟨hr,hs.1.trans hR⟩) ⟨hr.trans hs.1,hR⟩ hs.1.le
    simp only [zero_mul,Real.exp_zero,one_mul] at hm
    refine ((ENNReal.toReal_le_toReal (fin r hr) (fin s (hr.trans hs.1))).mp hm).trans ?_
    apply ENNReal.div_le_div_right
    rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact (measure_mono (subset_univ _)).trans (total_le he h hv)
  · exact (ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr (mass_ge he h hv hr hr'.le)

open private WeightPortmanteau.lower from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
lemma direction {z : GrassmannBundle (disk N) m} (hz : z ∈ V.val.support) : z.2 = P := by
  have := compactPlanes N m
  have := V.property.1.locallyCompactSpace
  have := V.property.2.2.2.1
  let g := fun y : GrassmannBundle (disk N) m => projectionGapSq y.2 P
  have hg : Continuous g := (continuous_projectionGapSq P).comp continuous_snd
  have hn : g z ≤ 0 := by
    by_contra! hp
    obtain ⟨b,hb,hbz⟩ := exists_between hp
    let O := {y | b < g y}
    have ho : IsOpen O := isOpen_lt continuous_const hg
    have hl := WeightPortmanteau.lower (v := fun i => (v i).val) (fun K hk =>
      Eventually.of_forall fun i => by
        have := (v i).property.2.2.2.1
        exact hk.measure_lt_top) hv ho (fun _ => O) (fun _ _ hs => Eventually.of_forall fun _ => hs)
    have ht := ENNReal.Tendsto.div (ENNReal.tendsto_ofReal he)
      (.inr (ENNReal.ofReal_pos.mpr hb).ne') tendsto_const_nhds (.inl ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_zero,ENNReal.zero_div] at ht
    apply ((Measure.mem_support_iff_forall _).mp hz O (ho.mem_nhds hbz)).not_ge
    refine hl.trans ?_
    rw [← ht.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
    have hu := (h i).2.2.2.2.2.2.2.2
    rw [tilt,(show {y : GrassmannBundle (ball (0 : E N) 1) m | y.1.val ∈ ball 0 1} = univ from eq_univ_of_forall (fun y : GrassmannBundle (disk N) m => y.1.property)),
      Measure.restrict_univ,ENNReal.ofReal_one,one_pow,div_one] at hu
    refine le_trans (measure_mono (t := {y | ENNReal.ofReal b ≤ ENNReal.ofReal (g y)})
      (fun y hy => ENNReal.ofReal_le_ofReal (le_of_lt hy))) ?_
    exact (meas_ge_le_lintegral_div hg.measurable.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hu _)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  suffices z.2.val.toLinearMap = P.val.toLinearMap by
    exact fun x => LinearMap.congr_fun this x
  apply (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext
  intro i
  have hi := (Finset.single_le_sum (f := fun j => ‖(z.2.val - P.val)
    (EuclideanSpace.basisFun (Fin N) ℝ j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))))

open private Varifold.defectInt from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
lemma radial {z : GrassmannBundle (disk N) m} (hz : z ∈ V.val.support) :
    perpProj z.2 (z.1.val - 0) = 0 := by
  by_cases h0 : z.1.val - 0 = 0
  · rw [h0,map_zero]
  let d := fun y : GrassmannBundle (disk N) m => ‖y.1.val - 0‖
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨s,hs,hsz⟩ := exists_between (show 0 < d z from norm_pos_iff.mpr h0)
  obtain ⟨r,hzr,hr⟩ := exists_between (show d z < 1 by
    rw [show d z = dist z.1.val 0 from (dist_eq_norm _ _).symm]; exact z.1.property)
  obtain ⟨R,hR,hR'⟩ := exists_between hr
  have hsr := hsz.trans hzr
  have had : V.admissibleRadius 0 R := adm (h 0).1 (hs.trans (hsr.trans hR)) hR'
  have eq := radial_identity V 0 R had (zeroVar N) (negative he h hv)
    (V.radialDomain 0 had) (Subset.refl _) s r hs hsr hR
  rw [ratio he h hv (hs.trans hsr) hr, ratio he h hv hs (hsr.trans hr)] at eq
  simp only [sub_self,radialMoment,zeroVar,VectorMeasure.integral_zero_vectorMeasure,
    zero_div,integral_zero,add_zero] at eq
  let A := d ⁻¹' Ico s r
  let f := fun y : GrassmannBundle (disk N) m =>
    ‖perpProj y.2 (y.1.val - 0)‖ ^ 2 / d y ^ (m+2)
  have hi : IntegrableOn f A V.val := by
    have hi' := Varifold.defectInt V 0 had hs hR (fun _ => 1) continuous_const
    refine (hi'.mono_set (show A ⊆ _ from preimage_mono Ico_subset_Icc_self)).congr_fun
      (fun y _ => ?_) (hd.measurable measurableSet_Ico)
    unfold f d radialDefect
    rw [pow_add]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hf := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun y => show 0 ≤ f y from div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
    hi).mp eq.symm
  have hz' : z ∈ (V.val.restrict A).support :=
    Measure.interior_inter_support ⟨mem_interior_iff_mem_nhds.mpr
      (hd.continuousAt (Ico_mem_nhds hsz hzr)),hz⟩
  refine Measure.support_subset_of_isClosed (t :=
    {y : GrassmannBundle (disk N) m | perpProj y.2 (y.1.val - 0) = 0})
    (isClosed_eq (by unfold perpProj; fun_prop) continuous_const) ?_ hz'
  filter_upwards [hf,ae_restrict_mem (hd.measurable (measurableSet_Ico (a := s) (b := r)))]
    with y hy hy'
  change _ / d y ^ (m+2) = (0 : ℝ) at hy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hy).resolve_right
    (pow_ne_zero _ (hs.trans_le hy'.1).ne')))

lemma onPlane : V.M ⊆ {x | x.val - 0 ∈ planeSubspace P} := by
  have := compactPlanes N m
  apply Measure.support_subset_of_isClosed
  · exact (planeSubspace P).closed_of_finiteDimensional.preimage
      (continuous_subtype_val.sub continuous_const)
  rw [weight,mem_ae_iff,Measure.map_apply measurable_fst]
  · apply ae_iff.mp
    filter_upwards [V.val.support_mem_ae] with z hz
    have hr := radial he h hv hz
    rw [direction he h hv hz,perpProj,sub_apply,
      one_apply_eq_self] at hr
    exact ⟨_,(sub_eq_zero.mp hr).symm⟩
  · exact ((planeSubspace P).closed_of_finiteDimensional.preimage
      (continuous_subtype_val.sub continuous_const)).measurableSet.compl

omit he h hv in
lemma planeMass (P : G N m) :
    unitPlaneVarifold (disk N) 0 P univ = ω m := by
  obtain ⟨B⟩ := plane_frame P
  let L := (planeSubspace P).subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  have eq : disk N ∩ {x | x - 0 ∈ planeSubspace P} =
      L.toAffineIsometry '' ball (0 : E m) 1 := by
    ext x
    simp only [disk,mem_inter_iff,mem_ofPred_eq,sub_zero,mem_ball,dist_zero_right,mem_image]
    constructor
    · rintro ⟨hx,hp⟩
      let y : planeSubspace P := ⟨x,hp⟩
      exact ⟨B.repr y,by rw [B.repr.norm_map]; exact hx,by
        change (B.repr.symm (B.repr y)).val = x
        rw [B.repr.symm_apply_apply]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show ‖L y‖ < 1 by rwa [L.norm_map], (B.repr.symm y).property⟩
  rw [unitPlaneVarifold,Measure.map_apply (show Measurable (fun x : disk N => (x,P)) from measurable_id.prodMk measurable_const)
    MeasurableSet.univ,preimage_univ,(MeasurableEmbedding.subtype_coe
    (show MeasurableSet (disk N) from measurableSet_ball)).comap_apply,
    image_univ,Subtype.range_val,Measure.restrict_apply (show MeasurableSet (disk N) from measurableSet_ball),
    eq,H_affineIsometry_image,lebesgueVolume_apply]
  try rfl

lemma identify : V.val = unitPlaneVarifold (disk N) 0 P := by
  obtain ⟨c,_,hc⟩ := stationaryPlane V 0 P (.inr ⟨0,1,rfl⟩)
    (stationary he h hv) (onPlane he h hv)
  have hm : V.weight univ = ω m := by
    refine le_antisymm (total_le he h hv) ?_
    rw [total]
    simpa using mass_ge he h hv zero_lt_one le_rfl
  rw [weight,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,hc,
    Measure.smul_apply,smul_eq_mul,planeMass] at hm
  have ho : ω m ≠ 0 := (measure_ball_pos volume (0 : E m) one_pos).ne'
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  have hc' : ENNReal.ofReal c = 1 :=
    (ENNReal.mul_left_inj ho hw).mp (hm.trans (one_mul _).symm)
  rw [hc,hc',one_smul]

end PlaneLimit

open PlaneLimit
theorem planeLimit : PlaneLimitSpec.planeLimit := by
  intro N m P v H e he h f
  obtain ⟨C,hC⟩ := he.bddAbove_range
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ,V,hφ,hv,_⟩ := Varifold.weakCompactness (h 0).1 (h 0).2.1.le isOpen_ball
    (v ∘ ns) (by
      intro K _
      refine lt_of_le_of_lt (b := ω m + ENNReal.ofReal C) (iSup_le fun i =>
        (measure_mono (subset_univ K)).trans ((wt (h (ns i))).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hC (mem_range_self _)))))) ?_
      exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,ENNReal.ofReal_lt_top⟩)
  have hi := identify (he.comp (hns.comp hφ.tendsto_atTop)) (fun i => h (ns (φ i))) hv
  refine ⟨φ,?_⟩
  rw [← hi]
  exact (WeightPortmanteau.fixed _ V hv).1 f
end A056
