import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SurfaceCoareaChart
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LevelTangent

noncomputable section
open MeasureTheory Filter Metric Set Function
open scoped Topology NNReal ENNReal
namespace A056.SurfaceCoareaChart
open ChartDifferential SurfaceArea
variable {m n q d : ℕ} {A S : Set (E m)} {p : E m → E n} {F : E m → E q}
  {f : E n → E q} {T : E n → G n m} {D : E n → E n →L[ℝ] E q}
  {g : E n → ℝ≥0∞} {L M K : ℝ≥0}

def J (T : E n → G n m) (D : E n → E n →L[ℝ] E q) (x : E n) :=
  ENNReal.ofReal (rowJacobian ((D x).comp (planeSubspace (T x)).subtypeL))

lemma measJ (ht : Measurable T) (hd : Measurable D) : Measurable (J T D) := by
  have hc : Continuous (fun z : (E n →L[ℝ] E q) × (E n →L[ℝ] E n) =>
      Real.sqrt (z.1.comp (z.2.comp (ContinuousLinearMap.adjoint z.1))).det) :=
    Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
      (continuous_fst.clm_comp (continuous_snd.clm_comp
        (ContinuousLinearMap.adjoint.continuous.comp continuous_fst))))
  convert (hc.measurable.comp (hd.prodMk (measurable_subtype_coe.comp ht))).ennreal_ofReal using 1
  funext x
  let P := planeSubspace (T x)
  change ENNReal.ofReal (Real.sqrt ((D x ∘L P.subtypeL).comp
    (ContinuousLinearMap.adjoint (D x ∘L P.subtypeL))).det) =
    ENNReal.ofReal (Real.sqrt ((D x).comp ((T x).val.comp (ContinuousLinearMap.adjoint (D x)))).det)
  rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL, plane_projection]
  rfl

lemma block (B : E m →L[ℝ] E n) (C : E n →L[ℝ] E q) (P : G n m)
    (hi : Injective B) (he : B.range = planeSubspace P) :
    rowJacobian (C.comp (planeSubspace P).subtypeL) * columnJacobian B =
    rowJacobian (C.comp B) * columnJacobian (B.comp (C.comp B).ker.subtypeL) := by
  rw [← he]
  let e := (LinearEquiv.ofInjective B.toLinearMap hi).toContinuousLinearEquiv
  let c := C.comp B.range.subtypeL
  by_cases h : Surjective c
  · have b := (TangentialGram.coarea e c h).2.2
    have h1 : columnJacobian e.toContinuousLinearMap = columnJacobian B := by
      rw [GramVolumes.column_eq, GramVolumes.column_eq]
      exact LinearMap.normDet_codRestrict (p := B.range) (f := B.toLinearMap)
        (fun x => ⟨x,rfl⟩)
    have h2 (U : Submodule ℝ (E m)) :
        columnJacobian (e.toContinuousLinearMap.comp U.subtypeL) =
        columnJacobian (B.comp U.subtypeL) := by
      rw [GramVolumes.column_eq, GramVolumes.column_eq]
      exact LinearMap.normDet_codRestrict (p := B.range) (f := (B.comp U.subtypeL).toLinearMap)
        (fun x => ⟨x,rfl⟩)
    rw [h1,h2] at b
    exact b
  · obtain ⟨h1,h2⟩ := (TangentialGram.rankLoss e c).2 h
    change rowJacobian c * _ = rowJacobian (c.comp e.toContinuousLinearMap) * _
    rw [h1,h2,zero_mul,zero_mul]

lemma positiveRow (B : E m →L[ℝ] E q) (h : Surjective B) :
    ENNReal.ofReal (rowJacobian B) ≠ 0 := by
  apply (ENNReal.ofReal_pos.mpr _).ne'
  refine lt_of_le_of_ne (rowJacobian_nonneg _) ?_
  rw [GramVolumes.row_eq]
  intro e
  apply LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp e.symm
  rw [← LinearMap.orthogonal_range, LinearMap.range_eq_top.mpr h, Submodule.top_orthogonal_eq_bot]

lemma localLip (hp : LipschitzWith L p) : LocallyLipschitzOn univ p :=
  fun _ _ => ⟨L,univ,self_mem_nhdsWithin,hp.lipschitzOnWith⟩

lemma transfer (hq : 1 ≤ q) (hqm : q ≤ m) (hf : LipschitzWith K F)
    {P : E m → Prop} (h : ∀ᵐ a ∂volume, P a) :
    ∀ᵐ y ∂euclideanVolume q, ∀ᵐ a ∂(H (↑(m-q) : ℝ)).restrict (fiber univ F y), P a := by
  let N := toMeasurable volume {a | ¬ P a}
  have hn : MeasurableSet N := measurableSet_toMeasurable _ _
  have hz : volume N = 0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  let w := N.indicator (fun _ => (1 : ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator hn
  have e := coarea_lintegral hq hqm isOpen_univ (localLip hf) hw.aemeasurable
  have hm := ((coarea hq hqm isOpen_univ (localLip hf)).1 w hw.aemeasurable).2.1
  simp only [w, ← indicator_mul_left, Measure.restrict_univ, lintegral_indicator hn,
    euclideanVolume, Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure] at e
  filter_upwards [(lintegral_eq_zero_iff' hm).mp e.symm] with y hy
  change (∫⁻ a in fiber univ F y, w a ∂H (↑(m-q) : ℝ)) = 0 at hy
  unfold w at hy
  rw [lintegral_indicator hn, setLIntegral_one] at hy
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable volume _) hy)

lemma pushH (hp : LipschitzWith L p) {P : E n → Prop}
    (hs : NullMeasurableSet S (H d))
    (him : NullMeasurableSet (p '' S) (H d))
    (h : ∀ᵐ a ∂(H d).restrict S, P (p a)) :
    ∀ᵐ x ∂(H d).restrict (p '' S), P x := by
  have hz : H d {a ∈ S | ¬ P (p a)} = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff'₀ hs).mp h))
    exact fun a ha k => ha.2 (k ha.1)
  apply ae_iff.mpr
  rw [Measure.restrict_apply₀' him]
  apply measure_mono_null _ (nullImage (localLip hp) (subset_univ _) hz)
  rintro _ ⟨hn,a,ha,rfl⟩
  exact ⟨a,⟨ha,hn⟩,rfl⟩

lemma areaOn (hd : 1 ≤ d) (hm : d ≤ m) (hn : d ≤ n)
    (hp : LipschitzWith L p) (hi : InjOn p S)
    (hs : NullMeasurableSet S (H d)) (hr : CountablyRectifiable d S)
    (hl : IsLocallyFiniteMeasure ((H d).restrict S))
    (him : NullMeasurableSet (p '' S) (H d))
    {U : E m → G m d} {B : E m → E m →L[ℝ] E n}
    (hc : SurfaceAreaSpec.onCharts S p U B)
    (hg : AEMeasurable (g ∘ p) ((H d).restrict S)) :
    (∫⁻ a in S, g (p a) * SurfaceAreaSpec.jac U B a ∂H d) =
      ∫⁻ x in p '' S, g x ∂H d := by
  have e : weightedMultiplicity S p (g ∘ p) = (p '' S).indicator g := by
    funext x
    rw [Area.weighted_tsum]
    simp only [comp_apply]
    rw [← tsum_image g (hi.mono (show fiber S p x ⊆ S from fun _ h => h.1))]
    by_cases h : x ∈ p '' S
    · rw [indicator_of_mem h, show p '' fiber S p x = {x} by
            ext z
            exact ⟨by rintro ⟨a,ha,rfl⟩; exact ha.2, by
              rintro rfl; obtain ⟨a,ha,rfl⟩ := h; exact ⟨a,⟨ha,rfl⟩,rfl⟩⟩]
      simp
    · rw [indicator_of_notMem h, show p '' fiber S p x = ∅ by
            apply eq_empty_of_forall_notMem
            rintro _ ⟨a,ha,_⟩; exact h ⟨a,ha.1,ha.2⟩]
      simp
  have eq := ((area hd hm hn hs hr hl isOpen_univ (subset_univ _) (localLip hp) hc).2 hg).2
  rw [e,lintegral_indicator₀ him] at eq
  exact eq

lemma isolated {R : Set (E n)} [IsLocallyFiniteMeasure ((H 0).restrict R)]
    {x : E n} (hx : x ∈ R) : HasApproxTangent R x (HasApproxTangent.zeroPlane n) := by
  have h : (H 0).restrict R (ball x 1) < ∞ := isBounded_ball.measure_lt_top
  rw [Measure.restrict_apply measurableSet_ball,H_zero,Measure.count_apply_lt_top] at h
  have hn := (h.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
    (show x ∈ ((ball x 1 ∩ R) \ {x})ᶜ by simp)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds x one_pos) hn)
  apply hasApproxTangent_isolated hr
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hx,mem_ball_self hr⟩)
  intro z hz
  by_contra he
  exact (hs hz.2).2 ⟨⟨(hs hz.2).1,hz.1⟩,he⟩

lemma countArea (hi : InjOn p S) (hs : NullMeasurableSet S (H 0))
    (him : NullMeasurableSet (p '' S) (H 0)) (g : E n → ℝ≥0∞) :
    (∫⁻ a in S, g (p a) ∂H 0) = ∫⁻ x in p '' S, g x ∂H 0 := by
  rw [← lintegral_indicator₀ hs,← lintegral_indicator₀ him,H_zero,H_zero,
    lintegral_count,lintegral_count,← tsum_subtype,← tsum_subtype,tsum_image g hi]

set_option maxHeartbeats 800000 in
lemma fiberArea {R : Set (E m)} (hm : d ≤ m) (hn : d ≤ n)
    (hp : LipschitzWith L p) (hs : NullMeasurableSet S (H d))
    (hr : CountablyRectifiable d S) (hl : IsLocallyFiniteMeasure ((H d).restrict S))
    (sub : R ⊆ S) (hR : NullMeasurableSet R (H d))
    (hb : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ M * dist (p x) (p y))
    (hg : AEMeasurable (g ∘ p) ((H d).restrict R))
    {w : E m → ℝ≥0∞} {V : E n → Submodule ℝ (E n)}
    (good : ∀ᵐ a ∂(H d).restrict R, DifferentiableAt ℝ p a ∧
      ∀ P : G m d, HasApproxTangent S a P →
        w a = g (p a) * ENNReal.ofReal (columnJacobian
          ((fderiv ℝ p a).comp (planeSubspace P).subtypeL)) ∧
        (planeSubspace P).map (fderiv ℝ p a).toLinearMap = V (p a))
    (ex : ∀ᵐ a ∂(H d).restrict R, ∃ P : G m d, HasApproxTangent S a P) :
    (∫⁻ a in R, w a ∂H d) = (∫⁻ x in p '' R, g x ∂H d) ∧
    NullMeasurableSet (p '' R) (H d) ∧ CountablyRectifiable d (p '' R) ∧
    IsLocallyFiniteMeasure ((H d).restrict (p '' R)) ∧
    ∀ᵐ x ∂(H d).restrict (p '' R), ∃ Q : G n d, HasApproxTangent (p '' R) x Q ∧
      planeSubspace Q = V x := by
  have him := imageMeas hp.lipschitzOnWith hb hR
  have fin := imageFinite hp.lipschitzOnWith hb sub (m := d)
  refine ⟨?_,him,imageRect hp.lipschitzOnWith sub hr,fin,?_⟩ <;>
    by_cases hd : d = 0
  · subst d
    simp only [Nat.cast_zero] at *
    refine Eq.trans ?_ (countArea (invLip hb).1.injOn hR him g)
    apply lintegral_congr_ae
    filter_upwards [good,ex] with a h he
    obtain ⟨P,hP⟩ := he
    have : Subsingleton (planeSubspace P) := by
      rw [show planeSubspace P = ⊥ from Submodule.finrank_eq_zero.mp P.property.2]
      infer_instance
    simpa using (h.2 P hP).1
  · have hd' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    obtain ⟨U,B,_,_,ht,hc⟩ := chartDifferential hd' hm hs hr hl isOpen_univ
      (subset_univ _) (localLip hp)
    have rect : CountablyRectifiable d R := by
      obtain ⟨A,r,h,hz⟩ := hr
      exact ⟨A,r,h,measure_mono_null (sdiff_subset_sdiff_left sub) hz⟩
    have hc' : SurfaceAreaSpec.onCharts R p U B :=
      fun h h' b => hc (h.mono_right sub) h' b
    refine Eq.trans ?_ (areaOn hd' hm hn hp (invLip hb).1.injOn hR rect
      (Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono_set _ sub)) him hc' hg)
    apply lintegral_congr_ae
    filter_upwards [good,ae_restrict_of_ae_restrict_of_subset sub ht] with a h t
    have eq : (B a).comp (planeSubspace (U a)).subtypeL =
        (fderiv ℝ p a).comp (planeSubspace (U a)).subtypeL := by
      rw [t.2.2.2 h.1,plane_projection]
      ext x : 1
      exact congrArg (fderiv ℝ p a) (Submodule.starProjection_eq_self_iff.mpr x.property)
    unfold SurfaceAreaSpec.jac
    rw [eq]
    exact (h.2 _ t.1).1
  · subst d
    apply pushH (d := 0) hp hR him
    simp only [Nat.cast_zero] at *
    filter_upwards [good,ex,ae_restrict_mem₀ hR] with a h he ha
    obtain ⟨P,hP⟩ := he
    refine ⟨_,isolated (mem_image_of_mem p ha),?_⟩
    rw [← (h.2 P hP).2,show planeSubspace P = ⊥ from Submodule.finrank_eq_zero.mp P.property.2,
      Submodule.map_bot]
    exact Submodule.finrank_eq_zero.mp (HasApproxTangent.zeroPlane n).property.2
  · have hd' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    obtain ⟨U,B,_,_,ht,hc⟩ := chartDifferential hd' hm hs hr hl isOpen_univ
      (subset_univ _) (localLip hp)
    apply pushH (d := d) hp hR him
    filter_upwards [good,ae_restrict_of_ae_restrict_of_subset sub ht,
      imageTangent hd' hm hn hr hl hc sub hR hp.lipschitzOnWith hb] with a h t hi
    obtain ⟨Q,hQ,e⟩ := hi
    refine ⟨Q,hQ,e.trans ?_⟩
    rw [← (h.2 _ t.1).2,t.2.2.2 h.1,plane_projection]
    ext x
    simp only [Submodule.mem_map]
    exact exists_congr fun y => and_congr_right fun hy => by
      simp only [ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,
        Submodule.starProjection_eq_self_iff.mpr hy]

def weight (p : E m → E n) (F : E m → E q) (T : E n → G n m)
    (D : E n → E n →L[ℝ] E q) (g : E n → ℝ≥0∞) (a : E m) :=
  g (p a) * J T D (p a) * columnJacobianAtENNReal p a / rowJacobianAtENNReal F a

lemma factor {a : E m} (hp : DifferentiableAt ℝ p a) (hf : DifferentiableAt ℝ F a)
    (hi : Injective (fderiv ℝ p a)) (he : (fderiv ℝ p a).range = planeSubspace (T (p a)))
    (hc : (D (p a)).comp (fderiv ℝ p a) = fderiv ℝ F a) (g : E n → ℝ≥0∞) :
    g (p a) * J T D (p a) * columnJacobianAtENNReal p a =
      g (p a) * ENNReal.ofReal (columnJacobian
        ((fderiv ℝ p a).comp (fderiv ℝ F a).ker.subtypeL)) * rowJacobianAtENNReal F a := by
  have e := block _ (D (p a)) _ hi he
  rw [hc,mul_comm (rowJacobian (fderiv ℝ F a))] at e
  simp only [J,columnJacobianAtENNReal,columnJacobianAt,ite_eq_left hp,
    rowJacobianAtENNReal,rowJacobianAt,ite_eq_left hf,mul_assoc]
  rw [← ENNReal.ofReal_mul (rowJacobian_nonneg _),← ENNReal.ofReal_mul
    (columnJacobian_nonneg _),e]

lemma chartIntegral (hm : 1 ≤ m) (hn : m ≤ n) (hp : LipschitzWith L p)
    (ha : NullMeasurableSet A volume) (hi : InjOn p A)
    (hg : AEMeasurable (g ∘ p) (volume.restrict A)) :
    (∫⁻ x in p '' A, g x ∂H m) = ∫⁻ a in A, g (p a) * columnJacobianAtENNReal p a := by
  obtain ⟨B,hs,hb,he⟩ := ha.exists_measurable_subset_ae_eq
  have ei : p '' B =ᵐ[H m] p '' A := by
    apply ae_eq_set.mpr
    refine ⟨by rw [sdiff_eq_empty.mpr (image_mono hs),measure_empty],?_⟩
    · have hz : H (↑m : ℝ) (A \ B) = 0 := by
        rw [H_eq_euclideanVolume]
        exact (ae_eq_set.mp he).2
      exact measure_mono_null (subset_image_sdiff _ _ _) (nullImage (localLip hp) (subset_univ _) hz)
  rw [← Measure.restrict_congr_set ei,← Measure.restrict_congr_set he]
  exact (chartArea hm hn hp hb (hi.mono hs)
    (hb.image_of_continuousOn_injOn hp.continuous.continuousOn (hi.mono hs))
    (hg.mono_set hs)).2.symm

def Good (p : E m → E n) (F : E m → E q) (T : E n → G n m)
    (D : E n → E n →L[ℝ] E q) (a : E m) : Prop :=
  DifferentiableAt ℝ p a ∧ DifferentiableAt ℝ F a ∧ Injective (fderiv ℝ p a) ∧
  (fderiv ℝ p a).range = planeSubspace (T (p a)) ∧
  (D (p a)).comp (fderiv ℝ p a) = fderiv ℝ F a

lemma kernelImage {B : E m →L[ℝ] E n} {C : E n →L[ℝ] E q} :
    (C.comp B).ker.map B.toLinearMap = B.range ⊓ C.ker := by
  ext x
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨⟨a,rfl⟩,h⟩
  · rintro ⟨⟨a,rfl⟩,h⟩
    exact ⟨a,h,rfl⟩

set_option maxHeartbeats 800000 in
lemma slices (hq : 1 ≤ q) (hqm : q ≤ m) (hn : m ≤ n)
    (ha : NullMeasurableSet A volume) (hp : LipschitzWith L p)
    (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y))
    (hf : LipschitzWith K F) (he : EqOn F (f ∘ p) A)
    (hg : AEMeasurable (g ∘ p) (volume.restrict A))
    (good : ∀ᵐ a ∂volume, a ∈ A → Good p F T D a) :
    ∀ᵐ y ∂euclideanVolume q, let d := m-q
      let R := fiber (p '' A) f y
      sliceLIntegral d univ F (A.indicator (weight p F T D g)) y =
        sliceLIntegral d (p '' A) f g y ∧
      NullMeasurableSet R (H d) ∧ CountablyRectifiable d R ∧
      IsLocallyFiniteMeasure ((H d).restrict R) ∧
      ∀ᵐ x ∂(H d).restrict R, ∃ P : G n d, HasApproxTangent R x P ∧
        planeSubspace P = planeSubspace (T x) ⊓ (D x).ker := by
  obtain ⟨B,hB,hAB⟩ := ha
  have ha' : NullMeasurableSet A volume := ⟨B,hB,hAB⟩
  have hw := (aemeasurable_indicator_iff₀ ha').mpr hg
  have hmeas := ((coarea hq hqm isOpen_univ (localLip hf)).1 _
    (hw.restrict.mono_ac (withDensity_absolutelyContinuous _ _))).1
  filter_upwards [levelTangent hq hqm isOpen_univ (localLip hf),
    transfer hq hqm hf good,transfer hq hqm hf hAB,hmeas] with y lev gd eq mg
  let d := m-q
  let S := fiber univ F y
  have hs : MeasurableSet S := MeasurableSet.univ.inter
    (hf.continuous.measurable (measurableSet_singleton y))
  have haS : NullMeasurableSet A ((H d).restrict S) := ⟨B,hB,eq⟩
  have hr := (nullMeasurableSet_restrict hs.nullMeasurableSet).mp haS
  have sub : A ∩ S ⊆ S := inter_subset_right
  have hi : fiber (p '' A) f y = p '' (A ∩ S) := by
    ext x
    constructor
    · rintro ⟨⟨a,h,rfl⟩,e⟩
      exact ⟨a,⟨h,mem_univ _,(he h).trans e⟩,rfl⟩
    · rintro ⟨a,⟨h,_,e⟩,rfl⟩
      exact ⟨⟨a,h,rfl⟩,(he h).symm.trans e⟩
  obtain ⟨rect,fin,tan⟩ := lev
  have hl : IsLocallyFiniteMeasure ((H d).restrict S) := by
    constructor
    intro x
    obtain ⟨V,hv,h⟩ := fin x (mem_univ x)
    exact ⟨V,hv,by rw [Measure.restrict_apply' hs,inter_comm]; exact h⟩
  have gm := (aemeasurable_indicator_iff₀ haS).mp mg
  rw [Measure.restrict_restrict₀ haS] at gm
  change (∫⁻ a in S, A.indicator (weight p F T D g) a ∂H d) =
    (∫⁻ x in fiber (p '' A) f y, g x ∂H d) ∧ _
  rw [hi,lintegral_indicator₀ haS,Measure.restrict_restrict₀ haS]
  apply fiberArea (Nat.sub_le m q) ((Nat.sub_le m q).trans hn) hp hs.nullMeasurableSet
    rect hl sub hr (fun x hx y hy => hb x hx.1 y hy.1) gm
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset sub gd,
      ae_restrict_of_ae_restrict_of_subset sub tan,ae_restrict_mem₀ hr] with a h t ha
    obtain ⟨dp,df,i,e,c⟩ := h ha.1
    obtain ⟨_,sur,P,hP,hk,hu⟩ := t
    refine ⟨dp,?_⟩
    intro Q hQ
    rw [hu Q hQ,hk]
    constructor
    · unfold weight
      rw [factor dp df i e c,rowJacobianAtENNReal,rowJacobianAt,ite_eq_left df,
        ENNReal.mul_div_cancel_right (positiveRow _ sur) ENNReal.ofReal_ne_top]
    · rw [← c,kernelImage,e]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset sub tan] with a h
    obtain ⟨_,_,P,hP,_⟩ := h
    exact ⟨P,hP⟩

open private A056.Critical.jac_cont from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CriticalImage

lemma measWeight (hp : LipschitzWith L p) (ht : Measurable T) (hd : Measurable D)
    (hg : AEMeasurable (g ∘ p) (volume.restrict A)) :
    AEMeasurable (weight p F T D g) (volume.restrict A) := by
  have hc : Continuous (fun B : E m →L[ℝ] E q => rowJacobian B) := by
    have ha : Continuous (fun B : E m →L[ℝ] E q => B.comp (ContinuousLinearMap.adjoint B)) :=
      continuous_id.clm_comp ContinuousLinearMap.adjoint.continuous
    exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp ha)
  have hr : Measurable (rowJacobianAt F) := by
    exact (hc.measurable.comp (measurable_fderiv ℝ F)).ite
      (measurableSet_of_differentiableAt ℝ F) measurable_const
  have hj : Measurable (columnJacobianAt p) := by
    exact (A056.Critical.jac_cont.measurable.comp (measurable_fderiv ℝ p)).ite
      (measurableSet_of_differentiableAt ℝ p) measurable_const
  exact ((hg.mul ((measJ ht hd).comp hp.continuous.measurable).aemeasurable).mul
    hj.ennreal_ofReal.aemeasurable).div hr.ennreal_ofReal.aemeasurable

set_option maxHeartbeats 800000 in
theorem chart : SurfaceCoareaChartSpec.chart := by
  intro m n q hq hqm hn A r f L M K ha hr low hf T D ht hd hc g hg
  obtain ⟨p,hp,ep,_⟩ := LipschitzExtension.extendVector hr
  have hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y) := by
    intro x hx y hy
    rw [ep hx,ep hy]
    exact low x hx y hy
  rw [← ep.image_eq] at hf hc hg ⊢
  have map : MapsTo p A (p '' A) := mapsTo_image _ _
  obtain ⟨F,hF,eF,_⟩ := LipschitzExtension.extendVector (hf.comp hp.lipschitzOnWith map)
  have good : ∀ᵐ a ∂volume, a ∈ A → Good p F T D a := by
    filter_upwards [hc map hp.lipschitzOnWith hb,hp.ae_differentiableAt,
      hF.ae_differentiableAt] with a h dp df ha
    exact ⟨dp,df,(h ha).2.2 _ _ dp.hasFDerivAt.hasFDerivWithinAt
      (df.hasFDerivAt.hasFDerivWithinAt.congr' eF.symm ha)⟩
  have hi : NullMeasurableSet (p '' A) (H m) :=
    imageMeas hp.lipschitzOnWith hb (by rw [H_eq_euclideanVolume]; exact ha)
  have gp : AEMeasurable (g ∘ p) (volume.restrict A) := by
    apply ((hg.measurable_mk.comp hp.continuous.measurable).aemeasurable).congr
    apply (ae_restrict_iff'₀ ha).mpr
    filter_upwards [pull hb ((ae_restrict_iff'₀ hi).mp hg.ae_eq_mk)] with a h ha'
    exact (h ha' (map ha')).symm
  have hs := slices hq hqm hn ha hp hb hF eF gp good
  have hw := (aemeasurable_indicator_iff₀ ha).mpr (measWeight (F := F) hp ht hd gp)
  have hmeas := ((coarea hq hqm isOpen_univ (localLip hF)).1 _
    (hw.restrict.mono_ac (withDensity_absolutelyContinuous _ _))).2.1
  have eq : sliceLIntegral (↑(m-q) : ℝ) univ F (A.indicator (weight p F T D g))
      =ᵐ[euclideanVolume q] sliceLIntegral (↑(m-q) : ℝ) (p '' A) f g :=
    hs.mono fun _ h => h.1
  refine ⟨hmeas.congr eq,?_,hs.mono fun _ h => h.2⟩
  have hw' := coarea_lintegral hq hqm isOpen_univ (localLip hF) hw.restrict
  simp only [euclideanVolume,Measure.restrict_univ,← indicator_mul_left,
    lintegral_indicator₀ ha] at hw'
  change (∫⁻ x in p '' A, g x * J T D x ∂H m) = _
  rw [← lintegral_congr_ae eq,← hw',chartIntegral (g := fun x => g x * J T D x)
    (hq.trans hqm) hn hp ha (invLip hb).1.injOn
    (gp.mul ((measJ ht hd).comp hp.continuous.measurable).aemeasurable)]
  apply lintegral_congr_ae
  apply (ae_restrict_iff'₀ ha).mpr
  filter_upwards [good] with a h ha'
  obtain ⟨dp,df,i,e,c⟩ := h ha'
  unfold weight
  by_cases hz : rowJacobianAtENNReal F a = 0
  · rw [factor dp df i e c,hz,mul_zero,mul_zero]
  · rw [ENNReal.div_mul_cancel hz ENNReal.ofReal_ne_top]

end A056.SurfaceCoareaChart
