import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.NormalSlice
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothSlice
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzExtension
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff
namespace A056.NormalSlice
variable {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}
open private compactPre cast_support from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
open private polar from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothSlice

theorem measurableMass : NormalSliceSpec.measurableMass := SmoothSlice.measurableMass

private lemma outside (T : Current U m) (h : HasLocallyFiniteMass T)
    {A : Set (E N)} (ha : MeasurableSet A) (α : TestForm U m)
    (hs : Disjoint (tsupport α) A) : restrictCurrent T h A ha α = 0 := by
  refine (CurrentMeasure.restriction_congr h ha (β := 0) ?_).trans (map_zero _)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun hy => Set.disjoint_left.mp hs hy hx)

theorem support : NormalSliceSpec.support := by
  intro N U m K hm T h f hf t x hx
  let y : U := ⟨x,hx.1⟩
  rcases lt_trichotomy (f y) t with hl|he|hg
  · let V : Opens (E N) := ⟨sliceSublevel f t,
      U.isOpen.isOpenMap_subtype_val _ (isOpen_Iio.preimage hf.continuous)⟩
    apply False.elim
    apply hx.2 V ⟨y,hl,rfl⟩
    intro α hα
    have hd : tsupport (boundaryD U m α) ⊆ sliceSublevel f t :=
      (cast_support (sub_add_cancel m 1) α).trans hα
    rw [currentSlice, sub_apply, currentBoundary,
      ContinuousLinearMap.comp_apply, CurrentMeasure.restriction_of_support_subset h.1 _ hd,
      CurrentMeasure.restriction_of_support_subset h.2 _ (show tsupport α ⊆ sliceSublevel f t from hα)]
    exact sub_self _
  · exact ⟨y,he,rfl⟩
  · let V : Opens (E N) := ⟨Subtype.val '' (f ⁻¹' Ioi t),
      U.isOpen.isOpenMap_subtype_val _ (isOpen_Ioi.preimage hf.continuous)⟩
    have dis : Disjoint (V : Set (E N)) (sliceSublevel f t) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
      obtain rfl := Subtype.ext e
      exact lt_asymm (show t < f b from ha) hb
    apply False.elim
    apply hx.2 V ⟨y,hg,rfl⟩
    intro α hα
    have hd : tsupport (boundaryD U m α) ⊆ (V : Set (E N)) :=
      (cast_support (sub_add_cancel m 1) α).trans hα
    rw [currentSlice, sub_apply, currentBoundary,
      ContinuousLinearMap.comp_apply, outside T h.1 _ _ (dis.mono_left hd),
      outside _ h.2 _ _ (dis.mono_left hα),sub_zero]

private lemma zeroMass (U : Opens (E N)) (m : ℤ) (W : Opens (E N)) :
    currentMassOn (0 : Current U m) W = 0 := by simp [currentMassOn]

private lemma boundaryNormal (T : Current U m) (h : IsLocallyNormal T) :
    IsLocallyNormal (currentBoundary T) := by
  refine ⟨h.2,?_⟩
  rw [currentBoundary_square T]
  intro W _ _
  rw [zeroMass]
  exact ENNReal.zero_lt_top

open private vanishes_iff from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
private lemma restrictZero (T : Current U m) (h : HasLocallyFiniteMass T) (hz : T = 0)
    {A : Set (E N)} (ha : MeasurableSet A) : restrictCurrent T h A ha = 0 := by
  obtain ⟨hs,he⟩ := (CurrentMeasure.restriction T h A ha).2
  have hv : currentVanishesOn T U := by intro α _; rw [hz]; rfl
  have hv' : currentVanishesOn (restrictCurrent T h A ha) U := by
    apply (vanishes_iff hs U).mpr
    rw [he]
    exact le_zero_iff.mp ((Measure.restrict_le_self _) |>.trans_eq ((vanishes_iff h U).mp hv))
  exact ContinuousLinearMap.ext fun α => hv' α α.tsupport_subset

theorem boundary : NormalSliceSpec.boundary := by
  intro N U m K hm T h
  refine ⟨boundaryNormal T h,fun f hf t => ?_⟩
  unfold currentSlice
  rw [restrictZero _ _ (currentBoundary_square T), sub_zero]
  have sub (R S : Current U (m-1)) :
      currentBoundary (R-S) = currentBoundary R - currentBoundary S := rfl
  rw [sub, currentBoundary_square _, zero_sub]


private lemma weakRestrict (T : Current U m) (h : HasLocallyFiniteMass T)
    (f : U → ℝ) (hf : LipschitzWith K f) (g : ℕ → U → ℝ)
    (hg : ∀ n, LipschitzWith K (g n)) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    ∀ᵐ t ∂(volume : Measure ℝ), currentWeaklyConverges atTop
      (fun n => restrictCurrent T h (sliceSublevel (g n) t) (sliceSublevel_measurable _ (hg n) t))
      (restrictCurrent T h (sliceSublevel f t) (sliceSublevel_measurable _ hf t)) := by
  obtain ⟨hr,τ,_,ht⟩ := polar T h
  have := U.isOpen.locallyCompactSpace
  have hc := Measure.countable_meas_level_set_pos (μ := currentMeasure T h) hf.continuous.measurable
  filter_upwards [show ∀ᵐ t ∂(volume : Measure ℝ), ¬ 0 < currentMeasure T h {x | f x = t} from ae_iff.mpr (by simpa only [not_not] using hc.measure_zero (volume : Measure ℝ))] with t ht'
  have hz : currentMeasure T h {x | f x = t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht')
  intro α
  obtain ⟨hb,hi,_,ha⟩ := ht α
  simp only [ha,sliceSublevel,preimage_image_eq _ Subtype.val_injective]
  have e (n : ℕ) := integral_indicator (μ := currentMeasure T h) ((hg n).continuous.measurable (measurableSet_Iio (a := t))) (f := fun x : U => τ x (α x))
  simp_rw [← integral_indicator (hf.continuous.measurable measurableSet_Iio), ← e]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hb.indicator ((hg n).continuous.measurable measurableSet_Iio)).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards with x
    exact norm_indicator_le_norm_self _ _
  · filter_upwards [show ∀ᵐ x ∂currentMeasure T h, f x ≠ t from ae_iff.mpr (by simpa using hz)] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne (show f x ≠ t from hx) with hlt|hgt
    · filter_upwards [(hl x).eventually (gt_mem_nhds hlt)] with n hn
      simp [hlt,show g n x < t from hn]
    · filter_upwards [(hl x).eventually (lt_mem_nhds hgt)] with n hn
      simp [hgt.not_gt,not_lt.mpr (show t < g n x from hn).le]

private lemma massLiminf (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (g : ℕ → U → ℝ)
    (hg : ∀ n, LipschitzWith K (g n)) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (W : Opens (E N)) :
    ∀ᵐ t ∂(volume : Measure ℝ), sliceMassOn T h f hf t W ≤
      liminf (fun n => sliceMassOn T h (g n) (hg n) t W) atTop := by
  filter_upwards [weakRestrict T h.1 f hf g hg hl,
    weakRestrict _ h.2 f hf g hg hl] with t ht hb
  unfold sliceMassOn currentMassOn
  refine iSup_le fun α => iSup_le fun hs => iSup_le fun hu => ?_
  have hc : Tendsto (fun n => currentSlice T h (g n) (hg n) t α) atTop
      (𝓝 (currentSlice T h f hf t α)) := (ht (boundaryD U m α)).sub (hb α)
  rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc).liminf_eq]
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun n => le_iSup_of_le α (le_iSup_of_le hs (le_iSup_of_le hu le_rfl))

private lemma approx (f : U → ℝ) (hf : LipschitzWith K f) :
    ∃ F : ℕ → E N → ℝ, (∀ n, ContDiffOn ℝ ∞ (F n) U) ∧
      (∀ n, LipschitzWith K (fun x : U => F n x)) ∧
      (∀ x : U, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ L : Set (E N), IsCompact L → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x : U, x.val ∈ L → dist (f x) (F n x) < ε := by
  classical
  let u : E N → ℝ := Function.extend Subtype.val f 0
  have eu (x : U) : u x = f x := Subtype.val_injective.extend_apply f 0 x
  have hu : LipschitzOnWith K u U := by
    intro x hx y hy
    rw [eu ⟨x,hx⟩,eu ⟨y,hy⟩]
    exact hf _ _
  obtain ⟨v,hv,ev,_⟩ := LipschitzExtension.extendScalar hu
  have eq (x : U) : v x = f x := (ev x.property).trans (eu x)
  obtain ⟨r,_,hp,hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hp⟩
  let F := fun n => Smoothing.smooth (Smoothing.byFunction univ v) (r n)
  have lim (L : Set (E N)) (hc : IsCompact L) : TendstoUniformlyOn F v atTop L := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε he => hr'.eventually (Metric.tendstoUniformlyOn_iff.mp
      (Smoothing.uniform univ v isOpen_univ hv.continuous.continuousOn L hc (subset_univ _)) ε he)
  refine ⟨F,fun n => ?_,fun n x y => Smoothing.lipschitz v K hv _ (hp n) x y,fun x => ?_,?_⟩
  · exact ((Smoothing.functionSmooth univ v isOpen_univ
      (hv.continuous.locallyIntegrable.locallyIntegrableOn univ)).1 _ (hp n)).1.mono
        (fun _ _ => subset_univ _)
  · rw [← eq x]
    exact (lim _ (isCompact_singleton (x := x.val))).tendsto_at (mem_singleton _)
  · intro L hc ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (lim L hc) ε he] with n hn x hx
    rw [← eq x]
    exact hn x hx

private lemma smoothBound (hm : 1 ≤ m) (T : Current U m) (h : IsLocallyNormal T)
    (g : U → ℝ) (hg : LipschitzWith K g) (F : E N → ℝ) (hd : ContDiffOn ℝ ∞ F U)
    (he : ∀ x : U, F x = g x) (W : Opens (E N)) (hc : IsCompact (closure (W : Set (E N))))
    (hs : closure (W : Set (E N)) ⊆ U) (J : Set ℝ) (hj : MeasurableSet J) :
    (∫⁻ t in J, sliceMassOn T h g hg t W) ≤
      (K : ℝ≥0∞) * currentMeasure T h.1 ((Subtype.val ⁻¹' (W : Set (E N))) ∩ g ⁻¹' J) := by
  refine (lintegral_mono_ae (ae_restrict_of_ae
    (SmoothSlice.density hm T h g hg F hd he W hc hs))).trans ?_
  rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)]
  apply mul_le_mul_right
  refine (Measure.setLIntegral_rnDeriv_le J).trans ?_
  rw [Measure.map_apply hg.continuous.measurable hj,
    Measure.restrict_apply (hg.continuous.measurable hj), inter_comm]

private lemma localBound (hm : 1 ≤ m) (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (W : Opens (E N))
    (hc : IsCompact (closure (W : Set (E N)))) (hs : closure (W : Set (E N)) ⊆ U)
    (I : Set ℝ) (hi : IsOpen I) :
    (∫⁻ t in I, sliceMassOn T h f hf t W) ≤
      (K : ℝ≥0∞) * currentMeasure T h.1 ((Subtype.val ⁻¹' (W : Set (E N))) ∩ f ⁻¹' I) := by
  obtain ⟨F,hd,hg,hl,hu⟩ := approx f hf
  let g := fun n (x : U) => F n x
  have := hi.locallyCompactSpace
  let C := CompactExhaustion.choice I
  let J := fun n => Subtype.val '' C n
  have hj : Monotone J := fun _ _ e => image_mono (C.subset e)
  have union : I = ⋃ n, J n := by
    simp only [J, ← image_iUnion, C.iUnion_eq, image_univ, Subtype.range_val]
  conv_lhs => rw [union, setLIntegral_iUnion_of_directed _ hj.directed_le]
  refine iSup_le fun i => ?_
  have cj : IsCompact (J i) := (C.isCompact i).image continuous_subtype_val
  obtain ⟨δ,hδ,hsδ⟩ := cj.exists_thickening_subset_open hi (Subtype.coe_image_subset _ _)
  refine (lintegral_mono_ae (ae_restrict_of_ae (massLiminf T h f hf g hg hl W))).trans ?_
  refine (lintegral_liminf_le (fun n => measurableMass T h (g n) (hg n) W)).trans ?_
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n,hn,he⟩ := (hb.and (hu _ hc δ hδ)).exists
  refine hn.trans ((smoothBound hm T h (g n) (hg n) (F n) (hd n)
    (fun _ => rfl) W hc hs _ cj.measurableSet).trans ?_)
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  exact ⟨hx.1,hsδ (Metric.mem_thickening_iff.mpr ⟨g n x,hx.2,he x (subset_closure hx.1)⟩)⟩

private lemma stages (W : Opens (E N)) :
    ∃ V : ℕ → Opens (E N), Monotone V ∧
      (∀ n, IsCompact (closure (V n : Set (E N))) ∧ closure (V n : Set (E N)) ⊆ W) ∧
      ∀ L : Set (E N), IsCompact L → L ⊆ W → ∃ n, L ⊆ V n := by
  have := W.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice ↥W
  refine ⟨fun n => ⟨Subtype.val '' interior (C n),W.isOpen.isOpenMap_subtype_val _ isOpen_interior⟩,
    fun _ _ e => image_mono (interior_mono (C.subset e)),fun n => ?_,?_⟩
  · have hc := (C.isCompact n).image continuous_subtype_val
    have hs := closure_minimal (image_mono interior_subset) hc.isClosed
    exact ⟨hc.of_isClosed_subset isClosed_closure hs,hs.trans (Subtype.coe_image_subset _ _)⟩
  · intro L hc hs
    obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact (compactPre hc hs)
    exact ⟨n+1,fun x hx => ⟨⟨x,hs hx⟩,C.subset_interior_succ n (hn hx),rfl⟩⟩

private lemma massMono (T : Current U m) {V W : Opens (E N)} (h : V ≤ W) :
    currentMassOn T V ≤ currentMassOn T W := by
  unfold currentMassOn
  exact iSup_mono fun α => iSup_le fun ha => le_iSup_of_le (ha.trans h) le_rfl

theorem bound : NormalSliceSpec.bound := by
  intro N U m K hm T h f hf W hw I hi
  obtain ⟨V,hv,hc,he⟩ := stages W
  let a := fun n t => sliceMassOn T h f hf t (V n)
  have ha : Monotone a := fun _ _ e t => massMono _ (hv e)
  have hl (t : ℝ) : sliceMassOn T h f hf t W ≤ ⨆ n, a n t := by
    unfold sliceMassOn currentMassOn
    refine iSup_le fun α => iSup_le fun hs => ?_
    obtain ⟨n,hn⟩ := he _ α.hasCompactSupport hs
    exact le_iSup_of_le n (le_iSup_of_le α (le_iSup_of_le hn le_rfl))
  refine (lintegral_mono hl).trans ?_
  rw [lintegral_iSup (fun n => measurableMass T h f hf (V n)) ha]
  refine iSup_le fun n => (localBound hm T h f hf (V n) (hc n).1 ((hc n).2.trans hw) I hi).trans ?_
  apply mul_le_mul_right
  exact measure_mono fun x hx => ⟨(hc n).2 (subset_closure hx.1),hx.2⟩

private lemma finiteNeg (T : Current U m) (h : HasLocallyFiniteMass T) :
    HasLocallyFiniteMass (-T) := by
  intro W hc hs
  refine lt_of_le_of_lt ?_ (h W hc hs)
  unfold currentMassOn
  refine iSup_le fun α => iSup_le fun ha => iSup_le fun hu => le_iSup_of_le (-α) ?_
  have hn : tsupport ⇑(-α) ⊆ (W : Set (E N)) := by
    change tsupport (-⇑α) ⊆ _
    rw [tsupport_neg]
    exact ha
  have hb : ∀ x, comass ((-α) x) ≤ 1 := by
    intro x
    change comass (-(α x)) ≤ 1
    simpa only [comass_eq_norm, norm_neg] using hu x
  refine le_iSup_of_le hn (le_iSup_of_le hb ?_)
  rw [map_neg]
  exact le_rfl

private lemma finiteAdd (T S : Current U m) (h : HasLocallyFiniteMass T)
    (g : HasLocallyFiniteMass S) : HasLocallyFiniteMass (T + S) := by
  intro W hc hs
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨h W hc hs,g W hc hs⟩)
  unfold currentMassOn
  refine iSup_le fun α => iSup_le fun ha => iSup_le fun hu => ?_
  exact (ENNReal.ofReal_add_le (p := T α) (q := S α)).trans (add_le_add
    (le_iSup_of_le α (le_iSup_of_le ha (le_iSup_of_le hu le_rfl)))
    (le_iSup_of_le α (le_iSup_of_le ha (le_iSup_of_le hu le_rfl))))

private lemma finiteAE (hm : 0 ≤ m) (T : Current U m) (h : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasLocallyFiniteMass (currentSlice T h f hf t) := by
  by_cases h0 : m = 0
  · subst m
    exact Eventually.of_forall fun t W _ _ => by
      rw [SliceData.currentSlice_degreeZero T h f hf t,zeroMass]
      exact ENNReal.zero_lt_top
  obtain ⟨V,_,hc,he⟩ := stages U
  have hn (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), sliceMassOn T h f hf t (V n) < (⊤ : ℝ≥0∞) := by
    have hs : V n ≤ U := subset_closure.trans (hc n).2
    have hb := bound (by omega) T h f hf (V n) hs univ isOpen_univ
    rw [setLIntegral_univ,preimage_univ,inter_univ,
      ← (CurrentMeasure.representation T h.1).2.2 (V n)] at hb
    exact ae_lt_top (measurableMass T h f hf (V n))
      (hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (h.1 (V n) (hc n).1 (hc n).2))).ne
  filter_upwards [ae_all_iff.mpr hn] with t ht W hw hs
  obtain ⟨n,hv⟩ := he _ hw hs
  exact (massMono _ (show W ≤ V n from subset_closure.trans hv)).trans_lt (ht n)

theorem normal : NormalSliceSpec.normal := by
  intro N U m K hm T h f hf
  obtain ⟨hb,he⟩ := boundary (K := K) hm T h
  filter_upwards [finiteAE (by omega) T h f hf,
    finiteAE (by omega) (currentBoundary T) hb f hf] with t ht ht'
  refine ⟨⟨ht,?_⟩, (CurrentMeasure.restriction T h.1 _ (sliceSublevel_measurable f hf t)).2.choose,?_⟩
  · rw [he f hf t]
    exact finiteNeg _ ht'
  · have hx := finiteAdd _ _ ht
      (CurrentMeasure.restriction (currentBoundary T) h.2 _ (sliceSublevel_measurable f hf t)).2.choose
    rw [currentSlice,sub_add_cancel] at hx
    exact hx

end A056.NormalSlice
