import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.HahnBanach
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.VectorPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonData
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported
namespace A056.LocalVectorMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def stage (K : CompactExhaustion X) (n : ℕ) : RCOpen X :=
  ⟨interior (K (n+1)), isOpen_interior, (K.isCompact _).of_isClosed_subset
    isClosed_closure (closure_minimal interior_subset (K.isCompact _).isClosed)⟩

private lemma restrict_density {ν : Measure X} {a : X → V} (ha : Integrable a ν)
    {s : Set X} (hs : MeasurableSet s) :
    (ν.withDensityᵥ a).restrict s = (ν.restrict s).withDensityᵥ a := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply ha (ht.inter hs),
    withDensityᵥ_apply ha.integrableOn ht, Measure.restrict_restrict ht]

theorem density (ν : Measure X) (_hν : IsRadon ν) (a : X → V) (ha : LocallyIntegrable a ν) :
    (∃ μ : LocalVectorMeasure X V, ∀ U, μ.val U = (ν.restrict U.val).withDensityᵥ a) ∧
    ∀ μ : LocalVectorMeasure X V, (∀ U, μ.val U = (ν.restrict U.val).withDensityᵥ a) →
      μ.variation = ν.withDensity (fun x => ‖a x‖ₑ) := by
  letI := FiniteDimensional.complete ℝ V
  have hi (U : RCOpen X) : Integrable a (ν.restrict U.val) :=
    (ha.integrableOn_isCompact U.property.2).mono_set subset_closure
  constructor
  · refine ⟨⟨fun U => (ν.restrict U.val).withDensityᵥ a, ?_, ?_⟩, fun _ => rfl⟩
    · intro U
      rw [Measure.variation_withDensityᵥ (hi U)]
      exact isFiniteMeasure_withDensity (hi U).hasFiniteIntegral.ne
    · intro U W h
      rw [restrict_density (hi W) U.property.1.measurableSet, Measure.restrict_restrict_of_subset h]
  intro μ h
  have he (U : RCOpen X) : μ.variation.restrict U.val =
      (ν.withDensity (fun x => ‖a x‖ₑ)).restrict U.val := by
    rw [variation_restrict, h, Measure.variation_withDensityᵥ (hi U),
      restrict_withDensity U.property.1.measurableSet]
  let K := CompactExhaustion.choice X
  ext s hs
  have H (m : Measure X) : m s = ⨆ n, (m.restrict (K n)) s := by
    simp only [Measure.restrict_apply hs]
    rw [← Monotone.measure_iUnion (s := fun n => s ∩ K n) (fun _ _ hij => Set.inter_subset_inter_right s (K.subset hij)),
      ← Set.inter_iUnion, K.iUnion_eq, Set.inter_univ]
  rw [H, H (ν.withDensity _)]
  congr 1
  funext n
  have hn := K.subset_interior_succ n
  have e := congrArg (fun m : Measure X => m.restrict (K n)) (he (stage K n))
  simp only [stage, Measure.restrict_restrict_of_subset hn] at e
  rw [e]

private lemma finite_rep (m : VectorMeasure X V) [IsFiniteMeasure m.variation] :
    ∃ a : X → V, Integrable a m.variation ∧ m = m.variation.withDensityᵥ a := by
  letI := FiniteDimensional.complete ℝ V
  let b := Module.finBasis ℝ V
  let c : Fin (Module.finrank ℝ V) → SignedMeasure X := fun i => VectorMeasure.mapRangeL (b.coord i).toContinuousLinearMap m
  have hc (i) : c i ≪ᵥ m.variation.toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro s hs h
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at h
    have hz : m s = 0 := enorm_eq_zero.mp (nonpos_iff_eq_zero.mp
      ((m.enorm_measure_le_variation s).trans_eq h))
    change (b.coord i) (m s) = 0
    rw [hz, map_zero]
  let f := fun i => (c i).rnDeriv m.variation
  have hi (i) : Integrable (f i) m.variation := (c i).integrable_rnDeriv _
  let a := fun x => ∑ i, f i x • b i
  have ha : Integrable a m.variation :=
    integrable_finsetSum _ fun i _ => (hi i).smul_const _
  refine ⟨a, ha, ?_⟩
  ext s hs
  rw [withDensityᵥ_apply ha hs]
  unfold a
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn.smul_const (b i))]
  refine (b.sum_repr (m s)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_const, ← withDensityᵥ_apply (hi i) hs,
    (c i).withDensityᵥ_rnDeriv_eq _ (hc i)]
  rfl

theorem polar (μ : LocalVectorMeasure X V) :
    ∃ σ : X → V, @Measurable X V _ (borel V) σ ∧
      (∀ᵐ x ∂μ.variation, ‖σ x‖ = 1) ∧
      ∀ U, μ.val U = (μ.variation.restrict U.val).withDensityᵥ σ := by
  classical
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  haveI := FiniteDimensional.proper ℝ V
  haveI := μ.variation_radon.2.1
  have rep (U : RCOpen X) : ∃ a : X → V, Measurable a ∧
      Integrable a (μ.variation.restrict U.val) ∧
      μ.val U = (μ.variation.restrict U.val).withDensityᵥ a := by
    rw [variation_restrict]
    haveI := μ.property.1 U
    obtain ⟨a, ha, he⟩ := finite_rep (μ.val U)
    have h := ha.aestronglyMeasurable
    exact ⟨h.mk a, h.stronglyMeasurable_mk.measurable, ha.congr h.ae_eq_mk,
      he.trans (WithDensityᵥEq.congr_ae h.ae_eq_mk)⟩
  choose a hm hi he using rep
  have mono (U W : RCOpen X) (h : U.val ⊆ W.val) :
      a U =ᵐ[μ.variation.restrict U.val] a W := by
    apply (hi U).ae_eq_of_withDensityᵥ_eq ((hi W).mono_measure (Measure.restrict_mono h le_rfl))
    rw [← he, ← μ.property.2 U W h, he W, restrict_density (hi W) U.property.1.measurableSet,
      Measure.restrict_restrict_of_subset h]
  let K := CompactExhaustion.choice X
  let σ := fun x => a (stage K (K.find x)) x
  have hf : Measurable K.find := measurable_find K.exists_mem (fun n => (K.isCompact n).measurableSet)
  have hσ : Measurable σ :=
    (measurable_from_prod_countable_left (f := fun p : X × ℕ => a (stage K p.2) p.1)
      (fun n => hm (stage K n))).comp (measurable_id.prodMk hf)
  have agree (U : RCOpen X) : a U =ᵐ[μ.variation.restrict U.val] σ := by
    have hh (n : ℕ) : ∀ᵐ x ∂μ.variation.restrict U.val,
        x ∈ (stage K n).val → a U x = a (stage K n) x := by
      let W := stage K n
      let Z : RCOpen X := ⟨U.val ∪ W.val, U.property.1.union W.property.1, by
        rw [closure_union]
        exact U.property.2.union W.property.2⟩
      have hw := (ae_restrict_iff' W.property.1.measurableSet).mp
        (mono W Z Set.subset_union_right)
      filter_upwards [mono U Z Set.subset_union_left, ae_restrict_of_ae hw] with x hx hy
      exact fun h => hx.trans (hy h).symm
    filter_upwards [ae_all_iff.mpr hh] with x hx
    exact hx (K.find x) (K.subset_interior_succ _ (K.mem_find x))
  have hp (U : RCOpen X) := (he U).trans (WithDensityᵥEq.congr_ae (agree U))
  refine ⟨σ, hσ, ?_, hp⟩
  have hl : LocallyIntegrable σ μ.variation := by
    intro x
    let U := stage K (K.find x)
    exact ⟨U.val, U.property.1.mem_nhds (K.subset_interior_succ _ (K.mem_find x)),
      (hi U).congr (agree U)⟩
  have hd := (density μ.variation μ.variation_radon σ hl).2 μ hp
  have hu := (withDensity_eq_iff_of_sigmaFinite (μ := μ.variation)
    hσ.enorm.aemeasurable (g := fun _ => 1) aemeasurable_const).mp
      (hd.symm.trans (by simp))
  filter_upwards [hu] with x hx
  simpa using congrArg ENNReal.toReal hx

private lemma compact_continuity [MeasurableSpace V] [BorelSpace V]
    (ν : Measure X) [IsLocallyFiniteMeasure ν] [ν.InnerRegular] [ν.OuterRegular]
    {σ : X → V} (hm : Measurable σ) {s : Set X} (hs : MeasurableSet s)
    {r : ℝ≥0∞} (hr : r < ν s) :
    ∃ K ⊆ s, IsCompact K ∧ r < ν K ∧ ContinuousOn σ K := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨C, hCs, hc, hcr⟩ := hs.exists_lt_isCompact hr
  obtain ⟨b, hb, -, ht⟩ := TopologicalSpace.exists_countable_basis V
  haveI := hb.to_subtype
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable'
    (tsub_pos_of_lt hcr).ne' b
  let A := fun i : b => C ∩ σ ⁻¹' i.val
  have ha (i : b) : MeasurableSet (A i) :=
    hc.measurableSet.inter (hm (ht.isOpen i.property).measurableSet)
  choose G hg ho _hfin he using fun i : b => (ha i).exists_isOpen_sdiff_lt
    (μ := ν) (measure_ne_top_of_subset Set.inter_subset_left hc.measure_lt_top.ne) (hδ i).ne'
  let D := ⋃ i, G i \ A i
  have hd : ν D < ν C - r :=
    (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum fun i => (he i).le).trans_lt hsum)
  have hlarge : r < ν (C \ D) := by
    by_contra! h
    apply hd.not_ge
    apply tsub_le_iff_left.mpr
    rw [add_comm]
    exact (measure_le_inter_add_sdiff ν C D).trans (add_le_add (measure_mono Set.inter_subset_right) h)
  obtain ⟨K, hk, hkc, hrk⟩ :=
    (hc.measurableSet.diff (MeasurableSet.iUnion fun i => (ho i).measurableSet.diff (ha i))).exists_lt_isCompact hlarge
  refine ⟨K, fun x hx => hCs (hk hx).1, hkc, hrk, continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  apply ht.continuous_iff.mpr
  intro t ht'
  let i : b := ⟨t, ht'⟩
  have eq : (K.domRestrict σ) ⁻¹' t = Subtype.val ⁻¹' G i := by
    ext x
    exact ⟨fun h => hg i ⟨(hk x.property).1, h⟩, fun h =>
      show σ x ∈ t from by
        by_contra hn
        exact (hk x.property).2 (Set.mem_iUnion.mpr ⟨i, h, fun h' => hn h'.2⟩)⟩
  rw [eq]
  exact (ho i).preimage continuous_subtype_val

private lemma norming_field {K s : Set X} (hk : IsCompact K) (hs : IsOpen s)
    (hks : K ⊆ s) {σ : X → V} (hc : ContinuousOn σ K) (hu : ∀ x ∈ K, ‖σ x‖ = 1)
    {c : ℝ} (hc1 : c < 1) :
    ∃ f : C_c(X, V →L[ℝ] ℝ), tsupport f ⊆ s ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      ∀ x ∈ K, c < f x (σ x) := by
  obtain ⟨W, hw, hkw, hcw⟩ := exists_isOpen_superset_and_isCompact_closure hk
  obtain ⟨O, ho, hko, hos⟩ := hk.exists_isOpen_closure_subset (hs.mem_nhdsSet.mpr hks)
  let t := fun x => {l : V →L[ℝ] ℝ | ‖l‖ ≤ 1 ∧ (x ∈ K → c < l (σ x)) ∧
    (x ∉ O ∩ W → l = 0)}
  have hconv (x) : Convex ℝ (t x) := by
    intro u hu' v hv a b ha hb hab
    refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      exact (add_le_add (mul_le_of_le_one_right ha hu'.1)
        (mul_le_of_le_one_right hb hv.1)).trans_eq hab
    · have he : IsLinearMap ℝ (fun l : V →L[ℝ] ℝ => l (σ x)) :=
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      exact convex_halfSpace_gt he c (hu'.2.1 hx) (hv.2.1 hx) ha hb hab
    · rw [hu'.2.2 hx, hv.2.2 hx, smul_zero, smul_zero, zero_add]
  have hloc (x) : ∃ l, ∀ᶠ y in 𝓝 x, l ∈ t y := by
    by_cases hx : x ∈ K
    · obtain ⟨l, hl, hlx⟩ := exists_dual_vector ℝ (σ x) (by simp [hu x hx])
      have hlt : c < l (σ x) := by simpa [hlx, hu x hx] using hc1
      have H : ∀ᶠ y in 𝓝[K] x, c < l (σ y) :=
        (l.continuous.continuousAt.tendsto.comp (hc x hx)).eventually (lt_mem_nhds hlt)
      refine ⟨l, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp H,
        (ho.inter hw).mem_nhds (show x ∈ O ∩ W from ⟨hko hx, hkw hx⟩)] with y hy hy'
      exact ⟨hl.le, hy, fun h => (h hy').elim⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact ⟨by simp, fun h => (hy h).elim, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  have supp : Function.support g ⊆ O ∩ W := fun x hx => by
    by_contra hn
    exact hx ((hg x).2.2 hn)
  exact ⟨⟨g, HasCompactSupport.of_support_subset_isCompact hcw
    (supp.trans (Set.inter_subset_right.trans subset_closure))⟩,
    (closure_mono (supp.trans Set.inter_subset_left)).trans hos,
    fun x => (hg x).1, fun x => (hg x).2.1⟩

private lemma field_bound {ν : Measure X} {σ : X → V} (hu : ∀ᵐ x ∂ν, ‖σ x‖ = 1)
    (f : C_c(X, V →L[ℝ] ℝ)) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∀ᵐ x ∂ν, ‖f x (σ x)‖ ≤ (tsupport f).indicator (fun _ => (1 : ℝ)) x := by
  filter_upwards [hu] with x hx
  by_cases h : x ∈ tsupport f
  · rw [Set.indicator_of_mem h]
    exact ((f x).le_opNorm (σ x)).trans (by simpa [hx] using hf x)
  · have hz : f x = 0 := not_not.mp fun hn => h (subset_closure (show x ∈ Function.support f from hn))
    simp [hz, h]

private lemma field_integrable [MeasurableSpace V] [BorelSpace V]
    {ν : Measure X} [IsLocallyFiniteMeasure ν] {σ : X → V}
    (hm : Measurable σ) (hu : ∀ᵐ x ∂ν, ‖σ x‖ = 1)
    (f : C_c(X, V →L[ℝ] ℝ)) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => f x (σ x)) ν := by
  haveI := FiniteDimensional.proper ℝ V
  have hk : IsCompact (tsupport f) := f.hasCompactSupport
  refine ((integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet).mono'
    ?_ (field_bound hu f hf)
  have h : Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.comp_aestronglyMeasurable (f.continuous.aestronglyMeasurable.prodMk hm.aestronglyMeasurable)

theorem variation_dual (μ : LocalVectorMeasure X V) (σ : X → V)
    (hm : @Measurable X V _ (borel V) σ)
    (hu : ∀ᵐ x ∂μ.variation, ‖σ x‖ = 1)
    (_hp : ∀ U, μ.val U = (μ.variation.restrict U.val).withDensityᵥ σ)
    (s : Set X) (hs : IsOpen s) :
    μ.variation s = ⨆ f : C_c(X, V →L[ℝ] ℝ), ⨆ (_ : tsupport f ⊆ s),
      ⨆ (_ : ∀ x, ‖f x‖ ≤ 1), ENNReal.ofReal (∫ x, f x (σ x) ∂μ.variation) := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  let ν := μ.variation
  haveI : IsLocallyFiniteMeasure ν := μ.variation_radon.2.1
  haveI : ν.InnerRegular := μ.variation_radon.2.2.2
  haveI : ν.Regular := μ.variation_radon.2.2.1
  apply le_antisymm
  swap
  · refine iSup_le fun f => iSup_le fun hfs => iSup_le fun hf => ?_
    have hk : IsCompact (tsupport f) := f.hasCompactSupport
    have hi : Integrable ((tsupport f).indicator (fun _ => (1 : ℝ))) ν :=
      (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
    have he := integral_mono_ae (field_integrable hm hu f hf) hi
      ((field_bound hu f hf).mono fun x hx => (le_abs_self _).trans hx)
    rw [integral_indicator_const _ hk.measurableSet, smul_eq_mul, mul_one, Measure.real] at he
    exact (ENNReal.ofReal_le_ofReal he).trans
      (ENNReal.ofReal_toReal_le.trans (measure_mono hfs))
  by_contra! h
  generalize hr : (⨆ f : C_c(X, V →L[ℝ] ℝ), ⨆ (_ : tsupport f ⊆ s),
      ⨆ (_ : ∀ x, ‖f x‖ ≤ 1), ENNReal.ofReal (∫ x, f x (σ x) ∂μ.variation)) = r at h
  have hrt : r ≠ ∞ := (h.trans_le le_top).ne
  have hh : r < ν (s ∩ {x | ‖σ x‖ = 1}) := by
    refine h.trans_eq (measure_congr ?_)
    filter_upwards [hu] with x hx
    simp [hx]
  obtain ⟨K, hks, hk, hrk, hc⟩ := compact_continuity ν hm
    (hs.measurableSet.inter (measurableSet_eq_fun hm.norm measurable_const)) hh
  have hkt := hk.measure_lt_top (μ := ν)
  have hlt := (ENNReal.toReal_lt_toReal hrt hkt.ne).mpr hrk
  have hpos := ENNReal.toReal_nonneg.trans_lt hlt
  obtain ⟨c, hrc, hc1⟩ := exists_between ((div_lt_one hpos).mpr hlt)
  have he := (div_lt_iff₀ hpos).mp hrc
  rw [mul_comm] at he
  obtain ⟨O, hko, ho, hfin, hsmall⟩ := hk.measurableSet.exists_isOpen_sdiff_lt hkt.ne
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr he)).ne'
  obtain ⟨f, hfs, hf, hfk⟩ := norming_field hk (hs.inter ho)
    (fun x hx => ⟨(hks hx).1, hko hx⟩) hc (fun x hx => (hks hx).2) hc1
  have hd := ho.measurableSet.diff hk.measurableSet
  have hdt := (measure_mono (Set.sdiff_subset (s := O) (t := K)) (μ := ν)).trans_lt hfin
  have hi : Integrable (K.indicator (fun _ => c) - (O \ K).indicator (fun _ => (1 : ℝ))) ν :=
    ((integrableOn_const hkt.ne).integrable_indicator hk.measurableSet).sub
      ((integrableOn_const hdt.ne).integrable_indicator hd)
  have low : ∫ x, (K.indicator (fun _ => c) - (O \ K).indicator (fun _ => (1 : ℝ))) x ∂ν
      ≤ ∫ x, f x (σ x) ∂ν := by
    apply integral_mono_ae hi (field_integrable hm hu f hf)
    filter_upwards [field_bound hu f hf] with x hx
    rw [Pi.sub_apply]
    by_cases hK : x ∈ K
    · simpa [hK] using (hfk x hK).le
    have hlo := (abs_le.mp (show |f x (σ x)| ≤ _ from hx)).1
    by_cases ht : x ∈ tsupport f
    · have hxO := (hfs ht).2
      simpa [hK, ht, hxO] using hlo
    · simp [ht] at hlo
      by_cases hxO : x ∈ O <;> simp [hK, hxO] <;> linarith
  simp only [Pi.sub_apply] at low
  rw [integral_sub ((integrableOn_const hkt.ne).integrable_indicator hk.measurableSet)
    ((integrableOn_const hdt.ne).integrable_indicator hd),
    integral_indicator_const _ hk.measurableSet, integral_indicator_const _ hd,
    smul_eq_mul, smul_eq_mul, mul_one, Measure.real, Measure.real] at low
  have hsml := (ENNReal.lt_ofReal_iff_toReal_lt hdt.ne).mp hsmall
  have gt : r < ENNReal.ofReal (∫ x, f x (σ x) ∂ν) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hrt).mpr (lt_of_lt_of_le (by linarith) low)
  apply gt.not_ge
  rw [← hr]
  exact le_iSup_of_le f (le_iSup_of_le (fun x hx => (hfs hx).1) (le_iSup_of_le hf le_rfl))

end A056.LocalVectorMeasure
