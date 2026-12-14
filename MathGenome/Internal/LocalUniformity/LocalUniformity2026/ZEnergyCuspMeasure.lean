import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCuspMeasure
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace LocalUniformity.Eisenstein.ZEnergy

open MeasureTheory MeasureTheory.Measure Topology TopologicalSpace Filter Set Function
open Hyperbolic ZQuotientSpec ZEnergySpec ZEnergyCuspMeasureSpec ZSeriesSpec
open KubSpec (Group)
open scoped ENNReal Pointwise
attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel

noncomputable section

attribute [local instance] orbitBorelSpace

open private compact_lifts from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private theorem span_eq_top_of_compact_quotient (Λ : AddSubgroup ℂ)
    [CompactSpace (ℂ ⧸ Λ)] : Submodule.span ℝ (Λ : Set ℂ) = ⊤ := by
  by_contra h
  obtain ⟨f, hf, hker⟩ :=
    (Submodule.span ℝ (Λ : Set ℂ)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  obtain ⟨K, hK, hsurj⟩ := compact_lifts Λ
  have hcont : Continuous f := f.continuous_of_finiteDimensional
  have hu : f '' K = univ := by
    apply eq_univ_of_forall
    intro r
    obtain ⟨z, rfl⟩ := f.surjective hf r
    obtain ⟨w, hw, hwz⟩ := hsurj (QuotientAddGroup.mk z)
    have hh := hker (Submodule.subset_span (QuotientAddGroup.eq_iff_sub_mem.mp hwz))
    exact ⟨w, hw, sub_eq_zero.mp (by simpa only [LinearMap.mem_ker, map_sub] using hh)⟩
  have hcompact := hK.image hcont
  rw [hu] at hcompact
  exact not_bddAbove_univ hcompact.bddAbove

/-- The discrete cusp lattice has a real basis whose integer span is the lattice. -/
theorem exists_horizontal_period {H : Subgroup Group} {m : Integer} {T : ℝ} (e : End H m T) :
    Nonempty (Period e) := by
  classical
  let Λ := e.lattice.toIntSubmodule
  let : DiscreteTopology Λ := e.lattice_at.1
  let : CompactSpace (ℂ ⧸ e.lattice) := e.lattice_at.2.1
  let : IsZLattice ℝ Λ := ⟨span_eq_top_of_compact_quotient e.lattice⟩
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  let I := Module.Free.ChooseBasisIndex ℤ Λ
  let : Fintype I := Fintype.ofFinite I
  have hc : Fintype.card I = Fintype.card (Fin 2) :=
    (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis Complex.basisOneI)
  let i := Fintype.equivOfCardEq hc
  refine ⟨⟨b.reindex i, ?_⟩⟩
  rw [Module.Basis.range_reindex, Module.Basis.ofZLatticeBasis_span]
  rfl

private theorem height_density_measurable (T : ℝ) :
    Measurable (fun y : Set.Ioi T => ENNReal.ofReal (1 / (y.val ^ 3))) := by
  fun_prop

theorem height_null : heightNullStatement := by
  intro T hT
  let A : Set (Set.Ioi T) := Subtype.val ⁻¹' Ioi (2 * T)
  have hA : MeasurableSet A := measurable_subtype_coe measurableSet_Ioi
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := T))
  change ae ((heightVolume T).restrict A) = _
  rw [heightVolume, restrict_withDensity hA, he.comap_restrict]
  apply Filter.ext
  intro s
  change (∀ᵐ y ∂((volume.comap (Subtype.val : Ioi T → ℝ)).restrict A).withDensity
      (fun y => ENNReal.ofReal (1 / y.val ^ 3)), y ∈ s) ↔
    ∀ᵐ y ∂(volume.comap (Subtype.val : Ioi T → ℝ)).restrict A, y ∈ s
  rw [ae_withDensity_iff_ae_restrict (height_density_measurable T)]
  have hpos : {y : Set.Ioi T | ENNReal.ofReal (1 / y.val ^ 3) ≠ 0} = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : 0 < y.val := lt_trans (by linarith) y.property
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rw [hpos, restrict_univ]

private lemma period_fundamental {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) : IsAddFundamentalDomain e.lattice p.region volume := by
  rw [← p.span_eq]
  exact ZSpan.isAddFundamentalDomain' p.basis volume

private lemma period_area {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) : 0 < p.covolume ∧ p.covolume < ∞ := by
  let : DiscreteTopology e.lattice := e.lattice_at.1
  let : Countable e.lattice := countable_of_Lindelof_of_discrete
  exact ⟨pos_iff_ne_zero.mpr ((period_fundamental p).measure_ne_zero (NeZero.ne _)),
    lt_of_le_of_lt (measure_mono (ZSpan.fundamentalDomain_subset_parallelepiped p.basis))
      p.basis.parallelepiped.isCompact.measure_lt_top⟩

private lemma planeHaar_proportional (μ ν : Measure ℂ) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (K : PositiveCompacts ℂ) : ν = (ν K / μ K) • μ := by
  have h₀ : μ K ≠ 0 := (measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have htop : μ K ≠ ∞ := K.isCompact.measure_ne_top
  calc
    ν = ν K • Measure.addHaarMeasure K := addHaarMeasure_unique ν K
    _ = ((ν K / μ K) * μ K) • Measure.addHaarMeasure K :=
      congrArg (fun c : ℝ≥0∞ => c • Measure.addHaarMeasure K)
        (ENNReal.div_mul_cancel h₀ htop).symm
    _ = (ν K / μ K) • (μ K • Measure.addHaarMeasure K) := by rw [smul_smul]
    _ = (ν K / μ K) • μ := congrArg (fun ξ : Measure ℂ => (ν K / μ K) • ξ)
      (addHaarMeasure_unique μ K).symm

set_option maxHeartbeats 600000 in
private lemma period_linear {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) :
    MeasurePreserving p.basis.equivFun.symm (volume.restrict unitSquare)
      (p.covolume⁻¹ • volume.restrict p.region) := by
  let f := p.basis.equivFun.symm.toContinuousLinearEquiv
  let ν := Measure.map f volume
  let : ν.IsAddHaarMeasure := f.isAddHaarMeasure_map _
  have hν : ν = p.covolume⁻¹ • (volume : Measure ℂ) := by
    obtain ⟨hpos, hfin⟩ := period_area p
    let K := p.basis.parallelepiped
    have hrel := planeHaar_proportional volume ν K
    have hpre : f ⁻¹' p.region = unitSquare := by
      ext x
      change (∀ i, p.basis.repr (f x) i ∈ Ico 0 1) ↔ x ∈ unitSquare
      simp only [← Module.Basis.equivFun_apply, show p.basis.equivFun (f x) = x from
        p.basis.equivFun.apply_symm_apply x, unitSquare, Set.mem_pi, mem_univ, forall_true_left]
    have hone : ν p.region = 1 := by
      change Measure.map f volume p.region = 1
      rw [Measure.map_apply f.continuous.measurable
        (show MeasurableSet p.region from ZSpan.fundamentalDomain_measurableSet _), hpre]
      simp [unitSquare, volume_pi, Measure.pi_pi, Real.volume_Ico]
    have hc := congrArg (fun μ : Measure ℂ => μ p.region) hrel
    rw [hone, Measure.smul_apply, smul_eq_mul] at hc
    change 1 = _ * p.covolume at hc
    rw [hrel]
    congr 1
    calc
      _ = (ν K / (volume : Measure ℂ) K) *
          (p.covolume * p.covolume⁻¹) := by rw [ENNReal.mul_inv_cancel hpos.ne' hfin.ne, mul_one]
      _ = p.covolume⁻¹ := by rw [← mul_assoc, ← hc, one_mul]
  have hpre : f ⁻¹' p.region = unitSquare := by
    ext x
    change (∀ i, p.basis.repr (f x) i ∈ Ico 0 1) ↔ x ∈ unitSquare
    simp only [← Module.Basis.equivFun_apply, show p.basis.equivFun (f x) = x from
      p.basis.equivFun.apply_symm_apply x, unitSquare, Set.mem_pi, mem_univ, forall_true_left]
  exact ⟨f.continuous.measurable, by
    change Measure.map f (volume.restrict unitSquare) = _
    rw [← hpre, ← Measure.restrict_map f.continuous.measurable
      (show MeasurableSet p.region from ZSpan.fundamentalDomain_measurableSet _)]
    change ν.restrict p.region = _
    rw [hν, Measure.restrict_smul]⟩

private lemma period_quotient {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) :
    MeasurePreserving (QuotientAddGroup.mk : ℂ → ℂ ⧸ e.lattice)
      (volume.restrict p.region) (p.covolume • e.horizontalMeasure) := by
  let Λ := e.lattice
  let : DiscreteTopology Λ := e.lattice_at.1
  let : Countable Λ := countable_of_Lindelof_of_discrete
  let : CompactSpace (ℂ ⧸ Λ) := e.lattice_at.2.1
  let : IsClosed (Λ : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  let : BorelSpace (ℂ ⧸ Λ) := ⟨rfl⟩
  let q : ℂ → ℂ ⧸ Λ := QuotientAddGroup.mk
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  let ν := Measure.map q (volume.restrict p.region)
  have huniv : ν univ = p.covolume := by simp [ν, Measure.map_apply hq, Period.covolume]
  let : IsFiniteMeasure ν := ⟨huniv.trans_lt (period_area p).2⟩
  have hfund := period_fundamental p
  let : ν.IsAddLeftInvariant := ⟨fun u => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective Λ u
    ext A hA
    rw [Measure.map_apply (measurable_const_add _) hA]
    let B := q ⁻¹' A
    have hB : MeasurableSet B := hq hA
    let D := a +ᵥ p.region
    have hD : IsAddFundamentalDomain Λ D volume := hfund.vadd_of_comm a
    have hpre : q ⁻¹' ((fun x => (q a) + x) ⁻¹' A) = (a + ·) ⁻¹' B := by
      ext x
      change q a + q x ∈ A ↔ q (a + x) ∈ A
      rw [show q (a + x) = q a + q x from (QuotientAddGroup.mk' Λ).map_add _ _]
    have hDp : (a + ·) ⁻¹' D = p.region := by
      ext x
      simp [D, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    change ν ((fun x => q a + x) ⁻¹' A) = ν A
    rw [show ν = Measure.map q (volume.restrict p.region) from rfl,
      Measure.map_apply hq ((measurable_const_add _ ) hA), Measure.map_apply hq hA,
      Measure.restrict_apply (hq ((measurable_const_add _) hA)), Measure.restrict_apply hB,
      hpre]
    conv_lhs => rw [← hDp, ← preimage_inter, measure_preimage_add]
    exact hD.measure_set_eq hfund hB (fun g => by
      ext x
      change q ((g : ℂ) + x) ∈ A ↔ q x ∈ A
      rw [show q ((g : ℂ) + x) = q g + q x from (QuotientAddGroup.mk' Λ).map_add _ _,
        show q g = 0 from QuotientAddGroup.eq_iff_sub_mem.mpr (by simp), zero_add])⟩
  let : e.horizontalMeasure.IsAddHaarMeasure := e.haar
  let K : PositiveCompacts (ℂ ⧸ Λ) := ⊤
  have hh := addHaarMeasure_unique e.horizontalMeasure K
  have hh' : e.horizontalMeasure = Measure.addHaarMeasure K := by
    simpa [K, PositiveCompacts.coe_top, e.probability] using hh
  refine ⟨hq, ?_⟩
  change ν = _
  rw [hh']
  simpa [K, PositiveCompacts.coe_top, huniv] using (addHaarMeasure_unique ν K)

/-- The normalized torus measure is the pushforward of normalized period area. -/
theorem period_normalized_measure {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) :
    MeasurePreserving (QuotientAddGroup.mk : ℂ → ℂ ⧸ e.lattice)
      (p.covolume⁻¹ • volume.restrict p.region) e.horizontalMeasure := by
  have hq := period_quotient p
  refine ⟨hq.measurable, ?_⟩
  rw [Measure.map_smul _ hq.measurable.aemeasurable, hq.map_eq, smul_smul,
    ENNReal.inv_mul_cancel (period_area p).1.ne' (period_area p).2.ne, one_smul]

theorem horizontal_period : periodStatement := by
  intro H m T e
  obtain ⟨p⟩ := exists_horizontal_period e
  obtain ⟨hpos, hfin⟩ := period_area p
  exact ⟨p, ZSpan.fundamentalDomain_measurableSet _, period_fundamental p, hpos, hfin,
    period_linear p, period_normalized_measure p⟩

/-- Integration over the probability torus is normalized integration over one period. -/
theorem horizontal_integral_period {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) {u : (ℂ ⧸ e.lattice) → ℂ}
    (hu : AEStronglyMeasurable u e.horizontalMeasure) :
    (∫ z, u z ∂e.horizontalMeasure) =
      p.covolume.toReal⁻¹ • ∫ z in p.region, u (QuotientAddGroup.mk z) := by
  have h := period_normalized_measure p
  have hm := integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hu)
  rw [h.map_eq, integral_smul_measure, ENNReal.toReal_inv] at hm
  exact hm

/-- Linear substitution from the unit square to the fixed period parallelogram. -/
theorem period_lintegral_unitSquare {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) {u : ℂ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ z in p.region, u z) =
      p.covolume * ∫⁻ x in unitSquare, u (p.basis.equivFun.symm x) := by
  have h := period_linear p
  have hm := lintegral_map hu h.measurable (μ := volume.restrict unitSquare)
  rw [h.map_eq, lintegral_smul_measure] at hm
  rw [← hm, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (period_area p).1.ne' (period_area p).2.ne, one_mul]

private def productCoordinates : ℝ × ℂ ≃ᵐ Coordinates :=
  ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm

private lemma productCoordinates_preserving :
    MeasurePreserving productCoordinates volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm _).comp
    ((MeasurePreserving.id _).prod Complex.volume_preserving_equiv_pi)

private lemma productCoordinates_height (z : ℝ × ℂ) : productCoordinates z 2 = z.1 := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z.1 (Complex.measurableEquivPi z.2) 2 = z.1
  simp

private lemma productCoordinates_horizontal (z : ℝ × ℂ) :
    horizontal (productCoordinates z) = z.2 := by
  apply Complex.ext <;> rfl

private lemma map_density_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) (μ : Measure α) (w : β → ℝ≥0∞) :
    Measure.map f (μ.withDensity (w ∘ f)) = (Measure.map f μ).withDensity w := by
  ext s hs
  rw [hf.map_apply, withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs,
    hf.restrict_map, hf.lintegral_map]
  rfl

theorem heightVolume_sFinite (T : ℝ) : SFinite (heightVolume T) := by
  let h := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := T))
  let : SigmaFinite ((volume : Measure ℝ).comap ((↑) : Ioi T → ℝ)) :=
    @MeasureTheory.SigmaFinite.of_map _ _ _ _ _ _ h.measurable.aemeasurable (by rw [h.map_comap]; infer_instance)
  unfold heightVolume
  infer_instance

private def liftedCoordinates (T : ℝ) : Ioi T × ℂ → Coordinates :=
  productCoordinates ∘ Prod.map Subtype.val id

private lemma liftedCoordinates_embedding (T : ℝ) :
    MeasurableEmbedding (liftedCoordinates T) :=
  productCoordinates.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id)

private lemma liftedCoordinates_measure {T : ℝ} (hT : 0 ≤ T)
    {D : Set ℂ} (hD : MeasurableSet D) :
    Measure.map (liftedCoordinates T) ((heightVolume T).prod (volume.restrict D)) =
      hyperbolicVolume.restrict (productCoordinates '' (Ioi T ×ˢ D)) := by
  let ν : Measure (Ioi T) := volume.comap Subtype.val
  let h := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := T))
  let : SigmaFinite ν :=
    @MeasureTheory.SigmaFinite.of_map _ _ _ _ _ _ h.measurable.aemeasurable (by rw [show ν = _ from rfl, h.map_comap]; infer_instance)
  have hbase : MeasurePreserving (Subtype.val : Ioi T → ℝ) ν (volume.restrict (Ioi T)) :=
    ⟨h.measurable, map_comap_subtype_coe measurableSet_Ioi volume⟩
  have hm :
      Measure.map (liftedCoordinates T) (ν.prod (volume.restrict D)) =
        volume.restrict (productCoordinates '' (Ioi T ×ˢ D)) := by
    have h₁ := hbase.prod (MeasurePreserving.id (volume.restrict D))
    rw [Measure.prod_restrict] at h₁
    exact ((productCoordinates_preserving.restrict_image_emb
      productCoordinates.measurableEmbedding _).comp h₁).map_eq
  let w : Coordinates → ℝ≥0∞ := fun p => ENNReal.ofReal (1 / p 2 ^ 3)
  have hcomp : (fun z : Ioi T × ℂ => ENNReal.ofReal (1 / z.1.val ^ 3)) =
      w ∘ liftedCoordinates T := by
    funext z
    simp [w, liftedCoordinates, productCoordinates_height]
  have hsub : productCoordinates '' (Ioi T ×ˢ D) ⊆ upper := by
    rintro _ ⟨z, hz, rfl⟩
    change 0 < productCoordinates z 2
    rw [productCoordinates_height]
    exact lt_of_le_of_lt hT hz.1
  have hmeas : MeasurableSet (productCoordinates '' (Ioi T ×ˢ D)) := productCoordinates.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioi.prod hD)
  rw [heightVolume, prod_withDensity_left (height_density_measurable T), hcomp,
    map_density_comp (liftedCoordinates_embedding T), hm, hyperbolicVolume,
    restrict_withDensity hmeas, restrict_restrict hmeas, inter_eq_left.mpr hsub]

open private act_upper act_mul act_one smooth_action from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
open private integralAction_volume_image from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private lemma upper_isOpen : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

private def upperVolume : Measure Upper :=
  hyperbolicVolume.comap Subtype.val

private lemma upper_chart {H : Subgroup Group} (hQ : QuotientCharts H) (p : Upper) :
    ∃ c : Chart H, p.val ∈ c.domain := by
  obtain ⟨U, hU, hp, hproj⟩ := hQ.2.2.1 p
  let f (q : U) : Coordinates := q.val.val
  have hf : IsOpenEmbedding f :=
    upper_isOpen.isOpenEmbedding_subtypeVal.comp hU.isOpenEmbedding_subtypeVal
  let φ : U ≃ₜ range f := hf.isEmbedding.toHomeomorph
  let hsub : range f ⊆ upper := by rintro _ ⟨q, rfl⟩; exact q.val.property
  refine ⟨⟨range f, hf.isOpen_range, hsub, ?_⟩, ⟨⟨p, hp⟩, rfl⟩⟩
  convert hproj.comp φ.symm.isOpenEmbedding using 1
  funext q
  congr 1
  exact Subtype.ext (congrArg Subtype.val (φ.apply_symm_apply q)).symm

private lemma chart_upper_image {H : Subgroup Group} (d : VolumeFrame H) (c : Chart H)
    {A : Set Upper} (hA : MeasurableSet A) (hsub : A ⊆ Subtype.val ⁻¹' c.domain) :
    MeasurableSet (project H '' A) ∧ d.measure (project H '' A) = upperVolume A := by
  let B : Set c.domain := (Subtype.val : c.domain → Coordinates) ⁻¹' (Subtype.val '' A)
  have hB : MeasurableSet B := measurable_subtype_coe
    ((MeasurableEmbedding.subtype_coe upper_isOpen.measurableSet).measurableSet_image.mpr hA)
  have hv : (Subtype.val : c.domain → Coordinates) '' B = Subtype.val '' A := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left]
    exact image_subset_iff.mpr hsub
  have hp : c.chartMap '' B = project H '' A := by
    ext x
    constructor
    · rintro ⟨q, ⟨p, hp, he⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      exact congrArg (project H) (Subtype.ext he)
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.val, hsub hp⟩, ⟨p, hp, rfl⟩, rfl⟩
  rw [← hp]
  exact ⟨c.open_embedding.measurableEmbedding.measurableSet_image.mpr hB,
    (chart_volume_image d c hB).trans (by
      rw [hv, upperVolume, (MeasurableEmbedding.subtype_coe upper_isOpen.measurableSet).comap_apply])⟩

private lemma quotient_image_measure {H : Subgroup Group} (d : VolumeFrame H) (hQ : QuotientCharts H)
    {S : Set Upper} (hS : MeasurableSet S) (hinj : InjOn (project H) S) :
    MeasurableSet (project H '' S) ∧ d.measure (project H '' S) = upperVolume S := by
  let : Nonempty (Chart H) :=
    ⟨(upper_chart hQ ⟨fun _ : Fin 3 => (1 : ℝ), by change (0 : ℝ) < 1; norm_num⟩).choose⟩
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun c : Chart H => (Subtype.val : Upper → Coordinates) ⁻¹' c.domain)
    (fun c => c.open_domain.preimage continuous_subtype_val)
    (fun p _ => let ⟨c, hp⟩ := upper_chart hQ p; mem_iUnion.mpr ⟨c, hp⟩)
  let U (n : ℕ) := (Subtype.val : Upper → Coordinates) ⁻¹' (c n).domain
  let W := disjointed U
  let A (n : ℕ) := W n ∩ S
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (MeasurableSet.disjointed (fun i => measurable_subtype_coe (c i).open_domain.measurableSet)
      n).inter hS
  have hAsub (n : ℕ) : A n ⊆ U n := inter_subset_left.trans (disjointed_subset _ _)
  have hsplit : (⋃ n, A n) = S := by
    rw [show (⋃ n, A n) = (⋃ n, W n) ∩ S from (iUnion_inter _ _).symm,
      iUnion_disjointed, eq_univ_of_univ_subset hc, univ_inter]
  have he (n : ℕ) := chart_upper_image d (c n) (hA n) (hAsub n)
  have hdis : Pairwise (Disjoint on A) :=
    (disjoint_disjointed U).mono fun _ _ h => h.mono inter_subset_left inter_subset_left
  have hdis' : Pairwise (Disjoint on fun n => project H '' A n) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨q, hq, rfl⟩ ⟨r, hr, hrq⟩
    exact disjoint_left.mp (hdis hij) hq (hinj hr.2 hq.2 hrq ▸ hr)
  rw [← hsplit, image_iUnion]
  exact ⟨MeasurableSet.iUnion (fun i => (he i).1), by
    rw [measure_iUnion hdis' (fun i => (he i).1), measure_iUnion hdis hA]
    exact tsum_congr fun n => (he n).2⟩

private lemma quotient_section {H : Subgroup Group} (d : VolumeFrame H) (hQ : QuotientCharts H)
    {S : Set Upper} (hS : MeasurableSet S) (hinj : InjOn (project H) S) :
    MeasurePreserving (project H) (upperVolume.restrict S) (d.measure.restrict (project H '' S)) := by
  have hm : Measurable (project H) := continuous_quot_mk.measurable
  refine ⟨hm, ?_⟩
  ext B hB
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.restrict_apply hB]
  have he := quotient_image_measure d hQ ((hm hB).inter hS)
    (hinj.mono (inter_subset_right : _ ∩ S ⊆ S))
  rw [← he.2]
  congr 1
  exact image_preimage_inter _ _ _

private def upperAction (g : Group) : Upper ≃ₜ Upper where
  toFun p := ⟨integralAction g p.val, act_upper g p.property⟩
  invFun p := ⟨integralAction g⁻¹ p.val, act_upper g⁻¹ p.property⟩
  left_inv p := Subtype.ext (by
    change integralAction g⁻¹ (integralAction g p.val) = p.val
    rw [← act_mul _ _ p.property, inv_mul_cancel, act_one p.property])
  right_inv p := Subtype.ext (by
    change integralAction g (integralAction g⁻¹ p.val) = p.val
    rw [← act_mul _ _ p.property, mul_inv_cancel, act_one p.property])
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    (fun p hp => (smooth_action g hp).1.continuousAt.continuousWithinAt)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
    (fun p hp => (smooth_action g⁻¹ hp).1.continuousAt.continuousWithinAt)).subtype_mk _

private lemma upperAction_preserving (g : Group) :
    MeasurePreserving (upperAction g) upperVolume upperVolume := by
  let f := (upperAction g).toMeasurableEquiv
  let hv := MeasurableEmbedding.subtype_coe upper_isOpen.measurableSet
  refine ⟨f.measurable, ?_⟩
  ext s hs
  change Measure.map f upperVolume s = upperVolume s
  rw [f.measurableEmbedding.map_apply, upperVolume, hv.comap_apply, hv.comap_apply]
  symm
  have he : (Subtype.val : Upper → Coordinates) '' s =
      integralAction g '' ((Subtype.val : Upper → Coordinates) '' (f ⁻¹' s)) := by
    calc
      _ = Subtype.val '' (f '' (f ⁻¹' s)) := by
        rw [image_preimage_eq_inter_range, f.surjective.range_eq, inter_univ]
      _ = _ := by rw [image_image, image_image]; rfl
  conv_lhs => rw [he]
  exact integralAction_volume_image g (fun _ ⟨p, _, hp⟩ => hp ▸ p.property)
    (he ▸ hv.measurableSet_image.mpr hs)

private def liftedUpper {T : ℝ} (hT : 0 ≤ T) (z : Ioi T × ℂ) : Upper :=
  ⟨liftedCoordinates T z, by
    change 0 < productCoordinates (z.1.val, z.2) 2
    rw [productCoordinates_height]
    exact lt_of_le_of_lt hT z.1.property⟩

private lemma liftedUpper_height {T : ℝ} (hT : 0 ≤ T) (z : Ioi T × ℂ) :
    (liftedUpper hT z).val 2 = z.1.val := productCoordinates_height _

private lemma liftedUpper_horizontal {T : ℝ} (hT : 0 ≤ T) (z : Ioi T × ℂ) :
    horizontal (liftedUpper hT z).val = z.2 := productCoordinates_horizontal _

private lemma liftedUpper_embedding {T : ℝ} (hT : 0 ≤ T) :
    MeasurableEmbedding (liftedUpper hT) := by
  let h := liftedCoordinates_embedding T
  refine ⟨fun _ _ e => h.injective (congrArg Subtype.val e), h.measurable.subtype_mk, ?_⟩
  intro A hA
  have he : liftedUpper hT '' A =
      Subtype.val ⁻¹' (liftedCoordinates T '' A) := by
    ext z
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, congrArg Subtype.val e⟩,
      fun ⟨u, hu, e⟩ => ⟨u, hu, Subtype.ext e⟩⟩
  rw [he]
  exact measurable_subtype_coe (h.measurableSet_image.mpr hA)

private lemma liftedUpper_preserving {T : ℝ} (hT : 0 ≤ T)
    {D : Set ℂ} (hD : MeasurableSet D) :
    MeasurePreserving (liftedUpper hT) ((heightVolume T).prod (volume.restrict D))
      (upperVolume.restrict (liftedUpper hT '' (univ ×ˢ D))) := by
  let f := liftedUpper hT
  let hv := MeasurableEmbedding.subtype_coe upper_isOpen.measurableSet
  refine ⟨(liftedUpper_embedding hT).measurable, ?_⟩
  ext s hs
  have hsm := hv.measurableSet_image.mpr hs
  have he := congrArg (fun μ : Measure Coordinates => μ (Subtype.val '' s))
    (liftedCoordinates_measure hT hD)
  have hpre : liftedCoordinates T ⁻¹' (Subtype.val '' s) = f ⁻¹' s := by
    ext z
    change (∃ a ∈ s, a.val = (f z).val) ↔ f z ∈ s
    exact ⟨fun ⟨a, ha, eq⟩ => (Subtype.ext eq : a = f z) ▸ ha, fun hz => ⟨f z, hz, rfl⟩⟩
  have himage : (Subtype.val : Upper → Coordinates) '' (f '' (univ ×ˢ D)) =
      productCoordinates '' (Ioi T ×ˢ D) := by
    rw [image_image]
    change (productCoordinates ∘ Prod.map Subtype.val id) '' (univ ×ˢ D) = _
    rw [image_comp]
    apply congrArg (fun A : Set (ℝ × ℂ) => productCoordinates '' A)
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.1.property, hw.2⟩
    · intro hz
      exact ⟨(⟨z.1, hz.1⟩, z.2), ⟨mem_univ _, hz.2⟩, rfl⟩
  rw [Measure.map_apply (liftedCoordinates_embedding T).measurable hsm,
    Measure.restrict_apply hsm, hpre, ← himage, ← (hv.injective.injOn (s := (univ : Set Upper))).image_inter (subset_univ _) (subset_univ _)] at he
  rw [Measure.map_apply (liftedUpper_embedding hT).measurable hs,
    Measure.restrict_apply hs, upperVolume, hv.comap_apply]
  exact he

theorem cuspMap_measurable {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) : Measurable (cuspMap e) := by
  let : BorelSpace (ℂ ⧸ e.lattice) := ⟨rfl⟩
  exact (continuous_subtype_val.comp (e.coord.continuous.comp continuous_swap)).measurable

private lemma period_representative {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (x : ℂ) :
    ∃ z ∈ p.region, (QuotientAddGroup.mk z : ℂ ⧸ e.lattice) = QuotientAddGroup.mk x := by
  refine ⟨ZSpan.fract p.basis x, ZSpan.fract_mem_fundamentalDomain _ _, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [← p.span_eq]
  change ZSpan.fract p.basis x - x ∈ Submodule.span ℤ (Set.range p.basis)
  rw [ZSpan.fract_apply, sub_right_comm, sub_self, zero_sub]
  exact Submodule.neg_mem _ (ZSpan.floor p.basis x).property

private lemma period_injective {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) :
    InjOn (QuotientAddGroup.mk : ℂ → ℂ ⧸ e.lattice) p.region := by
  intro a ha b hb he
  have h := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
  rw [← p.span_eq, sub_eq_neg_add] at h
  have hf := (ZSpan.fract_eq_fract p.basis a b).mpr h
  rwa [ZSpan.fract_eq_self.mpr ha, ZSpan.fract_eq_self.mpr hb] at hf

theorem cusp_volume : cuspVolumeStatement := by
  intro H m T e d p geom hT
  let : IsProbabilityMeasure e.horizontalMeasure := ⟨e.probability⟩
  let : SFinite (heightVolume T) := heightVolume_sFinite T
  let hT0 : 0 ≤ T := by linarith
  let f := liftedUpper hT0
  let E := upperAction e.representative
  let q : ℂ → ℂ ⧸ e.lattice := QuotientAddGroup.mk
  let B : Set (Ioi T × ℂ) := univ ×ˢ p.region
  let S := f '' B
  have hB : MeasurableSet B := MeasurableSet.univ.prod (ZSpan.fundamentalDomain_measurableSet _)
  have hS : MeasurableSet (E '' S) :=
    E.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      ((liftedUpper_embedding hT0).measurableSet_image.mpr hB)
  have hlift (z : Ioi T × ℂ) : project H (E (f z)) = cuspMap e (z.1, q z.2) := by
    have he := e.coord_lift (f z)
      (show T < (f z).val 2 by rw [liftedUpper_height]; exact z.1.property)
      (E (f z)) rfl
    have hx : (⟨(f z).val 2, by rw [liftedUpper_height]; exact z.1.property⟩ : Ioi T) = z.1 :=
      Subtype.ext (liftedUpper_height hT0 z)
    rw [liftedUpper_horizontal, hx] at he
    exact he.symm
  have hinj : InjOn (project H) (E '' S) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h
    rw [hlift, hlift] at h
    have hp : (q z.2, z.1) = (q w.2, w.1) := e.coord.injective (Subtype.ext h)
    have he : z = w := Prod.ext (congrArg Prod.snd hp)
      (period_injective p hz.2 hw.2 (congrArg Prod.fst hp))
    rw [he]
  have hregion : project H '' (E '' S) = cuspRegion H e.representative T := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rw [hlift]
      exact (e.coord (q z.2, z.1)).property
    · intro hx
      obtain ⟨⟨u, y⟩, he⟩ := e.coord.surjective ⟨x, hx⟩
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective e.lattice u
      obtain ⟨z, hz, hq⟩ := period_representative p w
      refine ⟨E (f (y, z)), ⟨f (y, z), ⟨(y, z), ⟨mem_univ _, hz⟩, rfl⟩, rfl⟩, ?_⟩
      exact (hlift (y, z)).trans (by
        change (e.coord (q z, y)).val = x
        rw [show q z = q w from hq]
        exact congrArg Subtype.val he)
  have hproj := quotient_section d geom.2.2.1 hS hinj
  have haction := (upperAction_preserving e.representative).restrict_image_emb
    E.toMeasurableEquiv.measurableEmbedding S
  have hcoords := liftedUpper_preserving hT0 (D := p.region) (ZSpan.fundamentalDomain_measurableSet _)
  have hleft := hproj.comp (haction.comp hcoords)
  have hright := (MeasurePreserving.id (heightVolume T)).prod (period_quotient p)
  rw [Measure.prod_smul_right] at hright
  rw [← hright.map_eq, Measure.map_map (cuspMap_measurable e) hright.measurable]
  convert hleft.map_eq using 2
  · funext z
    exact (hlift z).symm
  · exact hregion.symm

theorem mean_zero : meanZeroStatement := by
  intro H m geom T hT d e
  let p (i : Fin e.count) := Classical.choice (exists_horizontal_period (e.endAt i))
  let τ : Fin e.count → Measure (Ioi T) := fun i =>
    (p i).covolume • (heightVolume T).restrict (Subtype.val ⁻¹' (Ioi (2 * T)))
  let : SFinite (heightVolume T) := heightVolume_sFinite T
  let : ∀ i, SFinite (τ i) := fun i => by dsimp [τ]; infer_instance
  refine mean_zero_of_end_measure d e τ (fun i => ?_)
    (fun i => cuspMap_measurable (e.endAt i)) (fun i => ?_)
  · rw [show τ i = _ from rfl, ae_ennreal_smul_measure_eq (period_area (p i)).1.ne']
    exact height_null T hT
  · let : IsProbabilityMeasure (e.endAt i).horizontalMeasure := ⟨(e.endAt i).probability⟩
    change Measure.map (cuspMap (e.endAt i)) ((τ i).prod (e.endAt i).horizontalMeasure) ≤ _
    let μ := (heightVolume T).prod (e.endAt i).horizontalMeasure
    have hle : (τ i).prod (e.endAt i).horizontalMeasure ≤ (p i).covolume • μ := by
      change _ ≤ (p i).covolume • (heightVolume T).prod _
      rw [← Measure.prod_smul_left]
      exact Measure.prod_mono (_root_.smul_le_smul_left (p i).covolume Measure.restrict_le_self) le_rfl
    exact (Measure.map_mono hle (cuspMap_measurable (e.endAt i))).trans (by
      rw [show Measure.map (cuspMap (e.endAt i)) ((p i).covolume • μ) =
        d.measure.restrict (cuspRegion H (e.endAt i).representative T) from
          cusp_volume (e.endAt i) d (p i) geom hT]
      exact Measure.restrict_le_self)

end
end LocalUniformity.Eisenstein.ZEnergy
