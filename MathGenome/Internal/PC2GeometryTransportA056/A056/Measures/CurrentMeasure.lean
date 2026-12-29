import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorBounds
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRepresentation

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff CompactlySupported Distributions
namespace A056.CurrentMeasure
open RadonRepresentation
variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma compactPre {K : Set (E N)} (hc : IsCompact K) (hs : K ⊆ U) :
    IsCompact ((Subtype.val : U → E N) ⁻¹' K) := by
  apply IsInducing.subtypeVal.isEmbedding.isCompact_iff.mpr
  exact (image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → E N) from
    fun x hx => ⟨⟨x,hs hx⟩,rfl⟩)).symm ▸ hc

private def res (U : Opens (E N)) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    𝓓(U,V) →ₗ[ℝ] tests (U : Set (E N)) V ∞ where
  toFun f :=
    ⟨⟨⟨_, f.continuous.comp (continuous_subtype_val (p := (· ∈ (U : Set (E N)))))⟩,
      (compactPre f.hasCompactSupport f.tsupport_subset).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_comp_subset_preimage f continuous_subtype_val)⟩,
      f, f.contDiff, fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma res_inj : Function.Injective (res U V) := by
  intro f g h
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · exact congrArg (fun a : tests (U : Set (E N)) V ∞ => a.val ⟨x,hx⟩) h
  · exact (image_eq_zero_of_notMem_tsupport (fun h => hx (f.tsupport_subset h))).trans
      (image_eq_zero_of_notMem_tsupport (fun h => hx (g.tsupport_subset h))).symm

private lemma res_surj : Function.Surjective (res U V) := by
  intro f
  obtain ⟨g,hg,eg⟩ := f.property
  let F := Subtype.val.extend (⇑f.val) 0
  have eq (x : U) : F x = f.val x := Subtype.val_injective.extend_apply _ _ _
  have sub : tsupport F ⊆ Subtype.val '' tsupport f.val :=
    f.val.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hs : tsupport F ⊆ U := sub.trans (Subtype.coe_image_subset _ _)
  have hd : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · apply hg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      exact (eq ⟨y,hy⟩).trans (eg _).symm
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))
  refine ⟨⟨F,hd,f.val.hasCompactSupport.extend_zero continuous_subtype_val,hs⟩,?_⟩
  exact Subtype.ext (CompactlySupportedContinuousMap.ext eq)

private def equivTests (U : Opens (E N)) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    𝓓(U,V) ≃ₗ[ℝ] tests (U : Set (E N)) V ∞ :=
  LinearEquiv.ofBijective (res U V) ⟨res_inj,res_surj⟩

private lemma res_support (f : 𝓓(U,V)) :
    tsupport f ⊆ Subtype.val '' tsupport (res U V f).val := by
  apply closure_minimal _ (((res U V f).val.hasCompactSupport.isCompact.image
    continuous_subtype_val).isClosed)
  intro x hx
  exact ⟨⟨x,f.tsupport_subset (subset_closure hx)⟩, subset_closure hx,rfl⟩
end

private def functionalOf (T : Current U m) :=
  T.toLinearMap.comp (equivTests U (Covector N m)).symm.toLinearMap

private lemma apply_res (T : Current U m) (α : TestForm U m) :
    functionalOf T (res U _ α) = T α :=
  congrArg T ((equivTests U _).symm_apply_apply α)

private lemma rep_iff (T : Current U m) (ν : CurrentVectorMeasure U m) :
    CurrentRepresentation T ν ↔ Represents (functionalOf T) ν := by
  constructor
  · rintro ⟨hr,τ,hm,hu,hp,he⟩
    refine ⟨hr,τ,hm,?_,hp,?_⟩
    · simpa only [massNorm_eq_norm] using! hu
    intro f
    obtain ⟨α,rfl⟩ := res_surj f
    rw [apply_res]
    exact he α
  · rintro ⟨hr,τ,hm,hu,hp,he⟩
    refine ⟨hr,τ,hm,?_,hp,fun α => (apply_res T α).symm.trans (he _)⟩
    simpa only [massNorm_eq_norm] using! hu

private lemma mass_eq (T : Current U m) (V : Opens (E N)) :
    currentMassOn T V = unitSup (functionalOf T) (Subtype.val ⁻¹' (V : Set (E N))) := by
  apply le_antisymm
  · refine iSup_le fun α => iSup_le fun hs => iSup_le fun hb =>
      le_iSup_of_le (res U _ α) (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
    · exact (tsupport_comp_subset_preimage α continuous_subtype_val).trans (preimage_mono hs)
    · intro x
      simpa only [comass_eq_norm] using! hb x.val
    · rw [apply_res]
  · refine iSup_le fun f => ?_
    obtain ⟨α,rfl⟩ := res_surj f
    refine iSup_le fun hs => iSup_le fun hb =>
      le_iSup_of_le α (le_iSup_of_le ((res_support α).trans (image_subset_iff.mpr hs))
        (le_iSup_of_le ?_ ?_))
    · intro x
      rw [comass_eq_norm]
      by_cases hx : x ∈ U
      · exact hb ⟨x,hx⟩
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (α.tsupport_subset h)),norm_zero]
        exact zero_le_one
    · rw [apply_res]

private lemma bounded {X : Set (E N)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : tests X V ∞ →ₗ[ℝ] ℝ} (s : Set ↥X) (hf : unitSup L s < ⊤)
    (f : tests X V ∞) (hs : tsupport f.val ⊆ s)
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ x, ‖f.val x‖ ≤ r) :
    |L f| ≤ (unitSup L s).toReal * r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have : f = 0 := Subtype.ext (CompactlySupportedContinuousMap.ext fun x =>
      norm_le_zero_iff.mp (hb x))
    simp [this]
  have aux (a : ℝ) (ha : |a| = r⁻¹) : a * L f ≤ (unitSup L s).toReal := by
    have he : ENNReal.ofReal (L (a • f)) ≤ unitSup L s := by
      refine le_iSup_of_le (a • f) (le_iSup_of_le
        ((tsupport_smul_subset_right (fun _ => a) (⇑f.val)).trans hs) (le_iSup_of_le ?_ le_rfl))
      intro x
      change ‖a • f.val x‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,ha,inv_mul_le_iff₀ h,mul_one]
      exact hb x
    rw [map_smul,smul_eq_mul] at he
    exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp he
  rw [mul_comm, ← inv_mul_le_iff₀ h, ← abs_of_pos (inv_pos.mpr h), ← abs_mul, abs_le]
  exact ⟨neg_le.mp (by rw [← neg_mul]; exact aux _ (by rw [abs_neg,abs_of_pos (inv_pos.mpr h)])),
    aux _ (abs_of_pos (inv_pos.mpr h))⟩

private lemma localBound {T : Current U m} (h : HasLocallyFiniteMass T) :
    LocalBound (functionalOf T) := by
  intro W
  let V : Opens (E N) := ⟨Subtype.val '' W.val,
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ W.property.1⟩
  have hc : IsCompact ((Subtype.val : U → E N) '' closure W.val) :=
    W.property.2.image continuous_subtype_val
  have hs : closure (V : Set (E N)) ⊆ Subtype.val '' closure W.val :=
    closure_minimal (image_mono subset_closure) hc.isClosed
  have hf := h V (hc.of_isClosed_subset isClosed_closure hs)
    (hs.trans (Subtype.coe_image_subset _ _))
  rw [mass_eq] at hf
  exact ⟨_,ENNReal.toReal_nonneg,fun f hf' => bounded _ hf f
    (hf'.trans (subset_preimage_image _ _))⟩

private lemma mass_rep {T : Current U m} {ν : CurrentVectorMeasure U m}
    (h : CurrentRepresentation T ν) (V : Opens (E N)) :
    currentMassOn T V = ν.variation (Subtype.val ⁻¹' (V : Set (E N))) := by
  rw [mass_eq]
  exact ((RadonRepresentation.representation U.isOpen le_rfl (functionalOf T)).2 ν
    ((rep_iff T ν).mp h) |>.2 _ (V.isOpen.preimage continuous_subtype_val)).symm

theorem representation : CurrentMeasureSpec.representation := by
  intro N U m T h
  have ex : ∃! ν, CurrentRepresentation T ν := by
    simp_rw [rep_iff]
    exact (RadonRepresentation.representation U.isOpen le_rfl _).1.mp (localBound h)
  have he : currentMeasure T h = ex.exists.choose.variation := by
    unfold currentMeasure
    rw [dite_eq_left ex.exists]
  refine ⟨ex,fun ν hν => ?_, fun V => ?_⟩
  · rw [ex.unique hν ex.exists.choose_spec]
    exact he
  · rw [he]
    exact mass_rep ex.exists.choose_spec V

private lemma finite_rep {T : Current U m} {ν : CurrentVectorMeasure U m}
    (h : CurrentRepresentation T ν) : HasLocallyFiniteMass T := by
  have := h.1.2.1
  intro V hc hs
  rw [mass_rep h]
  exact lt_of_le_of_lt (measure_mono (preimage_mono subset_closure))
    (compactPre hc hs).measure_lt_top

private lemma uniqueCurrent {ν : CurrentVectorMeasure U m} {S T : Current U m}
    (hS : CurrentRepresentation S ν) (hT : CurrentRepresentation T ν) : S = T := by
  have e := (functional (V := Covector N m) U.isOpen ∞ ν).unique
    ((rep_iff S ν).mp hS) ((rep_iff T ν).mp hT)
  apply ContinuousLinearMap.ext
  intro α
  rw [← apply_res, ← apply_res T, e]

private abbrev continuousNorm (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance : ContinuousENorm (ExteriorVector N m) := continuousNorm (ExteriorVector N m)

private lemma unit_integrable {μ : Measure ↥U} (hr : IsRadon μ)
    {τ : U → ExteriorVector N m} (hm : @Measurable _ _ _ (borel _) τ)
    (hu : ∀ᵐ x ∂μ, ‖τ x‖ = 1) : LocallyIntegrable τ μ := by
  have := hr.2.1
  have := U.isOpen.locallyCompactSpace
  let := borel (ExteriorVector N m)
  have : BorelSpace (ExteriorVector N m) := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ (ExteriorVector N m)
  apply locallyIntegrable_iff.mpr
  intro K hK
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  refine (integrable_const (μ := μ.restrict K) (1 : ℝ)).mono' (f := τ) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae hu] with x hx using hx.le

private lemma action {μ : Measure ↥U} {τ : U → ExteriorVector N m}
    (hi : LocallyIntegrable τ μ) :
    ∃ T : Current U m, ∀ α : TestForm U m, T α = ∫ x : U, τ x (α x) ∂μ := by
  let F := Subtype.val.extend τ 0
  have eq (x : U) : F x = τ x := Subtype.val_injective.extend_apply _ _ _
  have emb := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have hh : LocallyIntegrableOn F U (μ.map Subtype.val) := by
    erw [← locallyIntegrable_comap U.isOpen.measurableSet, emb.comap_map]
    simpa only [eq] using hi
  refine ⟨densityCurrent U _ F hh, fun α => ?_⟩
  erw [densityCurrent_apply, emb.integral_map]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg
    (fun l : ExteriorVector N m => l (α x)) (eq x))

theorem converse : CurrentMeasureSpec.converse := by
  intro N U m ν
  have := U.isOpen.locallyCompactSpace
  obtain ⟨τ,hm,hu,hp⟩ := ν.polar
  obtain ⟨T,he⟩ := action (unit_integrable ν.variation_radon hm hu)
  have ht : CurrentRepresentation T ν :=
    ⟨ν.variation_radon,τ,hm,by simpa only [massNorm_eq_norm] using hu,hp,he⟩
  exact ⟨⟨T,ht,fun _ hs => uniqueCurrent hs ht⟩,fun _ => finite_rep⟩

private lemma restrictedRep {ν : CurrentVectorMeasure U m}
    {τ : U → ExteriorVector N m} (hm : @Measurable _ _ _ (borel _) τ)
    (hu : ∀ᵐ x ∂ν.variation, ‖τ x‖ = 1)
    (hp : ∀ W, ν.val W = (ν.variation.restrict W.val).withDensityᵥ τ)
    {s : Set ↥U} (hs : MeasurableSet s) :
    ∃ (S : Current U m) (ρ : CurrentVectorMeasure U m), CurrentRepresentation S ρ ∧
      (∀ W, ρ.val W = (ν.val W).restrict s) ∧ ρ.variation = ν.variation.restrict s ∧
      ∀ α : TestForm U m, S α = ∫ x in s, τ x (α x) ∂ν.variation := by
  have := U.isOpen.locallyCompactSpace
  have := ν.variation_radon.2.1
  let μ := ν.variation.restrict s
  have hr : IsRadon μ := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have hu' : ∀ᵐ x ∂μ, ‖τ x‖ = 1 := ae_restrict_of_ae hu
  have hi := unit_integrable hr hm hu'
  obtain ⟨S,he⟩ := action hi
  obtain ⟨⟨ρ,hρ⟩,hv⟩ := LocalVectorMeasure.density μ hr τ hi
  have eq : ρ.variation = μ := by
    rw [hv ρ hρ]
    refine (withDensity_congr_ae ?_).trans withDensity_one
    filter_upwards [hu'] with x hx
    rw [← ofReal_norm,hx,ENNReal.ofReal_one]; rfl
  refine ⟨S,ρ,⟨ρ.variation_radon,τ,hm,?_,?_,?_⟩,?_,eq,he⟩
  · rw [eq]
    simpa only [massNorm_eq_norm] using hu'
  · rw [eq]
    exact hρ
  · rw [eq]
    exact he
  intro W
  have hiW : Integrable τ (ν.variation.restrict W.val) :=
    ((unit_integrable ν.variation_radon hm hu).integrableOn_isCompact
      W.property.2).mono_set subset_closure
  rw [hρ,hp]
  unfold μ
  rw [← Measure.restrict_comm hs]
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hiW (ht.inter hs),
    withDensityᵥ_apply (show Integrable τ ((ν.variation.restrict W.val).restrict s) from hiW.integrableOn) ht, Measure.restrict_restrict ht]

private lemma restriction_unique {A : Set (E N)} {T S : Current U m}
    (h : HasLocallyFiniteMass T) (ha : MeasurableSet A) (hs : IsCurrentRestriction T S A) :
    restrictCurrent T h A ha = S := by
  have ex : ∃ R, IsCurrentRestriction T R A := ⟨S,hs⟩
  unfold restrictCurrent
  rw [dite_eq_left ex]
  obtain ⟨ν,ρ,ht,hr,he⟩ := ex.choose_spec
  obtain ⟨ν',ρ',ht',hr',he'⟩ := hs
  have e := (representation T h).1.unique ht ht'
  subst ν'
  have e' : ρ = ρ' := Subtype.ext (funext fun W => (he W).trans (he' W).symm)
  subst ρ'
  exact uniqueCurrent hr hr'

theorem restriction : CurrentMeasureSpec.restriction := by
  intro N U m T h A ha
  obtain ⟨ν,ht⟩ := (representation T h).1.exists
  obtain ⟨_,τ,hm,hu,hp,_⟩ := id ht
  simp only [massNorm_eq_norm] at hu
  obtain ⟨S,ρ,hr,he,hv,_⟩ := restrictedRep (ν := ν) hm hu hp (ha.preimage measurable_subtype_coe)
  have hs : IsCurrentRestriction T S A := ⟨ν,ρ,ht,hr,he⟩
  rw [restriction_unique h ha hs]
  refine ⟨hs,finite_rep hr,?_⟩
  rw [(representation S (finite_rep hr)).2.1 ρ hr,(representation T h).2.1 ν ht,hv]

theorem restriction_apply {T : Current U m} (h : HasLocallyFiniteMass T)
    {ν : CurrentVectorMeasure U m} (ht : CurrentRepresentation T ν)
    {τ : U → ExteriorVector N m} (hm : @Measurable _ _ _ (borel _) τ)
    (hu : ∀ᵐ x ∂ν.variation, massNorm (τ x) = 1)
    (hp : ∀ W, ν.val W = (ν.variation.restrict W.val).withDensityᵥ τ)
    {A : Set (E N)} (ha : MeasurableSet A) (α : TestForm U m) :
    restrictCurrent T h A ha α = ∫ x in Subtype.val ⁻¹' A, τ x (α x) ∂ν.variation := by
  simp only [massNorm_eq_norm] at hu
  obtain ⟨S,ρ,hr,he,_,hf⟩ := restrictedRep (ν := ν) hm hu hp (ha.preimage measurable_subtype_coe)
  rw [restriction_unique h ha (show IsCurrentRestriction T S A from ⟨ν,ρ,ht,hr,he⟩)]
  exact hf α

theorem locality : CurrentMeasureSpec.locality := by
  intro N U m T h A B ha hb α he
  obtain ⟨ν,ht⟩ := (representation T h).1.exists
  obtain ⟨_,τ,hm,hu,hp,_⟩ := id ht
  rw [restriction_apply h ht hm hu hp ha,restriction_apply h ht hm hu hp hb,
    ← integral_indicator (ha.preimage measurable_subtype_coe),
    ← integral_indicator (hb.preimage measurable_subtype_coe)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x.val ∈ tsupport α
  · have hh := Set.ext_iff.mp he x.val
    simp only [mem_inter_iff,hx,and_true] at hh
    have hh' : x ∈ Subtype.val ⁻¹' A ↔ x ∈ Subtype.val ⁻¹' B := hh
    by_cases h : x ∈ Subtype.val ⁻¹' A
    · rw [indicator_of_mem h, indicator_of_mem (hh'.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hh'.mpr h)]
  · simp [indicator,image_eq_zero_of_notMem_tsupport hx]

private lemma vanishes_iff {T : Current U m} (h : HasLocallyFiniteMass T) (V : Opens (E N)) :
    currentVanishesOn T V ↔ currentMeasure T h (Subtype.val ⁻¹' (V : Set (E N))) = 0 := by
  constructor
  · intro hv
    rw [← (representation T h).2.2 V]
    exact le_bot_iff.mp (iSup_le fun α => iSup_le fun hs => iSup_le fun _ => by
      rw [hv α hs,ENNReal.ofReal_zero]; exact le_rfl)
  intro hz α hs
  obtain ⟨ν,ht⟩ := (representation T h).1.exists
  rw [(representation T h).2.1 ν ht] at hz
  obtain ⟨_,τ,_,_,_,he⟩ := ht
  rw [he]
  apply integral_eq_zero_of_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
  change τ x (α x) = 0
  rw [image_eq_zero_of_notMem_tsupport (show x.val ∉ tsupport α from fun hy => hx (hs hy)),
    map_zero]

theorem support : CurrentMeasureSpec.support := by
  intro N U m T h
  ext x
  constructor
  · rintro ⟨hx,hv⟩
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    rw [Measure.mem_support_iff_forall,nhds_subtype_eq_comap]
    intro s hs
    obtain ⟨V,⟨hxV,ho⟩,hsub⟩ := ((nhds_basis_opens x).comap _).mem_iff.mp hs
    exact lt_of_lt_of_le (pos_of_ne_zero (mt (vanishes_iff h ⟨V,ho⟩).mpr
      (hv ⟨V,ho⟩ hxV))) (measure_mono hsub)
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.property,fun V hv hz => ?_⟩
    exact (Measure.mem_support_iff_forall y |>.mp hy _
      ((V.isOpen.preimage continuous_subtype_val).mem_nhds hv)).ne' ((vanishes_iff h V).mp hz)

private lemma cast_support {i j : ℤ} (e : i+1 = j) (α : TestForm U i) :
    tsupport ((Eq.mp (congrArg (fun k => TestForm U i →L[ℝ] TestForm U k) e)
      (formD U i)) α) ⊆ tsupport α := by
  subst j
  exact formD_support α

theorem boundarySupport : CurrentMeasureSpec.boundarySupport := by
  intro N U m T x hx
  exact ⟨hx.1, fun V hv hz => hx.2 V hv fun α hα =>
    hz (boundaryD U m α) ((cast_support (sub_add_cancel m 1) α).trans hα)⟩

theorem restriction_of_support_subset {T : Current U m} (h : HasLocallyFiniteMass T)
    {A : Set (E N)} (ha : MeasurableSet A) {α : TestForm U m} (hs : tsupport α ⊆ A) :
    restrictCurrent T h A ha α = T α := by
  obtain ⟨ν,ht⟩ := (representation T h).1.exists
  obtain ⟨_,τ,hm,hu,hp,he⟩ := id ht
  rw [restriction_apply h ht hm hu hp ha, he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (show x.val ∉ tsupport α from fun hy => hx (hs hy)),
    map_zero]

theorem restriction_congr {T : Current U m} (h : HasLocallyFiniteMass T)
    {A : Set (E N)} (ha : MeasurableSet A) {α β : TestForm U m} (he : EqOn α β A) :
    restrictCurrent T h A ha α = restrictCurrent T h A ha β := by
  obtain ⟨ν,ht⟩ := (representation T h).1.exists
  obtain ⟨_,τ,hm,hu,hp,_⟩ := id ht
  rw [restriction_apply h ht hm hu hp ha, restriction_apply h ht hm hu hp ha]
  exact setIntegral_congr_fun (ha.preimage measurable_subtype_coe) fun x hx =>
    congrArg (τ x) (he hx)

end A056.CurrentMeasure

namespace A056.CurrentMeasure
abbrev currentMeasure := @A056.currentMeasure
abbrev restrictCurrent := @A056.restrictCurrent
end A056.CurrentMeasure
