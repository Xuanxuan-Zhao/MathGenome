import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration
import Mathlib.Probability.Kernel.Composition.WithDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFactor

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory unitInterval

namespace OrdinaryV89.ApDisintegration

private theorem uniform_probability : IsProbabilityMeasure Specs.uniform := by
  constructor
  rw [Specs.uniform, comap_subtype_coe_apply measurableSet_Ico, image_univ,
    Subtype.range_coe, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

private theorem uniform_inclusion :
    ∃ j : Specs.UniformDomain → I, Measurable j ∧ Specs.uniform.map j = volume := by
  let j : Specs.UniformDomain → I := fun u => ⟨u.val, u.property.1, u.property.2.le⟩
  have hj : Measurable j := measurable_subtype_coe.subtype_mk
  refine ⟨j, hj, unitInterval.measurableEmbedding_coe.map_injective ?_⟩
  rw [Measure.map_map unitInterval.measurableEmbedding_coe.measurable hj]
  change Specs.uniform.map Subtype.val = (volume : Measure I).map Subtype.val
  rw [Specs.uniform, map_comap_subtype_coe measurableSet_Ico,
    unitInterval.measurePreserving_coe.map_eq]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

theorem uniformSampling : Specs.UniformSampling := by
  intro X K mX mK hK hn κ hκ
  let := uniform_probability
  obtain ⟨j, hj, hjmap⟩ := uniform_inclusion
  obtain ⟨s, hs, hmap⟩ := κ.exists_measurable_map_eq_unitInterval
  let S : X × Specs.UniformDomain → K := fun p => s p.1 (j p.2)
  have hS : Measurable S := hs.comp (measurable_fst.prodMk (hj.comp measurable_snd))
  have hpush (x : X) : Specs.uniform.map (fun u => S (x, u)) = κ x := by
    have hx : Measurable (s x) := hs.of_uncurry_left
    change Specs.uniform.map (s x ∘ j) = κ x
    rw [← Measure.map_map hx hj, hjmap, hmap]
  refine ⟨inferInstance, S, hS, hpush, ?_⟩
  intro ν hν
  have hp : Measurable (fun p : X × Specs.UniformDomain => (p.1, S p)) :=
    measurable_fst.prodMk hS
  apply Measure.ext_of_lintegral
  intro g hg
  have hgp : Measurable (fun p : X × Specs.UniformDomain => g (p.1, S p)) := hg.comp hp
  rw [lintegral_map hg hp, lintegral_prod _ hgp.aemeasurable, Measure.lintegral_compProd hg]
  congr with x
  have hx : Measurable (fun u => S (x, u)) :=
    hS.comp (measurable_const.prodMk measurable_id)
  have hgx : Measurable (fun k => g (x, k)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [← hpush x]
  exact (lintegral_map hgx hx).symm

private theorem disintegrate {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace K] [StandardBorelSpace K] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → X} {W : Ω → K} (hB : Measurable B) (hW : AEMeasurable W μ) :
    ∃ κ : Kernel X K, ∃ _ : IsMarkovKernel κ, Specs.Disintegrates μ B W κ := by
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  exact ⟨condDistrib W B μ, inferInstance, compProd_map_condDistrib hB.aemeasurable hW⟩

theorem conditionalLaw : Specs.ConditionalLaw := by
  intro Ω K mΩ mK hK μ hμ m hm W hW
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  have hId : @Measurable Ω Ω mΩ m id :=
    Measurable.of_comap_le (MeasurableSpace.comap_id.trans_le hm)
  obtain ⟨κ, hκ, hLaw⟩ := @disintegrate Ω Ω K mΩ m mK hK μ hμ id W hId hW
  obtain ⟨hU, S, hS, hpush, hprod⟩ := @uniformSampling Ω K m mK hK _ κ hκ
  have : IsFiniteMeasure (@Measure.map Ω Ω mΩ m id μ) :=
    @Measure.isFiniteMeasure_map Ω Ω m mΩ μ _ id
  refine ⟨κ, hκ, hLaw, S, hS, hpush, ?_⟩
  have hF : @Measurable (Ω × Specs.UniformDomain) (Ω × K) (m.prod inferInstance)
      (m.prod mK) (fun p => (p.1, S p)) := measurable_fst.prodMk hS
  have hJ : @Measurable (Ω × Specs.UniformDomain) (Ω × Specs.UniformDomain)
      (mΩ.prod inferInstance) (m.prod inferInstance) (Prod.map id id) :=
    (hId.comp measurable_fst).prodMk measurable_snd
  have hbase := @Measure.map_prod_map Ω Ω Specs.UniformDomain mΩ m inferInstance
    Specs.UniformDomain inferInstance id id μ Specs.uniform inferInstance hId measurable_id
  rw [Measure.map_id] at hbase
  exact ((Measure.map_map hF hJ).symm.trans
    (congrArg (@Measure.map (Ω × Specs.UniformDomain) (Ω × K)
      (m.prod inferInstance) (m.prod mK) (fun p => (p.1, S p))) hbase.symm)).trans
    ((hprod _).trans hLaw)

theorem conditionalTests : Specs.ConditionalTests := by
  intro Ω X K ι E mΩ mX mK hK hι _ _ _ _ _ _ μ hμ B W κ hκ hB hW hLaw f hf hbound
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  have heq := condDistrib_ae_eq_of_measure_eq_compProd hB.aemeasurable hW hLaw.symm
  apply ae_all_iff.mpr
  intro i
  obtain ⟨C, hC⟩ := hbound i
  have hi : Integrable (fun ω => f i (W ω)) μ :=
    (integrable_const C).mono' (((hf i).comp_aemeasurable hW).aestronglyMeasurable)
      (Eventually.of_forall fun ω => hC (W ω))
  have h := condExp_ae_eq_integral_condDistrib hB hW (hf i).stronglyMeasurable hi
  filter_upwards [h, ae_of_ae_map hB.aemeasurable heq] with ω hω hκω
  simpa only [hκω] using hω.symm

theorem factorDisintegration : Specs.FactorDisintegration := by
  intro Ω ι K mΩ hι X mX mK hK μ hμ B W hB hW
  exact disintegrate (measurable_pi_iff.mpr hB) hW

theorem borelSubspaceLaw : Specs.BorelSubspaceLaw := by
  intro Ω X K mΩ mX mK hK μ hμ B W A hB hW hA hmem
  obtain ⟨w, hw⟩ := hmem.exists
  let : Nonempty A := ⟨⟨W w, hw⟩⟩
  let : StandardBorelSpace A := hA.standardBorel
  let e := MeasurableEmbedding.subtype_coe hA
  let W₀ := e.invFun ∘ hW.mk W
  have h₀ : Measurable W₀ := e.measurable_invFun.comp hW.measurable_mk
  have hEq : W =ᵐ[μ] fun ω => (W₀ ω : K) := by
    filter_upwards [hmem, hW.ae_eq_mk] with ω hω heq
    change W ω = (e.invFun (hW.mk W ω) : K)
    rw [← heq]
    exact (congrArg Subtype.val (e.leftInverse_invFun ⟨W ω, hω⟩)).symm
  obtain ⟨κ, hκ, hLaw⟩ := disintegrate (μ := μ) hB h₀.aemeasurable
  refine ⟨W₀, h₀, hEq, κ, hκ, hLaw, ?_, ?_⟩
  · unfold Specs.Disintegrates at *
    have hp : Measurable (Prod.map (id : X → X) (Subtype.val : A → K)) :=
      measurable_fst.prodMk (e.measurable.comp measurable_snd)
    rw [Measure.compProd_map e.measurable, hLaw, Measure.map_map hp (hB.prodMk h₀)]
    apply Measure.map_congr
    filter_upwards [hEq] with ω hω
    exact Prod.ext rfl hω.symm
  · intro x
    rw [Kernel.map_apply' κ e.measurable x hA]
    have : Subtype.val ⁻¹' A = (univ : Set A) := eq_univ_of_forall Subtype.property
    rw [this, measure_univ]

private theorem map_withDensity_pullback {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} {F : Ω → X} (hF : AEMeasurable F μ)
    {d : X → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ F)).map F = (μ.map F).withDensity d := by
  apply Measure.ext_of_lintegral
  intro g hg
  calc
    _ = ∫⁻ a, (g ∘ F) a ∂μ.withDensity (d ∘ F) :=
      lintegral_map' (f := g) (g := F) hg.aemeasurable
        (hF.mono_ac (withDensity_absolutelyContinuous _ _))
    _ = ∫⁻ a, (d ∘ F) a * (g ∘ F) a ∂μ :=
      lintegral_withDensity_eq_lintegral_mul₀ (hd.comp_aemeasurable hF) (hg.comp_aemeasurable hF)
    _ = ∫⁻ x, d x * g x ∂μ.map F := (lintegral_map' (hd.mul hg).aemeasurable hF).symm
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hd hg).symm

theorem densityInvariance : Specs.DensityInvariance := by
  intro Ω X K mΩ mX mK μ hμ B W κ hκ hB hW hLaw d hd _
  obtain ⟨g, hg, rfl⟩ := hd.exists_eq_measurable_comp
  unfold Specs.Disintegrates at *
  rw [map_withDensity_pullback hB.aemeasurable hg, Measure.withDensity_compProd hg, hLaw]
  exact (map_withDensity_pullback (hB.aemeasurable.prodMk hW) (hg.comp measurable_fst)).symm

private theorem compProd_map_rectangle {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace K] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → X} (hB : Measurable B) (κ : Kernel X K) [IsMarkovKernel κ]
    {s : Set X} {t : Set K} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((μ.map B) ⊗ₘ κ) (s ×ˢ t) = ∫⁻ ω in B ⁻¹' s, κ (B ω) t ∂μ := by
  rw [Measure.compProd_apply_prod hs ht, Measure.restrict_map hB hs]
  exact lintegral_map (κ.measurable_coe ht) hB

private theorem map_joint_rectangle {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace K] {μ : Measure Ω} {B : Ω → X} {W : Ω → K}
    (hB : AEMeasurable B μ) (hW : AEMeasurable W μ)
    {s : Set X} {t : Set K} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.map (fun ω => (B ω, W ω))) (s ×ˢ t) = μ (B ⁻¹' s ∩ W ⁻¹' t) := by
  rw [Measure.map_apply_of_aemeasurable (hB.prodMk hW) (hs.prod ht), mk_preimage_prod]

theorem completedBorelVersion : Specs.CompletedBorelVersion := by
  intro Ω K _ _ _ μ W hW
  have h := hW.aemeasurable
  exact ⟨h.mk W, h.measurable_mk, h.ae_eq_mk⟩

private theorem countablyGenerated_coordinates {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    MeasurableSpace.comap (MeasurableSpace.mapNatBool Ω) inferInstance = m := by
  classical
  apply le_antisymm (MeasurableSpace.measurable_mapNatBool Ω).comap_le
  nth_rw 1 [← MeasurableSpace.generateFrom_natGeneratingSequence Ω]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨j, rfl⟩
  refine ⟨{b : ℕ → Bool | b j = true}, measurableSet_singleton true |>.preimage
    (measurable_pi_apply j), ?_⟩
  ext ω
  simp [MeasurableSpace.mapNatBool]

theorem moduloNullDisintegration : Specs.ModuloNullDisintegration := by
  intro Ω K mΩ mK hK μ hμ hsep m hm W hW
  obtain ⟨n, hn, hngen, hevents⟩ := @ApFactor.countablyGeneratedModuloNull Ω mΩ μ hμ hsep m hm
  let B := @MeasurableSpace.mapNatBool Ω n hngen
  have hfield : MeasurableSpace.comap B inferInstance = n :=
    @countablyGenerated_coordinates Ω n hngen
  have hBm : Measurable[m] B := Measurable.of_comap_le (hfield.trans_le hn)
  have hB : @Measurable Ω (ℕ → Bool) mΩ _ B :=
    Measurable.of_comap_le (hfield.trans_le (hn.trans hm))
  have hIdm : @Measurable Ω Ω mΩ m id :=
    Measurable.of_comap_le (MeasurableSpace.comap_id.trans_le hm)
  have hIdmae : @AEMeasurable Ω Ω m mΩ id μ := ⟨id, hIdm, EventuallyEq.rfl⟩
  have hrep (s : Set Ω) (hs : MeasurableSet[m] s) :
      ∃ v : Set (ℕ → Bool), MeasurableSet v ∧ s =ᵐ[μ] B ⁻¹' v := by
    obtain ⟨s', hs', heq⟩ := hevents s hs
    rw [← hfield] at hs'
    obtain ⟨v, hv, rfl⟩ := hs'
    exact ⟨v, hv, heq⟩
  obtain ⟨κ, hκ, hLaw⟩ := @disintegrate Ω (ℕ → Bool) K mΩ _ mK hK μ hμ B W hB hW
  let κm : @Kernel Ω K m mK := κ.comap B hBm
  have : IsMarkovKernel κm := Kernel.IsMarkovKernel.comap κ hBm
  have : IsFiniteMeasure (@Measure.map Ω Ω mΩ m id μ) :=
    @Measure.isFiniteMeasure_map Ω Ω m mΩ μ _ id
  refine ⟨B, hBm, hrep, κ, hκ, hLaw, ?_⟩
  change @Specs.Disintegrates Ω Ω K mΩ m mK μ id W κm
  unfold Specs.Disintegrates at *
  apply @Measure.ext_prod Ω K m mK
  intro s t hs ht
  obtain ⟨v, hv, heq⟩ := hrep s hs
  have hrect := congrArg (fun ν : Measure ((ℕ → Bool) × K) => ν (v ×ˢ t)) hLaw
  have hBae : @AEMeasurable Ω (ℕ → Bool) _ mΩ B μ := ⟨B, hB, EventuallyEq.rfl⟩
  rw [@compProd_map_rectangle Ω (ℕ → Bool) K mΩ _ mK μ _ B hB κ hκ v t hv ht,
    @map_joint_rectangle Ω (ℕ → Bool) K mΩ _ mK μ B W hBae hW v t hv ht] at hrect
  have hr := @map_joint_rectangle Ω Ω K mΩ m mK μ id W hIdmae hW s t hs ht
  calc
    _ = ∫⁻ ω in s, κ (B ω) t ∂μ :=
      @compProd_map_rectangle Ω Ω K mΩ m mK μ _ id hIdm κm _ s t hs ht
    _ = ∫⁻ ω in B ⁻¹' v, κ (B ω) t ∂μ := by rw [Measure.restrict_congr_set heq]
    _ = μ (B ⁻¹' v ∩ W ⁻¹' t) := hrect
    _ = μ (s ∩ W ⁻¹' t) := measure_congr (heq.symm.inter EventuallyEq.rfl)
    _ = _ := hr.symm

end OrdinaryV89.ApDisintegration
