import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.VectorPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalSignedRepresentation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported
namespace A056
namespace RadonCompactness
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]

private lemma diagonal (a : ℕ → ℕ × ℕ → ℝ) (b : ℕ × ℕ → ℝ)
    (h : ∀ i p, ‖a i p‖ ≤ b p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p, CauchySeq (fun i => a (φ i) p) := by
  obtain ⟨y, -, φ, hm, ht⟩ := (isCompact_univ_pi (fun p => isCompact_Icc
    (a := -b p) (b := b p))).tendsto_subseq (x := a)
    (fun i p _ => abs_le.mp (by simpa using h i p))
  exact ⟨φ, hm, fun p => (tendsto_pi_nhds.mp ht p).cauchySeq⟩

private lemma extract (μ : ℕ → Measure X) (hr : ∀ i, IsRadon (μ i))
    (hb : ∀ K : Set X, IsCompact K → (⨆ i, μ i K) < ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : C_c(X, ℝ),
      ∃ a, Tendsto (fun i => ∫ x, f x ∂μ (φ i)) atTop (𝓝 a) := by
  let K := CompactExhaustion.choice X
  let (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp (K.isCompact n)
  let (i : ℕ) : IsLocallyFiniteMeasure (μ i) := (hr i).2.1
  let R (n : ℕ) (f : C_c(X, ℝ)) : C(K n, ℝ) :=
    ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  let (n : ℕ) : Nonempty (range (R n)) := ⟨⟨_, mem_range_self 0⟩⟩
  let d (n : ℕ) := TopologicalSpace.denseSeq (range (R n))
  choose g hg using fun n j => (d n j).property
  let B (n : ℕ) := (⨆ i, μ i (K n)).toReal + 1
  have bp (n : ℕ) : 0 < B n := by unfold B; positivity
  have bound (n i : ℕ) : (μ i).real (K n) ≤ B n :=
    (ENNReal.toReal_mono (hb _ (K.isCompact n)).ne (le_iSup (fun j => μ j (K n)) i)).trans
      (le_add_of_nonneg_right zero_le_one)
  let A (i n : ℕ) (f : C_c(X, ℝ)) := ∫ x in K n, f x ∂μ i
  have est (i n : ℕ) (f : C_c(X, ℝ)) : ‖A i n f‖ ≤ ‖R n f‖ * B n :=
    (norm_setIntegral_le_of_norm_le_const (K.isCompact n).measure_lt_top
      (fun x hx => (R n f).norm_coe_le_norm ⟨x,hx⟩)).trans
        (mul_le_mul_of_nonneg_left (bound n i) (norm_nonneg _))
  obtain ⟨φ, hm, hc⟩ := diagonal (fun i p => A i p.1 (g p.1 p.2))
    (fun p => ‖R p.1 (g p.1 p.2)‖ * B p.1) (fun i p => est i _ _)
  refine ⟨φ, hm, fun f => ?_⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  have eq (i : ℕ) : (∫ x, f x ∂μ i) = A i n f :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (mt (@hn x) hx)).symm
  simp_rw [eq]
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq (range (R n))).exists_dist_lt
    ⟨_,mem_range_self f⟩ (show 0 < ε / 3 / B n from div_pos (by positivity) (bp n))
  change dist (R n f) (d n j).val < _ at hj
  rw [← hg, dist_eq_norm_sub, lt_div_iff₀ (bp n)] at hj
  have close (i : ℕ) : dist (A i n f) (A i n (g n j)) < ε / 3 := by
    unfold A
    rw [dist_eq_norm_sub, ← integral_sub f.integrable.integrableOn (g n j).integrable.integrableOn]
    exact (est i n (f - g n j)).trans_lt hj
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc (n,j)) (ε/3) (by positivity)
  refine ⟨N, fun i hi k hk => ?_⟩
  have h := hN i hi k hk
  change dist (A (φ i) n (g n j)) (A (φ k) n (g n j)) < ε / 3 at h
  exact (dist_triangle4 _ (A (φ i) n (g n j)) (A (φ k) n (g n j)) _).trans_lt
    (by linarith [close (φ i), close (φ k), dist_comm (A (φ k) n f) (A (φ k) n (g n j))])

open CompactlySupportedContinuousMap

private lemma cutoff (μ : Measure X) (hr : IsRadon μ)
    {K O : Set X} (hK : IsCompact K) (f : C_c(X, ℝ))
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (he : ∀ x ∈ K, f x = 1)
    (hs : tsupport f ⊆ O) :
    μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) ∧ ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ O := by
  have := hr.2.1
  have := hr.2.2.1
  have a := RealRMK.rieszMeasure_le_of_eq_one (integralPositiveLinearMap μ)
    (f := f) (fun x => (hf x).1) hK he
  have b := RealRMK.le_rieszMeasure_tsupport_subset (integralPositiveLinearMap μ) hf hs
  rw [RealRMK.rieszMeasure_integralPositiveLinearMap] at a b
  exact ⟨a,b⟩

end RadonCompactness
open RadonCompactness CompactlySupportedContinuousMap
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]

theorem positiveRadonCompactness (μ : ℕ → Measure X) (hr : ∀ i, IsRadon (μ i))
    (hb : ∀ K : Set X, IsCompact K → (⨆ i, μ i K) < ∞) :
    ∃ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ ∧ IsRadon ν ∧
      VaguelyConverges atTop (μ ∘ φ) ν ∧
      (∀ O : Set X, IsOpen O → ν O ≤ liminf (fun i => μ (φ i) O) atTop) ∧
      (∀ K : Set X, IsCompact K → limsup (fun i => μ (φ i) K) atTop ≤ ν K) := by
  obtain ⟨φ, hm, ht⟩ := extract μ hr hb
  choose L hL using ht
  have (i : ℕ) : IsLocallyFiniteMeasure (μ i) := (hr i).2.1
  let A (i : ℕ) := integralPositiveLinearMap (μ (φ i))
  have H (f : C_c(X, ℝ)) : Tendsto (fun i => A i f) atTop (𝓝 (L f)) := hL f
  let P : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (H (f+g))
        (by simpa only [map_add] using (H f).add (H g))
      map_smul' := fun c f => tendsto_nhds_unique (H (c • f))
        (by simpa only [map_smul, RingHom.id_apply] using (H f).const_smul c) }
    (fun f hf => ge_of_tendsto' (H f) fun i => (A i).map_nonneg hf)
  let ν := RealRMK.rieszMeasure P
  have hν : IsRadon ν := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hv : VaguelyConverges atTop (μ ∘ φ) ν := by
    intro f
    unfold ν
    rw [RealRMK.integral_rieszMeasure]
    exact hL f
  have bounds (K O : Set X) (hK : IsCompact K) (hO : IsOpen O) (hs : K ⊆ O) :
      ν K ≤ liminf (fun i => μ (φ i) O) atTop ∧
      limsup (fun i => μ (φ i) K) atTop ≤ ν O := by
    obtain ⟨g,he,hc,hts,hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hs
    let f : C_c(X, ℝ) := ⟨g,hc⟩
    have a := cutoff ν hν hK f hg (fun _ hx => he hx) hts
    have b (i : ℕ) := cutoff (μ (φ i)) (hr _) hK f hg (fun _ hx => he hx) hts
    have t := ENNReal.tendsto_ofReal (hv f)
    exact ⟨a.1.trans (t.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun i => (b i).2))),
      (limsup_le_limsup (Eventually.of_forall fun i => (b i).1)).trans (t.limsup_eq.le.trans a.2)⟩
  refine ⟨φ,ν,hm,hν,hv,?_,?_⟩
  · intro O hO
    rw [hO.measure_eq_iSup_isCompact ν]
    exact iSup_le fun K => iSup_le fun hs => iSup_le fun hK => (bounds K O hK hO hs).1
  · intro K hK
    rw [hK.measure_eq_iInf_isOpen]
    exact le_iInf fun O => le_iInf fun hs => le_iInf fun hO => (bounds K O hK hO hs).2

namespace RadonCompactness
open ContinuousLinearMap

private lemma signedDensity (m : Measure X) (g : X → ℝ) (hg : Continuous g)
    (hi : Integrable g m) (f : C_c(X, ℝ)) [IsFiniteMeasure m] :
    (∫ᵛ x, f x ∂•(m.withDensityᵥ g)) = ∫ x, f x * g x ∂m := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have he : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = (lsmul ℝ ℝ).flip := by
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    exact mul_comm a b
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi, he,
    VectorMeasure.integral_sub_vectorMeasure (LocalSigned.integrable _ f)
      (LocalSigned.integrable _ f), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul (hg.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul ((show Continuous (fun x => -g x) from hg.neg).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have aux (a : X → ℝ) (ha : Continuous a) :
      Integrable (fun x => max (a x) 0 * f x) m :=
    ((ha.max continuous_const).mul f.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_left)
  rw [← integral_sub (aux g hg) (aux (fun x => -g x) hg.neg)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma compactPreimage {K : Set X} (hK : IsCompact K) :
    IsCompact ((Prod.fst : X × Y → X) ⁻¹' K) := by
  simpa [Set.prod_eq] using hK.prod (isCompact_univ (X := Y))

private def pull (f : C_c(X, ℝ)) : C_c(X × Y, ℝ) :=
  ⟨⟨fun z => f z.1, f.continuous.comp continuous_fst⟩, by
    apply (compactPreimage (Y := Y) f.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage continuous_fst)
    exact fun z hz => subset_tsupport f hz⟩

private lemma localFinite (m : Measure (X × Y)) (hm : IsRadon m) (U : RCOpen X) :
    IsFiniteMeasure (m.restrict (Prod.fst ⁻¹' U.val)) := by
  have := hm.2.1
  exact ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono (preimage_mono subset_closure)).trans_lt
              (compactPreimage U.property.2).measure_lt_top⟩

private lemma barycenter (m : Measure (X × Y)) (hm : IsRadon m)
    (a : Y → V) (ha : Continuous a) (hb : ∀ y, ‖a y‖ ≤ 1) :
    ∃ ν : LocalVectorMeasure X V,
      (∀ U : RCOpen X, ν.val U =
        ((m.restrict (Prod.fst ⁻¹' U.val)).withDensityᵥ (fun z => a z.2)).map Prod.fst) ∧
      ∀ O : Set X, IsOpen O → ν.variation O ≤ m (Prod.fst ⁻¹' O) := by
  letI := FiniteDimensional.complete ℝ V
  let M (U : RCOpen X) := m.restrict (Prod.fst ⁻¹' U.val)
  have (U : RCOpen X) : IsFiniteMeasure (M U) := localFinite m hm U
  let b (z : X × Y) := a z.2
  have hi (U : RCOpen X) : Integrable b (M U) :=
    Integrable.of_bound (ha.comp continuous_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun z => hb z.2)
  let q (U : RCOpen X) := ((M U).withDensityᵥ b).map Prod.fst
  have bd (U : RCOpen X) : (q U).variation ≤ (M U).map Prod.fst := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro E hE
    unfold q
    rw [VectorMeasure.map_apply _ measurable_fst hE, Measure.map_apply measurable_fst hE,
      withDensityᵥ_apply (hi U) (measurable_fst hE)]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc
      _ ≤ ∫⁻ _ in Prod.fst ⁻¹' E, (1 : ℝ≥0∞) ∂M U := lintegral_mono fun z =>
        by rw [← ofReal_norm_eq_enorm]; exact (ENNReal.ofReal_le_ofReal (hb z.2)).trans_eq ENNReal.ofReal_one
      _ = _ := by simp
  have hc : CompatibleRestrictions q := by
    refine ⟨fun U => isFiniteMeasure_of_le _ (bd U), fun U W h => ?_⟩
    unfold q
    rw [VectorMeasure.restrict_map _ measurable_fst U.property.1.measurableSet]
    congr 1
    ext E hE
    have hs : MeasurableSet ((Prod.fst : X × Y → X) ⁻¹' U.val) := measurable_fst U.property.1.measurableSet
    rw [VectorMeasure.restrict_apply _ hs hE, withDensityᵥ_apply (hi W) (hE.inter hs),
      withDensityᵥ_apply (hi U) hE, ← Measure.restrict_restrict hE]
    unfold M
    rw [Measure.restrict_restrict_of_subset (preimage_mono h)]
  refine ⟨⟨q,hc⟩, fun _ => rfl, fun O hO => ?_⟩
  rw [LocalVectorMeasure.variation_iSup _ _ hO.measurableSet]
  refine iSup_le fun U => (bd U O).trans ?_
  rw [Measure.map_apply measurable_fst hO.measurableSet]
  exact Measure.restrict_le_self _

private def test (a : Y → V) (ha : Continuous a) (l : V →L[ℝ] ℝ) (f : C_c(X, ℝ)) :
    C_c(X × Y, ℝ) :=
  ⟨⟨fun z => f z.1 * l (a z.2), (pull (Y := Y) f).continuous.mul
    (l.continuous.comp (ha.comp continuous_snd))⟩,
    (pull (Y := Y) f).hasCompactSupport.mul_right⟩

private lemma mapped (d : SignedMeasure (X × Y)) (f : C_c(X, ℝ)) :
    (∫ᵛ x, f x ∂•(d.map Prod.fst)) = ∫ᵛ z, pull f z ∂•d := by
  have hi : d.Integrable (⇑f ∘ Prod.fst) := LocalSigned.integrable d (pull f)
  exact VectorMeasure.integral_map (μ := d) (f := ⇑f) (B := lsmul ℝ ℝ)
    measurable_fst f.continuous.aestronglyMeasurable hi

private lemma full (m : Measure (X × Y)) (a : Y → V) (ha : Continuous a)
    (l : V →L[ℝ] ℝ) (f : C_c(X, ℝ)) (U : RCOpen X) (hf : tsupport f ⊆ U.val) :
    (∫ z in Prod.fst ⁻¹' U.val, f z.1 * l (a z.2) ∂m) = ∫ z, test a ha l f z ∂m := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (mt (@hf z.1) hz), zero_mul]

private lemma evaluate (m : Measure (X × Y)) (hm : IsRadon m)
    (a : Y → V) (ha : Continuous a) (hb : ∀ y, ‖a y‖ ≤ 1)
    (ν : LocalVectorMeasure X V)
    (hν : ∀ U : RCOpen X, ν.val U =
        ((m.restrict (Prod.fst ⁻¹' U.val)).withDensityᵥ (fun z => a z.2)).map Prod.fst)
    (l : V →L[ℝ] ℝ) (f : C_c(X, ℝ)) (U : RCOpen X) (hf : tsupport f ⊆ U.val) :
    (∫ᵛ x, f x ∂•ν.coordinate U l) = ∫ z, test a ha l f z ∂m := by
  letI := FiniteDimensional.complete ℝ V
  let M := m.restrict (Prod.fst ⁻¹' U.val)
  have : IsFiniteMeasure M := localFinite m hm U
  let b (z : X × Y) := a z.2
  let g (z : X × Y) := l (b z)
  have hi : Integrable b M :=
    Integrable.of_bound (ha.comp continuous_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun z => hb z.2)
  have hg : Continuous g := l.continuous.comp (ha.comp continuous_snd)
  have ig : Integrable g M := l.integrable_comp hi
  have eq : ν.coordinate U l = (M.withDensityᵥ g).map Prod.fst := by
    ext E hE
    change l (ν.val U E) = _
    rw [hν, VectorMeasure.map_apply _ measurable_fst hE, VectorMeasure.map_apply _ measurable_fst hE,
      withDensityᵥ_apply hi (measurable_fst hE), withDensityᵥ_apply ig (measurable_fst hE)]
    exact (l.integral_comp_comm (hi.integrableOn (s := Prod.fst ⁻¹' E))).symm
  rw [eq, mapped]
  exact (signedDensity M g hg ig (pull f)).trans (full m a ha l f U hf)

private lemma graph (μ : LocalVectorMeasure X V) (a : Y → V) (ha : Continuous a)
    (hb : ∀ y, ‖a y‖ ≤ 1) (τ : X → Y) (ht : Measurable τ)
    (hp : ∀ U : RCOpen X, μ.val U = (μ.variation.restrict U.val).withDensityᵥ (a ∘ τ)) :
    ∃ m : Measure (X × Y), IsRadon m ∧
      (∀ K : Set X, MeasurableSet K → m (Prod.fst ⁻¹' K) = μ.variation K) ∧
      ∀ U : RCOpen X, μ.val U =
        ((m.restrict (Prod.fst ⁻¹' U.val)).withDensityᵥ (fun z => a z.2)).map Prod.fst := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  let F (x : X) := (x, τ x)
  have hF : Measurable F := measurable_id.prodMk ht
  let m := μ.variation.map F
  have eq (K : Set X) (hK : MeasurableSet K) : m (Prod.fst ⁻¹' K) = μ.variation K :=
    Measure.map_apply hF (measurable_fst hK)
  have := μ.variation_radon.2.1
  have : IsFiniteMeasureOnCompacts m := by
    constructor
    intro K hK
    have h := hK.image continuous_fst
    exact (measure_mono (subset_preimage_image Prod.fst K)).trans_lt
      ((eq _ h.measurableSet).trans_lt h.measure_lt_top)
  have hm : IsRadon m := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  refine ⟨m,hm,eq,fun U => ?_⟩
  have : IsFiniteMeasure (μ.variation.restrict U.val) := by
    rw [μ.variation_restrict]
    exact μ.property.1 U
  have := localFinite m hm U
  have h1 : Integrable (a ∘ τ) (μ.variation.restrict U.val) :=
    Integrable.of_bound (ha.measurable.comp ht).aestronglyMeasurable 1
      (Eventually.of_forall fun x => hb (τ x))
  have h2 : Integrable (fun z : X × Y => a z.2) (m.restrict (Prod.fst ⁻¹' U.val)) :=
    Integrable.of_bound (ha.comp continuous_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun z => hb z.2)
  ext E hE
  rw [hp, VectorMeasure.map_apply _ measurable_fst hE, withDensityᵥ_apply h1 hE,
    withDensityᵥ_apply h2 (measurable_fst hE)]
  unfold m
  rw [Measure.restrict_map hF (measurable_fst U.property.1.measurableSet),
    setIntegral_map (measurable_fst hE) (show Continuous (fun z : X × Y => a z.2) from ha.comp continuous_snd).aestronglyMeasurable
      hF.aemeasurable]
  rfl

end RadonCompactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma compactByGraph {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y]
    (μ : ℕ → LocalVectorMeasure X V)
    (hb : ∀ K : Set X, IsCompact K → (⨆ i, (μ i).variation K) < ∞)
    (a : Y → V) (ha : Continuous a) (hn : ∀ y, ‖a y‖ ≤ 1)
    (rep : ∀ i, ∃ τ : X → Y, Measurable τ ∧ ∀ U : RCOpen X,
      (μ i).val U = ((μ i).variation.restrict U.val).withDensityᵥ (a ∘ τ)) :
    ∃ (φ : ℕ → ℕ) (ν : LocalVectorMeasure X V), StrictMono φ ∧ IsRadon ν.variation ∧
      LocalVectorMeasure.VaguelyConverges atTop (μ ∘ φ) ν ∧
      ∀ O : Set X, IsOpen O → ν.variation O ≤ liminf (fun i => (μ (φ i)).variation O) atTop := by
  choose τ ht hp using rep
  choose m hm he hv using fun i => RadonCompactness.graph (μ i) a ha hn (τ i) (ht i) (hp i)
  have bound (K : Set (X × Y)) (hK : IsCompact K) : (⨆ i, m i K) < ∞ := by
    have h := hK.image continuous_fst
    refine lt_of_le_of_lt (iSup_mono fun i => ?_) (hb _ h)
    rw [← he i _ h.measurableSet]
    exact measure_mono (subset_preimage_image Prod.fst K)
  obtain ⟨φ,M,hφ,hM,htend,hl,-⟩ := positiveRadonCompactness m hm bound
  obtain ⟨ν, hν, hd⟩ := barycenter M hM a ha hn
  refine ⟨φ,ν,hφ,ν.variation_radon,?_,?_⟩
  · intro l f U hf
    simp only [Function.comp_apply, evaluate M hM a ha hn ν hν l f U hf,
      show ∀ i, (∫ᵛ x, f x ∂•(μ i).coordinate U l) = ∫ z, test a ha l f z ∂m i from
        fun i => evaluate (m i) (hm i) a ha hn (μ i) (hv i) l f U hf]
    exact htend (test a ha l f)
  · intro O hO
    have h := hl _ (hO.preimage continuous_fst)
    simp only [fun i => he i O hO.measurableSet] at h
    exact (hd O hO).trans h

theorem vectorRadonCompactness (μ : ℕ → LocalVectorMeasure X V)
    (hb : ∀ K : Set X, IsCompact K → (⨆ i, (μ i).variation K) < ∞) :
    ∃ (φ : ℕ → ℕ) (ν : LocalVectorMeasure X V), StrictMono φ ∧ IsRadon ν.variation ∧
      LocalVectorMeasure.VaguelyConverges atTop (μ ∘ φ) ν ∧
      ∀ O : Set X, IsOpen O → ν.variation O ≤ liminf (fun i => (μ (φ i)).variation O) atTop := by
  classical
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  haveI := FiniteDimensional.proper ℝ V
  let B := Metric.closedBall (0 : V) 1
  have hc : IsCompact B := isCompact_closedBall _ _
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc
  apply compactByGraph μ hb (fun y : B => y.val) continuous_subtype_val
    (fun y => by simpa only [dist_zero_right] using Metric.mem_closedBall.mp y.property)
  intro i
  obtain ⟨σ,hs,hu,hp⟩ := (μ i).polar
  let b := (σ ⁻¹' B).indicator σ
  have hm : Measurable b := hs.indicator (hs hc.measurableSet)
  have hmem (x : X) : b x ∈ B := by
    by_cases hx : x ∈ σ ⁻¹' B
    · unfold b
      rw [indicator_of_mem hx]
      exact hx
    · simp [b,hx,B]
  refine ⟨fun x => ⟨b x, hmem x⟩, hm.subtype_mk, fun U => ?_⟩
  rw [hp]
  apply WithDensityᵥEq.congr_ae
  apply ae_restrict_of_ae
  filter_upwards [hu] with x hx
  exact (indicator_of_mem (show x ∈ σ ⁻¹' B by simp [B, Metric.mem_closedBall,hx]) σ).symm

end A056
