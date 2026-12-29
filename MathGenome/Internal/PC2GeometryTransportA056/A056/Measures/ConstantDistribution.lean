import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ConstantDistribution
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UrysohnsLemma

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped ENNReal
namespace A056.Smoothing

variable {d : ℕ} {Ω : Set (E d)} {T : (E d → ℝ) → ℝ}

private lemma localAgreement (ho : IsOpen Ω) (hr : regularizes Ω T)
    (hw : ∀ v, weak Ω [v] T 0) {x : E d} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x r,
      smooth T t x = smooth T t y := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨R/2, half_pos hR, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hR))] with t ht htr y hy
  have hpos : 0 < t := ht
  have hs : ball x (R/2) ⊆ inside Ω t := by
    intro z hz w hw'
    apply hsub
    rw [mem_ball] at hz ⊢
    have := mem_closedBall.mp hw'
    have : t < R/2 := htr
    linarith [dist_triangle w z x]
  refine isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x (R/2)).isPreconnected
    (((hr t hpos).1.differentiableOn (by simp)).mono hs) ?_ (mem_ball_self (half_pos hR)) hy
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  exact commute Ω T 0 [v] ho hr (hw v) t hpos (hs hz)

private lemma agreement (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hr : regularizes Ω T)
    (hw : ∀ v, weak Ω [v] T 0) {x y : E d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (fun t => smooth T t x) =ᶠ[𝓝[>] (0 : ℝ)] (fun t => smooth T t y) := by
  refine hc.induction₂ (fun a b => (fun t => smooth T t a) =ᶠ[𝓝[>] (0 : ℝ)]
    (fun t => smooth T t b)) ?_ (fun _ _ _ _ _ _ h g => h.trans g)
    (fun _ _ _ _ h => h.symm) hx hy
  intro a ha
  obtain ⟨r, hp, he⟩ := localAgreement ho hr hw ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hp)] with b hb
  exact he.mono fun t h => h b hb

private lemma compactAgreement (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hr : regularizes Ω T)
    (hw : ∀ v, weak Ω [v] T 0) {x : E d} (hx : x ∈ Ω)
    {K : Set (E d)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ K, smooth T t x = smooth T t y := by
  have h : ∀ᶠ p : ℝ × E d in (𝓝[>] 0) ×ˢ 𝓝ˢ K,
      smooth T p.1 x = smooth T p.1 p.2 := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro y hy
    obtain ⟨r, hp, he⟩ := localAgreement ho hr hw (hs hy)
    have hb : ∀ᶠ z in 𝓝 y, z ∈ ball y r := ball_mem_nhds y hp
    exact (((agreement ho hc hr hw hx (hs hy)).and he).prod_mk hb).mono
      fun p h => h.1.1.trans (h.1.2 _ h.2)
  exact h.curry.mono fun _ h => h.self_of_nhdsSet

theorem constantFunction : Spec.constantFunction := by
  intro d Ω u ho hc hu hw
  rcases Ω.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0, by simp [h]⟩
  have hr := (functionSmooth Ω u ho hu).1
  obtain ⟨r,hp,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let B := closedBall x r
  have : NeZero (volume.restrict B) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact (measure_closedBall_pos volume x hp).ne'⟩
  have hloc : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (B ∪ K), u y = c := by
    intro K hk hK
    have hl := localLp Ω u 1 ho le_rfl ENNReal.one_lt_top
      (fun A ha hA => memLp_one_iff_integrable.mpr ((hu.mono_set hA).integrableOn_isCompact ha))
      (B ∪ K) ((isCompact_closedBall x r).union hk) (Set.union_subset hs hK)
    obtain ⟨s,ht,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae'
    have hb := ha.filter_mono (ae_mono (Measure.restrict_mono_set volume Set.subset_union_left))
    obtain ⟨a,ha',haB⟩ := (hb.and (ae_restrict_mem (μ := volume) measurableSet_closedBall)).exists
    refine ⟨u a, ?_⟩
    filter_upwards [ha, ae_restrict_mem (measurableSet_closedBall.union hk.measurableSet)] with y hy hyK
    have he := agreement ho hc hr hw ((Set.union_subset hs hK) hyK) (hs haB)
    exact tendsto_nhds_unique (hy.congr' (he.comp_tendsto ht)) ha'
  obtain ⟨c,hc'⟩ := hloc B (isCompact_closedBall x r) hs
  rw [Set.union_self] at hc'
  refine ⟨c, ?_⟩
  have := ho.locallyCompactSpace
  have hσ : IsSigmaCompact Ω := by
    simpa using (isSigmaCompact_univ (X := Ω)).image continuous_subtype_val
  obtain ⟨K,hk,hcov⟩ := hσ
  rw [← hcov, ae_restrict_iUnion_iff]
  intro i
  obtain ⟨b,hb⟩ := hloc _ (hk i) (hcov ▸ Set.subset_iUnion K i)
  obtain ⟨a,ha,ha'⟩ := (hc'.and (hb.filter_mono
    (ae_mono (Measure.restrict_mono_set volume Set.subset_union_left)))).exists
  rw [← ha, ha']
  exact hb.filter_mono (ae_mono (Measure.restrict_mono_set volume Set.subset_union_right))

private lemma testLimit (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hr : regularizes Ω T)
    (hv : vague Ω T) (hw : ∀ v, weak Ω [v] T 0) {x : E d} (hx : x ∈ Ω)
    (φ : E d → ℝ) (hf : Continuous φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Tendsto (fun t => (∫ y in Ω, φ y) * smooth T t x) (𝓝[>] 0) (𝓝 (T φ)) := by
  apply (hv φ hf hk hs).congr'
  filter_upwards [compactAgreement ho hc hr hw hx hk hs] with t ht
  rw [byFunction, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change φ y • smooth T t y = φ y * smooth T t x
  by_cases hy : y ∈ tsupport φ
  · rw [ht y hy, smul_eq_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_mul]

theorem constantMeasure : Spec.constantMeasure := by
  intro d Ω μ ho hc hw
  obtain ⟨_,hr,hv,_⟩ := vectorSmooth Ω μ ho
  rcases Ω.eq_empty_or_nonempty with h|⟨x,hx⟩
  · refine ⟨0, fun φ hf hk hs => ?_⟩
    have hl := hv φ hf hk hs
    simp only [byFunction, h, Measure.restrict_empty, integral_zero_measure] at hl
    rw [mul_zero]
    exact tendsto_nhds_unique hl tendsto_const_nhds
  obtain ⟨r,hp,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let ψ := fun y => scaledMollifier d r (x-y)
  have hψ : tsupport ψ ⊆ closedBall x r := kernel_support hp x
  have hcomp : HasCompactSupport ψ :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hψ
  obtain ⟨hd,_,_,_,_,_,_,hi⟩ := scaledMollifier_properties d r hp
  have hi' : (∫ y in Ω, ψ y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy (hs (hψ h))))]
    exact (integral_sub_left_eq_self (scaledMollifier d r) volume x).trans hi
  have hl := testLimit ho hc hr hv hw hx ψ
    (hd.continuous.comp (continuous_const.sub continuous_id)) hcomp (hψ.trans hs)
  simp only [hi', one_mul] at hl
  refine ⟨byVector μ ψ, fun φ hf hk hsub => ?_⟩
  exact tendsto_nhds_unique (testLimit ho hc hr hv hw hx φ hf hk hsub)
    (tendsto_const_nhds.mul hl)

open ContinuousLinearMap

private lemma compactValue (μ : LocalVectorMeasure Ω ℝ) (ho : IsOpen Ω)
    (W : RCOpen Ω) (c : ℝ)
    (he : ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      byVector μ φ = (∫ x in Ω, φ x) * c)
    {K : Set (E d)} (hk : IsCompact K) (hs : K ⊆ Subtype.val '' W.val) :
    μ.val W (Subtype.val ⁻¹' K) = volume.real K * c := by
  have hw := ho.isOpenMap_subtype_val _ W.property.1
  obtain ⟨A,ha,hac,hka,haw⟩ := exists_compact_closed_between hk hw hs
  have hao : A ⊆ Ω := haw.trans (Set.image_subset_iff.mpr fun y _ => y.property)
  obtain ⟨f,hf,hz,_,hb⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ hk
    hk.isClosed.isGδ isOpen_interior.isClosed_compl (Set.disjoint_left.mpr fun _ h ht => ht (hka h))
  let g (n : ℕ) (x : E d) := f x ^ (n+1)
  have hg (n : ℕ) : Continuous (g n) := f.continuous.pow _
  have hgA (n : ℕ) : tsupport (g n) ⊆ A := by
    apply closure_minimal _ hac
    intro x hx
    by_contra h
    have hx0 : f x = 0 := hz (show x ∈ (interior A)ᶜ from fun h' => h (interior_subset h'))
    exact hx (by simp [g,hx0])
  have hlim (x : E d) : Tendsto (fun n => g n x) atTop (𝓝 (K.indicator 1 x : ℝ)) := by
    by_cases h : x ∈ K
    · rw [Set.indicator_of_mem h]
      rw [hf] at h
      have hx : f x = 1 := h
      simp [g,hx]
    rw [Set.indicator_of_notMem h]
    have hx : f x ≠ 1 := fun e => h (hf.symm ▸ (show x ∈ f ⁻¹' {1} from e))
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (hb x).1 ((hb x).2.lt_of_ne hx)).comp
      (tendsto_add_atTop_nat 1)
  have hbound (n : ℕ) (x : E d) : ‖g n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ g n x from pow_nonneg (hb x).1 _)]
    exact pow_le_one₀ (hb x).1 (hb x).2
  have := μ.property.1 W
  have hv := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := μ.val W) (B := lsmul ℝ ℝ)
    (f := (Subtype.val ⁻¹' K).indicator (fun _ : Ω => (1 : ℝ))) (fun _ => 1)
    (fun n => ((hg n).comp continuous_subtype_val).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun y => hbound n y.val)
    (Eventually.of_forall fun y => hlim y.val)
  rw [VectorMeasure.integral_indicator_const _ (hk.measurableSet.preimage measurable_subtype_coe),
    lsmul_apply, one_smul] at hv
  have hl := tendsto_integral_of_dominated_convergence (μ := volume) (F := g)
    (f := K.indicator 1) (A.indicator fun _ => (1 : ℝ))
    (fun n => (hg n).aestronglyMeasurable)
    ((integrableOn_const ha.measure_lt_top.ne).integrable_indicator ha.measurableSet)
    (fun n => Eventually.of_forall fun x => by
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h]; exact hbound n x
      rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (g n) from fun h' => h (hgA n h')), norm_zero])
    (Eventually.of_forall hlim)
  rw [integral_indicator_one hk.measurableSet] at hl
  apply tendsto_nhds_unique hv
  apply (hl.mul_const c).congr'
  apply Eventually.of_forall
  intro n
  have hW : tsupport (fun y : Ω => g n y.val) ⊆ W.val := by
    have hp : tsupport (fun y : Ω => g n y.val) ⊆ Subtype.val ⁻¹' A :=
      closure_minimal (fun y hy => hgA n (subset_tsupport _ hy)) (hac.preimage continuous_subtype_val)
    exact hp.trans ((Set.preimage_mono haw).trans (Set.preimage_image_eq _ Subtype.val_injective).subset)
  simp only [Function.comp_apply]
  rw [← vector_eq μ (g n) W hW, he _ (hg n) (ha.of_isClosed_subset (isClosed_tsupport _) (hgA n))
    ((hgA n).trans hao), setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hao (hgA n h))))]

/-- Recover the values on arbitrary Borel sets from the continuous test identity. -/
theorem constantMeasure_sets (μ : LocalVectorMeasure Ω ℝ) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hw : ∀ v, weak Ω [v] (byVector μ) 0) :
    ∃ c : ℝ, ∀ U : RCOpen Ω, ∀ S : Set (E d), MeasurableSet S →
      μ.val U (Subtype.val ⁻¹' S) = volume.real (S ∩ Subtype.val '' U.val) * c := by
  obtain ⟨c,he⟩ := constantMeasure Ω μ ho hc hw
  refine ⟨c, fun U S hS => ?_⟩
  have := ho.locallyCompactSpace
  obtain ⟨V,hV,hUV,_,hVc⟩ := exists_open_between_and_isCompact_closure
    U.property.2 isOpen_univ (Set.subset_univ _)
  let W : RCOpen Ω := ⟨V,hV,hVc⟩
  let K := Subtype.val '' closure U.val
  have hk : IsCompact K := U.property.2.image continuous_subtype_val
  have hkw : K ⊆ Subtype.val '' W.val := Set.image_mono hUV
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  let ν := ((μ.val W).map Subtype.val).restrict K
  let ρ := c • (volume.restrict K).toSignedMeasure
  have hv (A : Set (E d)) (hA : MeasurableSet A) :
      ν A = μ.val W (Subtype.val ⁻¹' (A ∩ K)) := by
    unfold ν
    rw [VectorMeasure.restrict_apply _ hk.measurableSet hA,
      VectorMeasure.map_apply _ measurable_subtype_coe (hA.inter hk.measurableSet)]
  have hp (A : Set (E d)) (hA : MeasurableSet A) :
      ρ A = volume.real (A ∩ K) * c := by
    change c * (volume.restrict K).toSignedMeasure A = _
    rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def,
      Measure.restrict_apply hA, mul_comm, measureReal_def]
  have heq (A : Set (E d)) (hA : IsClosed A) : ν A = ρ A := by
    rw [hv _ hA.measurableSet, hp _ hA.measurableSet]
    exact compactValue μ ho W c he (hk.inter_left hA) (Set.inter_subset_right.trans hkw)
  have heq' : ν = ρ := VectorMeasure.ext_of_generateFrom {s | IsClosed s} heq
    (by rw [BorelSpace.measurable_eq (α := E d), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed (heq _ isClosed_univ)
  have hm := hS.inter (ho.isOpenMap_subtype_val _ U.property.1).measurableSet
  have ht := (hv _ hm).symm.trans ((congrArg (fun m : SignedMeasure (E d) =>
    m (S ∩ Subtype.val '' U.val)) heq').trans (hp _ hm))
  rw [Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans
    (Set.image_mono (subset_closure (s := U.val))) : S ∩ Subtype.val '' U.val ⊆ K),
    Set.preimage_inter, Set.preimage_image_eq _ Subtype.val_injective] at ht
  rw [← μ.property.2 U W (subset_closure.trans hUV), VectorMeasure.restrict_apply _
    U.property.1.measurableSet (hS.preimage measurable_subtype_coe)]
  exact ht

end A056.Smoothing
