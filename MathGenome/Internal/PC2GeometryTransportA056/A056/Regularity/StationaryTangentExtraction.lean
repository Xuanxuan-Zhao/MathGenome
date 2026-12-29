import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryTangentExtraction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_WEAK
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldRescaling

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace A056
namespace TangentExtraction
variable {N m : ℕ} {U : Set (E N)} {a : E N} {r : ℝ}

lemma preball (hr : 0 < r) (a : E N) (R : ℝ) :
    η a r ⁻¹' ball 0 R = ball a (r * R) := by
  ext x
  simp only [mem_preimage, mem_ball, η, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, dist_eq_norm]

lemma backBall {D : Set (E N)} (ho : IsOpen U) (hd : IsOpen D)
    (a : E N) (hr : 0 < r) (j : D → U)
    (hj : ∀ y, (j y).val = Rescaling.back a r (LinearIsometryEquiv.refl ℝ (E N)) y.val)
    (μ : Measure U) (ρ : Measure D) (c : ℝ≥0∞) (he : ρ = c • μ.comap j) :
    ∀ R : ℝ, ρ (Subtype.val ⁻¹' ball (0 : E N) R) ≤
      c * μ (Subtype.val ⁻¹' ball a (r * R)) := by
  let Q := LinearIsometryEquiv.refl ℝ (E N)
  intro R
  have hj' : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp j ho.isOpenEmbedding_subtypeVal
    have eq : Subtype.val ∘ j = (Rescaling.simHomeo a r Q hr).symm ∘ Subtype.val :=
      funext hj
    rw [eq]
    exact (Rescaling.simHomeo a r Q hr).symm.isOpenEmbedding.comp
      hd.isOpenEmbedding_subtypeVal
  let S := (Subtype.val : D → E N) ⁻¹' ball 0 R
  have sub : j '' S ⊆ (Subtype.val : U → E N) ⁻¹' ball a (r * R) := by
    rintro _ ⟨y,hy,rfl⟩
    change (j y).val ∈ ball a (r * R)
    rw [hj]
    change r • y.val + a ∈ ball a (r * R)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    apply mul_lt_mul_of_pos_left _ hr
    exact (dist_zero_right y.val) ▸ (show dist y.val 0 < R from hy)
  have eq : ρ S = c * μ (j '' S) := by
    exact (congrArg (fun p : Measure D => p S) he).trans
      (congrArg (fun t => c * t) (hj'.measurableEmbedding.comap_apply μ S))
  exact eq.le.trans (mul_le_mul_of_nonneg_left (measure_mono sub) zero_le)

lemma scaled (V : Varifold U m) (ν : LocalVectorMeasure U (E N))
    (hν : V.HasFirstVariation ν) (a : E N) (hr : 0 < r) :
    ∃ (B : Varifold (η a r '' U) m) (τ : LocalVectorMeasure (η a r '' U) (E N)),
    (B.val = V.rescale a r hr ∧ B.HasFirstVariation τ) ∧
    ∀ R : ℝ, τ.variation (Subtype.val ⁻¹' ball (0 : E N) R) ≤
      ENNReal.ofReal (r⁻¹ ^ m * r) * ν.variation (Subtype.val ⁻¹' ball a (r * R)) := by
  let Q := LinearIsometryEquiv.refl ℝ (E N)
  obtain ⟨F,hF,h⟩ := Rescaling.transform V a r hr Q
  obtain ⟨B,j,hB,hj,_,_,_,_,ht,_⟩ := h (η a r '' U) (V.rescaleDiffeo a r hr).property.2.1 (Subset.refl _)
  obtain ⟨τ,hτ,he⟩ := ht ν hν
  refine ⟨B,τ,⟨?_,hτ⟩,?_⟩
  · have hf : F = V.rescaleDiffeo a r hr := Subtype.ext hF
    change B.val = (V.push F).comap (fun x => x) at hB
    rw [Measure.comap_id] at hB
    exact hB.trans (congrArg V.push hf)
  exact backBall V.property.1 B.property.1 a hr j hj ν.variation τ.variation _ he

lemma mass (V : Varifold U m) (hr : 0 < r) (B : Varifold (η a r '' U) m)
    (hb : B.val = V.rescale a r hr) (R : ℝ) :
    B.ballMass 0 R = (ENNReal.ofReal r ^ m)⁻¹ * V.ballMass a (r * R) := by
  unfold Varifold.ballMass Varifold.ambientWeight Varifold.weight
  rw [Measure.map_map measurable_subtype_coe measurable_fst, hb]
  change (V.rescale a r hr).map (fun z => z.1.val) _ = _
  have hc : Continuous (η a r) := by unfold η; fun_prop
  rw [V.rescale_weight, blowUp, Measure.smul_apply,
    Measure.map_apply hc.measurable isOpen_ball.measurableSet, preball hr]
  rfl

lemma normMass (V : Varifold U m) (a : E N) (hr : 0 < r) {R : ℝ} (hR : 0 < R) :
    densityRatio m V.ambientWeight a (r * R) * ω m * ENNReal.ofReal R ^ m =
      (ENNReal.ofReal r ^ m)⁻¹ * V.ballMass a (r * R) := by
  rw [V.densityRatio_massRatio _ _ (mul_pos hr hR),
    ENNReal.div_mul_cancel (ω_pos m).ne' (ω_lt_top m).ne, Varifold.massRatio,
    ENNReal.ofReal_mul hr.le, mul_pow, div_eq_mul_inv,
    ENNReal.mul_inv (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)),
    mul_assoc, mul_assoc, ENNReal.inv_mul_cancel
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    mul_one, mul_comm]


abbrev Whole (N : ℕ) := (univ : Set (E N))
abbrev base (U : Set (E N)) (m : ℕ) : GrassmannBundle U m → E N := fun z => z.1.val
abbrev liftB (U : Set (E N)) (m : ℕ) : GrassmannBundle U m → GrassmannBundle (Whole N) m :=
  Prod.map (inclusion (subset_univ U)) id

lemma contLift : Continuous (liftB U m) :=
  (continuous_subtype_val.subtype_mk _).prodMap continuous_id

lemma ball_eq (B : Varifold U m) (R : ℝ) :
    B.ballMass 0 R = B.val (base U m ⁻¹' ball 0 R) := by
  rw [Varifold.ballMass, Varifold.ambientWeight, Varifold.weight,
    Measure.map_map measurable_subtype_coe measurable_fst,
    Measure.map_apply (measurable_subtype_coe.comp measurable_fst) isOpen_ball.measurableSet]
  rfl

lemma compactPre {K : Set (E N)} (hk : IsCompact K) (hs : K ⊆ U) :
    IsCompact ((Subtype.val : U → E N) ⁻¹' K) := by
  rw [IsInducing.subtypeVal.isEmbedding.isCompact_iff,
    image_preimage_eq_of_subset (hs.trans (by simp))]
  exact hk

open private bundleCompact from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau

lemma trunc (B : Varifold U m) (T : ℝ) (ht : closedBall (0 : E N) T ⊆ U) :
    ∃ W : Varifold (Whole N) m, IsFiniteMeasure W.val ∧
      W.val = (B.val.map (liftB U m)).restrict (base (Whole N) m ⁻¹' ball 0 T) := by
  have : CompactSpace (G N m) := plane_compact N m
  have : IsLocallyFiniteMeasure B.val := B.property.2.2.2.1
  have : LocallyCompactSpace (Whole N) := isOpen_univ.locallyCompactSpace
  let ρ := (B.val.map (liftB U m)).restrict (base (Whole N) m ⁻¹' ball 0 T)
  have : IsFiniteMeasure ρ := by
    constructor
    unfold ρ
    rw [Measure.restrict_apply_univ, Measure.map_apply contLift.measurable
      (show MeasurableSet (base (Whole N) m ⁻¹' ball 0 T) from isOpen_ball.measurableSet.preimage (measurable_subtype_coe.comp measurable_fst))]
    exact lt_of_le_of_lt (measure_mono (preimage_mono (preimage_mono ball_subset_closedBall)))
      (bundleCompact (m := m) (compactPre (isCompact_closedBall _ _) ht)).measure_lt_top
  exact ⟨⟨ρ,isOpen_univ,B.property.2.1, inferInstance, inferInstance, inferInstance,
    inferInstance⟩,this,rfl⟩

lemma bounded {f : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (hf : Tendsto f atTop (𝓝 b))
    (hb : b < ∞) (h : ∀ i, f i < ∞) : (⨆ i, f i) < ∞ := by
  obtain ⟨x,hx,hmax⟩ := hf.isCompact_insert_range.exists_isMaxOn
    (insert_nonempty _ _) continuous_id.continuousOn
  refine lt_of_le_of_lt (iSup_le fun i => hmax (mem_insert_of_mem _ (mem_range_self i))) ?_
  rcases hx with rfl | ⟨i,rfl⟩
  · exact hb
  · exact h i


lemma testEq (B : Varifold U m) 
    (X : VariationTest (Whole N))
    {R T : ℝ} (hX : tsupport X.val ⊆ ball 0 R)
    (hR : closedBall (0 : E N) R ⊆ U)
    (hT : R ≤ T) (W : Varifold (Whole N) m)
    (hw : W.val = (B.val.map (liftB U m)).restrict (base (Whole N) m ⁻¹' ball 0 T)) :
    W.firstVariation X = B.firstVariation ⟨X.val,X.property.1,X.property.2.1,
      hX.trans (ball_subset_closedBall.trans hR)⟩ := by
    unfold Varifold.firstVariation
    rw [hw, setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_map contLift.measurable.aemeasurable (Rescaling.div_cont X).aestronglyMeasurable]
    · rfl
    intro z hz
    have hs : z.1.val ∉ tsupport X.val := fun h => hz (ball_subset_ball hT (hX h))
    simp [tangentialDiv,fderiv_of_notMem_tsupport ℝ hs]

lemma localMass {X F : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (τ : LocalVectorMeasure X F) (O : RCOpen X) :
    (τ.val O).variation univ = τ.variation O.val := by
  rw [← τ.variation_restrict, Measure.restrict_apply_univ]

lemma pairBound {X F : Type} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : VectorMeasure X F) (B : F →L[ℝ] F →L[ℝ] ℝ) (f : X → F)
    {L : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) {b : ℝ≥0∞} (he : μ.variation univ = b) :
    ‖∫ᵛ x, f x ∂[B; μ]‖ₑ ≤ ENNReal.ofReal L * ‖B‖ₑ * b := by
  subst b
  apply VectorMeasure.enorm_integral_le_of_enorm_le_const
  exact Eventually.of_forall fun x => (ofReal_norm (f x)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hL x))

lemma vectorBound (τ : LocalVectorMeasure U (E N)) (O : RCOpen U)
    (Y : VariationTest U) {L : ℝ} (hL : ∀ x, ‖Y.val x‖ ≤ L) :
    ‖∫ᵛ x, Y.val x.val ∂[innerSL ℝ; τ.val O]‖ₑ ≤
    ENNReal.ofReal L * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ₑ * τ.variation O.val := by
  exact pairBound (τ.val O) (innerSL ℝ) (fun x => Y.val x.val)
    (fun x => hL x.val) (localMass τ O)

lemma testBound (B : Varifold U m) (τ : LocalVectorMeasure U (E N))
    (ht : B.HasFirstVariation τ) (X : VariationTest (Whole N))
    {R T L : ℝ} (hX : tsupport X.val ⊆ ball 0 R)
    (hL : ∀ x, ‖X.val x‖ ≤ L) (hR : closedBall (0 : E N) R ⊆ U)
    (hT : R ≤ T) (W : Varifold (Whole N) m)
    (hw : W.val = (B.val.map (liftB U m)).restrict (base (Whole N) m ⁻¹' ball 0 T)) :
    ‖W.firstVariation X‖ₑ ≤ ENNReal.ofReal L * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ₑ *
      τ.variation (Subtype.val ⁻¹' ball (0 : E N) R) := by
  let Y : VariationTest U := ⟨X.val,X.property.1,X.property.2.1,
    hX.trans (ball_subset_closedBall.trans hR)⟩
  let O : RCOpen U := ⟨Subtype.val ⁻¹' ball (0 : E N) R,
    isOpen_ball.preimage continuous_subtype_val,
    (compactPre (isCompact_closedBall _ _) hR).of_isClosed_subset isClosed_closure
      (closure_minimal (preimage_mono ball_subset_closedBall)
        (isClosed_closedBall.preimage continuous_subtype_val))⟩
  have he : W.firstVariation X = B.firstVariation Y := testEq B X hX hR hT W hw
  rw [he,ht Y O (preimage_mono hX)]
  exact vectorBound τ O Y hL

lemma limitMass {v : ℕ → Varifold (Whole N) m} {C : Varifold (Whole N) m}
    (hv : Varifold.WeaklyConverges atTop v C) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => (v i).ballMass 0 R) atTop
      (𝓝 (b * ENNReal.ofReal R ^ m))) (R : ℝ) (hR : 0 < R) :
    C.ballMass 0 R = b * ENNReal.ofReal R ^ m := by
  obtain ⟨_,ho,hk,_⟩ := WeightPortmanteau.fixed v C hv
  let p := (Subtype.val : Whole N → E N)
  have eq (W : Varifold (Whole N) m) (s : ℝ) :
      W.ballMass 0 s = W.weight (p ⁻¹' ball 0 s) :=
    Measure.map_apply measurable_subtype_coe isOpen_ball.measurableSet
  apply le_antisymm
  · rw [eq, ← (hl R hR).liminf_eq]
    simp_rw [eq]
    exact ho _ (isOpen_ball.preimage continuous_subtype_val)
  have hc : Continuous (fun s : ℝ => b * ENNReal.ofReal s ^ m) :=
    (ENNReal.continuous_const_mul hb).comp ((ENNReal.continuous_pow m).comp ENNReal.continuous_ofReal)
  apply le_of_tendsto (hc.continuousWithinAt (s := Iio R))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hR)] with s hs hs'
  have hK := compactPre (isCompact_closedBall (0 : E N) s) (subset_univ _)
  rw [← (hl s hs').limsup_eq,eq]
  refine le_trans ?_ ((hk _ hK).trans (measure_mono (preimage_mono
    (closedBall_subset_ball (show s < R from hs)))))
  refine limsup_le_limsup ?_
  exact Eventually.of_forall fun i => by
    rw [eq]
    exact measure_mono (preimage_mono ball_subset_closedBall)


variable {D : ℕ → Set (E N)} {T : ℕ → ℝ}
    {B : ∀ i, Varifold (D i) m} {W : ℕ → Varifold (Whole N) m}

lemma truncatedMass (hw : ∀ i, (W i).val = ((B i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop) (R : ℝ) :
    (fun i => (W i).ballMass 0 R) =ᶠ[atTop] fun i => (B i).ballMass 0 R := by
  filter_upwards [hT.eventually (eventually_ge_atTop R)] with i hi
  have hm : MeasurableSet (base (Whole N) m ⁻¹' ball 0 R) :=
    isOpen_ball.measurableSet.preimage (measurable_subtype_coe.comp measurable_fst)
  rw [ball_eq,ball_eq,hw,Measure.restrict_apply hm,
    inter_eq_left.mpr (preimage_mono (ball_subset_ball hi)),Measure.map_apply contLift.measurable hm]
  rfl

lemma uniform (hf : ∀ i, IsFiniteMeasure (W i).val) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => (W i).ballMass 0 R) atTop
      (𝓝 (b * ENNReal.ofReal R ^ m))) (K : Set (Whole N)) (hk : IsCompact K) :
    (⨆ i, (W i).weight K) < ∞ := by
  obtain ⟨R,hR,hs⟩ := (hk.image continuous_subtype_val).isBounded.subset_ball_lt 0 0
  refine lt_of_le_of_lt (iSup_mono fun i => ?_) (bounded (hl R hR)
    (ENNReal.mul_lt_top hb.lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) ?_)
  · rw [Varifold.ballMass, Varifold.ambientWeight,
      Measure.map_apply measurable_subtype_coe isOpen_ball.measurableSet]
    exact measure_mono (image_subset_iff.mp hs)
  · intro i
    have := hf i
    rw [ball_eq]
    exact measure_lt_top _ _


lemma recover {φ : ℕ → ℕ} (hφ : StrictMono φ) {C : Varifold (Whole N) m}
    (hv : Varifold.WeaklyConverges atTop (W ∘ φ) C)
    (hw : ∀ i, (W i).val = ((B i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop) :
    VaguelyConverges atTop (fun i => (B (φ i)).val.map (liftB (D (φ i)) m)) C.val := by
  intro f
  have hc : Continuous (base (Whole N) m) := continuous_subtype_val.comp continuous_fst
  obtain ⟨R,_,hs⟩ := (f.hasCompactSupport.image hc).isBounded.subset_ball_lt 0 0
  apply (hv f).congr'
  filter_upwards [(hT.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop R)] with i hi
  rw [Function.comp_apply,hw,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  exact image_eq_zero_of_notMem_tsupport fun h => hz (ball_subset_ball hi (hs (mem_image_of_mem _ h)))

lemma stationary {φ : ℕ → ℕ} (hφ : StrictMono φ) {C : Varifold (Whole N) m}
    (hv : Varifold.WeaklyConverges atTop (W ∘ φ) C)
    (hw : ∀ i, (W i).val = ((B i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop) (hd : ∀ i, closedBall (0 : E N) (T i) ⊆ D i)
    (τ : ∀ i, LocalVectorMeasure (D i) (E N)) (ht : ∀ i, (B i).HasFirstVariation (τ i))
    (hz : ∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0)) :
    C.Stationary := by
  intro X
  obtain ⟨R,hR,hs⟩ := X.property.2.1.isBounded.subset_ball_lt 0 0
  obtain ⟨L,hL⟩ := X.property.2.1.exists_bound_of_continuousOn X.property.1.continuous.continuousOn
  have hL' (x) : ‖X.val x‖ ≤ max L 0 := by
    by_cases hx : x ∈ tsupport X.val
    · exact (hL x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _
  have h : Tendsto (fun i => (W i).firstVariation X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    let c := ENNReal.ofReal (max L 0) * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ₑ
    have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top
    have lim := ENNReal.Tendsto.const_mul (hz R hR) (Or.inr hc)
    rw [mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hT.eventually (eventually_ge_atTop R)] with i hi
    exact testBound _ _ (ht i) X hs hL' ((closedBall_subset_closedBall hi).trans (hd i))
      hi _ (hw i)
  exact tendsto_nhds_unique (Varifold.firstVariation_tendsto hv X) (h.comp hφ.tendsto_atTop)


lemma expand (ha : a ∈ U) (ho : IsOpen U) {s : ℕ → ℝ} (hp : ∀ i, 0 < s i)
    (hs : Tendsto s atTop (𝓝 0)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ i, closedBall (0 : E N) (T i) ⊆ η a (s i) '' U := by
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  refine ⟨fun i => δ / s i, ?_,?_⟩
  · refine tendsto_atTop.2 fun b => ?_
    have hh : Tendsto (fun i => b * s i) atTop (𝓝 0) := by simpa using hs.const_mul b
    filter_upwards [hh.eventually (gt_mem_nhds hδ)] with i hi
    exact (le_div_iff₀ (hp i)).mpr (le_of_lt hi)
  intro i y hy
  refine ⟨s i • y + a, hd ?_,by simp [η, inv_smul_smul₀ (hp i).ne']⟩
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (hp i),mul_comm]
  rw [mem_closedBall,dist_zero_right] at hy
  exact (le_div_iff₀ (hp i)).mp hy

end TangentExtraction
open TangentExtraction

theorem stationaryTangentExtraction : stationaryTangentExtractionSpec := by
  intro N m U V hm a ha θ _ hθ hden ν hν hratio r hr hlim D
  obtain ⟨A,hA,hbound⟩ := hratio
  obtain ⟨T,hT,hd⟩ := expand ha V.property.1 hr hlim
  constructor
  · intro K hk
    obtain ⟨R,_,hs⟩ := hk.isBounded.subset_ball_lt 0 0
    filter_upwards [hT.eventually (eventually_ge_atTop R)] with i hi
    exact hs.trans ((ball_subset_ball hi).trans (ball_subset_closedBall.trans (hd i)))
  choose B τ hB hv using fun i => scaled V ν hν a (hr i)
  have hpos (R : ℝ) (hR : 0 < R) :
      Tendsto (fun i => r i * R) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlim.mul_const R,
      Eventually.of_forall fun i => mul_pos (hr i) hR⟩
  have hb := ENNReal.mul_ne_top hθ.ne (ω_lt_top m).ne
  have hl (R : ℝ) (hR : 0 < R) : Tendsto (fun i => (B i).ballMass 0 R) atTop
      (𝓝 (θ * ω m * ENNReal.ofReal R ^ m)) := by
    unfold Varifold.HasTheta hasDensity at hden
    refine (ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.mul_const (hden.comp (hpos R hR)) (Or.inr (ω_lt_top m).ne))
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).congr' ?_
    exact Eventually.of_forall fun i => (normMass V a (hr i) hR).trans
      (mass V (hr i) (B i) (hB i).1 R).symm

  have hz (R : ℝ) (hR : 0 < R) : Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0) := by
    have fin := ENNReal.mul_ne_top hb (ENNReal.pow_ne_top (n := m)
      (ENNReal.ofReal_ne_top (r := R)))
    have lim := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hlim)
      (Or.inr (ENNReal.mul_ne_top hA.ne fin))
      (ENNReal.Tendsto.const_mul (hl R hR) (Or.inr hA.ne)) (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_zero,zero_mul] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(hpos R hR).eventually hbound] with i hi
    refine (hv i R).trans ?_
    rw [mass V (hr i) (B i) (hB i).1, ENNReal.ofReal_mul (pow_pos (inv_pos.mpr (hr i)) m).le,
      ENNReal.ofReal_pow (inv_pos.mpr (hr i)).le, ENNReal.ofReal_inv_of_pos (hr i),
      ← ENNReal.inv_pow]
    exact (mul_le_mul_of_nonneg_left hi zero_le).trans_eq (by ac_rfl)
  refine ⟨B,τ,hB,hz,?_⟩
  choose W hf hw using fun i => trunc (B i) (T i) (hd i)
  have hl' (R : ℝ) (hR : 0 < R) := (hl R hR).congr' (truncatedMass hw hT R).symm
  obtain ⟨φ,C,hφ,hc,_⟩ := Varifold.weakCompactness hm V.property.2.1 isOpen_univ W
    (uniform hf hb hl')
  exact ⟨φ,C,hφ,recover hφ hc hw hT, stationary hφ hc hw hT hd τ (fun i => (hB i).2) hz,
    limitMass hc hb (fun R hR => (hl' R hR).comp hφ.tendsto_atTop)⟩
end A056

