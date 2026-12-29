import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRepresentation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace CompactlySupported
namespace A056
namespace BV
open RadonRepresentation
variable {n : ℕ} {Ω U : Set (E n)} {u : E n → ℝ} {X : E n → E n}

lemma divCont (h : ContDiff ℝ 1 X) : Continuous (divergence X) := by
  let T : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E n) A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ (E n)) A.toLinearMap B.toLinearMap
      map_smul' := fun c A => map_smul (LinearMap.trace ℝ (E n)) c A.toLinearMap }
  exact T.continuous_of_finiteDimensional.comp (h.continuous_fderiv one_ne_zero)

lemma divZero {x : E n} (hx : x ∉ tsupport X) : divergence X x = 0 := by
  have e : fderiv ℝ X x = 0 := not_not.mp fun h => hx (support_fderiv_subset ℝ h)
  simp [divergence,e]

def action (u : E n → ℝ) (X : E n → E n) := ∫ x, u x * divergence X x ∂euclideanVolume n

lemma action_eq (u : E n → ℝ) (h : tsupport X ⊆ U) :
    (∫ x in U, u x * divergence X x ∂euclideanVolume n) = action u X :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [divZero (mt (@h x) hx), mul_zero]

lemma intTest (hu : L1Loc Ω u) (h : IsBVTest Ω X) :
    Integrable (fun x => u x * divergence X x) (euclideanVolume n) := by
  have hc := divCont h.1
  obtain ⟨C,hC⟩ := h.2.1.isCompact.exists_bound_of_continuousOn hc.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport X) (by
    intro x hx
    by_contra he
    exact hx (by dsimp; rw [divZero he,mul_zero]))).mp
  exact (hu _ h.2.1 h.2.2).mul_bdd hc.aestronglyMeasurable
    ((ae_restrict_mem isClosed_closure.measurableSet).mono hC)

lemma lsc {v : ℕ → E n → ℝ} (hv : TendstoL1Loc Ω v u) (hs : U ⊆ Ω) :
    bvVariation u U ≤ liminf (fun j => bvVariation (v j) U) atTop := by
  refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ?_
  have H : IsBVTest Ω X := ⟨h.1,h.2.1,h.2.2.trans hs⟩
  obtain ⟨C,hC⟩ := h.2.1.isCompact.exists_bound_of_continuousOn (divCont h.1).continuousOn
  have t : Tendsto (fun j => action (v j) X) atTop (𝓝 (action u X)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (show Tendsto _ _ (𝓝 (0 : ℝ)) from mul_zero C ▸
        (hv.2.2 _ h.2.1 H.2.2).const_mul C)
    let K := tsupport X
    have hi := ((hv.1 j K h.2.1 H.2.2).sub (hv.2.1 K h.2.1 H.2.2)).norm
    rw [← action_eq _ (Subset.rfl : tsupport X ⊆ K), ← action_eq _ (Subset.rfl : tsupport X ⊆ K),
      ← integral_sub (intTest (hv.1 j) H).integrableOn (intTest hv.2.1 H).integrableOn,
      ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul C)
    filter_upwards [ae_restrict_mem (μ := euclideanVolume n) (show MeasurableSet K from isClosed_closure.measurableSet)] with x hx
    simp only [← sub_mul,norm_mul,Pi.sub_apply]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  rw [action_eq _ h.2.2, ← (ENNReal.tendsto_ofReal t).liminf_eq]
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun j => le_iSup_of_le X (le_iSup_of_le h
    (le_iSup_of_le b (by rw [action_eq _ h.2.2])))

abbrev Test (Ω : Set (E n)) := tests Ω (E n) 1

def extend (f : Test Ω) (x : E n) : E n := by
  classical
  exact if h : x ∈ Ω then f.val ⟨x,h⟩ else 0

@[simp] lemma extVal (f : Test Ω) (x : Ω) : extend f x = f.val x := by
  simp [extend,x.property]

lemma extSupp (f : Test Ω) : tsupport (extend f) ⊆ Subtype.val '' tsupport f.val := by
  apply closure_minimal _ (f.val.hasCompactSupport.isCompact.image continuous_subtype_val).isClosed
  intro x hx
  by_cases h : x ∈ Ω
  · exact ⟨⟨x,h⟩,subset_tsupport _ (by simpa [Function.mem_support,extend,h] using hx),rfl⟩
  · exact False.elim (hx (by simp [extend,h]))

lemma extTest (ho : IsOpen Ω) (f : Test Ω) : IsBVTest Ω (extend f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    (f.val.hasCompactSupport.isCompact.image continuous_subtype_val).of_isClosed_subset
      isClosed_closure (extSupp f), (extSupp f).trans (image_subset_iff.mpr fun y _ => y.property)⟩
  by_cases h : x ∈ Ω
  · obtain ⟨g,hg,e⟩ := f.property
    apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds h] with y hy
    exact (extVal f ⟨y,hy⟩).trans (e _).symm
  · apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
    have hx : x ∉ tsupport (extend f) := fun he => h (by
      obtain ⟨y,_,rfl⟩ := extSupp f he
      exact y.property)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

lemma suppEq (ho : IsOpen Ω) (X : E n → E n) :
    tsupport (fun x : Ω => X x) = Subtype.val ⁻¹' tsupport X :=
  (ho.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_subtype_val (Function.support X)).symm

def testOf (ho : IsOpen Ω) (h : IsBVTest Ω X) : Test Ω :=
  ⟨⟨⟨fun x => X x,h.1.continuous.comp continuous_subtype_val⟩,by
    change IsCompact (tsupport (fun x : Ω => X x))
    rw [suppEq ho,ho.isOpenEmbedding_subtypeVal.toIsEmbedding.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_right.mpr h.2.2]
    exact h.2.1⟩,X,h.1,fun _ => rfl⟩

lemma extOf (ho : IsOpen Ω) (h : IsBVTest Ω X) : extend (testOf ho h) = X := by
  funext x
  by_cases hx : x ∈ Ω
  · exact extVal (testOf ho h) ⟨x,hx⟩
  · simp [extend,hx,image_eq_zero_of_notMem_tsupport (mt (@h.2.2 x) hx)]

def L (ho : IsOpen Ω) (hu : L1Loc Ω u) : Test Ω →ₗ[ℝ] ℝ where
  toFun f := action u (extend f)
  map_add' f g := by
    have e : extend (f + g) = extend f + extend g := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [extend,hx]
    unfold action
    rw [e,← integral_add (intTest hu (extTest ho f)) (intTest hu (extTest ho g))]
    congr 1
    funext x
    unfold divergence
    rw [fderiv_add ((extTest ho f).1.differentiable one_ne_zero x)
      ((extTest ho g).1.differentiable one_ne_zero x),ContinuousLinearMap.toLinearMap_add,map_add,mul_add]
  map_smul' c f := by
    have e : extend (c • f) = c • extend f := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [extend,hx]
    unfold action
    rw [e, RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    congr 1
    funext x
    unfold divergence
    rw [fderiv_const_smul ((extTest ho f).1.differentiable one_ne_zero x),
      ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul,mul_left_comm]

lemma supEq (ho : IsOpen Ω) (hu : L1Loc Ω u) (hs : U ⊆ Ω) :
    bvVariation u U = unitSup (L ho hu) (Subtype.val ⁻¹' U) := by
  apply le_antisymm
  · refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ?_
    have H : IsBVTest Ω X := ⟨h.1,h.2.1,h.2.2.trans hs⟩
    have hf : tsupport (testOf ho H).val ⊆ Subtype.val ⁻¹' U := by
      change tsupport (fun x : Ω => X x) ⊆ _
      rw [suppEq ho]
      exact preimage_mono h.2.2
    refine le_iSup_of_le (testOf ho H) (le_iSup_of_le hf (le_iSup_of_le
      (show ∀ x : Ω, ‖(testOf ho H).val x‖ ≤ 1 from fun x => b x) ?_))
    rw [action_eq _ h.2.2]
    change _ ≤ ENNReal.ofReal (action u (extend (testOf ho H)))
    rw [extOf]
  · refine iSup_le fun f => iSup_le fun hf => iSup_le fun b => ?_
    have H : IsBVTest U (extend f) := ⟨(extTest ho f).1,(extTest ho f).2.1,
      (extSupp f).trans (image_subset_iff.mpr hf)⟩
    have hb (x) : ‖extend f x‖ ≤ 1 := by
      by_cases hx : x ∈ Ω
      · simpa [extend,hx] using b ⟨x,hx⟩
      · simp [extend,hx]
    refine le_iSup_of_le (extend f) (le_iSup_of_le H (le_iSup_of_le hb ?_))
    rw [action_eq _ H.2.2]
    exact le_rfl

lemma bounded (ho : IsOpen Ω) (hu : IsBVLoc Ω u) : LocalBound (L ho hu.1) := by
  intro W
  let U := Subtype.val '' W.val
  have hc := W.property.2.image (continuous_subtype_val (p := (· ∈ Ω)))
  have hs : closure U ⊆ Subtype.val '' closure W.val :=
    closure_minimal (image_mono subset_closure) hc.isClosed
  have ht : closure U ⊆ Ω := hs.trans (image_subset_iff.mpr fun x _ => x.property)
  have hf := hu.2 U (ho.isOpenEmbedding_subtypeVal.isOpenMap _ W.property.1)
    (hc.of_isClosed_subset isClosed_closure hs) ht
  rw [supEq ho hu.1 (subset_closure.trans ht),show (Subtype.val ⁻¹' U : Set Ω) = W.val from
    preimage_image_eq _ Subtype.val_injective] at hf
  let M := L ho hu.1
  let C := (unitSup M W.val).toReal
  refine ⟨C,ENNReal.toReal_nonneg,fun f h r hr b => ?_⟩
  rcases hr.eq_or_lt with e|hr
  · subst r
    have ez : f = 0 := by
      apply Subtype.ext
      ext x : 1
      exact norm_le_zero_iff.mp (b x)
    simp [ez]
  have aux (c : ℝ) (hc : |c| = r⁻¹) : c * M f ≤ C := by
    have s : tsupport (c • f).val ⊆ W.val := by
      refine Subset.trans (closure_mono ?_) h
      intro x hx hn
      exact hx (show c • f.val x = 0 by rw [show f.val x = 0 from hn,smul_zero])
    have d (x) : ‖(c • f).val x‖ ≤ 1 := by
      change ‖c • f.val x‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,hc,inv_mul_le_iff₀ hr,mul_one]
      exact b x
    rw [← smul_eq_mul,← map_smul]
    exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
      (le_iSup_of_le (c • f) (le_iSup_of_le s (le_iSup_of_le d le_rfl)))
  rw [mul_comm,← inv_mul_le_iff₀ hr,← abs_of_pos (inv_pos.mpr hr),← abs_mul]
  exact abs_le.mpr ⟨by linarith [aux (-r⁻¹) (by simp [abs_of_pos hr])],
    aux r⁻¹ (abs_of_pos (inv_pos.mpr hr))⟩

section Pair
variable {ν : Measure Ω} [IsFiniteMeasure ν] {σ : Ω → E n}
  {m : VectorMeasure Ω (E n)}

lemma unitInt {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {a : Ω → V} (ha : Measurable a) (hb : ∀ᵐ x ∂ν, ‖a x‖ = 1) :
    Integrable a ν :=
  (integrable_const (1 : ℝ)).mono' ha.aestronglyMeasurable (hb.mono fun _ h => h.le)

lemma simplePair (ha : Measurable σ) (hb : ∀ᵐ x ∂ν, ‖σ x‖ = 1)
    (hm : m = ν.withDensityᵥ σ) (hv : m.variation = ν) (g : SimpleFunc Ω (E n)) :
    (∫ᵛ x, g x ∂[innerSL ℝ; m]) = ∫ x, ⟪g x, σ x⟫ ∂ν := by
  haveI : IsFiniteMeasure m.variation := hv.symm ▸ inferInstanceAs (IsFiniteMeasure ν)
  have hi (f : SimpleFunc Ω (E n)) : Integrable (fun x => ⟪f x, σ x⟫) ν := by
    refine (f.integrable_of_isFiniteMeasure.norm).mono'
      (f.measurable.inner ha).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    exact (norm_inner_le_norm _ _).trans (by rw [hx,mul_one])
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    rw [SimpleFunc.coe_piecewise,SimpleFunc.coe_const,SimpleFunc.coe_const]
    change (∫ᵛ x, s.indicator (fun _ => c) x ∂[innerSL ℝ; m]) =
      ∫ x, ⟪s.indicator (fun _ => c) x, σ x⟫ ∂ν
    rw [VectorMeasure.integral_indicator_const _ hs,hm,withDensityᵥ_apply (unitInt ha hb) hs,
      ← (innerSL ℝ c).integral_comp_comm (unitInt ha hb).integrableOn,← integral_indicator hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx]
  | @add f g _ ef eg =>
    rw [SimpleFunc.coe_add,VectorMeasure.integral_add
      f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure,ef,eg,← integral_add (hi f) (hi g)]
    simp [inner_add_left]

lemma densityPair (ha : Measurable σ) (hb : ∀ᵐ x ∂ν, ‖σ x‖ = 1)
    (hm : m = ν.withDensityᵥ σ) (hv : m.variation = ν)
    (f : C_c(↥Ω,E n)) :
    (∫ᵛ x, f x ∂[innerSL ℝ; m]) = ∫ x, ⟪f x, σ x⟫ ∂ν := by
  let g := SimpleFunc.approxOn f f.continuous.measurable univ 0 (mem_univ _)
  have gt (x) : Tendsto (fun i => g i x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn _ _ (subset_closure (mem_univ _))
  let b := fun x => ‖f x‖ + ‖f x‖
  have gb (i x) : ‖g i x‖ ≤ b x := SimpleFunc.norm_approxOn_zero_le _ _ x i
  have hf : Integrable f ν := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hi : Integrable b ν := hf.norm.add hf.norm
  have tv : Tendsto (fun i => ∫ᵛ x, g i x ∂[innerSL ℝ; m]) atTop
      (𝓝 (∫ᵛ x, f x ∂[innerSL ℝ; m])) := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := m) (B := innerSL ℝ) (f := ⇑f) b
    (fun i => (g i).measurable.aestronglyMeasurable) (by rw [hv]; exact hi)
    (fun i => Eventually.of_forall (gb i)) (Eventually.of_forall gt)
  simp_rw [simplePair ha hb hm hv] at tv
  apply tendsto_nhds_unique tv
  refine tendsto_integral_of_dominated_convergence b
    (fun i => ((g i).measurable.inner ha).aestronglyMeasurable) hi (fun i => ?_) ?_
  · filter_upwards [hb] with x hx
    exact (norm_inner_le_norm _ _).trans (by rw [hx,mul_one]; exact gb i x)
  · exact Eventually.of_forall fun x => (gt x).inner tendsto_const_nhds

end Pair


lemma unitDensity (ho : IsOpen Ω) {ν : Measure Ω} (hr : IsRadon ν)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {a : Ω → V}
    (ha : Measurable a) (hb : ∀ᵐ x ∂ν, ‖a x‖ = 1) :
    ∃ μ : LocalVectorMeasure Ω V, μ.variation = ν ∧
      ∀ W, μ.val W = (ν.restrict W.val).withDensityᵥ a := by
  haveI := ho.locallyCompactSpace
  haveI := hr.2.1
  haveI := FiniteDimensional.proper ℝ V
  have hi : LocallyIntegrable a ν := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    haveI : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact unitInt ha (ae_restrict_of_ae hb)
  obtain ⟨⟨μ,hμ⟩,he⟩ := LocalVectorMeasure.density ν hr a hi
  refine ⟨μ,(he μ hμ).trans ((withDensity_congr_ae ?_).trans withDensity_one),hμ⟩
  filter_upwards [hb] with x hx
  simp [← ofReal_norm_eq_enorm,hx]

lemma polarPair {μ : LocalVectorMeasure Ω (E n)} {σ : Ω → E n}
    (ha : Measurable σ) (hb : ∀ᵐ x ∂μ.variation, ‖σ x‖ = 1)
    (hp : ∀ W, μ.val W = (μ.variation.restrict W.val).withDensityᵥ σ)
    (f : C_c(↥Ω,E n)) (W : RCOpen Ω) (h : tsupport f ⊆ W.val) :
    (∫ᵛ x, f x ∂[innerSL ℝ; μ.val W]) = ∫ x, ⟪f x, σ x⟫ ∂μ.variation := by
  haveI : IsFiniteMeasure (μ.variation.restrict W.val) := by
    rw [μ.variation_restrict]
    exact μ.property.1 W
  rw [densityPair ha (ae_restrict_of_ae hb) (hp W) (μ.variation_restrict W).symm f]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (mt (@h x) hx)]

lemma existsGradient (ho : IsOpen Ω) (hu : IsBVLoc Ω u) :
    ∃ μ, RepresentsGradient Ω u μ := by
  obtain ⟨m,hr,τ,ht,ht1,_,he⟩ :=
    ((representation ho (k := 1) (by decide) (L ho hu.1)).1.mp (bounded ho hu)).exists
  letI := borel (Dual (E n))
  haveI : BorelSpace (Dual (E n)) := ⟨rfl⟩
  let e := InnerProductSpace.toDual ℝ (E n)
  let σ := fun x => -e.symm (τ x)
  have ha : Measurable σ := (e.symm.continuous.measurable.comp ht).neg
  have hb : ∀ᵐ x ∂m.variation, ‖σ x‖ = 1 := by
    filter_upwards [ht1] with x hx
    simp [σ,hx]
  obtain ⟨μ,hm,hp⟩ := unitDensity ho hr ha hb
  refine ⟨μ,hu.1,fun X h W hs => ?_⟩
  let f := testOf ho h
  have hf : tsupport f.val ⊆ W.val := by
    change tsupport (fun x : Ω => X x) ⊆ _
    rw [suppEq ho]
    exact hs
  change (∫ᵛ x, f.val x ∂[innerSL ℝ; μ.val W]) = _
  rw [← hm] at hb hp
  rw [polarPair ha hb hp f.val W hf,hm]
  have eq := he f
  change action u (extend (testOf ho h)) = _ at eq
  rw [extOf] at eq
  unfold distributionalGradient
  rw [action_eq _ h.2.2,eq,← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change ⟪f.val x, σ x⟫ = -τ x (f.val x)
  rw [show σ x = -e.symm (τ x) from rfl,inner_neg_right,real_inner_comm]
  exact congrArg Neg.neg (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ))

lemma massEq (ho : IsOpen Ω) (hu : L1Loc Ω u)
    {μ : LocalVectorMeasure Ω (E n)} (hg : RepresentsGradient Ω u μ)
    {σ : Ω → E n} (ha : Measurable σ) (hb : ∀ᵐ x ∂μ.variation, ‖σ x‖ = 1)
    (hp : ∀ W, μ.val W = (μ.variation.restrict W.val).withDensityᵥ σ)
    (hU : IsOpen U) (hs : U ⊆ Ω) :
    bvVariation u U = μ.variation (Subtype.val ⁻¹' U) := by
  haveI := ho.locallyCompactSpace
  letI := borel (Dual (E n))
  haveI : BorelSpace (Dual (E n)) := ⟨rfl⟩
  let e := InnerProductSpace.toDual ℝ (E n)
  let τ : Ω → Dual (E n) := fun x => -e (σ x)
  have ht : Measurable τ := (e.continuous.measurable.comp ha).neg
  have ht1 : ∀ᵐ x ∂μ.variation, ‖τ x‖ = 1 := by
    filter_upwards [hb] with x hx
    simp [τ,hx]
  obtain ⟨m,hm,hmw⟩ := unitDensity ho μ.variation_radon ht ht1
  have H : Represents (L ho hu) m := by
    refine ⟨m.variation_radon,τ,ht,by rw [hm]; exact ht1,by rw [hm]; exact hmw,fun f => ?_⟩
    obtain ⟨s,hso,hfs,hsc⟩ :=
      exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
    let W : RCOpen Ω := ⟨s,hso,hsc⟩
    have h := extTest ho f
    have hsub : (Subtype.val ⁻¹' tsupport (extend f) : Set Ω) ⊆ W.val := by
      rw [← suppEq ho,show (fun x : Ω => extend f x) = ⇑f.val from funext (extVal f)]
      exact hfs
    have eq := hg.2 _ h W hsub
    rw [show (fun x : Ω => extend f x) = ⇑f.val from funext (extVal f),
      polarPair ha hb hp f.val W hfs,distributionalGradient,action_eq _ h.2.2] at eq
    change action u (extend f) = _
    rw [hm,← neg_eq_iff_eq_neg.mpr eq,← integral_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change -⟪f.val x, σ x⟫ = -(⟪σ x, f.val x⟫)
    rw [real_inner_comm]
  rw [supEq ho hu hs,← hm]
  exact ((representation ho (k := 1) (by decide) (L ho hu)).2 m H).2 _
    (hU.preimage continuous_subtype_val) |>.symm

end BV

theorem bvVariation_theorem : bvVariationSpec := by
  intro n Ω ho u hu
  haveI := ho.locallyCompactSpace
  have H (μ : LocalVectorMeasure Ω (E n)) (hg : RepresentsGradient Ω u μ) :
      (∃ σ : Ω → E n, Measurable σ ∧ (∀ᵐ x ∂μ.variation, ‖σ x‖ = 1) ∧
        ∀ W, μ.val W = (μ.variation.restrict W.val).withDensityᵥ σ) ∧
      ∀ U, IsOpen U → U ⊆ Ω → bvVariation u U = μ.variation (Subtype.val ⁻¹' U) := by
    obtain ⟨σ,ha,hb,hp⟩ := μ.polar
    rw [← BorelSpace.measurable_eq (α := E n)] at ha
    exact ⟨⟨σ,ha,hb,hp⟩,fun _ => BV.massEq ho hu hg ha hb hp⟩
  refine ⟨⟨BV.existsGradient ho,?_⟩,fun μ hg => ⟨μ.variation_radon,H μ hg⟩,
    fun _ hv _ _ hs => BV.lsc hv hs⟩
  rintro ⟨μ,hg⟩
  haveI := μ.variation_radon.2.1
  refine ⟨hu,fun U hU hc hs => ?_⟩
  rw [(H μ hg).2 U hU (subset_closure.trans hs)]
  have hk : IsCompact (Subtype.val ⁻¹' closure U : Set Ω) := by
    rw [ho.isOpenEmbedding_subtypeVal.toIsEmbedding.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_right.mpr hs]
    exact hc
  exact (measure_mono (preimage_mono subset_closure)).trans_lt hk.measure_lt_top

end A056
