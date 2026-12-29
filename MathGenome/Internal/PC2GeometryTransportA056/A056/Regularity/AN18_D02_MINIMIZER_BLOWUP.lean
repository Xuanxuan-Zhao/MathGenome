import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_MINIMIZER_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BoundaryVarifoldLimit
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ConstantRatioBoundaryCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.LocalPerimeterLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_DENSITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BoundaryVarifoldLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.ConstantRatioBoundaryCone
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal CompactlySupported
namespace A056
namespace MinimizerBlowup
open PerimeterLimit PerimeterScaling
open private mass_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity

variable {m : ℕ} {U s : Set (E (m+1))} {V : Varifold U m} {x : U}

lemma densityAt (hm : 1 ≤ m) (hs : MinimizesPerimeter U s)
    (hv : V.IsUnitBoundary s) (hx : x ∈ V.M) :
    V.HasTheta x.val (V.theta x.val) ∧ V.theta x.val < ∞ ∧ 1 ≤ V.theta x.val := by
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hs.1.mem_nhds x.property)
  have had : V.admissibleRadius x.val R := ⟨hm,x.property,hR,hb⟩
  let lam : LocalVectorMeasure U (E (m+1)) :=
    ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  have hl : V.HasNegativeFirstVariation lam := by
    intro X W _
    simp [PerimeterStationarity.stationary hs hv X,lam]
  have rep : Varifold.CurvatureSpec.localRepresentation V x.val R lam (fun _ => 0) := by
    intro W t _ _ _
    simp [lam]
  have H := Varifold.curvature_bounded V _ _ had lam hl _ rep 0
    aestronglyMeasurable_const (by simp)
  exact ⟨H.2.1,H.2.2,Varifold.one_le_theta_of_mem_support V
    (PerimeterTransport.structureLaw hv).1 x hx R none 0
    ⟨had,lam,_,hl,rep,aestronglyMeasurable_const,by simp⟩⟩

lemma masses (hd : V.HasTheta x.val (V.theta x.val)) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun r => blowUp m V.ambientWeight x.val r (ball 0 R))
      (𝓝[>] 0) (𝓝 (V.theta x.val * ω m * ENNReal.ofReal R ^ m)) := by
  have t : Tendsto (densityRatio m V.ambientWeight x.val) (𝓝[>] 0)
      (𝓝 (V.theta x.val)) := hd
  apply (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const (t.comp (dilate hR))
    (.inr (ω_lt_top m).ne)) (.inr (by finiteness))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [Function.comp_apply,V.densityRatio_massRatio _ _ (mul_pos hR hr),
    ENNReal.div_mul_cancel (ω_pos _).ne' (ω_lt_top _).ne,Varifold.massRatio,
    ENNReal.ofReal_mul hR.le,mul_pow,mul_comm (ENNReal.ofReal R ^ m),
    ENNReal.div_mul _ (.inr (by positivity)) (.inr (by finiteness)),
    ENNReal.mul_div_cancel_right (by positivity) (by finiteness),
    Varifold.ballMass,Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe
      measurableSet_ball,div_eq_mul_inv,mul_comm]
  exact (massEq' V.property.1 V.weight x.val r R hr).symm

lemma growthAt (hd : V.HasTheta x.val (V.theta x.val)) (hf : V.theta x.val < ∞) :
    growth V.weight x.val := by
  intro R hR
  let b := V.theta x.val * ω m * ENNReal.ofReal R ^ m
  have hb : b < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hf (ω_lt_top _)) (by finiteness)
  refine ⟨b.toReal + 1,by positivity,?_⟩
  have h : b < ENNReal.ofReal (b.toReal + 1) := (ENNReal.lt_ofReal_iff_toReal_lt hb.ne).2
    (lt_add_one _)
  filter_upwards [self_mem_nhdsWithin,(masses hd R hR).eventually (gt_mem_nhds h)] with r hr he
  exact (massEq' V.property.1 V.weight x.val r R hr).symm.le.trans he.le

/-- The boundary depends only on the indicator inside its open domain. -/
lemma uncut (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary (s ∩ U)) :
    V.IsUnitBoundary s := by
  obtain ⟨hn,u,T,⟨ha,hu,D,hD,hμ,hp⟩,ht⟩ := hv
  refine ⟨hn,u,T,⟨ha,hu,D,⟨hs.2.2.1.1,?_⟩,hμ,hp⟩,ht⟩
  intro X hX W hw
  rw [hD.2 X hX W hw]
  unfold distributionalGradient
  congr 1
  apply setIntegral_congr_fun hs.1.measurableSet
  intro y hy
  by_cases h : y ∈ s <;> simp [characteristic,hy,h]

open scoped ContDiff in
lemma scaled (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary s)
    (x : U) {r : ℝ} (hr : 0 < r) :
    MinimizesPerimeter (η x.val r '' U) (η x.val r '' s) ∧
    ∃ B : Varifold (η x.val r '' U) m, B.IsUnitBoundary (η x.val r '' s) ∧
      B.val = V.rescale x.val r hr ∧ B.ambientWeight = blowUp m V.ambientWeight x.val r := by
  have he : η x.val r = fun y => -(r⁻¹ • x.val) + r⁻¹ • LinearIsometryEquiv.refl ℝ (E (m+1)) y := by
    ext1 y
    simp [η,sub_eq_add_neg,add_comm]
  have hmin : MinimizesPerimeter (η x.val r '' U) (η x.val r '' s) := by
    rw [he]
    exact PerimeterStationarity.similarity hs _ _ (inv_pos.mpr hr)
  refine ⟨hmin,?_⟩
  obtain ⟨ν,hν⟩ : ∃ ν, IsOutwardPolar s V.weight ν := by
    obtain ⟨_,ν,_,h,_⟩ := hv
    exact ⟨ν,h⟩
  have f : ContDiffOn ℝ ∞ (V.rescaleDiffeo x.val r hr).val.1 U :=
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contDiffOn
  have g : ContDiffOn ℝ ∞ (V.rescaleDiffeo x.val r hr).val.2 (η x.val r '' U) :=
    ((contDiff_id.const_smul r).add contDiff_const).contDiffOn
  obtain ⟨_,B,w,hB,hval,_⟩ := PerimeterTransport.transport _ f g hs.2.1 hv hν
  change B.val = V.rescale x.val r hr at hval
  refine ⟨B,?_,hval,?_⟩
  · apply uncut hmin
    rw [← image_inter (show Function.Injective (η x.val r) from (zoom x.val hr).injective)]
    exact hB
  · rw [Varifold.ambientWeight,Varifold.weight,Measure.map_map measurable_subtype_coe
      measurable_fst,hval]
    exact V.rescale_weight _ _ _

lemma compactIndicators (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary s)
    (hg : growth V.weight x.val) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (ht : Tendsto r atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (F : Set (E (m+1))), StrictMono φ ∧
      TendstoL1Loc univ (fun j => characteristic (η x.val (r (φ j)) '' s)) (characteristic F) := by
  obtain ⟨_,ν,_,hp,_⟩ := hv
  obtain ⟨hc,hp'⟩ := PerimeterTransport.cutPolar hs.1 hp
  have := (radon hs.1 hp).2.1
  obtain ⟨b,hb,hU⟩ := isOpen_iff.mp hs.1 x.val x.property
  obtain ⟨d,hd,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo 0 b) ≠ 0 from (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hb)).ne')
    (ae_restrict_of_ae (BallFlux.ballFlux (Nat.succ_pos m) hs.1 hc hp' x.val x.property).2)
  have sub := (closedBall_subset_ball hd.2).trans hU
  obtain ⟨ha,_,_,hper,_⟩ := good ⟨hd.1,sub⟩
  have hk : IsCompact ((Subtype.val : U → _) ⁻¹' closedBall x.val d) :=
    IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _) (by rwa [Subtype.range_val])
  let S := s ∩ U ∩ ball x.val d
  have hf : perimeter S univ < ∞ := hper.trans_lt (ENNReal.add_lt_top.mpr
    ⟨(measure_mono (preimage_mono ball_subset_closedBall)).trans_lt hk.measure_lt_top,ha⟩)
  let v := fun j => characteristic (η x.val (r j) '' S)
  have hl (j) : L1Loc univ (v j) :=
    charLoc (imageNull _ (hr j) (hc.2.1.inter measurableSet_ball.nullMeasurableSet))
  have bound (O : Set (E (m+1))) (ho : IsOpen O) (ko : IsCompact (closure O)) (_ : closure O ⊆ univ) :
      ∃ C : ℝ, ∀ j, (∫ y in O, ‖v j y‖ ∂euclideanVolume (m+1)) ≤ C ∧
        bvVariation (v j) O ≤ ENNReal.ofReal C := by
    obtain ⟨C,hC⟩ := varBound hs.1 hc hp' x.property hg hd.1 ho ko
    let a := fun j => bvVariation (v j) O
    have hbnd : (⨆ j, a j) < ∞ := uniform (fun i => varFinite _ (hr i) hf O) (ht.eventually hC)
    have : IsFiniteMeasure ((euclideanVolume (m+1)).restrict O) :=
      isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt ko.measure_lt_top).ne
    refine ⟨max (∫ _ in O, (1 : ℝ) ∂euclideanVolume (m+1)) (⨆ j, a j).toReal,
      fun j => ⟨le_max_of_le_left ?_,(le_iSup a j).trans ?_⟩⟩
    · exact integral_mono (((hl j _ ko (subset_univ _)).mono_set subset_closure).norm)
        (integrable_const _) (charBound _)
    · exact (ENNReal.ofReal_toReal hbnd.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨φ,u,hφ,hu⟩ := BV.compactness isOpen_univ v hl bound
  obtain ⟨F,hF,_,he⟩ := BV.indicatorLimit isOpen_univ hu (by
    intro j
    apply Eventually.of_forall
    intro y
    simp only [Function.comp_apply,v,characteristic,indicator]
    split <;> simp)
  rw [Measure.restrict_univ] at he
  refine ⟨φ,F,hφ,fun j => charLoc (imageNull _ (hr _) hs.2.1),
    charLoc hF.nullMeasurableSet,fun K hK hsub => (hu.2.2 K hK hsub).congr' ?_⟩
  filter_upwards [(ht.comp hφ.tendsto_atTop).eventually
    (expanding (hs.1.inter isOpen_ball) ⟨x.property,mem_ball_self hd.1⟩ K hK)] with j hj
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet,ae_restrict_of_ae he] with y hy ey
  have eq : η x.val (r (φ j)) '' S =
      η x.val (r (φ j)) '' s ∩ η x.val (r (φ j)) '' (U ∩ ball x.val d) := by
    unfold S
    rw [inter_assoc]
    exact image_inter (zoom x.val (hr _)).injective
  simp only [Function.comp_apply,v]
  simp only [Function.comp_apply] at hj
  rw [eq,cutEq (hj hy),ey]
  rfl

lemma ballLimit {μ : ℕ → Measure (E (m+1))} {ρ : Measure (E (m+1))}
    [IsLocallyFiniteMeasure ρ] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hb : ∀ K, IsCompact K → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, μ j K ≤ C)
    (hv : A056.VaguelyConverges atTop μ ρ)
    (ht : ∀ R : ℝ, 0 < R →
      Tendsto (fun j => μ j (ball 0 R)) atTop (𝓝 (c * ENNReal.ofReal R ^ m)))
    (R : ℝ) (hR : 0 < R) :
    ρ (ball 0 R) = c * ENNReal.ofReal R ^ m := by
  have cont : Continuous (fun r : ℝ => c * ENNReal.ofReal r ^ m) :=
    by
      rw [continuous_iff_continuousAt]
      intro r
      exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal tendsto_id)) (.inr hc)
  apply le_antisymm
  · apply ge_of_tendsto (cont.continuousWithinAt (s := Ioi R) (x := R)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (measure_mono ball_subset_closedBall).trans
      ((LocalLimit.sandwich hb hv (isCompact_closedBall 0 R) isOpen_ball
        (closedBall_subset_ball ht')).2.trans_eq (ht t (hR.trans ht')).liminf_eq)
  · apply le_of_tendsto (cont.continuousWithinAt (s := Iio R) (x := R)).tendsto
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht'
    rw [← (ht t ht'.1).liminf_eq]
    exact (liminf_le_liminf (Eventually.of_forall fun _ =>
      measure_mono ball_subset_closedBall)).trans
      (LocalLimit.sandwich hb hv (isCompact_closedBall 0 t) isOpen_ball
        (closedBall_subset_ball ht'.2)).1

lemma identify {F : Set (E (m+1))} (hF : GloballyMinimizesPerimeter F)
    {ρ : Measure (univ : Set (E (m+1)))} (hρ : IsPerimeterMeasure F ρ)
    [IsLocallyFiniteMeasure (ρ.map Subtype.val)]
    (B : Varifold (univ : Set (E (m+1))) m) (hB : B.IsUnitBoundary F) :
    B.ambientWeight = ρ.map Subtype.val ∧
    ∀ W, IsOpen W → ρ.map Subtype.val W = perimeter F W := by
  have e (W : Set (E (m+1))) (ho : IsOpen W) : ρ.map Subtype.val W = perimeter F W := by
    obtain ⟨D,hD,h⟩ := hρ
    rw [h,Measure.map_apply measurable_subtype_coe ho.measurableSet]
    exact ((bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 W ho (subset_univ _)).symm
  have e' (W : Set (E (m+1))) (ho : IsOpen W) : B.ambientWeight W = perimeter F W := by
    rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe ho.measurableSet,
      mass_eq hB ho (subset_univ _)]
  have : IsLocallyFiniteMeasure B.ambientWeight := by
    refine ⟨fun y => ⟨ball y 1, ball_mem_nhds y zero_lt_one, ?_⟩⟩
    rw [e' _ isOpen_ball]
    exact hF.2.2.1.2 _ isOpen_ball (LocalLimit.ballCompact y 1) (subset_univ _)
  exact ⟨Measure.OuterRegular.ext_isOpen fun W ho => (e' W ho).trans (e W ho).symm,e⟩

lemma simultaneous (boundary : BoundaryVarifoldLimitSpec.limit)
    (cone : ConstantRatioBoundaryConeSpec.conclusion)
    (hm : 1 ≤ m) (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary s)
    (hd : V.HasTheta x.val (V.theta x.val)) (hf : V.theta x.val < ∞) (hl : 1 ≤ V.theta x.val)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝[>] 0))
    {F : Set (E (m+1))} (hi : TendstoL1Loc univ (fun j => characteristic (η x.val (r j) '' s))
      (characteristic F)) {ρ : Measure (E (m+1))} [IsLocallyFiniteMeasure ρ]
    (hw : A056.VaguelyConverges atTop (fun j => blowUp m V.ambientWeight x.val (r j)) ρ) :
    ∃ B : Varifold (univ : Set (E (m+1))) m,
      GloballyMinimizesPerimeter F ∧ IsSetCone F ∧ B.IsUnitBoundary F ∧ B.val ≠ 0 ∧
      B.ambientWeight = ρ ∧
      ∀ f : C_c(E (m+1) × G (m+1) m, ℝ),
        Tendsto (fun j => ∫ z, f (z.1.val, z.2) ∂V.rescale x.val (r j) (hr j))
          atTop (𝓝 (∫ z, f (z.1.val, z.2) ∂B.val)) := by
  let W := fun j => η x.val (r j) '' U
  let S := fun j => η x.val (r j) '' s
  let μ := fun j => blowUp m V.ambientWeight x.val (r j)
  have hW (K) (hK : IsCompact K) : ∀ᶠ j in atTop, K ⊆ W j :=
    ht.eventually (expanding hs.1 x.property K hK)
  have hS (j) : MinimizesPerimeter (W j) (S j) := (scaled hs hv x (hr j)).1
  choose v hv' he hμ using fun j => (scaled hs hv x (hr j)).2
  have hp (O) (ho : IsOpen O) (hk : IsCompact (closure O)) :
      ∀ᶠ j in atTop, μ j O = perimeter (S j) O := by
    filter_upwards [hW _ hk] with j hj
    unfold μ
    rw [← hμ j,Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe ho.measurableSet]
    exact (mass_eq (hv' j) ho (subset_closure.trans hj)).symm
  let c := V.theta x.val * ω m
  have fc : c ≠ ∞ := ENNReal.mul_ne_top hf.ne (ω_lt_top _).ne
  have hmass (R) (hR : 0 < R) :
      Tendsto (fun j => μ j (ball 0 R)) atTop (𝓝 (c * ENNReal.ofReal R ^ m)) :=
    (masses hd R hR).comp ht
  have hb (K) (hk : IsCompact K) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, μ j K ≤ C := by
    obtain ⟨R,hR,hsu⟩ := hk.isBounded.subset_ball_lt 0 0
    have hfin : c * ENNReal.ofReal R ^ m < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr fc)
      (by finiteness)
    obtain ⟨C,h₁,h₂⟩ := exists_between hfin
    exact ⟨C,h₂,((hmass R hR).eventually (gt_mem_nhds h₁)).mono fun _ h =>
      (measure_mono hsu).trans h.le⟩
  obtain ⟨hF,p,hp',e⟩ := localPerimeterLimit hS hW hi hp hb inferInstance hw
  subst ρ
  obtain ⟨B,hB⟩ := PerimeterTransport.existence hF.1 hF.2.1 hF.2.2.1
  obtain ⟨hweight,hper⟩ := identify hF hp' B hB
  have hball := ballLimit fc hb hw hmass
  refine ⟨B,hF,(cone hm hF ?_).2.1,hB,?_,hweight,?_⟩
  · intro a b ha hb'
    rw [← hper _ isOpen_ball,← hper _ isOpen_ball,hball a ha,hball b hb',
      ENNReal.mul_div_cancel_right (by positivity) (by finiteness),
      ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]
  · intro hz
    have h := hball 1 one_pos
    rw [← hweight,Varifold.ambientWeight,Varifold.weight,hz] at h
    have hc : 0 < c := ENNReal.mul_pos_iff.mpr ⟨zero_lt_one.trans_le hl,ω_pos _⟩
    exact hc.ne (by simpa using h)
  · intro f
    have htest : ∀ g : C_c(E (m+1), ℝ), tsupport g ⊆ univ →
        Tendsto (fun j => ∫ y, g y.val ∂(v j).weight) atTop
          (𝓝 (∫ y, g y.val ∂B.weight)) := by
      intro g _
      have H := hw g
      rw [← hweight,show B.ambientWeight = B.weight.map Subtype.val from rfl,integral_map measurable_subtype_coe.aemeasurable
        (show Continuous (fun z => g z) from g.continuous).aestronglyMeasurable] at H
      apply H.congr'
      filter_upwards with j
      rw [← hμ j,Varifold.ambientWeight,integral_map measurable_subtype_coe.aemeasurable
        (show Continuous (fun z => g z) from g.continuous).aestronglyMeasurable]
    apply (boundary hB hv' (fun K hk _ => hW K hk) hi htest f (subset_univ _)).congr'
    filter_upwards with j
    rw [he j]

end MinimizerBlowup

theorem minimizerBlowup_conditional (boundary : BoundaryVarifoldLimitSpec.limit)
    (cone : ConstantRatioBoundaryConeSpec.conclusion) : MinimizerBlowupSpec.statement := by
  intro m hm U s hs V hv x hx r hr _ ht
  have ht' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hr⟩
  obtain ⟨hd,hf,hl⟩ := MinimizerBlowup.densityAt hm hs hv hx
  have hg := MinimizerBlowup.growthAt hd hf
  obtain ⟨φ,F,hφ,hi⟩ := MinimizerBlowup.compactIndicators hs hv hg hr ht'
  have : IsLocallyFiniteMeasure V.weight := by
    obtain ⟨_,_,_,hp,_⟩ := hv
    exact (PerimeterLimit.radon hs.1 hp).2.1
  obtain ⟨ψ,ρ,hψ,hρ,hw⟩ := PerimeterLimit.scalarCompact hs.1 x.property hg
    (a := r ∘ φ) (fun j => hr _) (ht'.comp hφ.tendsto_atTop)
  have := hρ.2.1
  let σ := φ ∘ ψ
  have hσ := hφ.comp hψ
  have hi' : TendstoL1Loc univ (fun j => characteristic (η x.val (r (σ j)) '' s))
      (characteristic F) :=
    ⟨fun j => hi.1 (ψ j),hi.2.1,fun K hk h => (hi.2.2 K hk h).comp hψ.tendsto_atTop⟩
  obtain ⟨B,hF,hc,hB,hn,he,hv'⟩ := MinimizerBlowup.simultaneous boundary cone hm hs hv hd hf hl
    (r := r ∘ σ) (fun j => hr _) (ht'.comp hσ.tendsto_atTop) hi' hw
  exact ⟨σ,F,B,hσ,hF,hc,hB,hn,hi',he.symm ▸ hw,hv'⟩

end A056

theorem _root_.«A056».«minimizerBlowup» : _root_.«A056».«MinimizerBlowupSpec».«statement» :=
  @_root_.«A056».«minimizerBlowup_conditional» (@_root_.«A056».«boundaryVarifoldLimit») (@_root_.«A056».«constantRatioBoundaryCone»)
