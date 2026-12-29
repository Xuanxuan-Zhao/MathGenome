import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FullScaleVarifoldPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FullDensityTangentPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_RELATIVE_DIFFERENTIATION
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal CompactlySupported
namespace A056
open TangentExtraction
namespace PlaneLimits
open private bundleCompact intK mass from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
open private covering weight_local ball_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDensity
variable {N m : ℕ} {U : Set (E N)} {θ : ℝ≥0∞}
abbrev X (N m : ℕ) := GrassmannBundle (Whole N) m
abbrev w (ψ : C(G N m, ℝ)) (z : GrassmannBundle U m) := ENNReal.ofReal (ψ z.2)

lemma wmeas (ψ : C(G N m, ℝ)) : Measurable (w (U := U) ψ) :=
  (ψ.continuous.comp continuous_snd).measurable.ennreal_ofReal

lemma wfin [LocallyCompactSpace U] [CompactSpace (G N m)] (ψ : C(G N m, ℝ)) (μ : Measure (GrassmannBundle U m)) {K}
    (hk : IsCompact K) (hf : μ K < ∞) : μ.withDensity (w ψ) K < ∞ := by
  have hi := intK hk hf ((ψ.continuous.comp continuous_snd).max (continuous_const (y := (0 : ℝ))))
  rw [withDensity_apply _ hk.measurableSet]
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => le_max_right _ _)
  simpa [Function.comp_def,w,ENNReal.ofReal_max] using he.symm.trans_lt ENNReal.ofReal_lt_top

lemma marginalLocal (V : Varifold U m) (ψ : C(G N m, ℝ)) :
    IsLocallyFiniteMeasure (planeMarginal V ψ) := by
  have : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  have : CompactSpace (G N m) := plane_compact N m
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have : IsFiniteMeasureOnCompacts (planeMarginal V ψ) := by
    constructor
    intro K hk
    rw [planeMarginal,Measure.map_apply measurable_fst hk.measurableSet]
    exact wfin ψ _ (bundleCompact hk) (bundleCompact hk).measure_lt_top
  infer_instance

abbrev inside (N m : ℕ) := base (Whole N) m ⁻¹' ball 0 1
abbrev disk (N m : ℕ) := base (Whole N) m ⁻¹' closedBall 0 1
lemma op : IsOpen (inside N m) :=
  isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)
lemma cp : IsCompact (disk N m) := by
  have : CompactSpace (G N m) := plane_compact N m
  exact bundleCompact (compactPre (isCompact_closedBall _ _) (subset_univ _))

lemma boundary (C : Varifold (Whole N) m) (ht : θ < ∞)
    (h : ∀ R : ℝ, 0 < R → C.ballMass 0 R = θ * ω m * ENNReal.ofReal R ^ m) :
    C.val (disk N m \ inside N m) = 0 := by
  have : IsLocallyFiniteMeasure C.val := C.property.2.2.2.1
  have sub : inside N m ⊆ disk N m := preimage_mono ball_subset_closedBall
  rw [measure_sdiff sub op.measurableSet.nullMeasurableSet
    (ne_top_of_le_ne_top cp.measure_lt_top.ne (measure_mono sub)), tsub_eq_zero_iff_le,
    show C.val (inside N m) = _ from (ball_eq C 1).symm, h _ one_pos]
  have hc : Continuous (fun s : ℝ => θ * ω m * ENNReal.ofReal s ^ m) :=
    (ENNReal.continuous_const_mul (ENNReal.mul_ne_top ht.ne (ω_lt_top m).ne)).comp
      ((ENNReal.continuous_pow m).comp ENNReal.continuous_ofReal)
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 1))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s at hs
  rw [← h s (one_pos.trans hs),ball_eq]
  exact measure_mono (preimage_mono (closedBall_subset_ball hs))

-- Apply the compact/open set bounds to the weighted measures. Only eventual
-- finiteness on each compact is available on the expanding domains.
lemma weightedLimit {v : ℕ → Measure (X N m)} (C : Varifold (Whole N) m)
    (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : VaguelyConverges atTop v C.val) (hn : C.val (disk N m \ inside N m) = 0)
    (ψ : C(G N m, ℝ)) :
    Tendsto (fun i => (v i).withDensity (w ψ) (disk N m)) atTop
      (𝓝 (C.val.withDensity (w ψ) (inside N m))) := by
  have : LocallyCompactSpace (Whole N) := isOpen_univ.locallyCompactSpace
  have : CompactSpace (G N m) := plane_compact N m
  have : IsLocallyFiniteMeasure C.val := C.property.2.2.2.1
  have : IsFiniteMeasureOnCompacts (C.val.withDensity (w ψ)) :=
    ⟨fun {K} hk => wfin ψ _ hk hk.measure_lt_top⟩
  have hv' : VaguelyConverges atTop (fun i => (v i).withDensity (w ψ))
      (C.val.withDensity (w ψ)) := by
    intro g
    have eq (μ : Measure (X N m)) :
        (∫ z, g z ∂μ.withDensity (w ψ)) = ∫ z, (w ψ z).toReal * g z ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul (wmeas ψ)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      rfl
    simp_rw [eq]
    have hc : Continuous (fun z : X N m => (w ψ z).toReal) :=
      ENNReal.continuousOn_toReal.comp_continuous
        (ENNReal.continuous_ofReal.comp (ψ.continuous.comp continuous_snd)) (fun _ => ENNReal.ofReal_ne_top)
    exact hv ⟨⟨_, hc.mul g.continuous⟩, g.hasCompactSupport.mul_left⟩
  exact mass (fun K hk => (hf K hk).mono fun i hi => wfin ψ _ hk hi)
    hv' op cp ((withDensity_absolutelyContinuous _ _) hn)
    (fun _ _ hs => Eventually.of_forall fun _ => hs.trans (preimage_mono ball_subset_closedBall))
    (fun _ _ hs => Eventually.of_forall fun _ => hs)

lemma evalPlane (P : G N m) (ψ : C(G N m, ℝ)) :
    (θ • unitPlaneVarifold (Whole N) 0 P).withDensity (w ψ) (inside N m) =
      θ * (ENNReal.ofReal (ψ P) * ω m) := by
  have hg : Measurable (fun x : Whole N => (x,P)) := measurable_id.prodMk measurable_const
  rw [withDensity_smul_measure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ op.measurableSet, ← FlatTangent.planeUnit P]
  unfold unitPlaneVarifold
  rw [setLIntegral_map op.measurableSet (wmeas ψ) hg,
    Measure.map_apply hg (op (N := N) (m := m)).measurableSet]
  simp [w,lintegral_const,inside]

abbrev scaledV (V : Varifold U m) (x : U) (r : ℝ) (hr : 0 < r) :=
  (V.rescale x.val r hr).map (liftB (η x.val r '' U) m)

lemma evalScaled (V : Varifold U m) (x : U) (r : ℝ) (hr : 0 < r) (ψ : C(G N m, ℝ)) :
    (scaledV V x r hr).withDensity (w ψ) (disk N m) =
      (ENNReal.ofReal r ^ m)⁻¹ * planeMarginal V ψ (closedBall x r) := by
  let F := V.rescaleDiffeo x.val r hr
  let g := liftB (η x.val r '' U) m ∘ bundleMap (m := m) F
  have hg : Measurable g := contLift.measurable.comp (V.measurable_rescale_bundleMap _ _ hr)
  have hj : (fun z : GrassmannBundle U m =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 z.1) z.2)) =
      fun _ => (ENNReal.ofReal r ^ m)⁻¹ := by
    funext z
    change ENNReal.ofReal (planeJacobian (fderiv ℝ (η x.val r) z.1) z.2) = _
    rw [Varifold.planeJacobian_eta _ _ _ _ hr, ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ENNReal.ofReal_inv_of_pos hr, ENNReal.inv_pow]
  have he : g ⁻¹' disk N m = Prod.fst ⁻¹' closedBall x r := by
    ext z
    change dist (η x.val r z.1) 0 ≤ 1 ↔ dist z.1.val x.val ≤ r
    simp only [dist_eq_norm,η,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr,mul_one]
  have hw : (fun z => w ψ (g z)) = w ψ := by
    funext z
    change ENNReal.ofReal (ψ (planeImage (fderiv ℝ (η x.val r) z.1) z.2)) = _
    rw [Varifold.planeImage_eta _ _ _ _ hr]
  have hs : scaledV V x r hr = (ENNReal.ofReal r ^ m)⁻¹ • V.val.map g := by
    change ((V.push F).map _) = _
    rw [Varifold.push,hj,withDensity_const,Measure.map_map contLift.measurable
      (V.measurable_rescale_bundleMap _ _ hr),Measure.map_smul _ hg.aemeasurable]
  rw [hs,withDensity_smul_measure,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ cp.measurableSet,setLIntegral_map cp.measurableSet (wmeas ψ) hg,
    he,hw,planeMarginal,Measure.map_apply measurable_fst measurableSet_closedBall,
    withDensity_apply _ (measurableSet_closedBall.preimage measurable_fst)]

lemma unitMarginal (V : Varifold U m) : planeMarginal V 1 = V.weight := by
  simp [planeMarginal,Varifold.weight,withDensity_const]

def Differentiates (V : Varifold U m) (x : U) (ψ : C(G N m, ℝ)) :=
  Tendsto (fun r => planeMarginal V ψ (closedBall x r) / V.weight (closedBall x r))
    (𝓝[>] (0 : ℝ)) (𝓝 ((planeMarginal V ψ).rnDeriv V.weight x))

-- Both closed-ball masses acquire the same dilation factor. The limiting
-- denominator is positive and finite, so dividing recovers the derivative.
lemma identify (V : Varifold U m) (x : U) (hp : 0 < θ) (ht : θ < ∞)
    (P : G N m) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hl : Tendsto r atTop (𝓝 0))
    (lim : ∀ ψ : C(G N m, ℝ), Tendsto (fun i =>
      (scaledV V x (r i) (hr i)).withDensity (w ψ) (disk N m)) atTop
      (𝓝 (θ * (ENNReal.ofReal (ψ P) * ω m))))
    (ψ : C(G N m, ℝ)) (hd : Differentiates V x ψ) :
    (planeMarginal V ψ).rnDeriv V.weight x = ENNReal.ofReal (ψ P) := by
  have h := lim 1
  simp only [ContinuousMap.one_apply, ENNReal.ofReal_one,one_mul] at h
  have h0 := mul_ne_zero hp.ne' (ω_pos m).ne'
  have hf := ENNReal.mul_ne_top ht.ne (ω_lt_top m).ne
  have hh := ENNReal.Tendsto.div (lim ψ) (.inr h0) h (.inl hf)
  rw [mul_left_comm θ, ENNReal.mul_div_cancel_right h0 hf] at hh
  refine tendsto_nhds_unique (hd.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hl,Eventually.of_forall hr⟩)) (hh.congr fun i => ?_)
  simp only [Function.comp_apply,evalScaled,unitMarginal]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (hr i)).ne'))

-- Work on U since extension by zero can lose local finiteness at the boundary.
-- Rational inner closed balls transfer the zero limit to open balls.
lemma indicators (V : Varifold U m) (s : Set U) (hs : MeasurableSet s) :
    ∀ᵐ x ∂V.weight, x ∉ s →
    Tendsto (fun t => V.weight.restrict s (ball x t) / V.weight (ball x t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  have := weight_local V
  have := covering U
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (V.weight.restrict s) V.weight,
    Measure.rnDeriv_restrict_self V.weight hs] with x h hd
  intro hx
  rw [hd,indicator_of_notMem hx] at h
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε he
  by_cases ht : ε = ∞
  · exact Eventually.of_forall fun _ => ht.symm ▸ le_top
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h ε he)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  apply (ENNReal.div_le_iff_le_mul (.inr ht) (.inr he.ne')).mpr
  apply ball_bound
  intro q hq hqr
  have hh := hb (show (q : ℝ) ∈ Ioo 0 δ from ⟨hq,hqr.trans hr.2⟩)
  exact (measure_mono ball_subset_closedBall).trans
    (((ENNReal.div_le_iff_le_mul (.inr ht) (.inr he.ne')).mp hh).trans
      (mul_le_mul_right (measure_mono (closedBall_subset_ball hqr)) _))

def Approx (V : Varifold U m) (x : U) (θ : ℝ≥0∞) :=
  ∀ b : ℝ, 0 < b → ENNReal.ofReal b < θ →
    Tendsto (fun t => V.ambientWeight ({y | V.lowerTheta y < ENNReal.ofReal b} ∩
      ball x.val t) / V.ballMass x.val t) (𝓝[>] (0 : ℝ)) (𝓝 0)

lemma approxAE (V : Varifold U m) : ∀ᵐ x ∂V.weight, Approx V x (V.lowerTheta x.val) := by
  let s := fun q : ℚ => {x : U | V.lowerTheta x.val < ENNReal.ofReal q}
  have hs (q : ℚ) : MeasurableSet (s q) :=
    measurableSet_lt (V.measurable_lowerTheta.comp measurable_subtype_coe) measurable_const
  filter_upwards [ae_all_iff.mpr (fun q => indicators V (s q) (hs q))] with x hx
  intro b hb hl
  obtain ⟨q,hq,hq'⟩ : ∃ q : ℚ, b < q ∧ ENNReal.ofReal q < V.lowerTheta x.val := by
    by_cases ht : V.lowerTheta x.val = ∞
    · obtain ⟨q,hq⟩ := exists_rat_gt b
      exact ⟨q,hq,ht.symm ▸ ENNReal.ofReal_lt_top⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_iff_lt_toReal hb.le ht).mp hl)
    exact ⟨q,hq,(ENNReal.ofReal_lt_iff_lt_toReal (hb.trans hq).le ht).mpr hq'⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hx q (not_lt.mpr hq'.le)) (fun _ => zero_le) ?_
  intro t
  dsimp only
  rw [Varifold.ballMass,Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe
    ((measurableSet_lt V.measurable_lowerTheta measurable_const).inter measurableSet_ball),
    Measure.map_apply measurable_subtype_coe measurableSet_ball,
    Measure.restrict_apply measurableSet_ball]
  apply ENNReal.div_le_div_right
  apply measure_mono
  intro y hy
  exact ⟨hy.2,lt_of_lt_of_le hy.1 (ENNReal.ofReal_le_ofReal hq.le)⟩

def ValueAt (V : Varifold U m) (x : U) (ψ : ℕ → C(G N m, ℝ)) (P : G N m) :=
  ∀ n, ((planeMarginal V (ψ n)).rnDeriv V.weight x).toReal -
    ((planeMarginal V (-(ψ n))).rnDeriv V.weight x).toReal = ψ n P

lemma unique {V : Varifold U m} {x : U} {ψ : ℕ → C(G N m, ℝ)} (hd : DenseRange ψ)
    {P Q : G N m} (h : ValueAt V x ψ P) (k : ValueAt V x ψ Q) : P = Q := by
  have he : (fun f : C(G N m, ℝ) => f P) = (fun f => f Q) :=
    hd.equalizer (continuous_eval_const _) (continuous_eval_const _)
      (funext fun i => (h i).symm.trans (k i))
  have hh := congrFun he (⟨fun z => dist z Q,continuous_id.dist continuous_const⟩ : C(G N m, ℝ))
  exact dist_eq_zero.mp (hh.trans (dist_self Q))

def Ratio (V : Varifold U m) (x : U) (ν : LocalVectorMeasure U (E N)) :=
  ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ν.variation (Subtype.val ⁻¹' ball x.val t) ≤ A * V.ballMass x.val t

lemma extractPlane (V : Varifold U m) (hm : 1 ≤ m) (x : U)
    (hp : 0 < θ) (ht : θ < ∞) (hd : V.HasTheta x.val θ)
    (ν : LocalVectorMeasure U (E N)) (hν : V.HasFirstVariation ν)
    (hb : Ratio V x ν) (ha : Approx V x θ)
    (ψ : ℕ → C(G N m, ℝ)) (hdiff : ∀ n, Differentiates V x (ψ n) ∧
      Differentiates V x (-(ψ n))) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hl : Tendsto r atTop (𝓝 0)) :
    ∃ (P : G N m) (φ : ℕ → ℕ), ValueAt V x ψ P ∧ VaguelyConverges atTop
      (fun i => scaledV V x (r (φ i)) (hr (φ i))) (θ • unitPlaneVarifold univ 0 P) := by
  obtain ⟨hex,B,τ,hB,_,φ,C,hφ,hc,_,h0⟩ :=
    stationaryTangentExtraction V hm x.val x.property θ hp ht hd ν hν hb r hr hl
  have hv : VaguelyConverges atTop (fun i => scaledV V x (r (φ i)) (hr (φ i))) C.val := by
    simp_rw [fun i => (hB i).1] at hc
    exact hc
  have hs := hl.comp hφ.tendsto_atTop
  obtain ⟨P,he⟩ := fullDensityTangentPlane V hm x.val x.property θ hp ht hd ν hν hb ha
    (r ∘ φ) (fun i => hr (φ i)) hs C hv
  have hf (K : Set (X N m)) (hk : IsCompact K) :
      ∀ᶠ i in atTop, scaledV V x (r (φ i)) (hr (φ i)) K < ∞ := by
    have : CompactSpace (G N m) := plane_compact N m
    have hk' := hk.image (show Continuous (base (Whole N) m) from
      continuous_subtype_val.comp continuous_fst)
    filter_upwards [hφ.tendsto_atTop.eventually (hex _ hk')] with i hi
    have : IsLocallyFiniteMeasure (B (φ i)).val := (B (φ i)).property.2.2.2.1
    unfold scaledV
    rw [← (hB (φ i)).1,Measure.map_apply contLift.measurable hk.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_)
      (bundleCompact (m := m) (compactPre hk' hi)).measure_lt_top
    intro z hz
    exact ⟨liftB _ m z,hz,rfl⟩
  have lim := weightedLimit C hf hv (boundary C ht h0)
  rw [he] at hv
  refine ⟨P,φ,?_,hv⟩
  have iden := identify V x hp ht P (r := r ∘ φ) (fun i => hr (φ i)) hs (by
    intro f
    have h := lim f
    rw [he,evalPlane] at h
    exact h)
  intro n
  rw [iden _ (hdiff n).1,iden _ (hdiff n).2,ContinuousMap.neg_apply,
    ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
  generalize ψ n P = u
  grind

lemma aeDiff (V : Varifold U m) (ψ : C(G N m, ℝ)) :
    ∀ᵐ x ∂V.weight, Differentiates V x ψ := by
  have := covering U
  have := weight_local V
  have := marginalLocal V ψ
  exact Besicovitch.ae_tendsto_rnDeriv _ _

end PlaneLimits
open PlaneLimits

theorem fullScaleVarifoldPlane : fullScaleVarifoldPlaneSpec := by
  rintro N m U V hm ⟨ν,hν⟩ hpos
  have : CompactSpace (G N m) := plane_compact N m
  let ψ := TopologicalSpace.denseSeq C(G N m, ℝ)
  have hd : DenseRange ψ := TopologicalSpace.denseRange_denseSeq _
  refine ⟨ψ,hd,?_⟩
  filter_upwards [hpos, Varifold.ae_finite_density V hm ⟨ν,hν⟩,
    Varifold.ae_variation_bound V hm ν.variation ⟨ν,hν,rfl⟩, approxAE V,
    ae_all_iff.mpr (fun n => (aeDiff V (ψ n)).and (aeDiff V (-(ψ n))))] with
      x hp hden hvar ha hdiff
  obtain ⟨θ,ht,hθ⟩ := hden
  have he : V.theta x.val = θ := Tendsto.limUnder_eq hθ
  rw [← he] at ht hθ
  rw [← V.theta_eq_lowerTheta x.val ⟨_,hθ⟩] at ha
  have hb : Ratio V x ν := by
    obtain ⟨A,R,_,hR,hh⟩ := hvar
    refine ⟨ENNReal.ofReal A,ENNReal.ofReal_lt_top,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR.2.2.1] with r hr
    rw [Varifold.ballMass,Varifold.ambientWeight,
      Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact (hh r hr).2
  have ex := extractPlane V hm x hp ht hθ ν hν hb ha ψ hdiff
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨P,_,hP,_⟩ := ex u hu hu'
  refine ⟨P,hθ,hp,ht,?_,hP⟩
  intro f
  -- A sequence avoiding a limit neighborhood would have a convergent
  -- subsequence whose plane agrees on every member of the dense family.
  by_contra hh
  obtain ⟨s,hs,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hh
  obtain ⟨r,hr,hbad⟩ := exists_seq_forall_of_frequently
    (hfreq.and_eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
  have hp' : ∀ i, 0 < r i := fun i => (hbad i).2
  obtain ⟨Q,φ,hQ,hlim⟩ := ex r hp' (hr.mono_right nhdsWithin_le_nhds)
  have eq := PlaneLimits.unique hd hP hQ
  subst Q
  obtain ⟨i,hi⟩ := ((hlim f).eventually hs).exists
  apply (hbad (φ i)).1
  simp only [dif_pos (hp' (φ i))]
  exact hi
end A056
