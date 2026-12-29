import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterScaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_SPHERICAL_FLUX

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace CompactlySupported
namespace A056
namespace PerimeterLimit
open BV PerimeterScaling
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}
  {x e : E n} {r R : ℝ}

lemma radon (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν) : IsRadon μ := by
  haveI := ho.locallyCompactSpace
  obtain ⟨_,_,D,_,hd,_⟩ := hp
  rw [hd]
  exact D.variation_radon

lemma dilate (hR : 0 < R) : Tendsto (fun r : ℝ => R*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨by simpa using t.const_mul R, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hR hr

lemma ballEq (x : E n) (hr : 0 < r) (R : ℝ) :
    η x r ⁻¹' ball 0 R = ball x (R*r) := by
  ext y
  simp only [mem_preimage,mem_ball,dist_zero_right,η,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,inv_mul_eq_div,div_lt_iff₀ hr]

def weight (n : ℕ) (r : ℝ) := (ENNReal.ofReal r ^ (n-1))⁻¹

lemma cancel (n : ℕ) (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C) :
    (ENNReal.ofReal r ^ n)⁻¹ * ENNReal.ofReal (C * r^n) = ENNReal.ofReal C := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hr.le,mul_left_comm,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness),mul_one]

def growth (μ : Measure Ω) (x : E n) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    weight n r * μ (Subtype.val ⁻¹' ball x (R*r)) ≤ ENNReal.ofReal C

lemma grows {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ (Subtype.val ⁻¹' ball x t) ≤
      ENNReal.ofReal (C*t^(n-1))) : growth μ x := by
  intro R hR
  refine ⟨C*R^(n-1),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(dilate hR).eventually h] with r hr hb
  change 0 < r at hr
  refine (mul_le_mul_right hb _).trans ?_
  rw [mul_pow,← mul_assoc,weight,cancel _ hr (by positivity)]

lemma uniform {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i < ∞)
    {C : ℝ} (hb : ∀ᶠ i in atTop, a i ≤ ENNReal.ofReal C) : (⨆ i, a i) < ∞ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let b := ∑ i ∈ Finset.range N, a i
  have hf : b < ∞ := ENNReal.sum_lt_top.mpr fun i _ => ha i
  refine lt_of_le_of_lt (b := b + ENNReal.ofReal C) (iSup_le fun i => ?_)
    (ENNReal.add_lt_top.mpr ⟨hf,ENNReal.ofReal_lt_top⟩)
  rcases lt_or_ge i N with hi|hi
  · exact le_add_right (Finset.single_le_sum (f := a) (fun _ _ => bot_le)
      (Finset.mem_range.mpr hi))
  · exact le_add_left (hN i hi)


lemma massEq' (ho : IsOpen Ω) (μ : Measure Ω) (x : E n) (r R : ℝ) (hr : 0 < r) :
    blowUp (n-1) (μ.map Subtype.val) x r (ball 0 R) =
      weight n r * μ (Subtype.val ⁻¹' ball x (R*r)) := by
  rw [blowUp, Measure.smul_apply, Measure.map_apply (show Measurable (η x r) from
    (zoom x hr).measurable) measurableSet_ball,ballEq x hr,
    Measure.map_apply measurable_subtype_coe measurableSet_ball]
  rfl

lemma scalarEq (μ : Measure Ω) (x : E n) (r : ℝ) (hr : 0 < r) (f : C_c(E n, ℝ)) :
    (∫ z, f z ∂blowUp (n-1) (μ.map Subtype.val) x r) =
      (r^(n-1))⁻¹ * ∫ y, f (η x r y.val) ∂μ := by
  have hm : Measurable (η x r) := (zoom x hr).measurable
  rw [blowUp,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,integral_map hm.aemeasurable (show Continuous (fun z => f z) from f.continuous).aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable
      (show Measurable (fun z => f (η x r z)) from f.continuous.measurable.comp hm).aestronglyMeasurable]

lemma scalarCompact (ho : IsOpen Ω) (hx : x ∈ Ω) [IsLocallyFiniteMeasure μ]
    (hg : growth μ x) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ht : Tendsto a atTop (𝓝[>] 0)) :
    ∃ (ψ : ℕ → ℕ) (m : Measure (E n)), StrictMono ψ ∧ IsRadon m ∧
      VaguelyConverges atTop (fun j => blowUp (n-1) (μ.map Subtype.val) x (a (ψ j))) m := by
  obtain ⟨U,⟨hU,hu⟩,hf⟩ := μ.finiteAt_nhds (⟨x,hx⟩ : Ω) |>.exists_mem_basis
    (nhds_basis_opens _)
  let p := μ.restrict U
  haveI : IsFiniteMeasure p := isFiniteMeasure_restrict.mpr hf.ne
  let M := fun i => blowUp (n-1) (p.map Subtype.val) x (a i)
  have hr (i) : IsRadon (M i) := by
    haveI : IsFiniteMeasure (M i) := by
      constructor
      rw [show M i = blowUp (n-1) (p.map Subtype.val) x (a i) from rfl,blowUp,Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (by have := ha i; simp; positivity) (measure_lt_top _ _)
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have bound (K : Set (E n)) (hk : IsCompact K) : (⨆ i, M i K) < ∞ := by
    obtain ⟨R,hR,hkR⟩ := hk.isBounded.subset_ball_lt 0 0
    obtain ⟨C,_,hc⟩ := hg R hR
    refine uniform (fun i => by haveI := (hr i).2.1; exact hk.measure_lt_top)
      (C := C) ?_
    filter_upwards [ht.eventually hc] with i hi
    refine (measure_mono hkR).trans ?_
    rw [show M i = blowUp (n-1) (p.map Subtype.val) x (a i) from rfl,massEq' ho _ _ _ _ (ha i)]
    exact (mul_le_mul_right (Measure.restrict_le_self _) _).trans hi
  obtain ⟨ψ,m,hψ,hm,hv,_⟩ := positiveRadonCompactness M hr bound
  refine ⟨ψ,m,hψ,hm,fun f => (hv f).congr' ?_⟩
  have op := ho.isOpenMap_subtype_val _ hu
  filter_upwards [(ht.comp hψ.tendsto_atTop).eventually
    (expanding op (show x ∈ Subtype.val '' U from ⟨⟨x,hx⟩,hU,rfl⟩) _ f.hasCompactSupport)] with i hi
  rw [Function.comp_apply,show M (ψ i) = blowUp (n-1) (p.map Subtype.val) x (a (ψ i)) from rfl,
    scalarEq _ _ _ (ha _),scalarEq _ _ _ (ha _)]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro h
  obtain ⟨z,⟨w,hw,rfl⟩,hz⟩ := hi h
  exact hy ((Subtype.ext ((zoom x (ha (ψ i))).injective hz) : w = y) ▸ hw)


lemma truncation (hn : 1 ≤ n) (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) (hx : x ∈ reducedBoundary μ ν) :
    ∃ d : ℝ, 0 < d ∧ perimeter (s ∩ ball x d) univ < ∞ := by
  obtain ⟨⟨hx,_⟩,v,ht,hv⟩ := hx
  obtain ⟨b,hb,hsub⟩ := isOpen_iff.mp ho x hx
  have t : Tendsto (fun r => ⟪v,polarAverage μ ν x r⟫) (𝓝[>] 0) (𝓝 ⟪v,v⟫) :=
    tendsto_const_nhds.inner ht
  obtain ⟨c,hc,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (t.eventually (lt_mem_nhds (show 1/2 < ⟪v,v⟫ by rw [real_inner_self_eq_norm_sq,hv]; norm_num)))
  obtain ⟨d,hd,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo 0 (min b c)) ≠ 0 from (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr (lt_min hb hc))).ne')
     (ae_restrict_of_ae (BallFlux.ballFlux hn ho hs hp x hx).2)
  obtain ⟨ha,_,_,hp',_⟩ := good ⟨hd.1,(closedBall_subset_ball (lt_min_iff.mp hd.2).1).trans hsub⟩
  have hm := DensityEstimate.finite (h ⟨hd.1,(lt_min_iff.mp hd.2).2⟩)
  exact ⟨d,hd.1,hp'.trans_lt (ENNReal.add_lt_top.mpr
    ⟨(ENNReal.toReal_pos_iff.mp hm).2,ha⟩)⟩

lemma varFinite [NeZero n] (x : E n) (hr : 0 < r)
    (hf : perimeter s univ < ∞) (U : Set (E n)) :
    perimeter (η x r '' s) U < ∞ := by
  refine lt_of_le_of_lt (b := weight n r * perimeter s univ) ?_
    (ENNReal.mul_lt_top (by simp [weight]; positivity) hf)
  refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ?_
  have H : IsBVTest (zoom x hr '' univ) X :=
    ⟨h.1,h.2.1,by rw [image_univ, (zoom x hr).surjective.range_eq]; exact subset_univ _⟩
  have P := pullTest x hr H
  rw [action_eq _ h.2.2,show η x r = ⇑(zoom x hr) from rfl,actionPull x hr s h.1,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (by exact ENNReal.inv_ne_top.mpr (by positivity))]
  refine mul_le_mul_right ?_ _
  refine le_iSup_of_le (X ∘ zoom x hr) (le_iSup_of_le P (le_iSup_of_le
    (fun y => b (zoom x hr y)) ?_))
  rw [action_eq _ P.2.2]

lemma cutEq {A B : Set (E n)} {y : E n} (hy : y ∈ B) :
    characteristic (A ∩ B) y = characteristic A y := by
  by_cases h : y ∈ A
  · rw [characteristic, characteristic, indicator_of_mem (show y ∈ A ∩ B from ⟨h,hy⟩),indicator_of_mem h]
  · rw [characteristic, characteristic, indicator_of_notMem (show y ∉ A ∩ B from fun h1 => h h1.1), indicator_of_notMem h]

lemma varBound [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) (hx : x ∈ Ω) (hg : growth μ x)
    {d : ℝ} (hd : 0 < d) {U : Set (E n)} (hu : IsOpen U) (hk : IsCompact (closure U)) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), perimeter (η x r '' (s ∩ ball x d)) U ≤ ENNReal.ofReal C := by
  obtain ⟨R,hR,hK⟩ := hk.isBounded.subset_ball_lt 0 0
  obtain ⟨C,_,hc⟩ := hg R hR
  refine ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin,hc,expanding ho hx _ hk,
    expanding isOpen_ball (mem_ball_self hd : x ∈ ball x d) _ hk] with r hr hb hΩ hD
  change 0 < r at hr
  obtain ⟨op,_,⟨D,hg',eq⟩,_⟩ := scaling ho hs hp hx hr
  have he : perimeter (η x r '' (s ∩ ball x d)) U = perimeter (η x r '' s) U := by
    have he' : (η x r '' (s ∩ ball x d)) = (η x r '' s) ∩ (η x r '' ball x d) :=
      image_inter (zoom x hr).injective
    unfold perimeter bvVariation
    congr! 5 with X h b
    apply setIntegral_congr_fun hu.measurableSet
    intro y hy
    dsimp only
    rw [he',cutEq (hD (subset_closure hy))]
  rw [he,perimeter,(bvVariation_theorem op hg'.1).2.1 D hg' |>.2.2 U hu
    (subset_closure.trans hΩ),← eq,Measure.smul_apply,smul_eq_mul]
  let F := (zoom x hr).image Ω
  rw [Measure.map_apply (show Measurable (fun y : Ω =>
    (⟨η x r y,mem_image_of_mem _ y.property⟩ : ↥(η x r '' Ω))) from F.measurable)
    (measurable_subtype_coe hu.measurableSet)]
  refine le_trans (mul_le_mul_right (measure_mono ?_) _) hb
  rw [← ballEq x hr]
  exact fun y hy => hK (subset_closure hy)


lemma charBound (s : Set (E n)) (y : E n) : ‖characteristic s y‖ ≤ 1 := by
  by_cases hy : y ∈ s <;> simp [characteristic,hy]

lemma imageNull (x : E n) (hr : 0 < r) (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (η x r '' s) volume := by
  change NullMeasurableSet (zoom x hr '' s) (euclideanVolume n)
  rw [(zoom x hr).image_eq_preimage_symm]
  apply hs.preimage
  refine ⟨(zoom x hr).symm.measurable,?_⟩
  change (euclideanVolume n).map _ ≪ _
  rw [mappedVolume]
  intro A hA
  simp [hA]

lemma indicatorCompact [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) (hx : x ∈ reducedBoundary μ ν) (hg : growth μ x)
    {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ht : Tendsto a atTop (𝓝[>] 0)) :
    ∃ (ψ : ℕ → ℕ) (S : Set (E n)), StrictMono ψ ∧ MeasurableSet S ∧
      TendstoL1Loc univ (fun j => characteristic (η x (a (ψ j)) '' s)) (characteristic S) := by
  obtain ⟨d,hd,hf⟩ := truncation NeZero.one_le ho hs hp hx
  let v := fun j => characteristic (η x (a j) '' (s ∩ ball x d))
  have loc (j) : L1Loc univ (v j) :=
    charLoc (imageNull x (ha j) (hs.2.1.inter measurableSet_ball.nullMeasurableSet))
  have bd (U : Set (E n)) (hu : IsOpen U) (hk : IsCompact (closure U)) (_ : closure U ⊆ univ) :
      ∃ C : ℝ, ∀ j, (∫ y in U, ‖v j y‖ ∂euclideanVolume n) ≤ C ∧
        bvVariation (v j) U ≤ ENNReal.ofReal C := by
    obtain ⟨C,hC⟩ := varBound ho hs hp hx.1.choose hg hd hu hk
    have hfin := uniform (fun i => varFinite x (ha i) hf U) (ht.eventually hC)
    let B := ⨆ i, bvVariation (v i) U
    refine ⟨max (∫ _ in U, (1 : ℝ) ∂euclideanVolume n) B.toReal,fun j => ⟨?_,?_⟩⟩
    · haveI : IsFiniteMeasure ((euclideanVolume n).restrict U) :=
        isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
      apply le_max_of_le_left
      exact integral_mono (((loc j _ hk (subset_univ _)).mono_set subset_closure).norm)
        (integrable_const _) (charBound _)
    · exact (le_iSup (fun i => bvVariation (v i) U) j).trans
        ((ENNReal.ofReal_toReal hfin.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  obtain ⟨ψ,u,hψ,hl⟩ := compactness isOpen_univ v loc bd
  obtain ⟨S,hS,_,he⟩ := indicatorLimit isOpen_univ hl (by
    intro j
    apply Eventually.of_forall
    intro y
    simp only [Function.comp_apply,v,characteristic,indicator]
    split <;> simp)
  rw [Measure.restrict_univ] at he
  refine ⟨ψ,S,hψ,hS,fun j => charLoc (imageNull x (ha _) hs.2.1),
    charLoc hS.nullMeasurableSet,fun K hk hK => (hl.2.2 K hk hK).congr' ?_⟩
  filter_upwards [(ht.comp hψ.tendsto_atTop).eventually
    (expanding isOpen_ball (mem_ball_self hd : x ∈ ball x d) K hk)] with j hj
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae he] with y hy ey
  have eq : η x (a (ψ j)) '' (s ∩ ball x d) =
      η x (a (ψ j)) '' s ∩ η x (a (ψ j)) '' ball x d := image_inter (zoom x (ha _)).injective
  have hyD : y ∈ η x (a (ψ j)) '' ball x d := hj hy
  simp only [Function.comp_apply,v]
  rw [eq,cutEq hyD,ey]
  rfl


lemma normalEstimate (hp : IsOutwardPolar s μ ν) (he : ‖e‖ = 1)
    {d t : ℝ} (ht : 0 < t) (havg : 1/2 < ⟪e,polarAverage μ ν x d⟫)
    (hsmall : 1 - ⟪e,polarAverage μ ν x d⟫ ≤ t^2/2) :
    (∫ y in Subtype.val ⁻¹' ball x d, ‖ν y - e‖ ∂μ) ≤
      t * (μ (Subtype.val ⁻¹' ball x d)).toReal := by
  let B : Set Ω := Subtype.val ⁻¹' ball x d
  have hB : 0 < (μ B).toReal := DensityEstimate.finite havg
  haveI : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.mpr (ENNReal.toReal_pos_iff.mp hB).2.ne
  have hu : ∀ᵐ y ∂μ.restrict B, ‖ν y‖ = 1 := ae_restrict_of_ae hp.2.1
  have hi : Integrable ν (μ.restrict B) :=
    (integrable_const (1 : ℝ)).mono' hp.1.restrict.aestronglyMeasurable (hu.mono fun _ h => h.le)
  have h : (∫ y in B, t * ‖ν y - e‖ ∂μ) ≤
      ∫ y in B, (1 + t^2/2) - ⟪e,ν y⟫ ∂μ := by
    apply integral_mono_ae ((hi.sub (integrable_const e)).norm.const_mul t)
      ((integrable_const _).sub (hi.const_inner e))
    filter_upwards [hu] with y hy
    have hn := norm_sub_sq_real (ν y) e
    rw [hy,he,real_inner_comm] at hn
    change t * ‖ν y - e‖ ≤ 1 + t^2/2 - ⟪e,ν y⟫
    nlinarith [sq_nonneg (‖ν y - e‖ - t)]
  rw [integral_const_mul,integral_sub (integrable_const _) (hi.const_inner e),
    setIntegral_const,smul_eq_mul,integral_inner hi] at h
  change 1 - ⟪e,(μ B).toReal⁻¹ • (∫ y in B, ν y ∂μ)⟫ ≤ _ at hsmall
  rw [real_inner_smul_right,inv_mul_eq_div] at hsmall
  have hl := (le_div_iff₀ hB).mp (show 1 - t^2/2 ≤ ⟪e,∫ y in B, ν y ∂μ⟫ / (μ B).toReal
    by linarith)
  apply le_of_mul_le_mul_left _ ht
  rw [measureReal_def] at h
  change t * (∫ y in B, ‖ν y - e‖ ∂μ) ≤ t * (t * (μ B).toReal)
  linarith

lemma errorLimit (hp : IsOutwardPolar s μ ν) (he : ‖e‖ = 1)
    (ht : Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 e)) (hg : growth μ x)
    (hR : 0 < R) :
    Tendsto (fun r : ℝ => (r^(n-1))⁻¹ *
      ∫ y in Subtype.val ⁻¹' ball x (R*r), ‖ν y - e‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hg R hR
  have t : Tendsto (fun r => ⟪e,polarAverage μ ν x (R*r)⟫) (𝓝[>] 0) (𝓝 1) := by
    simpa [real_inner_self_eq_norm_sq,he,Function.comp_def] using
      (show Tendsto (fun r => ⟪e,polarAverage μ ν x r⟫) (𝓝[>] 0) (𝓝 ⟪e,e⟫) from
        tendsto_const_nhds.inner ht).comp (dilate hR)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let u := ε/2/C
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [self_mem_nhdsWithin,hb,t.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    t.eventually (lt_mem_nhds (show 1 - u^2/2 < 1 by nlinarith))] with r hr hb' h1 h2
  change 0 < r at hr
  rw [Real.dist_eq,sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ => norm_nonneg _))]
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'
  rw [weight,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hC.le] at H
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (normalEstimate hp he hu h1
    (by linarith)) (by positivity)) ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left H hu.le).trans_lt (by unfold u; rw [div_mul_cancel₀ _ hC.ne']; linarith)


def outward (μ : Measure Ω) (ν : Ω → E n) (x v : E n) (f : C_c(E n, ℝ)) (r : ℝ) :=
  (r^(n-1))⁻¹ * ∫ y, f (η x r y.val) * ⟪v,ν y⟫ ∂μ

lemma vectorLimit (hp : IsOutwardPolar s μ ν) (he : ‖e‖ = 1)
    (ht : Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 e)) (hg : growth μ x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) {m : Measure (E n)}
    (hv : VaguelyConverges atTop (fun j => blowUp (n-1) (μ.map Subtype.val) x (a j)) m)
    (v : E n) (f : C_c(E n, ℝ)) :
    Tendsto (fun j => outward μ ν x v f (a j)) atTop (𝓝 (⟪v,e⟫ * ∫ z, f z ∂m)) := by
  obtain ⟨R,hR,hK⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have t : Tendsto (fun r => ⟪e,polarAverage μ ν x (R*r)⟫) (𝓝[>] 0) (𝓝 ⟪e,e⟫) :=
    tendsto_const_nhds.inner (ht.comp (dilate hR))
  have err := ((errorLimit hp he ht hg hR).comp ha).const_mul (M * ‖v‖)
  rw [mul_zero] at err
  have lo := ((hv f).const_mul ⟪v,e⟫).sub err
  have up := ((hv f).const_mul ⟪v,e⟫).add err
  rw [sub_zero] at lo
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  all_goals
    filter_upwards [ha.eventually self_mem_nhdsWithin, (t.comp ha).eventually
      (lt_mem_nhds (show 1/2 < ⟪e,e⟫ by rw [real_inner_self_eq_norm_sq,he]; norm_num))] with j hr hj
    let r := a j
    change 0 < r at hr
    let B : Set Ω := Subtype.val ⁻¹' ball x (R*r)
    let g := fun y : Ω => f (η x r y.val)
    have gz (y : Ω) (hy : y ∉ B) : g y = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := (f : E n → ℝ))
      intro h
      apply hy
      change y.val ∈ ball x (R*r)
      rw [← ballEq x hr]
      exact hK h
    haveI : IsFiniteMeasure (μ.restrict B) :=
      isFiniteMeasure_restrict.mpr (ENNReal.toReal_pos_iff.mp (DensityEstimate.finite hj)).2.ne
    have hi : Integrable ν (μ.restrict B) :=
      (integrable_const (1 : ℝ)).mono' hp.1.restrict.aestronglyMeasurable
        ((ae_restrict_of_ae hp.2.1).mono fun _ h => h.le)
    have gm : AEStronglyMeasurable g (μ.restrict B) :=
      (f.continuous.comp ((zoom x hr).continuous.comp continuous_subtype_val)).aestronglyMeasurable
    have gb : ∀ᵐ y ∂μ.restrict B, ‖g y‖ ≤ M := Eventually.of_forall fun y => hM _
    have ig := (integrable_const (M : ℝ) (μ := μ.restrict B)).mono' gm gb
    have bound : |(∫ y, g y * ⟪v,ν y⟫ ∂μ) - ⟪v,e⟫ * ∫ y, g y ∂μ| ≤
        M * ‖v‖ * ∫ y in B, ‖ν y - e‖ ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
        (f := fun y => g y * ⟪v,ν y⟫) (fun y hy => by rw [gz y hy,zero_mul]),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero gz,← integral_const_mul,
        ← integral_sub ((hi.const_inner v).bdd_mul gm gb) (ig.const_mul _),
        ← integral_const_mul,← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le ((hi.sub (integrable_const e)).norm.const_mul _)
      apply Eventually.of_forall
      intro y
      rw [mul_comm ⟪v,e⟫,← mul_sub,← inner_sub_right,norm_mul,mul_assoc]
      exact mul_le_mul (hM _) (norm_inner_le_norm _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM 0))
    simp only [outward,Function.comp_apply]
    rw [scalarEq μ x (a j) hr f]
    have h := mul_le_mul_of_nonneg_left (abs_le.mp bound).1 (show 0 ≤ (r^(n-1))⁻¹ by positivity)
    have h' := mul_le_mul_of_nonneg_left (abs_le.mp bound).2 (show 0 ≤ (r^(n-1))⁻¹ by positivity)
    unfold g B r at *
    linarith


lemma massChar (B : Set (E n)) (hs : NullMeasurableSet s volume) :
    (∫ y in B, characteristic s y) = volume.real (B ∩ s) := by
  rw [characteristic,integral_indicator₀ (hs.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply₀ (hs.mono Measure.restrict_le_self),inter_comm]
  rfl

lemma phaseLimit {a : ℕ → ℝ} {S : Set (E n)} (hS : MeasurableSet S)
    (hs : NullMeasurableSet s volume) (ha : ∀ i, 0 < a i)
    (hl : TendstoL1Loc univ (fun j => characteristic (η x (a j) '' s)) (characteristic S))
    (R : ℝ) : Tendsto (fun j => volume.real (ball 0 R ∩ η x (a j) '' s)) atTop
      (𝓝 (volume.real (ball 0 R ∩ S))) := by
  let K := closedBall (0 : E n) R
  have hk := isCompact_closedBall (0 : E n) R
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (hl.2.2 K hk (subset_univ _))
  have v := hl.1 j K hk (subset_univ _)
  have u := hl.2.1 K hk (subset_univ _)
  rw [← massChar _ (imageNull x (ha j) hs),← massChar _ hS.nullMeasurableSet,
    ← integral_sub (v.mono_set ball_subset_closedBall) (u.mono_set ball_subset_closedBall)]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set (v.sub u).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => ball_subset_closedBall h))

def phases (s : Set (E n)) (x : E n) (c : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal (c * t^n) ≤ volume (s ∩ ball x t) ∧
    ENNReal.ofReal (c * t^n) ≤ volume (ball x t \ s)

lemma phasePos {a : ℕ → ℝ} {S : Set (E n)} (hS : MeasurableSet S)
    (hs : NullMeasurableSet s volume) (ha : ∀ i, 0 < a i)
    (ht : Tendsto a atTop (𝓝[>] 0))
    (hl : TendstoL1Loc univ (fun j => characteristic (η x (a j) '' s)) (characteristic S))
    {c : ℝ} (hc : 0 < c) (hb : phases s x c) (R : ℝ) (hR : 0 < R) :
    0 < volume (ball 0 R ∩ S) ∧ 0 < volume (ball 0 R ∩ Sᶜ) := by
  let B := ball (0 : E n) R
  have hf : volume B ≠ ∞ := measure_ball_lt_top.ne
  have h (j) (hj : ENNReal.ofReal (c * (R*a j)^n) ≤ volume (s ∩ ball x (R*a j)) ∧
        ENNReal.ofReal (c * (R*a j)^n) ≤ volume (ball x (R*a j) \ s)) :
      c*R^n ≤ volume.real (B ∩ η x (a j) '' s) ∧
      c*R^n ≤ volume.real B - volume.real (B ∩ η x (a j) '' s) := by
    have eq : η x (a j) '' ball x (R*a j) = B := by
      rw [← ballEq x (ha j)]
      exact (zoom x (ha j)).surjective.image_preimage _
    have scale (A : Set (E n)) (hA : ENNReal.ofReal (c*(R*a j)^n) ≤ volume A) :
        ENNReal.ofReal (c*R^n) ≤ volume (η x (a j) '' A) := by
      rw [mul_pow,← mul_assoc] at hA
      rw [volumeScaling x (ha j)]
      exact (cancel n (ha j) (show 0 ≤ c*R^n by positivity)).symm.le.trans (mul_le_mul_right hA _)
    have l := scale _ hj.1
    have u := scale _ hj.2
    rw [show η x (a j) '' (s ∩ ball x (R*a j)) =
      η x (a j) '' s ∩ η x (a j) '' ball x (R*a j) from image_inter (zoom x (ha j)).injective,
      eq,inter_comm] at l
    rw [show η x (a j) '' (ball x (R*a j) \ s) =
      η x (a j) '' ball x (R*a j) \ η x (a j) '' s from image_sdiff (zoom x (ha j)).injective _ _,
      eq] at u
    rw [← eq_sub_of_add_eq' (measureReal_inter_add_sdiff₀ (imageNull x (ha j) hs) hf)]
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset inter_subset_left hf)).mp l,
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset sdiff_subset hf)).mp u⟩
  have hh := ((dilate hR).comp ht).eventually hb
  have t := phaseLimit hS hs ha hl R
  have L := ge_of_tendsto t (hh.mono fun j hj => (h j hj).1)
  have U := ge_of_tendsto (t.const_sub (volume.real B)) (hh.mono fun j hj => (h j hj).2)
  have p : 0 < c*R^n := by positivity
  rw [← sdiff_eq]
  refine ⟨(ENNReal.toReal_pos_iff.mp (p.trans_le L)).1,?_⟩
  have q := measureReal_inter_add_sdiff₀ hS.nullMeasurableSet hf
  exact (ENNReal.toReal_pos_iff.mp (show 0 < volume.real (B \ S) by unfold B at *; linarith)).1


lemma actionLimit {w : ℕ → E n → ℝ} {u : E n → ℝ} (hl : TendstoL1Loc univ w u)
    {X : E n → E n} (hX : IsBVTest univ X) :
    Tendsto (fun j => action (w j) X) atTop (𝓝 (action u X)) := by
  let K := tsupport X
  have hk : IsCompact K := hX.2.1
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (divCont hX.1).continuousOn
  have t := (hl.2.2 K hk (subset_univ _)).mul_const C
  rw [zero_mul] at t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) t
  have sub : tsupport X ⊆ K := Subset.rfl
  rw [← action_eq _ sub,← action_eq _ sub,← integral_sub
    (intTest (hl.1 j) hX).integrableOn (intTest hl.2.1 hX).integrableOn,← integral_mul_const]
  apply norm_integral_le_of_norm_le
    (((hl.1 j K hk (subset_univ _)).sub (hl.2.1 K hk (subset_univ _))).norm.mul_const C)
  filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
  simp only [← sub_mul,norm_mul,Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)

open scoped ContDiff in
lemma testField (v : E n) {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    IsBVTest univ (fun y => f y • v) ∧
    ∀ y, divergence (fun z => f z • v) y = fderiv ℝ f y v := by
  refine ⟨⟨(hf.of_le (by simp)).smul contDiff_const,hk.smul_right,subset_univ _⟩,fun y => ?_⟩
  rw [divergence,((hf.differentiable (by simp) y).hasFDerivAt.smul_const v).fderiv]
  exact LinearMap.trace_smulRight (fderiv ℝ f y).toLinearMap v

open scoped ContDiff in
lemma distribution [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) (hx : x ∈ Ω)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {S : Set (E n)} (hl : TendstoL1Loc univ (fun j => characteristic (η x (a j) '' s))
      (characteristic S))
    {m : Measure (E n)}
    (hv : ∀ v f, Tendsto (fun j => outward μ ν x v f (a j)) atTop
      (𝓝 (⟪v,e⟫ * ∫ z, f z ∂m))) (v : E n) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) :
    (∫ y, characteristic S y * fderiv ℝ f y v) = ⟪v,e⟫ * ∫ z, f z ∂m := by
  obtain ⟨hX,hd⟩ := testField v hf hk
  let X := fun y => f y • v
  have eq := (outward_iff ho hs.2.1 (radon ho hp) hp.1 hp.2.1).mp hp
  have T := actionLimit hl hX
  have A : action (characteristic S) X = ⟪v,e⟫ * ∫ z, f z ∂m := by
    refine tendsto_nhds_unique (T.congr' ?_) (hv v ⟨⟨f,hf.continuous⟩,hk⟩)
    filter_upwards [ha.eventually self_mem_nhdsWithin,ha.eventually
      (expanding ho hx (tsupport X) hX.2.1)] with j hj hsub
    change 0 < a j at hj
    have P := pullTest x hj (X := X) (Ω := Ω) ⟨hX.1,hX.2.1,hsub⟩
    change action (characteristic (zoom x hj '' s)) X = _
    rw [actionPull x hj s hX.1,eq _ P,ENNReal.toReal_inv,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hj.le,outward]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => real_inner_smul_left _ _ _
  simpa only [action,X,hd] using A

open scoped ContDiff in
lemma smoothLe {m p : Measure (E n)} [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure p]
    (heq : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, f y ∂m) = ∫ y, f y ∂p) {U : Set (E n)} (hu : IsOpen U) : m U ≤ p U := by
  rw [hu.measure_eq_iSup_isCompact m]
  refine iSup_le fun K => iSup_le fun h => iSup_le fun hk => ?_
  obtain ⟨V,hV,hkv,hvu,hc⟩ := exists_open_between_and_isCompact_closure hk hu h
  obtain ⟨f,hf,hb,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hk.isClosed hkv
  have ht : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    rwa [hs]
  have H : (∫ y, K.indicator (fun _ => (1 : ℝ)) y ∂m) ≤ ∫ y, V.indicator (fun _ => (1 : ℝ)) y ∂p := by
    apply le_trans (b := ∫ y, f y ∂m)
    · apply integral_mono (integrable_indicator_iff hk.measurableSet |>.mpr
        (integrableOn_const hk.measure_lt_top.ne)) (hf.continuous.integrable_of_hasCompactSupport ht)
      intro y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy,(ho y).mp hy]
      · rw [indicator_of_notMem hy]; exact (hb (mem_range_self y)).1
    · rw [heq f hf ht]
      apply integral_mono (hf.continuous.integrable_of_hasCompactSupport ht)
        (integrable_indicator_iff hV.measurableSet |>.mpr (integrableOn_const
          ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne))
      intro y
      by_cases hy : y ∈ V
      · rw [indicator_of_mem hy]; exact (hb (mem_range_self y)).2
      · rw [indicator_of_notMem hy]
        exact le_of_eq (not_ne_iff.mp fun h => hy (hs ▸ (show y ∈ Function.support f from h)))
  rw [integral_indicator hk.measurableSet,integral_indicator hV.measurableSet,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at H
  exact ((ENNReal.toReal_le_toReal hk.measure_lt_top.ne
    ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne).mp H).trans
      (measure_mono (subset_closure.trans hvu))


lemma charAE {S T : Set (E n)} (h : S =ᵐ[volume] T) :
    characteristic S =ᵐ[volume] characteristic T := by
  filter_upwards [h] with y hy
  have eq : y ∈ S ↔ y ∈ T := iff_of_eq hy
  by_cases hy' : y ∈ S
  · rw [characteristic,characteristic,indicator_of_mem hy',indicator_of_mem (eq.mp hy')]
  · rw [characteristic,characteristic,indicator_of_notMem hy',indicator_of_notMem (mt eq.mpr hy')]

open scoped ContDiff in
lemma identify {m : Measure (E n)} [IsLocallyFiniteMeasure m] (he : ‖e‖ = 1)
    (hd : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, characteristic {z | ⟪z,e⟫ < 0} y * fderiv ℝ f y e) =
        ⟪e,e⟫ * ∫ z, f z ∂m) :
    m = (H ((n - 1 : ℕ) : ℝ)).restrict {z : E n | ⟪z,e⟫ = 0} := by
  obtain ⟨hs,p,hp,_,ho⟩ := halfSpace e he
  have hm := radon isOpen_univ ho
  haveI := hm.2.1
  rw [← hp]
  haveI : IsLocallyFiniteMeasure (p.map Subtype.val) := by
    constructor
    intro y
    refine ⟨ball y 1,ball_mem_nhds _ zero_lt_one,?_⟩
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
    let F := Homeomorph.Set.univ (E n)
    have hk : IsCompact (F ⁻¹' closedBall y 1) := by
      rw [← F.image_symm]
      exact (isCompact_closedBall y 1).image F.symm.continuous
    exact (measure_mono (preimage_mono ball_subset_closedBall)).trans_lt (hk.measure_lt_top (μ := p))
  have eq (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
      (∫ y, f y ∂m) = ∫ y, f y ∂p.map Subtype.val := by
    obtain ⟨hX,hdiv⟩ := testField e hf hk
    have h := (outward_iff isOpen_univ hs.2.1 hm ho.1 ho.2.1).mp ho _ hX
    simp only [action,hdiv,real_inner_smul_left,integral_mul_const] at h
    have H := (hd f hf hk).symm.trans h
    rw [real_inner_self_eq_norm_sq,he,one_pow,one_mul,mul_one] at H
    rw [integral_map measurable_subtype_coe.aemeasurable hf.continuous.aestronglyMeasurable]
    exact H
  exact Measure.OuterRegular.ext_isOpen fun _ hu =>
    le_antisymm (smoothLe eq hu) (smoothLe (fun f hf hk => (eq f hf hk).symm) hu)

lemma replaceLimit {w : ℕ → E n → ℝ} {S T : Set (E n)}
    (hl : TendstoL1Loc univ w (characteristic S)) (h : S =ᵐ[volume] T) :
    TendstoL1Loc univ w (characteristic T) := by
  refine ⟨hl.1,fun K hk hs => (hl.2.1 K hk hs).congr (ae_restrict_of_ae (charAE h)),
    fun K hk hs => (hl.2.2 K hk hs).congr' (Eventually.of_forall fun j => ?_)⟩
  exact integral_congr_ae (ae_restrict_of_ae ((charAE h).mono fun y hy => by dsimp only; rw [hy]))

end PerimeterLimit
open PerimeterLimit

theorem perimeterLimit : perimeterLimitSpec := by
  intro n hn Ω s ho hs μ ν hp x hx r hr
  letI : NeZero n := ⟨by omega⟩
  haveI := (radon ho hp).2.1
  let e := reducedNormal μ ν x
  obtain ⟨he,ht⟩ : ‖e‖ = 1 ∧ Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 e) := by
    obtain ⟨v,t,hv⟩ := hx.2
    unfold e reducedNormal
    rw [if_pos hx,t.limUnder_eq]
    exact ⟨hv,t⟩
  obtain ⟨c,C,hc,hC,hflux⟩ := sphericalFlux n hn
  have hb := hflux ho hs hp x hx
  have hg := grows hC (hb.mono fun _ h => h.2.2)
  have hph : phases s x c := hb.mono fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually self_mem_nhdsWithin)
  let τ := fun j => j + N
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_right h _
  have pos (j) : 0 < r (τ j) := hN _ (Nat.le_add_left N j)
  obtain ⟨ψ,m,hψ,hm,hv⟩ := scalarCompact ho hx.1.choose hg pos (hr.comp hτ.tendsto_atTop)
  let b := r ∘ τ ∘ ψ
  have tb : Tendsto b atTop (𝓝[>] 0) := hr.comp (hτ.comp hψ).tendsto_atTop
  obtain ⟨χ,S,hχ,hS,hl⟩ := indicatorCompact ho hs hp hx hg (fun j => pos (ψ j)) tb
  let a := b ∘ χ
  have ta : Tendsto a atTop (𝓝[>] 0) := tb.comp hχ.tendsto_atTop
  have vv : VaguelyConverges atTop (fun j => blowUp (n-1) (μ.map Subtype.val) x (a j)) m :=
    fun f => (hv f).comp hχ.tendsto_atTop
  have vec := vectorLimit hp he ht hg ta vv
  have D := distribution ho hs hp hx.1.choose ta hl vec
  have both := phasePos hS hs.2.1 (fun j => pos (ψ (χ j))) ta hl hc hph
  have hhalf := (halfSpaceRigidity S e m hS.nullMeasurableSet he hm.2.1
    (fun v f hf hk => by rw [D v f hf hk,neg_mul])).2.2 both
  have lim := replaceLimit hl hhalf
  haveI := hm.2.1
  have em := identify (m := m) he (distribution ho hs hp hx.1.choose ta lim vec e)
  refine ⟨τ ∘ ψ ∘ χ,hτ.comp (hψ.comp hχ),lim,?_,?_⟩
  · rw [em] at vv
    exact vv
  · rw [em] at vec
    exact vec

end A056

