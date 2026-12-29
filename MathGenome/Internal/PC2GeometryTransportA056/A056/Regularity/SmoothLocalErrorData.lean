import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothLocalErrorData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff ENNReal
namespace A056.LocalError
open Smoothing
variable {m : ℕ} {D : Set (E m)} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def region (U : RCOpen D) := cthickening 1 (Subtype.val '' closure U.val : Set (E m))

lemma region_compact (U : RCOpen D) : IsCompact (region U) :=
  (U.property.2.image continuous_subtype_val).cthickening

set_option maxHeartbeats 800000 in
lemma cut_regular (U : RCOpen D) (μ : LocalVectorMeasure D V) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1) :
    ContDiff ℝ ∞ (cutSmooth U μ t) ∧ tsupport (cutSmooth U μ t) ⊆ region U := by
  have := μ.property.1 U
  obtain ⟨hs, _, _, _, _, hc, _⟩ := scaledMollifier_properties m t ht
  refine ⟨?_,
    closure_minimal ?_ (region_compact U).isClosed⟩
  · have he : cutSmooth U μ t = (vectorAction (μ.val U)) ∘ shift hs.continuous hc := by funext x; rfl
    rw [he]
    exact (vectorAction (μ.val U)).contDiff.comp (shift_contDiff hs hc)
  intro x hx
  by_contra hn
  apply hx
  rw [cutSmooth, ← VectorMeasure.integral_zero (B := lsmul ℝ ℝ) (μ := μ.val U)]
  apply VectorMeasure.integral_congr_ae
  rw [← μ.variation_restrict U]
  filter_upwards [ae_restrict_mem U.property.1.measurableSet] with y hy
  apply image_eq_zero_of_notMem_tsupport (f := fun z => scaledMollifier m t (x-z))
  intro h
  apply hn
  exact mem_cthickening_of_dist_le x y.val 1 _ ⟨y, subset_closure hy, rfl⟩
    ((dist_comm _ _).trans_le ((mem_closedBall.mp (kernel_support ht x h)).trans ht'))

lemma cut_bound (U : RCOpen D) (μ : LocalVectorMeasure D V) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1) :
    ENNReal.ofReal (∫ x, ‖cutSmooth U μ t x‖) ≤ μ.variation (closure U.val) := by
  have := μ.property.1 U
  obtain ⟨hs, _, hn, _, _, hc, _, hone⟩ := scaledMollifier_properties m t ht
  obtain ⟨h,hh⟩ := cut_regular U μ ht ht'
  have hi : Integrable (cutSmooth U μ t) := h.continuous.integrable_of_hasCompactSupport
    ((region_compact U).of_isClosed_subset (isClosed_tsupport _) hh)
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  let ν := (μ.val U).variation
  calc
    _ ≤ ∫⁻ x : E m, ∫⁻ y : D, ENNReal.ofReal (scaledMollifier m t (x-y.val)) ∂ν := by
      apply lintegral_mono
      intro x
      have hiν : Integrable (fun y : D => scaledMollifier m t (x-y.val)) ν := int_bounded ν (shift hs.continuous hc x)
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal hiν
        (Eventually.of_forall fun y => hn (x-y.val))]
      apply ENNReal.ofReal_le_ofReal
      unfold cutSmooth
      refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
      simp only [Real.norm_of_nonneg (hn _)]
      exact mul_le_of_le_one_left (integral_nonneg fun y => hn (x-y.val)) opNorm_lsmul_le
    _ = ν Set.univ := by
      rw [lintegral_lintegral_swap]
      · have he (y : D) : (∫⁻ x, ENNReal.ofReal (scaledMollifier m t (x-y.val))) = 1 := by
          have hi' : Integrable (fun x => scaledMollifier m t (x-y.val)) :=
            (hs.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
              (hc.comp_homeomorph (Homeomorph.subRight y.val))
          rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => hn _),
            integral_sub_right_eq_self, show (∫ x, scaledMollifier m t x) = 1 from hone,
            ENNReal.ofReal_one]
        simp [he]
      · exact (hs.continuous.comp (continuous_fst.sub
          (continuous_subtype_val.comp continuous_snd))).measurable.ennreal_ofReal.aemeasurable
    _ ≤ _ := by
      rw [show ν = μ.variation.restrict U.val from (μ.variation_restrict U).symm,
        Measure.restrict_apply_univ]
      exact measure_mono subset_closure

lemma errors (U : RCOpen D) {μ : ℕ → LocalVectorMeasure D V} (h : Small μ)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) :
    Errors (region U) (fun i => cutSmooth U (μ i) (t i)) := by
  refine ⟨fun i => cut_regular U _ (ht i) (ht' i), ?_⟩
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h _ U.property.2) (fun i => bot_le) (fun i => cut_bound U (μ i) (ht i) (ht' i))
  simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => norm_nonneg _)] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

lemma cut_diff (U : RCOpen D) (μ : LocalVectorMeasure D V) {t : ℝ} (ht : 0 < t)
    (x : E m) (hU : ∀ y : D, y.val ∈ closedBall x t → y ∈ U.val) (vs : List (E m)) :
    diff vs (cutSmooth U μ t) x =
      byVector μ (fun y => diff vs (scaledMollifier m t) (x-y)) := by
  have := μ.property.1 U
  obtain ⟨hs, _, _, _, _, hc, _⟩ := scaledMollifier_properties m t ht
  have he : cutSmooth U μ t = (vectorAction (μ.val U)) ∘ shift hs.continuous hc := by funext z; rfl
  rw [he, diff_shift _ vs hs hc, vector_eq μ _ U]
  · rfl
  apply Set.Subset.trans _ (show Subtype.val ⁻¹' closedBall x t ⊆ U.val from fun y => hU y)
  apply closure_minimal _ (isClosed_closedBall.preimage continuous_subtype_val)
  intro y hy
  have hm := diff_support vs (scaledMollifier m t) (subset_tsupport _ (show
    x-y.val ∈ Function.support (diff vs (scaledMollifier m t)) from hy))
  rw [(scaledMollifier_properties m t ht).2.2.2.2.1, mem_closedBall, dist_zero_right] at hm
  change y.val ∈ closedBall x t
  rwa [mem_closedBall, dist_comm, dist_eq_norm]

variable {f : ℕ → E m → ℝ} {b : ℝ} {G : ℕ → LocalVectorMeasure D (E m)}
  {M : ℕ → LocalVectorMeasure D (Mat m)}

lemma identity_cut (ho : IsOpen D) (h : Data D f b G M) (i : ℕ) (U : RCOpen D)
    {t : ℝ} (ht : 0 < t) (x : E m) (hx : closedBall x t ⊆ D)
    (hU : ∀ y : D, y.val ∈ closedBall x t → y ∈ U.val) (j : Fin m) :
    diff [axis j] (smooth (byFunction D (f i)) t) x =
      cutSmooth U (G i) t x j - ∑ k, diff [axis k] (cutSmooth U (M i) t) x k j := by
  have hs := (scaledMollifier_properties m t ht).1
  have hk := kernel_support ht x
  have eq := h.equation i j (fun y => scaledMollifier m t (x-y))
    (hs.comp (contDiff_const.sub contDiff_id))
    ((isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport _) hk) (hk.trans hx)
  have refl (k : Fin m) : (fun y => -diff [axis k] (fun z => scaledMollifier m t (x-z)) y) =
      fun y => diff [axis k] (scaledMollifier m t) (x-y) := by
    rw [diff_reflect _ hs]
    simp
  rw [((functionSmooth D _ ho (h.loc i)).1 t ht).2 _ x hx]
  change _ = diff [] (cutSmooth U (G i) t) x j - _
  simp only [cut_diff U _ ht x hU]
  simp only [refl] at eq
  exact eq

lemma scales (ho : IsOpen D) (hl : ∀ i, LocallyIntegrableOn (f i) D)
    {K : Set (E m)} (hk : IsCompact K) (hkD : K ⊆ D) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i, t i < δ) ∧
      Tendsto (fun i => eLpNorm (smooth (byFunction D (f i)) (t i) - f i) 1
        (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨u,ha,hp,hu⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  obtain ⟨v,_,hv,hlv⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have hlim := tendsto_nhdsWithin_iff.mp hu |>.1
  let err (i k : ℕ) := eLpNorm (smooth (byFunction D (f i)) (u k) - f i) 1
    (volume.restrict K)
  have hev (i : ℕ) : ∀ᶠ k in atTop, u k < δ ∧ err i k ≤ v i := by
    have hh := localLp D (f i) 1 ho le_rfl (by simp)
      (fun L hL hLD => memLp_one_iff_integrable.mpr
        (((hl i).mono_set hLD).integrableOn_isCompact hL)) K hk hkD
    exact (hlim.eventually (gt_mem_nhds hd)).and
      (ENNReal.tendsto_nhds_zero.mp (hh.comp hu) _ (hv i).1)
  obtain ⟨w,hw,he⟩ := extraction_forall_of_eventually hev
  exact ⟨u ∘ w,fun i => hp _,ha.comp_strictMono hw,hlim.comp hw.tendsto_atTop,
    fun i => (he i).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hlv (fun _ => bot_le) (fun i => (he i).2)⟩

lemma by_restrict {K : Set (E m)} {φ : E m → ℝ} (hφ : tsupport φ ⊆ K)
    (hK : K ⊆ D) (u : E m → ℝ) : byFunction D u φ = byFunction K u φ := by
  unfold byFunction
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (by
    intro x hx; rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hK (hφ h))), zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (by
    intro x hx; rw [image_eq_zero_of_notMem_tsupport (mt (@hφ x) hx), zero_smul])]

lemma pairing_bound {K : Set (E m)} {u φ : E m → ℝ} {C : ℝ}
    (hu : IntegrableOn u K) (hφ : ∀ y, ‖φ y‖ ≤ C) :
    ‖byFunction K u φ‖ ≤ C * ∫ y in K, ‖u y‖ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hu.norm.const_mul C)
  exact Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hφ y) (norm_nonneg _)

lemma avg_limit (h : Data D f b G M) {a : E m} {r s R : ℝ} (hs : s < R)
    (hD : closedBall a R ⊆ D) {F : ℕ → E m → ℝ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (closedBall a R))
    (herr : Tendsto (fun i => eLpNorm (F i - f i) 1 (volume.restrict (closedBall a R)))
      atTop (𝓝 0)) : Averages a r s b F := by
  intro ψ hψ hc _ hone hsup
  let K := closedBall a R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hf (i : ℕ) : IntegrableOn (f i) K :=
    ((h.loc i).mono_set hD).integrableOn_isCompact hk
  have hi (i : ℕ) : IntegrableOn (F i) K := (hF i).continuousOn.integrableOn_compact hk
  let φ (x y : E m) := ψ (x-y)
  have hp (x : E m) : Continuous (φ x) := hψ.continuous.comp (continuous_const.sub continuous_id)
  have ht (x) (hx : x ∈ closedBall a r) : tsupport (φ x) ⊆ K :=
    (hsup x hx).trans (ball_subset_ball hs.le |>.trans ball_subset_closedBall)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  obtain ⟨B,hB⟩ := h.bound K hk hD
  have hiφ (x) {u : E m → ℝ} (hu : IntegrableOn u K) :
      Integrable (fun y => φ x y • u y) (volume.restrict K) :=
    hu.bdd_mul (hp x).aestronglyMeasurable (Eventually.of_forall fun y => hC (x-y))
  have herror : Tendsto (fun i => C * ∫ y in K, ‖(F i - f i) y‖) atTop (𝓝 0) := by
    have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herr
    rw [ENNReal.toReal_zero] at hl
    refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from (mul_zero C) ▸ hl.const_mul C).congr' ?_
    apply Eventually.of_forall
    intro i
    have hm := ((hi i).sub (hf i)).aestronglyMeasurable
    simp only [Function.comp_apply, K, integral_norm_eq_lintegral_enorm hm,
      eLpNorm_one_eq_lintegral_enorm hm]
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall a r)).mp
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  have h3 : 0 < ε/3 := by positivity
  let η := ε/3 / (|B|+1)
  have hη : 0 < η := by unfold η; positivity
  have hηB : η * B ≤ ε/3 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) hη.le)
    exact (div_mul_cancel₀ _ (by positivity : |B|+1 ≠ 0)).le
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hψ.continuous) η hη
  have hw := h.weakLimit (φ x) (hp x) (hc.comp_homeomorph (Homeomorph.subLeft x))
    ((ht x hx).trans hD)
  have he : (∫ y, φ x y) = 1 := (integral_sub_left_eq_self ψ volume x).trans hone
  rw [he, mul_one] at hw
  refine ⟨ball x δ ∩ closedBall a r, by rw [Set.inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds x hd), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hw _ h3, herror.eventually (gt_mem_nhds h3)]
    with i hw' he' z hz
  rw [by_restrict (ht x hx) hD] at hw'
  rw [by_restrict (ht z hz.2) (Set.subset_univ K)]
  refine lt_of_le_of_lt (dist_triangle4 b (byFunction K (f i) (φ x))
    (byFunction K (f i) (φ z)) (byFunction K (F i) (φ z))) ?_
  have h1 : dist (byFunction K (f i) (φ x)) (byFunction K (f i) (φ z)) ≤ ε/3 := by
    rw [dist_eq_norm_sub, byFunction, byFunction, ← integral_sub (hiφ x (hf i)) (hiφ z (hf i))]
    simp only [← sub_smul]
    refine (pairing_bound (φ := fun y => φ x y - φ z y) (C := η) (hf i) ?_).trans
      ((mul_le_mul_of_nonneg_left (hB i) hη.le).trans hηB)
    intro y
    rw [← dist_eq_norm_sub]
    apply (hδ _).le
    rw [dist_sub_right, dist_comm]
    exact hz.1
  have h2 : dist (byFunction K (f i) (φ z)) (byFunction K (F i) (φ z)) < ε/3 := by
    rw [dist_comm, dist_eq_norm_sub, byFunction, byFunction, ← integral_sub (hiφ z (hi i)) (hiφ z (hf i))]
    simp only [← smul_sub]
    exact lt_of_le_of_lt (pairing_bound (φ := φ z) ((hi i).sub (hf i)) (fun y => hC (z-y))) he'
  rw [dist_comm] at hw'
  linarith only [hw',h1,h2]

theorem regularize : Spec := by
  intro m D f b G M ho h a r s R _ _ hs hD
  have hk := isCompact_closedBall a R
  have := ho.locallyCompactSpace
  obtain ⟨W,hW,hsub,_,hc⟩ := exists_open_between_and_isCompact_closure
    (compact_lift hk hD) isOpen_univ (Set.subset_univ _)
  let U : RCOpen D := ⟨W,hW,hc⟩
  obtain ⟨δ,hδ,hth⟩ := hk.exists_cthickening_subset_open ho hD
  obtain ⟨t,ht,ha,hl,hsmall,herr⟩ := scales ho h.loc hk hD
    (lt_min one_pos (lt_min hδ (sub_pos.mpr hs)))
  have ht1 (i) := (lt_min_iff.mp (hsmall i)).1.le
  have ht2 (i) := lt_min_iff.mp (lt_min_iff.mp (hsmall i)).2
  have hF (i) : ContDiffOn ℝ ∞ (smooth (byFunction D (f i)) (t i)) (closedBall a R) := by
    apply (((functionSmooth D _ ho (h.loc i)).1 _ (ht i)).1).mono
    intro x hx
    exact (closedBall_subset_closedBall (ht2 i).1.le).trans
      ((closedBall_subset_cthickening hx δ).trans hth)
  refine ⟨U,t,region U,fun _ hy => hsub hy,ht,ha,hl,region_compact U,hF,herr,
    errors U h.smallG ht ht1, errors U h.smallM ht ht1, ?_, avg_limit h hs hD hF herr⟩
  intro i x hx j
  have hb : closedBall x (t i) ⊆ closedBall a R := by
    intro y hy
    apply mem_closedBall.mpr
    exact (dist_triangle y x a).trans ((add_le_add (mem_closedBall.mp hy)
      (mem_ball.mp hx).le).trans (le_sub_iff_add_le.mp (ht2 i).2.le))
  exact identity_cut ho h i U (ht i) x (hb.trans hD) (fun _ hy => hsub (hb hy)) j

end A056.LocalError
