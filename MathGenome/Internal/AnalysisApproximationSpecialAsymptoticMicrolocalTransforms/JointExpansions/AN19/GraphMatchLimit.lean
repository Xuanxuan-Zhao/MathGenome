import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphMatchLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_06

noncomputable section
open Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal
namespace JointExpansions.AN19.GraphMatchLimit
open Matching GraphMatchData KernelPairing
open JointAnalysis.AN07 (splitCoords productOpen)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n N M : ℕ}

section Transport
variable {D : ℕ} (e : E (n+n) ≃L[ℝ] E n × E n)
local notation "T" => (e.prodCongr (ContinuousLinearEquiv.refl ℝ (E D)))
variable {S : Set ((E n × E n) × E D)} {φ : (E n × E n) × E D → ℝ}
  {a : (E n × E n) × E D → ℂ} {μ : ℝ}

lemma symbol_pull (h : phaseSymbol Set.univ μ a) :
    phaseSymbol Set.univ μ (a ∘ T) := by
  have ha : ContDiff ℝ ∞ a := contDiffOn_univ.mp (by simpa using h.1)
  have eq (l : List (E (n+n) × E D)) :
      partials l (a ∘ T) = partials (l.map T) a ∘ T := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      have hs (k : List ((E n × E n) × E D)) : ContDiff ℝ ∞ (partials k a) := by
        induction k with
        | nil => exact ha
        | cons w k hk => exact (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      funext x
      change fderiv ℝ (partials l (a ∘ T)) x v = _
      rw [ih]
      exact DFunLike.congr_fun ((((hs _).differentiable (by simp) (T x)).hasFDerivAt.comp x
        (T).toContinuousLinearMap.hasFDerivAt).fderiv) v
  refine ⟨(ha.comp (T).contDiff).contDiffOn, ?_⟩
  intro K _ hk v w
  obtain ⟨C,hC,hh⟩ := h.2 (e '' K) (Set.subset_univ _) (hk.image e.continuous) (v.map e) w
  refine ⟨C,hC,fun q hq => ?_⟩
  rw [eq]
  simpa [List.map_append,List.map_map,Function.comp_def] using
    hh (T q) ⟨⟨q.1,hq.1,rfl⟩,trivial⟩

lemma phase_pull (h : NondegeneratePhase S φ) :
    NondegeneratePhase (T ⁻¹' S) (φ ∘ T) := by
  refine ⟨⟨⟨h.1.1.1.preimage (T).continuous,fun q hq => h.1.1.2 (T q) hq⟩,
    h.1.2.1.comp (T).contDiff.contDiffOn (fun _ hq => hq),
    fun q hq => h.1.2.2 (T q) hq⟩, ?_⟩
  have eq (j : Fin D) : phasePartial (φ ∘ T) j = phasePartial φ j ∘ T := by
    funext q
    unfold phasePartial
    rw [(T).comp_right_fderiv,ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ (T q) (e 0,_) = _
    rw [map_zero]
    rfl
  intro q hq
  obtain ⟨hi,hn⟩ := h.2 (T q) ⟨hq.1, fun j => by
    have hh := hq.2 j
    rw [eq] at hh
    exact hh⟩
  constructor
  · simp_rw [eq, ContinuousLinearEquiv.comp_right_fderiv]
    let A := (T).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    exact hi.map' A.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
  · change fderiv ℝ ((fun x => φ (x,q.2)) ∘ e) q.1 ≠ 0
    rw [e.comp_right_fderiv]
    intro he
    apply hn
    apply ContinuousLinearMap.ext
    intro z
    have hz := DFunLike.congr_fun he (e.symm z)
    simpa [phaseLift] using hz

lemma shell_pull (h : NondegeneratePhase S φ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization S a) (hd : D ≠ 0) :
    Shells.data (productOpen (a := n) (b := n) ⊤ ⊤) (T ⁻¹' S) (φ ∘ T) μ (a ∘ T) := by
  refine ⟨fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩,phase_pull e h,?_,?_,fun h => (hd h).elim⟩
  · obtain ⟨K,hK,hs,hk⟩ := hl
    exact ⟨T ⁻¹' K,(T).toHomeomorph.isCompact_preimage.mpr hK, Set.preimage_mono hs,
      fun q hq ht => hk (T q) (tsupport_comp_subset_preimage a (T).continuous hq) ht⟩
  · rw [show (productOpen (a := n) (b := n) ⊤ ⊤ : Set (E (n+n))) = Set.univ from
      Set.eq_univ_of_forall fun _ => ⟨trivial,trivial⟩]
    exact symbol_pull e ha
end Transport

/-- Push forward volume under the homogeneous encoding. The exceptional first
frequency slice is null, even when the middle space has dimension zero. -/
lemma encode_integral (hN : 0 < N) (g : Block N M n → ℂ) (hg : Measurable g) :
    (∫ u, g (encode 0 u)) = ∫ u, ((radius u ^ n)⁻¹ : ℝ) • g u := by
  let J := fun u : Block N M n => ENNReal.ofReal ((radius u ^ n)⁻¹)
  have hj : Measurable J := by unfold J radius; fun_prop
  have he : Measurable (encode (n := N) (k := M) (0 : E n)) := by
    unfold encode radius
    fun_prop
  have hm : Measure.map (encode (0 : E n)) (volume : Measure (Block N M n)) =
      volume.withDensity J := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf he, lintegral_withDensity_eq_lintegral_mul _ hj hf,
      Measure.volume_eq_prod,lintegral_prod (fun a => f (encode 0 a)) (hf.comp he).aemeasurable,
      lintegral_prod _ (hj.mul hf).aemeasurable]
    let : NeZero N := ⟨hN.ne'⟩
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ x : E N, x ≠ 0 by simp [ae_iff]] with x hx
    have h1 : Measurable (fun p : E M × E n => (x,p)) := measurable_const.prodMk measurable_id
    rw [Measure.volume_eq_prod,lintegral_prod (fun p => f (encode 0 (x,p))) ((hf.comp he).comp h1).aemeasurable,
      lintegral_prod (fun p => (J * f) (x,p)) ((hj.mul hf).comp h1).aemeasurable]
    apply lintegral_congr
    intro y
    let r := radius (x,y,(0 : E n))
    have hr : 0 < r := by unfold r radius; dsimp; positivity
    change (∫⁻ z : E n, f (x,y,r • (z - 0))) =
      ∫⁻ z : E n, ENNReal.ofReal ((r ^ n)⁻¹) * f (x,y,z)
    simp only [sub_zero]
    have hf' : Measurable (fun z : E n => f (x,y,z)) := by fun_prop
    rw [← lintegral_map hf' (show Measurable (fun z : E n => r • z) by fun_prop),
      Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure,lintegral_const_mul _ hf']
    simp [E,abs_of_pos (show 0 < (r ^ n)⁻¹ by positivity)]
  rw [← integral_map he.aemeasurable hg.aestronglyMeasurable,hm,
    integral_withDensity_eq_integral_toReal_smul hj (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    simp [J,ENNReal.toReal_ofReal (show 0 ≤ (radius u ^ n)⁻¹ by unfold radius; positivity)]

variable {P : Global n N} {Q : Global n M} (d : Data P Q)
  {α : E N → ℂ} {β : E M → ℂ}

/-- On the compact angular patch the first frequency alone controls the full
frequency. A bump on the enlarged space thus leaves the product unchanged. -/
lemma cutoff (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) :
    ∃ γ : E (N+M+n) → ℂ, FrequencyCutoff γ ∧
      ∀ (z : E n × E n) t (r : ℝ), 0 < r →
        d.amp (z,t) * γ (r • t) =
        d.amp (z,t) * (α (r • (d.L t).1) * β (r • (d.L t).2.1)) := by
  obtain ⟨K,hK,hs,hk⟩ := d.angular
  let f := fun p : Point n n N M n × E N => ‖p.2‖ / ‖(d.L p.1.2).1‖
  have hne (q) (hq : q ∈ K) : (d.L q.2).1 ≠ 0 :=
    (P.rep.2.1.1.1.2 _ (d.legs q (hs hq)).1).1
  have hc : ContinuousOn f (K ×ˢ tsupport α) := by
    unfold f
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => norm_ne_zero_iff.mpr (hne _ hp.1))
  obtain ⟨C,hC⟩ := (hK.prod ha.2.1).exists_bound_of_continuousOn hc
  let b : ContDiffBump (0 : E (N+M+n)) := ⟨|C|+1,|C|+2,by positivity,by linarith⟩
  let A := fun t => α (d.L t).1 * β (d.L t).2.1
  refine ⟨fun t => A t * (b t : ℂ), ⟨?_,?_,?_⟩,?_⟩
  · have hα := ha.1
    have hβ := hb.1
    have hB : ContDiff ℝ ∞ b := b.contDiff
    unfold A
    exact ((hα.comp d.L.contDiff.fst).mul (hβ.comp d.L.contDiff.snd.fst)).mul (Complex.ofRealCLM.contDiff.comp hB)
  · exact (b.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 by simp)).mul_left
  · have ht : Tendsto d.L (𝓝 0) (𝓝 0) := by simpa using d.L.continuous.tendsto 0
    filter_upwards [(continuous_fst.tendsto _ |>.comp ht).eventually ha.2.2,((continuous_fst.comp continuous_snd).tendsto _ |>.comp ht).eventually hb.2.2,b.eventuallyEq_one]
      with t h1 h2 h3
    change α (d.L t).1 = 1 at h1
    change β (d.L t).2.1 = 1 at h2
    change b t = 1 at h3
    simp [A,h1,h2,h3]
  intro z t r hr
  simp only [A,map_smul,Prod.smul_fst,Prod.smul_snd]
  by_cases h : d.amp (z,t) = 0
  · simp [h]
  by_cases hx : α (r • (d.L t).1) = 0
  · simp [hx]
  have ht : t ≠ 0 := by
    rintro rfl
    exact h (by simp [Data.amp,productAmp,d.cutoff.2.1.self_of_nhds])
  have hq := hk (z,t) (subset_tsupport _ h) ht
  have hn := hne _ hq
  simp only [map_smul,Prod.smul_fst,smul_ne_zero_iff] at hn
  have H := hC ((z,‖t‖⁻¹ • t),r • (d.L t).1) ⟨hq,subset_tsupport _ hx⟩
  have he : f ((z,‖t‖⁻¹ • t),r • (d.L t).1) = ‖r • t‖ := by
    simp only [f,map_smul,Prod.smul_fst,norm_smul,norm_inv,norm_norm]
    field_simp [norm_ne_zero_iff.mpr hn.2,norm_ne_zero_iff.mpr ht]
  rw [he,Real.norm_of_nonneg (norm_nonneg _)] at H
  have hB := b.one_of_mem_closedBall (x := r • t) (by
    rw [Metric.mem_closedBall,dist_zero_right]
    change _ ≤ |C| + 1
    linarith [le_abs_self C])
  simp [hB]

lemma wave_meas (hp : NondegeneratePhase d.S d.phase) (z : E n × E n)
    {γ : E (N+M+n) → ℂ} (hc : FrequencyCutoff γ) (r : ℝ) :
    Measurable (fun t => Complex.exp (Complex.I * (d.phase (z,t) : ℂ)) *
      (d.amp (z,t) * γ (r • t))) := by
  classical
  have hm : Measurable (d.S.indicator d.phase) :=
    hp.1.2.1.continuousOn.measurable_piecewise continuous_zero.continuousOn
      hp.1.1.1.measurableSet
  have ha : Continuous d.amp := continuousOn_univ.mp (by
    simpa [Data.amp] using d.classicalAmp.1.1.continuousOn)
  have he : (fun t => Complex.exp (Complex.I * (d.phase (z,t) : ℂ)) *
      (d.amp (z,t) * γ (r • t))) =
      fun t => Complex.exp (Complex.I * ((d.S.indicator d.phase (z,t) : ℝ) : ℂ)) *
      (d.amp (z,t) * γ (r • t)) := by
    funext t
    by_cases h : d.amp (z,t) = 0
    · simp [h]
    have ht : t ≠ 0 := by
      rintro rfl
      exact h (by simp [Data.amp,productAmp,d.cutoff.2.1.self_of_nhds])
    obtain ⟨K,_,hs,hk⟩ := d.angular
    have hS : (z,t) ∈ d.S := by
      simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using
        (d.cone.2 _ (hs (hk (z,t) (subset_tsupport _ h) ht))).2 ‖t‖ (norm_pos_iff.mpr ht)
    rw [Set.indicator_of_mem hS]
  rw [he]
  have hg := hc.1.continuous
  fun_prop

lemma matched_eq (hN : 0 < N) (hp : NondegeneratePhase d.S d.phase)
    {γ : E (N+M+n) → ℂ} (hc : FrequencyCutoff γ)
    (he : ∀ (z : E n × E n) t (r : ℝ), 0 < r →
        d.amp (z,t) * γ (r • t) =
        d.amp (z,t) * (α (r • (d.L t).1) * β (r • (d.L t).2.1)))
    (j : ℕ) (z : E n × E n) :
    d.matched α β j z = phaseCutoffKernel d.phase d.amp γ ((2 : ℝ)^j)⁻¹ z := by
  let r := ((2 : ℝ)^j)⁻¹
  let c := phaseFactor (n+n) (N+M+n)
  let W := fun t => Complex.exp (Complex.I * (d.phase (z,t) : ℂ)) *
      (d.amp (z,t) * γ (r • t))
  let g := fun u : Block N M n => (radius u ^ n) • (c * W (d.L.symm u))
  have hg : Measurable g := by
    have hw : Measurable W := wave_meas d hp z hc r
    have hl := d.L.symm.continuous.measurable
    unfold g radius
    fun_prop
  have rad (u : Block N M n) (hu : u.1 ≠ 0) : 0 < radius u := by
    unfold radius
    positivity
  let : NeZero N := ⟨hN.ne'⟩
  have hn : ∀ᵐ u : Block N M n, u.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : E N, x ≠ 0 by simp [ae_iff]))
  trans ∫ u, g (encode 0 u)
  · apply integral_congr_ae
    filter_upwards [hn] with u hu
    have hr := rad u hu
    have hdec := (Matching.change 0 u hr).1
    have hr' : radius (encode 0 u) = radius u := rfl
    have hnorm := (normalization n n n N M P.order Q.order).2
    dsimp only [g,W,c]
    rw [he _ _ _ (by unfold r; positivity),← hnorm]
    simp only [Data.amp,productAmp,Data.phase,combined,left,right,
      ContinuousLinearEquiv.apply_symm_apply,hdec,hr',Complex.ofReal_add,
      mul_add,Complex.exp_add,Complex.real_smul,Complex.ofReal_inv]
    simp only [encode, r]
    field_simp [Complex.ofReal_ne_zero.mpr (pow_ne_zero n hr.ne')]
    ring_nf
    rw [mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero n hr.ne'))]
  rw [encode_integral hN g hg]
  trans ∫ u, c * W (d.L.symm u)
  · apply integral_congr_ae
    filter_upwards [hn] with u hu
    exact inv_smul_smul₀ (pow_ne_zero n (rad u hu).ne') _
  rw [← d.volume_preserving.integral_comp d.L.toHomeomorph.measurableEmbedding]
  simp only [ContinuousLinearEquiv.symm_apply_apply,integral_const_mul]
  unfold phaseCutoffKernel
  rw [show Module.finrank ℝ (E n × E n) = n+n by simp [E,Module.finrank_prod]]
  rfl

/-- Apply shell convergence after splitting the Euclidean base into two blocks. -/
lemma represented {D : ℕ} {S : Set ((E n × E n) × E D)}
    {φ : (E n × E n) × E D → ℝ} {a : (E n × E n) × E D → ℂ} {m : ℝ}
    (hd : D ≠ 0) (hp : NondegeneratePhase S φ) (hl : angularLocalization S a)
    (ha : classicalPhaseAmplitude Set.univ (phaseOrder (n+n) D m) a) :
    ∃ K : RectangleTest (n := n) (m := n) ⊤ ⊤ →L[ℂ] ℂ,
      productPhaseKernel ⊤ ⊤ S φ m a K := by
  let e := splitCoords n n
  obtain ⟨K,hK,_⟩ := Shells.convergence (shell_pull e hp ha.1 hl hd)
  refine ⟨K.comp flatten,fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩,hp,hl,?_,?_⟩
  · rw [show (rectangle (n := n) (m := n) ⊤ ⊤ : Set (E n × E n)) = Set.univ from
      Set.eq_univ_of_forall fun _ => ⟨trivial,trivial⟩,
      show Module.finrank ℝ (E n × E n) = n+n by simp [E,Module.finrank_prod]]
    exact ha
  intro χ hc v
  simp only [ite_eq_right hd]
  apply (hK χ hc (flatten v)).congr'
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [← (JointAnalysis.AN11.Diagonal.split_volume n).integral_comp
    e.toHomeomorph.measurableEmbedding]
  simp only [phaseCutoffKernel,show Module.finrank ℝ (E n × E n) = n+n by simp [E,Module.finrank_prod],
    show Module.finrank ℝ (E (n+n)) = n+n by simp [E]]
  rfl

theorem limit_conditional : Expected.limit := by
  intro n N M hN hM P Q d hp
  have hd : N+M+n ≠ 0 := by omega
  obtain ⟨K,hK⟩ := represented hd hp d.angular d.classicalAmp
  refine ⟨K,hK,?_⟩
  intro α β ha hb u v
  obtain ⟨γ,hc,he⟩ := cutoff d ha hb
  have h := hK.2.2.2.2 γ hc (productTest v u)
  simp only [ite_eq_right hd] at h
  have ht : Tendsto (fun j : ℕ => ((2 : ℝ)^j)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    · exact Eventually.of_forall fun j => show 0 < ((2 : ℝ)^j)⁻¹ by positivity
  simp_rw [matched_eq d hN hp hc he]
  exact h.comp ht

end JointExpansions.AN19.GraphMatchLimit

theorem _root_.«JointExpansions».«AN19».«GraphMatchLimit».«limit» : _root_.«JointExpansions».«AN19».«GraphMatchLimit».«Expected».«limit» :=
  @_root_.«JointExpansions».«AN19».«GraphMatchLimit».«limit_conditional»
