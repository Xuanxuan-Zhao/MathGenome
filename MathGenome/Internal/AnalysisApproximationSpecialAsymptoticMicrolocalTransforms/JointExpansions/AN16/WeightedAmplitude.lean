import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightedAdjoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedAmplitude
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory JointExpansions.AN19 Set Metric
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16.WeightedAmplitude
variable {n : ℕ}

theorem cutoff : Expected.cutoff := by
  constructor
  · let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp), ?_, fun t => by simp only [b.neg]⟩
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]
  intro n χ h
  have he : ∀ᶠ ξ : E n in 𝓝 0, radial χ ξ = 1 :=
    (show Tendsto (fun ξ : E n => ‖ξ‖) (𝓝 0) (𝓝 0) by
      simpa using (continuous_norm.continuousAt (x := (0 : E n))).tendsto).eventually h.2.2.1
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, ?_, he⟩
  · intro ξ
    by_cases hz : ξ = 0
    · subst ξ
      exact (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq he
    exact h.1.contDiffAt.comp ξ (contDiffAt_norm ℝ hz)
  obtain ⟨R,hR⟩ := h.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ)
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E n) R)
  intro ξ hx
  by_contra hn
  exact hx (by simpa [mem_closedBall_zero_iff] using hR (subset_tsupport χ
    (show χ ‖ξ‖ ≠ 0 from hn)))

private abbrev P (n : ℕ) := E n × E n × E n

private lemma factor_ext (w : RadonWeight n) (a : P n) (v : P n → E n)
    (hv : ContDiffAt ℝ ∞ v a) (d : Direction n) (hd : v a = d.val) :
    ∃ F : P n → ℂ, ContDiffAt ℝ ∞ F a ∧
      ∀ᶠ p in 𝓝 a, ∀ u : Direction n, v p = u.val → F p = factor w p.1 p.2.1 u := by
  let b (p : P n) := dot p.1 (v p)
  have hb : ContDiffAt ℝ ∞ b a := contDiffAt_fst.inner ℝ hv
  obtain ⟨U,W,ho,ha,hs,he⟩ := w.property.2.1 d (b a) a.1
  obtain ⟨V,Y,vo,va,vs,ve⟩ := w.property.2.1 d (b a) a.2.1
  let f (p : P n) := (v p,b p,p.1)
  let g (p : P n) := (v p,b p,p.2.1)
  have hf : ContDiffAt ℝ ∞ f a := hv.prodMk (hb.prodMk contDiffAt_fst)
  have hg : ContDiffAt ℝ ∞ g a := hv.prodMk (hb.prodMk (contDiffAt_snd.fst))
  have hu : U ∈ 𝓝 (f a) := ho.mem_nhds (by simpa [f,hd] using ha)
  have hy : V ∈ 𝓝 (g a) := vo.mem_nhds (by simpa [g,hd] using va)
  refine ⟨fun p => conj (W (f p)) * Y (g p),
    (Complex.conjCLE.contDiff.contDiffAt.comp a ((hs.contDiffAt hu).comp a hf)).mul
      ((vs.contDiffAt hy).comp a hg), ?_⟩
  filter_upwards [hf.continuousAt hu,hg.continuousAt hy] with p hp hq u e
  simp only [mem_preimage,f,g,e] at hp hq
  simp only [f,g,e,he u _ _ hp,ve u _ _ hq]
  simp only [factor,b,e]

private lemma unit_scale (ξ : E n) (h : ξ ≠ 0) (r : ℝ) (hr : 0 < r) :
    unitDir (r • ξ) (smul_ne_zero hr.ne' h) = unitDir ξ h := by
  ext1
  simp [unitDir,norm_smul,abs_of_pos hr,smul_smul,hr.ne']

theorem leading : Expected.leading := by
  intro n w
  refine ⟨?_,?_,?_⟩
  · intro a ha
    change a.2.2 ≠ 0 at ha
    have hξ : ContDiffAt ℝ ∞ (fun p : P n => p.2.2) a := contDiffAt_snd.snd
    have hn := hξ.norm ℝ ha
    have hn0 := norm_ne_zero_iff.mpr ha
    let v (p : P n) := ‖p.2.2‖⁻¹ • p.2.2
    have hv : ContDiffAt ℝ ∞ v a := (hn.inv hn0).smul hξ
    obtain ⟨F,hF,eF⟩ := factor_ext w a v hv (unitDir _ ha) rfl
    obtain ⟨G,hG,eG⟩ := factor_ext w a (fun p => -v p) hv.neg
      (unitDir _ (neg_ne_zero.mpr ha)) (by simp [v,unitDir])
    apply ContDiffAt.contDiffWithinAt
    apply ((contDiffAt_const (c := (2 * (Real.pi : ℂ)) ^ (n-1))).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp a
        (hn.rpow_const_of_ne (p := 1 - (n : ℝ)) hn0)) |>.mul (hF.add hG)).congr_of_eventuallyEq
    filter_upwards [eF,eG,hξ.continuousAt.eventually_ne ha] with p hf hg hp
    simp only [amp,dite_eq_left hp,hf (unitDir _ hp) rfl,
      hg (unitDir _ (neg_ne_zero.mpr hp)) (by simp [unitDir,v])]
    rfl
  · intro x z ξ h r hr
    simp only [amp,dite_eq_left h,dite_eq_left (smul_ne_zero hr.ne' h),← smul_neg,
      unit_scale ξ h r hr,unit_scale (-ξ) (neg_ne_zero.mpr h) r hr,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr,Real.mul_rpow hr.le (norm_nonneg ξ),
      Complex.ofReal_mul,Complex.real_smul]
    ring
  · obtain ⟨K,hK,h⟩ := w.property.2.2
    refine ⟨Prod.snd '' K,hK.image continuous_snd,fun x z ξ hne => ?_⟩
    by_contra bad
    have hz (v : Direction n) : factor w x z v = 0 := by
      unfold factor
      by_cases hx : (dot x v.val,x) ∈ K
      · rw [h v _ z (fun hz => bad ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hz⟩),mul_zero]
      simp [h v _ _ hx]
    exact hne (by simp [amp,hz])

private lemma high_smooth (w : RadonWeight n) {χ} (h : EvenCut χ) :
    ContDiff ℝ ∞ (high w χ) := by
  have hc := cutoff.2 (n := n) h
  have ht : ContDiff ℝ ∞ (fun p : P n => p.2.2) := contDiff_snd.snd
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have he := ht.continuous.continuousAt (x := p)
    rw [ContinuousAt,hp] at he
    filter_upwards [he.eventually hc.2.2] with q hq
    simp [high,hq]
  exact (contDiffAt_const.sub (hc.1.comp ht).contDiffAt).mul
    ((leading w).1.contDiffAt (ht.continuous.continuousAt.eventually_ne hp))

private def dil (r : ℝ) : P n →L[ℝ] P n :=
  let a := ContinuousLinearMap.fst ℝ (E n) (E n × E n)
  let b := ContinuousLinearMap.snd ℝ (E n) (E n × E n)
  a.prod (((ContinuousLinearMap.fst ℝ _ _).comp b).prod
    (r • (ContinuousLinearMap.snd ℝ _ _).comp b))

private def scales (f : P n → ℂ) (R m : ℝ) : Prop :=
  ∀ (p : P n), R < ‖p.2.2‖ → ∀ r : ℝ, 1 ≤ r → f (dil r p) = (r ^ m) • f p

private lemma scales_step {f : P n → ℂ} {R m : ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : scales f R m) (v : P n) (k : ℝ) (hv : ∀ r : ℝ, 1 ≤ r → dil r v = (r ^ k) • v) :
    scales (fun p => fderiv ℝ f p v) R (m-k) := by
  intro p hp r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have he : f ∘ dil r =ᶠ[𝓝 p] (r ^ m) • f := by
    have hc : Continuous (fun p : P n => ‖p.2.2‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact hs q hq r hr
  have hd := hf.differentiable (by simp)
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [((hd _).hasFDerivAt.comp p (dil r).hasFDerivAt).fderiv, fderiv_const_smul (hd p)] at e
  have ev := DFunLike.congr_fun e v
  rw [ContinuousLinearMap.comp_apply,hv r hr,map_smul,smul_apply] at ev
  rw [Real.rpow_sub hr0,div_eq_inv_mul,← smul_smul,← ev,inv_smul_smul₀
    (Real.rpow_pos_of_pos hr0 k).ne']

private lemma scales_word {f : P n → ℂ} {R m : ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : scales f R m) (v : E n → P n) (k : ℝ)
    (hv : ∀ x r, 1 ≤ r → dil r (v x) = (r ^ k) • v x) (l : List (E n)) :
    scales (partials (l.map v) f) R (m-l.length*k) ∧
    ContDiff ℝ ∞ (partials (l.map v) f) := by
  have sm := contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ
    hf.contDiffOn (l.map v))
  refine ⟨?_,sm⟩
  clear sm
  induction l with
  | nil => simpa [partials] using hs
  | cons x l ih =>
    have hd := contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ
      hf.contDiffOn (l.map v))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub]
    exact scales_step hd ih (v x) k (hv x)

private lemma scales_mixed {f : P n → ℂ} {R m : ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : scales f R m) (α γ β : MI n) :
    scales (partials ((coords α).map (fun v => (v, 0, 0)) ++
        (coords γ).map (fun v => (0, v, 0)) ++ (coords β).map (fun v => (0, 0, v))) f)
        R (m - (∑ i, β i : ℕ)) := by
  have b := scales_word hf hs (fun v => (0,0,v)) 1 (by
    intro x r hr
    simp [dil]) (coords β)
  have c := scales_word b.2 b.1 (fun v => (0,v,0)) 0 (by
    intro x r hr
    simp [dil]) (coords γ)
  have a := scales_word c.2 c.1 (fun v => (v,0,0)) 0 (by
    intro x r hr
    simp [dil]) (coords α)
  have len : (coords β).length = ∑ i, β i := by
    simp only [coords,List.length_flatMap,List.length_replicate]
    simpa using (List.sum_toFinset β (List.nodup_finRange n)).symm
  simpa only [partials,List.foldr_append,mul_zero,sub_zero,mul_one,len] using a.1

private lemma scales_bound {f : P n → ℂ} {R m : ℝ} (hf : Continuous f)
    (hs : scales f R m) (hm : m ≤ 0) {K L : Set (E n)} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ z ∈ L, ∀ ξ, ‖f (x,z,ξ)‖ ≤ C * rho ξ ^ m := by
  let A := max R 0 + 1
  have ha : 0 < A := by unfold A; positivity
  have hb : R < A := by unfold A; linarith [le_max_left R (0:ℝ)]
  have hc : Continuous (fun p : P n => ‖f p‖ / rho p.2.2 ^ m) := by
    apply hf.norm.div
    · apply Continuous.rpow_const
      · unfold rho
        fun_prop
      exact fun p => .inl (KernelLimit.rho_pos _).ne'
    exact fun p => (Real.rpow_pos_of_pos (KernelLimit.rho_pos _) _).ne'
  obtain ⟨C,hC⟩ := (hK.prod (hL.prod (isCompact_closedBall (0 : E n) A))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x hx z hz ξ => ?_⟩
  have localB (η : E n) (hη : ‖η‖ ≤ A) : ‖f (x,z,η)‖ ≤ max C 0 * rho η ^ m := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (KernelLimit.rho_pos _) _)).mp
    exact (le_abs_self _).trans ((hC (x,z,η) ⟨hx,hz,mem_closedBall_zero_iff.mpr hη⟩).trans
      (le_max_left _ _))
  by_cases h : ‖ξ‖ ≤ A
  · exact localB ξ h
  have hn : 0 < ‖ξ‖ := ha.trans (lt_of_not_ge h)
  let r := ‖ξ‖ / A
  have hr : 1 ≤ r := (one_le_div ha).mpr (le_of_not_ge h)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let η := r⁻¹ • ξ
  have he : ‖η‖ = A := by
    rw [show η = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr0)]
    unfold r
    field_simp
  have hξ : r • η = ξ := smul_inv_smul₀ hr0.ne' _
  have ht := hs (x,z,η) (hb.trans_eq he.symm) r hr
  change f (x,z,r • η) = _ at ht
  rw [hξ] at ht
  rw [ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  refine (mul_le_mul_of_nonneg_left (localB η he.le) (Real.rpow_nonneg hr0.le _)).trans ?_
  rw [mul_left_comm,← Real.mul_rpow hr0.le (KernelLimit.rho_pos η).le]
  apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
  apply Real.rpow_le_rpow_of_nonpos (KernelLimit.rho_pos ξ) _ hm
  unfold rho
  rw [← hξ,norm_smul,Real.norm_eq_abs,abs_of_pos hr0]
  nth_rw 2 [← Real.sqrt_sq hr0.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  nlinarith

theorem estimates : Expected.estimates := by
  intro n w χ h
  have hf := high_smooth w h
  obtain ⟨R,hR⟩ := h.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have he (x z ξ : E n) (hξ : max R 0 < ‖ξ‖) :
      high w χ (x,z,ξ) = amp w (x,z,ξ) := by
    have hz : χ ‖ξ‖ = 0 := by
      by_contra hn
      have hb := hR (subset_tsupport χ hn)
      exact ((le_max_left _ _).trans_lt hξ).not_ge (by simpa using hb)
    simp [high,radial,hz]
  have hs : scales (high w χ) (max R 0) (1 - (n : ℝ)) := by
    rintro ⟨x,z,ξ⟩ hp r hr
    change max R 0 < ‖ξ‖ at hp
    have hr0 := zero_lt_one.trans_le hr
    change high w χ (x,z,r • ξ) = _
    rw [he _ _ ξ hp,he _ _ (r • ξ)]
    · exact (leading w).2.1 _ _ _ (norm_pos_iff.mp ((le_max_right _ _).trans_lt hp)) _ hr0
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0]
    exact hp.trans_le (le_mul_of_one_le_left (norm_nonneg _) hr)
  refine ⟨isOpen_univ,hf.contDiffOn,?_⟩
  intro K _ hK L _ hL α γ β
  apply scales_bound _ (scales_mixed hf hs α γ β) _ hK hL
  · exact (contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ hf.contDiffOn _)).continuous
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast w.property.1
  linarith [Nat.cast_nonneg (α := ℝ) (∑ i, β i)]

private abbrev half := Ioi (0 : ℝ)
private abbrev dm : Measure half := (volume : Measure ℝ).comap Subtype.val

private instance dm_sf : SigmaFinite dm := by
  have h : Measure.volumeIoiPow 0 = dm := by simp [Measure.volumeIoiPow,dm]
  rw [← h]
  infer_instance

private lemma polar_integral [NeZero n] (f : E n → ℂ) :
    (∫ ξ, f ξ ∂euclideanVolume n) =
    ∫ p : Direction n × half, (p.2.val ^ (n-1)) • f (p.2.val • p.1.val)
      ∂(surfaceMeasure n).prod dm := by
  let H := homeomorphUnitSphereProd (E n)
  have h := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd.integral_comp
    H.measurableEmbedding (fun p => f (H.symm p).val)
  simp only [H, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
    integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at h
  have hd : Module.finrank ℝ (E n) = n := by simp [E]
  rw [hd,Measure.volumeIoiPow,prod_withDensity_right (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt p.2.property) _)]


private def opposite (v : Direction n) : Direction n := ⟨-v.val, by simp⟩

private lemma split_signed [NeZero n] (g : Direction n × ℝ → ℂ)
    (hg : Integrable g ((surfaceMeasure n).prod volume)) :
    (∫ p : Direction n × half, (g (p.1,p.2.val) + g (opposite p.1,-p.2.val))
      ∂(surfaceMeasure n).prod dm) = ∫ p, g p ∂(surfaceMeasure n).prod volume := by
  let := (PolarVolume.sphere n).1
  have hm : MeasurePreserving (Prod.map (@id (Direction n)) (fun t : half => t.val))
      ((surfaceMeasure n).prod dm) ((surfaceMeasure n).prod (volume.restrict half)) :=
    (MeasurePreserving.id _).prod (measurePreserving_subtype_coe measurableSet_Ioi)
  have hn : MeasurePreserving (Prod.map (@opposite n) (fun t : ℝ => -t))
      ((surfaceMeasure n).prod volume) ((surfaceMeasure n).prod volume) :=
    (show MeasurePreserving (@opposite n) (surfaceMeasure n) (surfaceMeasure n) from
      PolarVolume.invariant n (LinearIsometryEquiv.neg ℝ)).prod (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
  have h1 := (hm.integrable_comp_emb (MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)) (g := g)).mpr
      (hg.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  have h2 := (hm.integrable_comp_emb (MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)) (g := g ∘ _)).mpr
      (((hn.integrable_comp hg.aestronglyMeasurable).mpr hg).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self))
  change Integrable (fun p : Direction n × half => g (p.1,p.2.val)) _ at h1
  change Integrable (fun p : Direction n × half => g (opposite p.1,-p.2.val)) _ at h2
  rw [integral_add h1 h2,integral_prod _ h1,integral_prod _ h2,integral_prod _ hg]
  have hv : MeasurePreserving (@opposite n) (surfaceMeasure n) (surfaceMeasure n) :=
    PolarVolume.invariant n (LinearIsometryEquiv.neg ℝ)
  let e : Direction n ≃ᵐ Direction n :=
    ⟨⟨opposite,opposite,fun v => Subtype.ext (neg_neg _),fun v => Subtype.ext (neg_neg _)⟩,
      hv.measurable,hv.measurable⟩
  rw [hv.integral_comp e.measurableEmbedding
    (fun v => ∫ t : half, g (v,-t.val) ∂dm)]
  have hi : Integrable (fun v : Direction n => ∫ t : half, g (v,-t.val) ∂dm) (surfaceMeasure n) :=
    (hv.integrable_comp_emb e.measurableEmbedding).mp h2.integral_prod_left
  rw [← integral_add h1.integral_prod_left hi]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with v hv'
  rw [integral_subtype_comap measurableSet_Ioi (fun t => g (v,t)),
      integral_subtype_comap measurableSet_Ioi (fun t => g (v,-t)),integral_comp_neg_Ioi 0
      (fun t => g (v,t)),neg_zero,← compl_Ioi]
  exact integral_add_compl measurableSet_Ioi hv'

open private WeightedAdjoint.weight_cont from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightedAdjoint

private def lineTerm (w : RadonWeight n) (χ : ℝ → ℂ) (ε : ℝ) (q : E n × E n)
    (p : Direction n × ℝ) :=
  factor w q.1 q.2 p.1 * (Complex.exp
    (Complex.I * (dot (q.1 - q.2) p.1.val : ℂ) * p.2) * χ (ε*p.2))

private lemma line_cont (w : RadonWeight n) {χ} (h : EvenCut χ) (ε : ℝ) :
    Continuous (Function.uncurry (lineTerm w χ ε)) := by
  have hn := w.property.1
  let : NeZero n := ⟨by omega⟩
  let := (PolarVolume.sphere n).1
  have hc := h.1.continuous
  unfold Function.uncurry lineTerm factor dot
  apply Continuous.mul
  · apply Continuous.mul
    · apply Complex.continuous_conj.comp
      exact (WeightedAdjoint.weight_cont w).comp (f := fun p : (E n × E n) × Direction n × ℝ => ((p.2.1,inner ℝ p.1.1 p.2.1.val),p.1.1))
        (by fun_prop)
    exact (WeightedAdjoint.weight_cont w).comp (f := fun p : (E n × E n) × Direction n × ℝ => ((p.2.1,inner ℝ p.1.1 p.2.1.val),p.1.2))
      (by fun_prop)
  fun_prop

private lemma line_int (w : RadonWeight n) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε)
    (q : E n × E n) : Integrable (lineTerm w χ ε q) ((surfaceMeasure n).prod volume) := by
  have hn := w.property.1
  let : NeZero n := ⟨by omega⟩
  let := (PolarVolume.sphere n).1
  have hc : Continuous (lineTerm w χ ε q) :=
    (line_cont w h ε).comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  have ht : HasCompactSupport (fun t => χ (ε*t)) :=
    h.2.1.comp_homeomorph (Homeomorph.mulLeft₀ ε he.ne')
  apply HasCompactSupport.intro (isCompact_univ.prod ht.isCompact)
  intro p hp
  have hz : χ (ε*p.2) = 0 := by
    by_contra h'
    exact hp ⟨mem_univ _,subset_tsupport _ h'⟩
  simp [lineTerm,hz]

private lemma unit_of_dir (v : Direction n) (r : ℝ) (hr : 0 < r) (h : r • v.val ≠ 0) :
    unitDir (r • v.val) h = v := by
  ext1
  simp [unitDir,norm_smul,abs_of_pos hr,inv_smul_smul₀ hr.ne']

private lemma polar_point (w : RadonWeight n) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε)
    (q : E n × E n) (v : Direction n) (r : ℝ) (hr : 0 < r) :
    (r ^ (n-1)) • (Complex.exp (Complex.I * (dot (q.1-q.2) (r • v.val) : ℂ)) *
       (amp w (q.1,q.2,r • v.val) * radial χ (ε • (r • v.val)))) =
    (2 * (Real.pi : ℂ)) ^ (n-1) *
      (lineTerm w χ ε q (v,r) + lineTerm w χ ε q (opposite v,-r)) := by
  have hv : r • v.val ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp [norm_smul,hr.ne']
  have ho : unitDir (-(r • v.val)) (neg_ne_zero.mpr hv) = opposite v := by
    ext1
    simp [unitDir,norm_smul,abs_of_pos hr,opposite,inv_smul_smul₀ hr.ne']
  have hx : r ^ (1 - (n : ℝ)) = (r ^ (n-1))⁻¹ := by
    have hn : 1 ≤ n := le_trans (by decide) w.property.1
    rw [← Real.rpow_natCast,← Real.rpow_neg hr.le,Nat.cast_sub hn,Nat.cast_one,neg_sub]
  simp only [amp,dite_eq_left hv,ho,unit_of_dir v r hr hv,radial,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,abs_of_pos he,mem_sphere_zero_iff_norm.mp v.property,
    mul_one,hx,lineTerm,opposite,dot,real_inner_smul_right,inner_neg_right,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv,Complex.real_smul,
    mul_neg,h.2.2.2,neg_mul,neg_neg]
  have hne : ((r ^ (n-1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero (n-1) hr.ne'
  field_simp [hne]

private lemma offset_eq (w : RadonWeight n) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε)
    (q : E n × E n) : offset w χ ε q =
    (2 * (Real.pi : ℂ))⁻¹ * ∫ p, lineTerm w χ ε q p ∂(surfaceMeasure n).prod volume := by
  have hn := w.property.1
  let : NeZero n := ⟨by omega⟩
  let := (PolarVolume.sphere n).1
  rw [integral_prod _ (line_int w h he q)]
  simp only [offset,lineTerm,integral_const_mul]

theorem polar : Expected.polar := by
  intro n w χ h ε he
  have hn := w.property.1
  let : NeZero n := ⟨by omega⟩
  funext q
  rw [offset_eq w h he,cutoffKernel,inverseFourier,polar_integral]
  have e := fun p : Direction n × half => polar_point w h he q p.1 p.2.val p.2.property
  simp_rw [e]
  rw [integral_const_mul,split_signed _ (line_int w h he q)]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show (2 * (Real.pi : ℂ)) ^ n = (2 * (Real.pi : ℂ)) ^ (n-1) *
    (2 * (Real.pi : ℂ)) from by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

section Families
variable {X Y V B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {i : Y → V} {F : X → Y → B}

private def Family (i : Y → V) (F : X → Y → B) : Prop :=
  ∀ x y, ∃ G : X × V → B, ContDiffAt ℝ ∞ G (x,i y) ∧
    ∀ᶠ p : X × Y in 𝓝 (x,y), F p.1 p.2 = G (p.1,i p.2)

private def dX (F : X → Y → B) (x : X) (y : Y) := fderiv ℝ (fun z => F z y) x

omit [FiniteDimensional ℝ X] [CompleteSpace B] in
private lemma Family.cont (h : Family i F) (hi : Continuous i) :
    Continuous (Function.uncurry F) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,y⟩
  obtain ⟨G,hG,e⟩ := h x y
  exact (hG.continuousAt.comp (f := fun p : X × Y => (p.1,i p.2)) (continuous_fst.prodMk (hi.comp continuous_snd)).continuousAt).congr
    (EventuallyEq.symm (show Function.uncurry F =ᶠ[𝓝 (x,y)] G ∘ (fun p : X × Y => (p.1,i p.2)) from e))

omit [FiniteDimensional ℝ X] [CompleteSpace B] in
private lemma Family.diff (h : Family i F) (x : X) (y : Y) :
    HasFDerivAt (fun z => F z y) (dX F x y) x := by
  obtain ⟨G,hG,e⟩ := h x y
  have t : Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply DifferentiableAt.hasFDerivAt
  exact ((hG.comp (f := fun z => (z,i y)) x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)).congr_of_eventuallyEq (t.eventually e)

omit [FiniteDimensional ℝ X] [CompleteSpace B] in
private lemma Family.der (h : Family i F) : Family i (dX F) := by
  intro x y
  obtain ⟨G,hG,e⟩ := h x y
  refine ⟨fun p => fderiv ℝ (fun z => G (z,p.2)) p.1, ?_, ?_⟩
  · apply ContDiffAt.fderiv (f := fun p : X × V => fun z => G (z,p.2))
      (g := Prod.fst) _ contDiffAt_fst (n := ∞) (by simp)
    exact hG.comp (f := fun p : (X × V) × X => (p.2,p.1.2)) ((x,i y),x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  filter_upwards [eventually_eventually_nhds.mpr e] with p hp
  have t : Tendsto (fun z => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact Filter.EventuallyEq.fderiv_eq (t.eventually hp)

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ] {S : Set Y}

private lemma Family.integrate (h : Family i F) (hi : Continuous i) (hs : IsCompact S)
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] (m : ℕ) :
    ContDiff ℝ m (fun x => ∫ y in S, F x y ∂μ) := by
  induction m generalizing B with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_parametric_integral_of_continuous (h.cont hi) hs
  | succ m ih =>
    have hc := h.der.cont hi
    have hd (x : X) : HasFDerivAt (fun z => ∫ y in S, F z y ∂μ)
        (∫ y in S, dX F x y ∂μ) x := by
      obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod hs).exists_bound_of_continuousOn
        hc.continuousOn
      have hu (z : X) : Continuous (F z) :=
        (h.cont hi).comp (continuous_const.prodMk continuous_id)
      have hv : Continuous (dX F x) := hc.comp (continuous_const.prodMk continuous_id)
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := dX F)
        (bound := fun _ => M) (closedBall_mem_nhds x one_pos)
        (Eventually.of_forall fun z => (hu z).aestronglyMeasurable)
        ((hu x).continuousOn.integrableOn_compact hs) hv.aestronglyMeasurable
        _ (integrableOn_const hs.measure_lt_top.ne)
        (Eventually.of_forall fun y z _ => h.diff z y)
      filter_upwards [ae_restrict_mem hs.measurableSet] with y hy z hz
      exact hM (z,y) ⟨hz,hy⟩
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun z => ∫ y in S, F z y ∂μ) = _ from funext fun x => (hd x).fderiv]
    exact ih h.der
end Families

private lemma smooth_offset (w : RadonWeight n) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε) :
    ContDiff ℝ ∞ (offset w χ ε) := by
  have hn := w.property.1
  let : NeZero n := ⟨by omega⟩
  let := (PolarVolume.sphere n).1
  let i (p : Direction n × ℝ) := (p.1.val,p.2)
  have hi : Continuous i := by unfold i; fun_prop
  have hf : Family i (lineTerm w χ ε) := by
    rintro ⟨x,z⟩ ⟨v,t⟩
    obtain ⟨F,hF,hE⟩ := factor_ext w (x,z,v.val) (fun p => p.2.2)
      contDiffAt_snd.snd v rfl
    let a (p : (E n × E n) × E n × ℝ) := (p.1.1,p.1.2,p.2.1)
    refine ⟨fun p => F (a p) * (Complex.exp
      (Complex.I * (dot (p.1.1 - p.1.2) p.2.1 : ℂ) * p.2.2) * χ (ε*p.2.2)), ?_, ?_⟩
    · apply ContDiffAt.mul (hF.comp (f := a) _ (by unfold a; fun_prop))
      have hc := h.1
      unfold dot
      apply ContDiffAt.mul _ (hc.contDiffAt.comp _ (f := fun p : (E n × E n) × E n × ℝ => ε * p.2.2) (by fun_prop))
      apply ContDiffAt.cexp
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (f := fun p : (E n × E n) × E n × ℝ => inner ℝ (p.1.1 - p.1.2) p.2.1)
        ((contDiffAt_fst.fst.sub contDiffAt_fst.snd).inner ℝ contDiffAt_snd.fst))).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (f := fun p : (E n × E n) × E n × ℝ => p.2.2) contDiffAt_snd.snd)
    have ht : Continuous (fun p : (E n × E n) × Direction n × ℝ =>
        (p.1.1,p.1.2,p.2.1.val)) := by fun_prop
    filter_upwards [(ht.continuousAt (x := ((x,z),v,t))).eventually hE] with p hp
    exact congrArg (fun c => c * (Complex.exp
      (Complex.I * (dot (p.1.1 - p.1.2) p.2.1.val : ℂ) * p.2.2) * χ (ε*p.2.2)))
        (hp p.2.1 rfl).symm
  have ht : HasCompactSupport (fun t => χ (ε*t)) :=
    h.2.1.comp_homeomorph (Homeomorph.mulLeft₀ ε he.ne')
  let S := (univ : Set (Direction n)) ×ˢ tsupport (fun t => χ (ε*t))
  have hs : IsCompact S := isCompact_univ.prod ht.isCompact
  have eq : offset w χ ε = fun q => (2 * (Real.pi : ℂ))⁻¹ *
      ∫ p in S, lineTerm w χ ε q p ∂(surfaceMeasure n).prod volume := by
    funext q
    rw [offset_eq w h he, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro p hp
    have hz : χ (ε*p.2) = 0 := by
      by_contra h'
      exact hp ⟨mem_univ _,subset_tsupport _ h'⟩
    simp [lineTerm,hz]
  rw [eq]
  exact contDiff_const.mul (contDiff_infty.mpr (hf.integrate hi hs _))

theorem low : Expected.low := fun w _ h => smooth_offset w h one_pos

open scoped FourierTransform

private def deltaCut (χ : ℝ → ℂ) (ε u : ℝ) :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * (u : ℂ) * t) * χ (ε*t)

private lemma mass {χ} (h : EvenCut χ) :
    Integrable (𝓕⁻ χ) ∧ (∫ t, 𝓕⁻ χ t) = 1 ∧ Continuous (𝓕⁻ χ) := by
  let f := h.2.1.toSchwartzMap h.1
  have ef : 𝓕⁻ χ = ⇑(𝓕⁻ f : SchwartzMap ℝ ℂ) := (SchwartzMap.fourierInv_coe f).symm
  rw [ef]
  refine ⟨(𝓕⁻ f : SchwartzMap ℝ ℂ).integrable,?_,(𝓕⁻ f : SchwartzMap ℝ ℂ).continuous⟩
  have e := congrArg (fun g : SchwartzMap ℝ ℂ => g 0)
    (show (𝓕 (𝓕⁻ f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) = f from FourierTransform.fourier_fourierInv_eq f)
  change (𝓕 (𝓕⁻ f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) 0 = χ 0 at e
  rw [SchwartzMap.fourier_coe,Real.fourier_eq', h.2.2.1.self_of_nhds] at e
  simpa using e

private lemma dilate_delta {χ : ℝ → ℂ} {ε : ℝ} (he : 0 < ε) (a : ℝ) (g : ℝ → ℂ) :
    (∫ s, deltaCut χ ε (a-s) * g s) =
    ∫ u, 𝓕⁻ χ u * g (a - 2*Real.pi*ε*u) := by
  let b := 2*Real.pi*ε
  have hb : 0 < b := by unfold b; positivity
  have t := Measure.integral_comp_mul_left (fun u => deltaCut χ ε (a-(a-u)) * g (a-u)) b
  rw [integral_sub_left_eq_self (fun s => deltaCut χ ε (a-s) * g s) volume a] at t
  rw [abs_of_pos (inv_pos.mpr hb)] at t
  rw [← smul_inv_smul₀ hb.ne' (∫ s, deltaCut χ ε (a-s) * g s),← t,← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [sub_sub_cancel,← smul_mul_assoc]
  congr 1
  rw [deltaCut, Real.fourierInv_eq']
  have e := Measure.integral_comp_mul_left
    (fun v => Complex.exp ((↑(2*Real.pi*inner ℝ v u) * Complex.I)) • χ v) ε
  rw [abs_of_pos (inv_pos.mpr he)] at e
  have e' : (∫ t : ℝ, Complex.exp (Complex.I * (↑(b*u) : ℂ) * t) * χ (ε*t)) =
      ε⁻¹ • ∫ v : ℝ, Complex.exp ((↑(2*Real.pi*inner ℝ v u) * Complex.I)) • χ v := by
    rw [← e]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Real.inner_apply,smul_eq_mul,b,Complex.ofReal_mul]
    congr 2
    ring
  rw [e',Complex.real_smul,Complex.real_smul]
  unfold b
  push_cast
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hε := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  simp only [mul_right_comm (2 * (Real.pi : ℂ)) _ Complex.I]


private lemma delta_cont {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε) :
    Continuous (deltaCut χ ε) := by
  have ht : HasCompactSupport (fun t => χ (ε*t)) :=
    h.2.1.comp_homeomorph (Homeomorph.mulLeft₀ ε he.ne')
  let f (u t : ℝ) := Complex.exp (Complex.I * (u : ℂ) * t) * χ (ε*t)
  have hc : Continuous (Function.uncurry f) := by
    have := h.1.continuous
    unfold Function.uncurry f
    fun_prop
  have eq (u : ℝ) : deltaCut χ ε u = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t in tsupport (fun t => χ (ε*t)), f u t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    intro t ht'
    simp [f,show χ (ε*t) = 0 from not_not.mp (fun h' => ht' (subset_tsupport _ h'))]
  rw [funext eq]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous hc ht.isCompact)

open private C05_01.splitNorm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01
open private WeightedAdjoint.frame from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightedAdjoint

private def sectionInt (v : Direction n) (g : E n → ℂ) (s : ℝ) :=
  ∫ y : perp v, g (s • v.val + y.val)

private lemma sections (v c : Direction n) {g : E n → ℂ} (hg : Continuous g)
    {R M : ℝ} (hz : ∀ z, R < ‖z‖ → g z = 0) (hb : ∀ z, ‖g z‖ ≤ M) :
    Continuous (sectionInt v g) ∧ ∀ s, ‖sectionInt v g s‖ ≤
      volume.real (closedBall (0 : perp c) R) * M := by
  let f (s : ℝ) (y : perp c) := g (s • v.val + (WeightedAdjoint.frame c v y).val)
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  have eq (s : ℝ) : sectionInt v g s = ∫ y in closedBall (0 : perp c) R, f s y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact ((OrthogonalCoordinates.integrals v (WeightedAdjoint.frame c v)).1
        (fun y => g (s • v.val + y.val))).symm
    intro y hy
    rw [mem_closedBall_zero_iff,not_le] at hy
    have h := (le_max_right _ _).trans (C05_01.splitNorm v s (WeightedAdjoint.frame c v y))
    rw [LinearIsometryEquiv.norm_map] at h
    exact hz _ (hy.trans_le h)
  rw [funext eq]
  refine ⟨continuous_parametric_integral_of_continuous hc (isCompact_closedBall _ _),fun s => ?_⟩
  rw [mul_comm _ M]
  exact norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f s) (isCompact_closedBall (0 : perp c) R).measure_lt_top
    (fun y _ => hb _)

private lemma slice_change (v : Direction n) (x : E n) {g : E n → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε) :
    (∫ z, deltaCut χ ε (dot (x-z) v.val) * g z) =
    ∫ u, 𝓕⁻ χ u * sectionInt v g (dot x v.val - 2*Real.pi*ε*u) := by
  let f (z : E n) := deltaCut χ ε (dot (x-z) v.val) * g z
  have hc : Continuous f := ((delta_cont h he).comp
    (f := fun z => dot (x-z) v.val) (by unfold dot; fun_prop)).mul hg
  have hi : Integrable f := hc.integrable_of_hasCompactSupport (hs.mul_left)
  have hm : MeasurePreserving (fun p : ℝ × perp v => p.1 • v.val + p.2.val)
      (volume.prod volume) volume := (FiberVolume.directionSplit v).1
  have hi' := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have e := integral_map (μ := volume.prod volume) hm.measurable.aemeasurable (f := f) hc.aestronglyMeasurable
  rw [hm.map_eq] at e
  refine e.trans ((integral_prod _ hi').trans ?_)
  rw [← dilate_delta he]
  apply integral_congr_ae
  filter_upwards with s
  rw [sectionInt,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_def,f,dot,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,real_inner_comm v.val y.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,one_pow,mul_one,add_zero]

private lemma approx {χ} (h : EvenCut χ) (a : ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) {M : ℝ} (hb : ∀ t, ‖g t‖ ≤ M) :
    let F := fun ε : ℝ => ∫ u, 𝓕⁻ χ u * g (a - 2*Real.pi*ε*u)
    Tendsto F (𝓝[>] 0) (𝓝 (g a)) ∧ ∀ ε, ‖F ε‖ ≤ ∫ u, ‖𝓕⁻ χ u‖ * M := by
  obtain ⟨hi,he,hc⟩ := mass h
  have b (ε u : ℝ) : ‖𝓕⁻ χ u * g (a - 2*Real.pi*ε*u)‖ ≤ ‖𝓕⁻ χ u‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  refine ⟨?_,fun ε => norm_integral_le_of_norm_le (hi.norm.mul_const M)
    (Eventually.of_forall (b ε))⟩
  have eq : g a = ∫ u, 𝓕⁻ χ u * g a := by rw [integral_mul_const,he,one_mul]
  conv_rhs => rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖𝓕⁻ χ u‖ * M)
    (Eventually.of_forall fun ε => (show Continuous (fun u =>
      𝓕⁻ χ u * g (a - 2*Real.pi*ε*u)) by fun_prop).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall (b ε)) (hi.norm.mul_const M)
  filter_upwards with u
  have ht : Continuous (fun ε : ℝ => 𝓕⁻ χ u * g (a - 2*Real.pi*ε*u)) := by fun_prop
  simpa [ContinuousWithinAt] using (ht.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)

private def testFactor (w : RadonWeight n) (φ : KernelTest (whole n))
    (x : E n) (v : Direction n) (z : E n) := factor w x z v * φ (x,z)

private lemma test_cont [IsFiniteMeasure (surfaceMeasure n)] (w : RadonWeight n)
    (φ : KernelTest (whole n)) :
    Continuous (fun p : E n × Direction n × E n => testFactor w φ p.1 p.2.1 p.2.2) := by
  have hw := WeightedAdjoint.weight_cont w
  have hc := φ.contDiff.continuous
  unfold testFactor factor dot
  refine Continuous.mul (Continuous.mul (Complex.continuous_conj.comp ?_) ?_) (by fun_prop)
  · exact hw.comp (f := fun p : E n × Direction n × E n =>
      ((p.2.1,inner ℝ p.1 p.2.1.val),p.1)) (by fun_prop)
  exact hw.comp (f := fun p : E n × Direction n × E n =>
    ((p.2.1,inner ℝ p.1 p.2.1.val),p.2.2)) (by fun_prop)

private lemma test_bounds [IsFiniteMeasure (surfaceMeasure n)] (w : RadonWeight n)
    (φ : KernelTest (whole n)) :
    ∃ R M : ℝ, (∀ x v z, ‖testFactor w φ x v z‖ ≤ M) ∧
      ∀ x v z, R < ‖x‖ ∨ R < ‖z‖ → testFactor w φ x v z = 0 := by
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hz (x v z) (hh : R < ‖x‖ ∨ R < ‖z‖) : testFactor w φ x v z = 0 := by
    have he : φ (x,z) = 0 := by
      by_contra hn
      have hb := mem_closedBall_zero_iff.mp (hR (subset_tsupport φ hn))
      rw [Prod.norm_def,max_le_iff] at hb
      exact hh.elim (not_lt_of_ge hb.1) (not_lt_of_ge hb.2)
    simp [testFactor,he]
  let K := closedBall (0 : E n) R
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := (hk.prod (isCompact_univ.prod hk)).exists_bound_of_continuousOn
    (test_cont w φ).continuousOn
  refine ⟨R,max M 0,fun x v z => ?_,hz⟩
  by_cases hh : R < ‖x‖ ∨ R < ‖z‖
  · rw [hz _ _ _ hh,norm_zero]; exact le_max_right _ _
  push Not at hh
  exact (hM (x,v,z) ⟨mem_closedBall_zero_iff.mpr hh.1,mem_univ _,
    mem_closedBall_zero_iff.mpr hh.2⟩).trans (le_max_left _ _)

private def tested (w : RadonWeight n) (φ : KernelTest (whole n)) (χ : ℝ → ℂ)
    (ε : ℝ) (x : E n) (v : Direction n) :=
  ∫ z, deltaCut χ ε (dot (x-z) v.val) * testFactor w φ x v z

private lemma pair_int {f : E n × E n → ℂ} (hf : Continuous f)
    (φ : KernelTest (whole n)) :
    Integrable (fun q => f q * φ q) (volume.prod volume) :=
  (hf.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

private lemma tested_eq [IsFiniteMeasure (surfaceMeasure n)] (w : RadonWeight n)
    (φ : KernelTest (whole n)) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε) :
    kernelPairing (offset w χ ε) φ =
      ∫ x, ∫ v, tested w φ χ ε x v ∂surfaceMeasure n := by
  rw [kernelPairing,euclideanVolume,integral_prod _ (pair_int (smooth_offset w h he).continuous φ)]
  apply integral_congr_ae
  filter_upwards with x
  let f (v : Direction n) (z : E n) :=
    deltaCut χ ε (dot (x-z) v.val) * testFactor w φ x v z
  have hc : Continuous (Function.uncurry f) :=
    ((delta_cont h he).comp (f := fun p : Direction n × E n => dot (x-p.2) p.1.val)
      (by unfold dot; fun_prop)).mul ((test_cont w φ).comp
        (continuous_const.prodMk continuous_id))
  obtain ⟨R,_,_,hz⟩ := test_bounds w φ
  have hs : HasCompactSupport (Function.uncurry f) := by
    apply HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0 : E n) R))
    rintro ⟨v,z⟩ hp
    have h' : R < ‖z‖ := lt_of_not_ge fun hy => hp ⟨mem_univ _,mem_closedBall_zero_iff.mpr hy⟩
    simp [Function.uncurry,f,hz x v z (.inr h')]
  have hi : Integrable (Function.uncurry f) ((surfaceMeasure n).prod volume) :=
    hc.integrable_of_hasCompactSupport hs
  refine Eq.trans ?_ (integral_integral_swap hi).symm
  apply integral_congr_ae
  filter_upwards with z
  rw [offset,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  unfold f deltaCut testFactor
  ring

private lemma tested_meas [IsFiniteMeasure (surfaceMeasure n)] (w : RadonWeight n)
    (φ : KernelTest (whole n)) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε) :
    StronglyMeasurable (Function.uncurry (tested w φ χ ε)) := by
  let F (p : (E n × Direction n) × E n) :=
    deltaCut χ ε (dot (p.1.1-p.2) p.1.2.val) * testFactor w φ p.1.1 p.1.2 p.2
  have hc : Continuous F :=
    ((delta_cont h he).comp (f := fun p : (E n × Direction n) × E n =>
      dot (p.1.1-p.2) p.1.2.val) (by unfold dot; fun_prop)).mul
      ((test_cont w φ).comp (f := fun p : (E n × Direction n) × E n =>
        (p.1.1,p.1.2,p.2)) (by fun_prop))
  exact hc.stronglyMeasurable.integral_prod_right

theorem delta : Expected.delta := by
  intro n w χ h φ
  have hn := w.property.1
  have : NeZero n := ⟨by omega⟩
  have := (PolarVolume.sphere n).1
  obtain ⟨c,_⟩ := nonempty_of_measure_ne_zero (ne_of_gt (PolarVolume.sphere n).2.2)
  obtain ⟨R,M,hb,hz⟩ := test_bounds w φ
  let B := volume.real (closedBall (0 : perp c) R) * M
  let C := ∫ u, ‖𝓕⁻ χ u‖ * B
  have aux (x : E n) (v : Direction n) :
      Tendsto (fun ε => tested w φ χ ε x v) (𝓝[>] 0)
        (𝓝 (sectionInt v (testFactor w φ x v) (dot x v.val))) ∧
      ∀ ε, 0 < ε → ‖tested w φ χ ε x v‖ ≤ C := by
    have hg : Continuous (testFactor w φ x v) :=
      (test_cont w φ).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hs : HasCompactSupport (testFactor w φ x v) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E n) R)
        (fun z hy => hz _ _ _ (.inr (lt_of_not_ge fun hh => hy (mem_closedBall_zero_iff.mpr hh))))
    obtain ⟨hc,hm⟩ := sections v c hg (fun z ht => hz _ _ _ (.inr ht)) (hb x v)
    have ha := approx h (dot x v.val) hc hm
    refine ⟨ha.1.congr' ?_,fun ε he => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact (slice_change v x hg hs h he).symm
    rw [tested,slice_change v x hg hs h he]
    exact ha.2 ε
  have innerLim (x : E n) :
      Tendsto (fun ε => ∫ v, tested w φ χ ε x v ∂surfaceMeasure n) (𝓝[>] 0)
        (𝓝 (WeightedAdjoint.slice w φ x)) := by
    have eq : WeightedAdjoint.slice w φ x =
        ∫ v : Direction n, sectionInt v (testFactor w φ x v) (dot x v.val) ∂surfaceMeasure n := by
      unfold WeightedAdjoint.slice WeightedAdjoint.back
      apply integral_congr_ae
      filter_upwards with v
      simp only [Function.uncurry,weightedRadon,AN16.R,sectionInt,testFactor,factor,subspaceVolume,
        mul_assoc,integral_const_mul]
    rw [eq]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C) _ _
      (integrable_const _) (Eventually.of_forall fun v => (aux x v).1)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact ((tested_meas w φ h he).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact Eventually.of_forall fun v => (aux x v).2 _ he
  let A := closedBall (0 : E n) R
  let D := ∫ _v : Direction n, C ∂surfaceMeasure n
  have hi : Integrable (A.indicator (fun _ => D)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hm : Tendsto (fun ε => ∫ x, ∫ v, tested w φ χ ε x v ∂surfaceMeasure n)
      (𝓝[>] 0) (𝓝 (normalPair w φ)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
      (Eventually.of_forall innerLim)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact ((tested_meas w φ h he).integral_prod_right (ν := surfaceMeasure n)).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with ε he
    filter_upwards with x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact norm_integral_le_of_norm_le (integrable_const C)
        (Eventually.of_forall fun v => (aux x v).2 _ he)
    have hx' : R < ‖x‖ := lt_of_not_ge fun hh => hx (mem_closedBall_zero_iff.mpr hh)
    simp [indicator_of_notMem hx,tested,hz x _ _ (.inl hx')]
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (tested_eq w φ h he).symm

private lemma cutoff_nested {χ} (h : EvenCut χ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t, χ t * χ (ε*t) = χ t := by
  obtain ⟨R,hR⟩ := h.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp h.2.2.1
  have ht : Tendsto (fun ε : ℝ => ‖ε‖ * R) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => ‖ε‖ * R) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with ε he t
  by_cases hz : χ t = 0
  · simp [hz]
  have hb := mem_closedBall_zero_iff.mp (hR (subset_tsupport χ hz))
  have ho : χ (ε*t) = 1 := hδ (by
    rw [mem_ball_zero_iff,norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) he)
  rw [ho,mul_one]

private lemma split_point (w : RadonWeight n) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε)
    (hn : ∀ t, χ t * χ (ε*t) = χ t) (q : E n × E n) (v : Direction n) (r : ℝ) (hr : 0 < r) :
    (r ^ (n-1)) • (Complex.exp (Complex.I * (dot (q.1-q.2) (r • v.val) : ℂ)) *
       (high w χ (q.1,q.2,r • v.val) * radial χ (ε • (r • v.val)))) =
    (2 * (Real.pi : ℂ)) ^ (n-1) *
      ((lineTerm w χ ε q - lineTerm w χ 1 q) (v,r) +
       (lineTerm w χ ε q - lineTerm w χ 1 q) (opposite v,-r)) := by
  simp only [Pi.sub_apply]
  rw [sub_add_sub_comm,mul_sub,← polar_point w h he q v r hr,
    ← polar_point w h one_pos q v r hr,← smul_sub,← mul_sub]
  have ht (ξ : E n) : radial χ ξ * radial χ (ε • ξ) = radial χ ξ := by
    simpa [radial,norm_smul,abs_of_pos he] using hn ‖ξ‖
  rw [one_smul,high,sub_mul,one_mul,sub_mul,mul_right_comm (radial χ _) _ (radial χ _),
    ht,mul_comm (radial χ _)]

private lemma split_kernel (w : RadonWeight n) {χ} (h : EvenCut χ) {ε : ℝ} (he : 0 < ε)
    (ht : ∀ t, χ t * χ (ε*t) = χ t) (q : E n × E n) :
    cutoffKernel (high w χ) (radial χ) ε q = offset w χ ε q - offset w χ 1 q := by
  have hn := w.property.1
  let : NeZero n := ⟨by omega⟩
  rw [offset_eq w h he,offset_eq w h one_pos,cutoffKernel,inverseFourier,polar_integral]
  have e := fun p : Direction n × half => split_point w h he ht q p.1 p.2.val p.2.property
  simp_rw [e]
  have h1 := line_int w h he q
  have h2 := line_int w h one_pos q
  rw [integral_const_mul,split_signed _ (h1.sub h2)]
  simp only [Pi.sub_apply,integral_sub h1 h2]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show (2 * (Real.pi : ℂ)) ^ n = (2 * (Real.pi : ℂ)) ^ (n-1) *
    (2 * (Real.pi : ℂ)) from by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

theorem result : Expected.result := by
  intro n w χ h
  obtain ⟨K,hK,_⟩ := KernelLimit.distributionLimit (U := whole n) (estimates w h)
  refine ⟨K,hK,fun φ => ?_⟩
  have hk := hK _ (cutoff.2 h) φ
  have hd := (delta w h φ).sub (tendsto_const_nhds (x := kernelPairing (offset w χ 1) φ))
  have heq : (fun ε => kernelPairing (cutoffKernel (high w χ) (radial χ) ε) φ) =ᶠ[𝓝[>] 0]
      (fun ε => kernelPairing (offset w χ ε) φ - kernelPairing (offset w χ 1) φ) := by
    filter_upwards [self_mem_nhdsWithin,cutoff_nested h] with ε he ht
    have hi := pair_int (smooth_offset w h he).continuous φ
    have hj := pair_int (low w h).continuous φ
    simp only [kernelPairing,euclideanVolume,split_kernel w h he ht,sub_mul]
    exact integral_sub hi hj
  exact (sub_eq_iff_eq_add'.mp (tendsto_nhds_unique hd (hk.congr' heq)))

end JointExpansions.AN16.WeightedAmplitude
