import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LineAdjoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PolarVolume
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section
open MeasureTheory Set JointExpansions.AN16 Filter Topology
open scoped ENNReal ContDiff ComplexConjugate
namespace JointExpansions.AN19.LineAdjoint
variable {n : ℕ}

theorem support : Expected.support := by
  intro n _ w
  refine ⟨_, w.compact.isCompact.image (continuous_fst), ?_⟩
  intro x v t h
  have h₁ : w.eval x v ≠ 0 := by
    intro e
    simp [amplitude, e] at h
  have h₂ : w.eval (x + t • v.val) v ≠ 0 := by
    intro e
    simp [amplitude, e] at h
  exact ⟨⟨(x,v), subset_closure h₁, rfl⟩, ⟨(_,v), subset_closure h₂, rfl⟩⟩

theorem smooth : Expected.smooth := by
  intro n _ w a ha hz
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have h : Tendsto (fun q : E n × E n => ‖q.2‖) (𝓝 p) (𝓝 0) := by
      simpa [ContinuousAt,hp] using (continuous_snd.norm.continuousAt (x := p))
    filter_upwards [h.eventually hz, (show Tendsto (fun q : E n × E n => -‖q.2‖)
      (𝓝 p) (𝓝 0) by simpa using h.neg).eventually hz] with q h1 h2
    simp [kernel, h1, h2]
  have hr : ContDiffAt ℝ ∞ (fun q : E n × E n => ‖q.2‖) p :=
    contDiffAt_snd.norm ℝ hp
  have hn := norm_ne_zero_iff.mpr hp
  have hu := (hr.inv hn).smul contDiffAt_snd
  have hne : ‖p.2‖⁻¹ • p.2 ≠ 0 := smul_ne_zero (inv_ne_zero hn) hp
  have hw (b : E n × E n → E n) (hb : ContDiffAt ℝ ∞ b p)
      (c : E n × E n → E n) (hc : ContDiffAt ℝ ∞ c p) (h : c p ≠ 0) :
      ContDiffAt ℝ ∞ (fun q => w.W (b q,c q)) p :=
    (w.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds h)).comp p
      (hb.prodMk hc)
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold kernel
  apply ContDiffAt.mul
  · apply ContDiffAt.inv
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hr).pow _
    · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn)
  exact (((ha.contDiffAt.comp p hr).mul
    (hc.contDiffAt.comp p (hw _ contDiffAt_fst _ hu hne))).mul
    (hw _ (contDiffAt_fst.add contDiffAt_snd) _ hu hne)).add
    (((ha.contDiffAt.comp p hr.neg).mul
    (hc.contDiffAt.comp p (hw _ contDiffAt_fst _ hu.neg (neg_ne_zero.mpr hne)))).mul
    (hw _ (contDiffAt_fst.add contDiffAt_snd) _ hu.neg (neg_ne_zero.mpr hne)))

local instance [NeZero n] : IsFiniteMeasure (surfaceMeasure n) := (PolarVolume.sphere n).1

private theorem polarIntegral [NeZero n] (K : E n → ℂ) (hK : Integrable K) :
    (∫ z, K z) = ∫ v : Direction n, ∫ r in Ioi (0 : ℝ),
      (r ^ (n-1)) • K (r • v.val) ∂volume ∂surfaceMeasure n := by
  let F := fun p : Direction n × Ioi (0 : ℝ) => K (p.2.val • p.1.val)
  have he : F ∘ (homeomorphUnitSphereProd (E n)) =
      fun p : ({0}ᶜ : Set (E n)) => K p.val := by
    funext p
    exact congrArg (fun q : ({0}ᶜ : Set (E n)) => K q.val)
      ((homeomorphUnitSphereProd (E n)).symm_apply_apply p)
  have h := (PolarVolume.polar n).integrable_comp_emb (g := F)
    (Homeomorph.measurableEmbedding _)
  rw [he] at h
  have hi : IntegrableOn K ({0}ᶜ : Set (E n)) := hK.integrableOn
  rw [integrableOn_iff_comap_subtypeVal (by measurability)] at hi
  have hF := h.mp hi
  have e := (PolarVolume.polar n).integral_comp (Homeomorph.measurableEmbedding _) F
  simp only [Function.comp_def] at he
  unfold euclideanVolume at e
  rw [he, integral_subtype_comap (measurableSet_singleton _).compl K,
    restrict_compl_singleton, integral_prod F hF] at e
  refine e.trans ?_
  apply integral_congr_ae
  filter_upwards with v
  simp only [Measure.volumeIoiPow, ENNReal.ofReal, F]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ (n-1)) • K (a • v.val)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hx).le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private def opp (v : Direction n) : Direction n := ⟨-v.val, by simp⟩

private theorem splitTime [NeZero n] (G : Direction n × ℝ → ℂ)
    (hg : Integrable G ((surfaceMeasure n).prod volume)) :
    (∫ v, ∫ t, G (v,t) ∂volume ∂surfaceMeasure n) =
    ∫ v, ∫ t in Ioi (0 : ℝ), G (v,t) + G (opp v,-t) ∂volume ∂surfaceMeasure n := by
  have ho : MeasurePreserving opp (surfaceMeasure n) (surfaceMeasure n) :=
    PolarVolume.invariant n (LinearIsometryEquiv.neg ℝ)
  have hp := ho.prod ((volume : Measure ℝ).measurePreserving_neg)
  have hg' := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
  have hi := hg.integral_prod_left
  have h1 := hg.restrict (s := univ ×ˢ Ioi (0 : ℝ))
  have h2 := hg'.restrict (s := univ ×ˢ Ioi (0 : ℝ))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h1 h2
  refine Eq.trans ?_ (integral_integral_add h1 h2).symm
  let H := fun v : Direction n => ∫ t in Iic (0 : ℝ), G (v,t)
  have h3 := hg.restrict (s := univ ×ˢ Iic (0 : ℝ))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h3
  have hH : Integrable H (surfaceMeasure n) := h3.integral_prod_left
  have he : (∫ v, H (opp v) ∂surfaceMeasure n) = ∫ v, H v ∂surfaceMeasure n := by
    exact (integral_map ho.measurable.aemeasurable
      (f := H) (by rw [ho.map_eq]; exact hH.aestronglyMeasurable)).symm.trans (by rw [ho.map_eq])
  simp only [Function.comp_apply, Prod.map_apply]
  have hn (v : Direction n) := integral_comp_neg_Ioi 0 (fun t => G (opp v,t))
  simp only [neg_zero] at hn
  simp_rw [hn]
  rw [show (∫ v, ∫ t in Iic (0 : ℝ), G (opp v,t) ∂volume ∂surfaceMeasure n) =
      ∫ v, H v ∂surfaceMeasure n from he, ← integral_add h1.integral_prod_left hH]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with v hv
  simpa [H, compl_Ioi] using (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hv).symm

theorem continuousWeight (w : Weight n) :
    Continuous (fun p : E n × Direction n => w.eval p.1 p.2) := by
  apply w.smooth.continuousOn.comp_continuous
    (f := fun p : E n × Direction n => (p.1,p.2.val)) (by fun_prop)
  intro p
  exact ne_zero_of_mem_unit_sphere p.2

theorem substitution : Expected.substitution := by
  intro n hn w a ha hz f hf x
  let : NeZero n := ⟨by omega⟩
  let G := fun p : Direction n × ℝ =>
    a p.2 * amplitude w x p.1 p.2 * f (x + p.2 • p.1.val)
  let K := fun z : E n => kernel w a (x,z) * f (x+z)
  have he (v : Direction n) (r : ℝ) (hr : 0 < r) :
      G (v,r) + G (opp v,-r) = r ^ (n-1) • K (r • v.val) := by
    have h : ‖r • v.val‖ = r := by rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mem_sphere_zero_iff_norm.mp v.property, mul_one]
    simp only [G, amplitude, opp, Weight.eval, K, kernel, h, inv_smul_smul₀ hr.ne',
      neg_smul, smul_neg, neg_neg, Complex.real_smul, Complex.ofReal_pow]
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  obtain ⟨S,hS,hs⟩ := support hn w
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (continuous_id.sub (continuous_const (y := x))).continuousOn
  have hb (v : Direction n) (t : ℝ) (ht : G (v,t) ≠ 0) : ‖t‖ ≤ C := by
    have h := hC _ (hs x v t (by intro e; simp [G,e] at ht)).2
    simpa [norm_smul,mem_sphere_zero_iff_norm.mp v.property] using h
  have hg : Integrable G ((surfaceMeasure n).prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hw := continuousWeight w
      unfold G amplitude
      have h1 := hw.comp (show Continuous (fun p : Direction n × ℝ => (x,p.1)) by fun_prop)
      have h2 := hw.comp (show Continuous (fun p : Direction n × ℝ =>
        (x + p.2 • p.1.val,p.1)) by fun_prop)
      exact (ha.continuous.comp continuous_snd |>.mul
        ((Complex.continuous_conj.comp h1).mul h2)).mul (hf.comp (by fun_prop))
    · apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) C))
      exact fun p hp => ⟨mem_univ _, by simpa using hb p.1 p.2 hp⟩
  have hk : Integrable K := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((smooth hn w a ha hz).continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hf.comp (continuous_const.add continuous_id))
    · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (max C 0))
      intro z h
      simp only [Metric.mem_closedBall,dist_zero_right]
      by_cases h0 : z = 0
      · simp [h0]
      have hr := norm_pos_iff.mpr h0
      let v : Direction n := ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hr.ne']⟩
      have e := he v ‖z‖ hr
      rw [show ‖z‖ • v.val = z from smul_inv_smul₀ hr.ne' z] at e
      by_contra! hl
      have h1 : G (v,‖z‖) = 0 := by
        by_contra h'
        exact (not_le.mpr hl) (le_max_of_le_left (by simpa using hb _ _ h'))
      have h2 : G (opp v,-‖z‖) = 0 := by
        by_contra h'
        exact (not_le.mpr hl) (le_max_of_le_left (by simpa using hb _ _ h'))
      exact (smul_ne_zero (pow_ne_zero _ hr.ne') (show K z ≠ 0 from h)) (by rw [← e,h1,h2,add_zero])
  refine (splitTime G hg).trans (Eq.trans ?_ (polarIntegral K hk).symm)
  apply integral_congr_ae
  filter_upwards with v
  exact setIntegral_congr_fun measurableSet_Ioi (he v)

abbrev Lines (n : ℕ) := Direction n × E n
def split (p : Lines n) : Lines n × ℝ :=
  ((p.1,project p.1 p.2),dot p.2 p.1.val)
def join (p : Lines n × ℝ) : Lines n := (p.1.1, p.1.2 + p.2 • p.1.1.val)
def base (n : ℕ) := (surfaceMeasure n).prod (volume : Measure (E n))
/-- Push the unit-width slab onto the space of lines. The unused ambient
coordinate along each direction has mass one before projection. -/
def lines (n : ℕ) :=
  ((base n).restrict ((fun p => (split p).2) ⁻¹' Ioc 0 1)).map (fun p => (split p).1)

theorem continuousSplit : Continuous (split (n := n)) := by unfold split project dot; fun_prop

theorem split_coord (v : Direction n) (y : perp v) (t : ℝ) :
    split (v, y.val + t • v.val) = ((v,y.val),t) := by
  have hy : inner ℝ y.val v.val = 0 := by
    rw [real_inner_comm]
    exact y.property _ (Submodule.subset_span (by simp))
  simp [split, project, dot, inner_add_left, real_inner_smul_left, hy,
    mem_sphere_zero_iff_norm.mp v.property]


local instance [NeZero n] : SigmaFinite (base n) := by unfold base; infer_instance

private theorem integrateSplit (g : Lines n × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g (split p) ∂base n) =
    lineLIntegral (fun v y => ∫⁻ t, g ((v,y.val),t)) := by
  rw [base, lintegral_prod _ (show Measurable (fun p => g (split p)) from hg.comp continuousSplit.measurable).aemeasurable]
  unfold lineLIntegral
  apply lintegral_congr
  intro v
  have hm : Measurable (fun x : E n => g (split (v,x))) :=
    hg.comp (continuousSplit.measurable.comp (measurable_const.prodMk measurable_id))
  have h := (FiberVolume.directionSplit v).2.lintegral_comp hm
  unfold offsetVolume euclideanVolume subspaceVolume at *
  rw [← h, lintegral_prod _ (show Measurable (fun p : perp v × ℝ => g (split (v,p.1.val + p.2 • v.val))) from hm.comp (FiberVolume.directionSplit v).2.measurable).aemeasurable]
  simp_rw [split_coord]

theorem linesIntegral (g : Lines n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂lines n) = lineLIntegral (fun v y => g (v,y.val)) := by
  let A : Set (Lines n × ℝ) := Prod.snd ⁻¹' Ioc 0 1
  have hA : MeasurableSet A := measurable_snd measurableSet_Ioc
  rw [lines, lintegral_map hg continuousSplit.fst.measurable,
    ← lintegral_indicator (continuousSplit.snd.measurable measurableSet_Ioc)]
  refine (integrateSplit (A.indicator (fun p => g p.1))
    ((hg.comp measurable_fst).indicator hA)).trans ?_
  unfold lineLIntegral
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro y
  change (∫⁻ t : ℝ, (Ioc (0 : ℝ) 1).indicator (fun _ => g (v,y.val)) t) = _
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
  simp

theorem splitVolume : MeasurePreserving split (base n) ((lines n).prod volume) := by
  refine ⟨continuousSplit.measurable, Measure.ext_of_lintegral _ ?_⟩
  intro g hg
  rw [lintegral_map hg continuousSplit.measurable, integrateSplit g hg,
    lintegral_prod _ hg.aemeasurable, linesIntegral _ hg.lintegral_prod_right']

theorem joinVolume : MeasurePreserving join ((lines n).prod volume) (base n) := by
  have h : join ∘ split = (id : Lines n → Lines n) := by
    ext p <;> simp [join, split, project]
  have hm : Measurable (join (n := n)) := by unfold join; fun_prop
  refine ⟨hm, ?_⟩
  rw [← splitVolume.map_eq, Measure.map_map hm continuousSplit.measurable, h, Measure.map_id]

local instance [NeZero n] : SigmaFinite (lines n) := by
  let s := fun k : ℕ => {p : Lines n | ‖p.2‖ ≤ (k : ℝ)}
  apply Measure.sigmaFinite_of_countable (countable_range s)
  · rintro _ ⟨k,rfl⟩
    have hm : MeasurableSet (s k) := measurableSet_le measurable_snd.norm measurable_const
    rw [lines, Measure.map_apply continuousSplit.fst.measurable hm,
      Measure.restrict_apply (continuousSplit.fst.measurable hm)]
    apply lt_of_le_of_lt (measure_mono (t := univ ×ˢ Metric.closedBall (0 : E n) (k+1)) ?_)
    · rw [base, Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_closedBall_lt_top)
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    have h1 : ‖project p.1 p.2‖ ≤ (k : ℝ) := hp.1
    have h2 : dot p.2 p.1.val ∈ Ioc (0 : ℝ) 1 := hp.2
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ = ‖project p.1 p.2 + dot p.2 p.1.val • p.1.val‖ := by simp [project]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2.1,
          mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
        exact h2.2))
  · rw [sUnion_range, eq_univ_iff_forall]
    intro p
    exact mem_iUnion.mpr (exists_nat_ge ‖p.2‖)


section
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B}

private theorem energy (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e := L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K] at e
  simp only [Complex.ofReal_pow]
  exact e.symm

private theorem sqInt {f : A → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private theorem energy' {f : A → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← energy]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ e => by dsimp only; rw [e])

private theorem cauchy [IsFiniteMeasure μ] {f : A → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have ho : MemLp (fun _ : A => (1 : ℂ)) 2 μ := memLp_const _
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (ho.toLp _) (hf.toLp _)) 2
  rw [L2.inner_def, mul_pow, energy' ho, energy' hf] at h
  have he : (∫ x, inner ℂ (ho.toLp _ x) (hf.toLp _ x) ∂μ) = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ho.coeFn_toLp,hf.coeFn_toLp] with x h1 h2
    rw [h1,h2]; simp [RCLike.inner_apply]
  rw [he] at h
  simpa using h

/-- Cauchy–Schwarz on a finite fiber, integrated over the base. -/
private theorem marginal [SigmaFinite μ] [IsFiniteMeasure ν] {F : A × B → ℂ}
    (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, F (x,y) ∂ν) 2 μ ∧
    (∫ x, ‖∫ y, F (x,y) ∂ν‖ ^ 2 ∂μ) ≤ ν.real univ * ∫ p, ‖F p‖ ^ 2 ∂μ.prod ν := by
  have hi := sqInt hF
  have hm := hF.aestronglyMeasurable.integral_prod_right'
  have hb := hi.integral_prod_left.const_mul (ν.real univ)
  have hle : ∀ᵐ x ∂μ, ‖∫ y, F (x,y) ∂ν‖ ^ 2 ≤ ν.real univ * ∫ y, ‖F (x,y)‖ ^ 2 ∂ν := by
    filter_upwards [hi.prod_right_ae,hF.aestronglyMeasurable.prodMk_left] with x hx he
    exact cauchy ((memLp_two_iff_integrable_sq_norm he).mpr hx)
  have h := hb.mono_nonneg (hm.norm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hle
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr h, ?_⟩
  rw [integral_prod _ hi, ← integral_const_mul]
  exact integral_mono_ae h hb hle
end

private theorem bounds (w : Weight n) : ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧
    (∀ x v, w.eval x v ≠ 0 → ‖x‖ ≤ R) ∧ (∀ x v, ‖w.eval x v‖ ≤ B) := by
  obtain ⟨R,hR⟩ := w.compact.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨B,hB⟩ := w.compact.isCompact.exists_bound_of_continuousOn (continuousWeight w).continuousOn
  refine ⟨max R 1,max B 0,lt_max_of_lt_right one_pos,le_max_right _ _,?_,?_⟩
  · exact fun x v h => le_max_of_le_left (hR (x,v) (subset_closure h))
  intro x v
  by_cases h : w.eval x v = 0
  · rw [h,norm_zero]; exact le_max_right _ _
  exact le_max_of_le_left (hB (x,v) (subset_closure h))

private def fw (w : Weight n) (f : E n → ℂ) (p : Lines n × ℝ) :=
  w.eval (join p).2 (join p).1 * f (join p).2

private theorem timeBound {w : Weight n} {R : ℝ}
    (hR : ∀ x v, w.eval x v ≠ 0 → ‖x‖ ≤ R) :
    ∀ᵐ p ∂(lines n).prod (volume : Measure ℝ),
      w.eval (join p).2 (join p).1 ≠ 0 → p.2 ∈ Icc (-R) R := by
  rw [← splitVolume.map_eq]
  apply (ae_map_iff continuousSplit.measurable.aemeasurable ?_).mpr
  filter_upwards with p
  simp only [join, split, project, sub_add_cancel]
  intro h
  rw [mem_Icc, ← abs_le]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [mem_sphere_zero_iff_norm.mp p.1.property,mul_one]; exact hR _ _ h)
  · have hc : Continuous (fun p : Lines n × ℝ => w.eval (join p).2 (join p).1) :=
      (continuousWeight w).comp (show Continuous (fun p : Lines n × ℝ => ((join p).2,(join p).1)) by unfold join; fun_prop)
    simp only [ne_eq, imp_iff_not_or,not_not,ofPred_or]
    exact (measurableSet_eq_fun hc.measurable measurable_const).union (measurable_snd measurableSet_Icc)


private theorem mpIntegral {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {μ : Measure A} {ν : Measure B}
    {π : A → B} (h : MeasurePreserving π μ ν) {f : B → C} (hf : Integrable f ν) :
    (∫ x, f (π x) ∂μ) = ∫ y, f y ∂ν :=
  (integral_map h.measurable.aemeasurable (f := f)
    (by rw [h.map_eq]; exact hf.aestronglyMeasurable)).symm.trans (by rw [h.map_eq])

variable [NeZero n]

private theorem liftInput (f : Lp ℂ 2 (volume : Measure (E n))) :
    MemLp (fun p : Lines n => f p.2) 2 (base n) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Lp.memLp f).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)).mpr
  exact (sqInt (Lp.memLp f)).comp_snd _

private theorem forward (w : Weight n) (f : Lp ℂ 2 (volume : Measure (E n)))
    {R B : ℝ} (hr : 0 < R) (hb : 0 ≤ B)
    (hR : ∀ x v, w.eval x v ≠ 0 → ‖x‖ ≤ R) (hB : ∀ x v, ‖w.eval x v‖ ≤ B) :
    MemLp (transform w f) 2 (lines n) ∧
    (∫ p, ‖transform w f p‖ ^ 2 ∂lines n) ≤
      2 * R * B ^ 2 * (surfaceMeasure n).real univ * ‖f‖ ^ 2 := by
  have hi := (liftInput f).comp_measurePreserving joinVolume
  have hw : Continuous (fun p : Lines n × ℝ => w.eval (join p).2 (join p).1) :=
    (continuousWeight w).comp (show Continuous (fun p : Lines n × ℝ => ((join p).2,(join p).1)) by unfold join; fun_prop)
  have hF : MemLp (fw w f) 2 ((lines n).prod volume) := by
    apply (hi.const_mul (B : ℂ)).mono (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with p
    simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg (f (join p).2))
  let I := Icc (-R) R
  have hI := hF.restrict (univ ×ˢ I)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hI
  have hν : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
  obtain ⟨hm,he⟩ := marginal hI
  have eq : transform w f =ᵐ[lines n] fun p => ∫ t in I, fw w f (p,t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (timeBound hR)] with p hp
    rw [← integral_indicator (show MeasurableSet I from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    change fw w f (p,t) = _
    by_cases ht' : t ∈ I
    · rw [indicator_of_mem ht']
    rw [indicator_of_notMem ht']
    exact mul_eq_zero_of_left (by by_contra hh; exact ht' (ht hh)) _
  refine ⟨hm.ae_eq eq.symm, ?_⟩
  have eq2 := integral_congr_ae (eq.fun_comp (fun z => ‖z‖ ^ 2))
  simp only [Function.comp_apply] at eq2
  rw [eq2]
  refine he.trans ?_
  have hv : (volume.restrict I).real univ = 2 * R := by
    simp [Measure.real,I, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R + R)]
    linarith
  rw [hv]
  have hle : (lines n).prod (volume.restrict I) ≤ (lines n).prod volume := by
    simpa using (Measure.prod_restrict (μ := lines n) (ν := volume) univ I).trans_le
      Measure.restrict_le_self
  have hsq := sqInt hi
  have hcomp := mpIntegral joinVolume (sqInt (liftInput f))
  rw [base, integral_fun_snd (fun x => ‖f x‖ ^ 2),smul_eq_mul,energy] at hcomp
  calc
    _ ≤ 2 * R * ∫ p, ‖fw w f p‖ ^ 2 ∂(lines n).prod volume :=
      mul_le_mul_of_nonneg_left (integral_mono_measure hle
        (Eventually.of_forall fun _ => sq_nonneg _) (sqInt hF)) (by positivity)
    _ ≤ 2 * R * ∫ p, B ^ 2 * ‖f (join p).2‖ ^ 2 ∂(lines n).prod volume := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono (sqInt hF) (hsq.const_mul _)
      intro p
      simp only [fw,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB _ _) _) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, hcomp]; ring

private def bw (w : Weight n) (g : Lines n → ℂ) (p : Lines n) :=
  conj (w.eval p.2 p.1) * g (split p).1

private theorem backward (w : Weight n) (g : Lp ℂ 2 (lines n)) :
    MemLp (bw w g) 2 (base n) := by
  obtain ⟨R,B,hr,hb,hR,hB⟩ := bounds w
  let I := Icc (-R) R
  have hν : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
  let G := fun p : Lines n × ℝ => g p.1
  have hg := Lp.memLp g
  have hG : MemLp G 2 ((lines n).prod (volume.restrict I)) := by
    apply (memLp_two_iff_integrable_sq_norm
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mpr
    exact (sqInt hg).comp_fst _
  have hG' : MemLp ((univ ×ˢ I).indicator G) 2 ((lines n).prod volume) := by
    rw [memLp_indicator_iff_restrict (MeasurableSet.prod MeasurableSet.univ
      measurableSet_Icc).nullMeasurableSet, ← Measure.prod_restrict,Measure.restrict_univ]
    exact hG
  have hm : AEStronglyMeasurable (bw w g) (base n) :=
    (Complex.continuous_conj.comp ((continuousWeight w).comp continuous_swap)).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp splitVolume.quasiMeasurePreserving))
  apply ((hG'.comp_measurePreserving splitVolume).const_mul (B : ℂ)).mono hm
  filter_upwards [splitVolume.quasiMeasurePreserving.ae (timeBound hR)] with p h
  by_cases he : w.eval p.2 p.1 = 0
  · simp [bw,he]; positivity
  have ht : split p ∈ univ ×ˢ I := ⟨mem_univ _,h (by simpa [join,split,project] using he)⟩
  simp only [bw,Function.comp_apply,indicator_of_mem ht,G,norm_mul,RCLike.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)


private theorem backMem (w : Weight n) (g : Lp ℂ 2 (lines n)) :
    MemLp (back w g) 2 (volume : Measure (E n)) :=
  (marginal ((backward w g).comp_measurePreserving Measure.measurePreserving_swap)).1

private theorem forwardMem (w : Weight n) (f : Lp ℂ 2 (volume : Measure (E n))) :
    MemLp (transform w f) 2 (lines n) := by
  obtain ⟨R,B,hr,hb,hR,hB⟩ := bounds w
  exact (forward w f hr hb hR hB).1

/-- Evaluate one integrable pairing in the two systems of coordinates. -/
private theorem pairing (w : Weight n) (f : Lp ℂ 2 (volume : Measure (E n)))
    (g : Lp ℂ 2 (lines n)) :
    inner ℂ g ((forwardMem w f).toLp _) = inner ℂ ((backMem w g).toLp _) f := by
  let H := fun p : Lines n => inner ℂ (bw w g p) (f p.2)
  have hi : Integrable H (base n) := by
    refine (L2.integrable_inner (𝕜 := ℂ) ((backward w g).toLp _) ((liftInput f).toLp _)).congr ?_
    filter_upwards [(backward w g).coeFn_toLp,(liftInput f).coeFn_toLp] with p h1 h2
    exact congrArg₂ (inner ℂ) h1 h2
  have hj := (joinVolume.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hinv : ∀ᵐ p ∂(lines n).prod (volume : Measure ℝ), split (join p) = p := by
    rw [← splitVolume.map_eq]
    apply (ae_map_iff continuousSplit.measurable.aemeasurable (p := fun p : Lines n × ℝ => split (join p) = p)
      (measurableSet_eq_fun (continuousSplit.measurable.comp joinVolume.measurable) measurable_id)).mpr
    filter_upwards with p
    rw [show join (split p) = p by simp [join,split,project]]
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ p, H (join p) ∂(lines n).prod (volume : Measure ℝ) := by
      have e := integral_prod _ hj
      simp only [Function.comp_apply] at e
      rw [e]
      apply integral_congr_ae
      filter_upwards [(forwardMem w f).coeFn_toLp, Measure.ae_ae_of_ae_prod hinv] with p hp he
      rw [hp,RCLike.inner_apply, transform, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [he] with t ht
      unfold H bw
      rw [ht,RCLike.inner_apply,map_mul,starRingEnd_self_apply]
      simp only [join]
      ring
    _ = ∫ p, H p ∂base n := mpIntegral joinVolume hi
    _ = _ := by
      rw [base, integral_prod_symm H hi]
      apply integral_congr_ae
      filter_upwards [(backMem w g).coeFn_toLp] with x hx
      simp only [H,RCLike.inner_apply,hx]
      rw [integral_const_mul,integral_conj]
      rfl

omit [NeZero n] in
private theorem backTransform (w : Weight n) (f : E n → ℂ) :
    back w (transform w f) = normal w f := by
  funext x
  unfold back normal
  apply integral_congr_ae
  filter_upwards with v
  let F := fun t : ℝ => w.eval (project v x + t • v.val) v * f (project v x + t • v.val)
  change conj (w.eval x v) * (∫ t, F t) = _
  rw [← integral_add_right_eq_self F (dot x v.val), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have e : project v x + (t + dot x v.val) • v.val = x + t • v.val := by
    rw [project,add_smul]; abel
  simp only [F,e,amplitude,mul_assoc]

private theorem backCongr (w : Weight n) {g h : Lines n → ℂ} (he : g =ᵐ[lines n] h) :
    back w g =ᵐ[volume] back w h := by
  have hp := (Measure.quasiMeasurePreserving_fst.comp
    splitVolume.quasiMeasurePreserving).ae he
  have hs : ∀ᵐ p ∂(volume : Measure (E n)).prod (surfaceMeasure n),
      g (split p.swap).1 = h (split p.swap).1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with v hv
  exact congrArg (fun z => conj (w.eval x v) * z) hv

private theorem makeOperator (w : Weight n) :
    ∃ T : Lp ℂ 2 (volume : Measure (E n)) →L[ℂ] Lp ℂ 2 (lines n),
      ∀ f, T f = (forwardMem w f).toLp _ := by
  let L : Lp ℂ 2 (volume : Measure (E n)) →ₗ[ℂ] Lp ℂ 2 (lines n) := {
    toFun := fun f => (forwardMem w f).toLp _
    map_add' := by
      intro f₁ f₂
      apply ext_inner_left ℂ
      intro g
      rw [inner_add_right,pairing,pairing,pairing,inner_add_right]
    map_smul' := by
      intro c f
      apply ext_inner_left ℂ
      intro g
      rw [RingHom.id_apply,inner_smul_right,pairing,pairing,inner_smul_right] }
  obtain ⟨R,B,hr,hb,hR,hB⟩ := bounds w
  let C := 2 * R * B ^ 2 * (surfaceMeasure n).real univ
  have hc : 0 ≤ C := by unfold C; positivity
  have hL (f) : ‖L f‖ ≤ Real.sqrt C * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hc]
    change ‖(forwardMem w f).toLp _‖ ^ 2 ≤ _
    rw [energy']
    exact (forward w f hr hb hR hB).2
  exact ⟨L.mkContinuous _ hL,fun _ => rfl⟩

theorem hilbert : Expected.hilbert := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  refine ⟨lines n,inferInstance,linesIntegral,?_⟩
  intro w
  obtain ⟨T,hT⟩ := makeOperator w
  have ht (f) : ⇑(T f) =ᵐ[lines n] transform w f := by
    rw [hT]; exact (forwardMem w f).coeFn_toLp
  have ha (g) : ⇑(T.adjoint g) =ᵐ[volume] back w g := by
    have he : T.adjoint g = (backMem w g).toLp _ := by
      apply ext_inner_right ℂ
      intro f
      rw [T.adjoint_inner_left,hT,pairing]
    rw [he]
    exact (backMem w g).coeFn_toLp
  refine ⟨T,ht,?_,ha,?_⟩
  · intro R B hr hb hR hB f
    rw [hT,energy']
    exact (forward w f hr hb hR hB).2
  intro f
  rw [← backTransform]
  exact (ha _).trans (backCongr w (ht f))

end JointExpansions.AN19.LineAdjoint
