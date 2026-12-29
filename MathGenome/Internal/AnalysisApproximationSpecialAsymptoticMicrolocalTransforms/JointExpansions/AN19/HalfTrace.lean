import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfTrace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfDensity

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace JointExpansions.AN19.Flat
namespace Trace
open ExpandedFA.Sobolev.OneDimensional
variable {n : ℕ} {f g : ℝ → ℂ}

def ext (f : ℝ → ℂ) := (Ioi (0:ℝ)).indicator f

theorem localExt (h : MemLp f 2 halfLine) : LocallyIntegrable (ext f) volume :=
  ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr h).locallyIntegrable
    (by norm_num)

def prim (g : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, ext g s

theorem prim_cont (h : MemLp g 2 halfLine) : Continuous (prim g) :=
  intervalIntegral.continuous_primitive (fun _ _ =>
    ((localExt h).integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0

theorem prim_eq (g : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    prim g t = ∫ s in (0:ℝ)..t, g s := by
  rw [prim, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ h => indicator_of_mem h.1 _)

theorem endpoint (h : weakTime f g) : ∃ z, sliceEndpoint f g z := by
  have hz : ∃ z, (ext f - prim g) =ᵐ[halfLine] fun _ => z := by
    apply ae_eq_const_of_integral_deriv_eq_zero isOpen_Ioi ordConnected_Ioi
      ((localExt h.1).sub (prim_cont h.2.1).locallyIntegrable)
    intro ψ hψ hc hs
    let φ := Complex.ofRealCLM ∘ ψ
    have hp : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hψ
    have ht : tsupport φ ⊆ tsupport ψ := tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) _
    have hk : HasCompactSupport φ := hc.of_isClosed_subset (isClosed_tsupport _) ht
    have hw := h.2.2 φ hp hk (ht.trans hs)
    have hd (t : ℝ) : deriv φ t = ↑(deriv ψ t) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hψ.differentiable (by simp) t).hasDerivAt)).deriv
    have hi := integral_test_mul_primitive (localExt h.2.1) 0 hp hk
    have e (u v : ℝ → ℂ) : (∫ t, v t * ext u t) = ∫ t, u t * v t ∂halfLine := by
      rw [← integral_indicator measurableSet_Ioi]
      simp [ext, indicator, mul_comm]
    rw [e] at hi
    rw [← e f] at hw
    have eq := neg_injective (hw.symm.trans hi)
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub ((localExt h.1).integrable_smul_left_of_hasCompactSupport
      (hψ.continuous_deriv (by simp)) hc.deriv)
      ((prim_cont h.2.1).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (hψ.continuous_deriv (by simp)) hc.deriv)]
    simp only [hd] at eq
    simpa only [Complex.real_smul, prim, sub_eq_zero] using eq
  obtain ⟨z,hz⟩ := hz
  refine ⟨z, ?_⟩
  unfold sliceEndpoint
  filter_upwards [hz, ae_restrict_mem (μ := volume) measurableSet_Ioi] with t he ht
  rw [Pi.sub_apply, ext, indicator_of_mem ht, prim_eq g (le_of_lt ht)] at he
  exact sub_eq_iff_eq_add.mp he

theorem ep_prim {z : ℂ} (h : sliceEndpoint f g z) :
    f =ᵐ[halfLine] fun t => z + prim g t := by
  filter_upwards [show f =ᵐ[halfLine] _ from h,
    ae_restrict_mem (μ := volume) measurableSet_Ioi] with t he ht
  rw [prim_eq g (le_of_lt ht)]
  exact he

theorem small {v : ℝ → ℂ} (hv : MemLp v 2 halfLine) {ε : ℝ} (he : 0 < ε) :
    ∃ t > (0:ℝ), ‖v t‖ ^ 2 < ε := by
  by_contra! hn
  have ht := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable |>.mp hv).measure_ge_lt_top he
  have hs : Ioi (0:ℝ) ⊆ {x | ε ≤ ‖v x‖ ^ 2} := fun x hx => hn x hx
  have := lt_of_le_of_lt (measure_mono hs) ht
  simp [halfLine, Measure.restrict_apply, measurableSet_Ioi] at this

set_option maxHeartbeats 800000 in
theorem endpoint_le {z : ℂ} (hf : MemLp f 2 halfLine) (hg : MemLp g 2 halfLine)
    (he : sliceEndpoint f g z) {k : ℝ} (hk : 0 < k) :
    k * ‖z‖ ^ 2 ≤ k^2 * (∫ t, ‖f t‖ ^ 2 ∂halfLine) + ∫ t, ‖g t‖ ^ 2 ∂halfLine := by
  let v := fun t => z + prim g t
  have hv : MemLp v 2 halfLine := hf.ae_eq (ep_prim he)
  have hc : Continuous v := continuous_const.add (prim_cont hg)
  let d := fun t => ext g t * v t + ext g t * v t
  have hi := (localExt hg).mul_continuous hc
  have hd : LocallyIntegrable d volume := hi.add hi
  have hder : ∀ᵐ t ∂volume, HasDerivAt (fun x => v x * v x) (d t) t := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (localExt hg)] with t ht
    have h : HasDerivAt v (ext g t) t := (ht 0).const_add z
    simpa [d, mul_comm] using! h.mul h
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have gsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hd' : Integrable d halfLine := by
    refine ((hg.integrable_mul hv).add (hg.integrable_mul hv)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simp [d, ext, ht]
  have hb : k * (∫ t, ‖d t‖ ∂halfLine) ≤
      k^2 * (∫ t, ‖f t‖ ^ 2 ∂halfLine) + ∫ t, ‖g t‖ ^ 2 ∂halfLine := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hsq.const_mul _) gsq]
    apply integral_mono_ae (hd'.norm.const_mul _) ((hsq.const_mul _).add gsq)
    filter_upwards [ep_prim he, ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht hx
    change f t = v t at ht
    simp only [d, ext, Pi.add_apply, indicator_of_mem hx, ht]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk.le)
    simp only [norm_mul]
    nlinarith [sq_nonneg (k * ‖v t‖ - ‖g t‖)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.le) hb
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨b,hb,hsmall⟩ := small hv hε
  have ha : AbsolutelyContinuousOnInterval v 0 b :=
    (show LipschitzWith 0 (fun _ : ℝ => z) from LipschitzWith.const z).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (integral_primitive_absolutelyContinuous (fun _ _ =>
        ((localExt hg).integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0 b 0)
  have hmul : AbsolutelyContinuousOnInterval (fun t => v t * v t) 0 b := ha.smul ha
  have eq := integral_eq_sub_of_absolutelyContinuous_of_ae_hasDerivAt hmul hd
    (hder.mono (fun _ h _ => h))
  rw [intervalIntegral.integral_of_le hb.le, show v 0 = z by simp [v,prim]] at eq
  have hl := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 b)) d
  rw [eq] at hl
  have hl' := setIntegral_mono_set hd'.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (show Ioc 0 b ⊆ Ioi (0:ℝ) from fun _ h => h.1).eventuallyLE
  have hh := norm_sub_norm_le (z*z) (v b * v b)
  rw [norm_sub_rev, norm_mul, norm_mul] at hh
  change (∫ t in Ioc 0 b, ‖d t‖) ≤ ∫ t, ‖d t‖ ∂halfLine at hl'
  nlinarith

def value (F G : Freq n) (η : E n) : ℂ :=
  ∫ t in Ioc (0:ℝ) 1, F (η,t) - ∫ s in Ioc (0:ℝ) t, G (η,s)

theorem value_meas (F G : Freq n) : Measurable (value F G) := by
  unfold value
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply (Lp.stronglyMeasurable F).sub
  apply StronglyMeasurable.integral_prod_right
  exact ((Lp.stronglyMeasurable G).comp_measurable
    (show Measurable (fun p : (E n × ℝ) × ℝ => (p.1.1,p.2)) by fun_prop)).indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd))

theorem value_endpoint (F G : Freq n) (η : E n)
    (hw : weakTime (fun t => F (η,t)) (fun t => G (η,t))) :
    sliceEndpoint (fun t => F (η,t)) (fun t => G (η,t)) (value F G η) := by
  obtain ⟨z,hz⟩ := endpoint hw
  have he : value F G η = z := by
    trans ∫ _ in Ioc (0:ℝ) 1, z
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)),
        ae_mono (Measure.restrict_mono (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1) le_rfl)
          (show (fun t => F (η,t)) =ᵐ[halfLine] _ from hz)] with t ht he
      rw [intervalIntegral.integral_of_le ht.1.le] at he
      exact sub_eq_iff_eq_add.mpr he
    · simp [Real.volume_real_Ioc]
  rwa [he]

theorem k_one (η : E n) : 1 ≤ kappa η := by
  unfold kappa rho
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖η‖])

theorem weighted {F G : E n → ℝ → ℂ} {z : E n → ℂ} (hz : Measurable z)
    (he : ∀ᵐ η, weakTime (F η) (G η) ∧ sliceEndpoint (F η) (G η) (z η))
    (j : ℕ) (hf : Integrable (moment (j+1) F)) (hg : Integrable (moment j G)) :
    MemLp z 2 volume ∧
    Integrable (fun η => kappa η ^ (2*j+1) * ‖z η‖ ^ 2) ∧
    (∫ η, kappa η ^ (2*j+1) * ‖z η‖ ^ 2) ≤ energy (j+1) F + energy j G := by
  have hk (η : E n) : 0 < kappa η := lt_of_lt_of_le zero_lt_one (k_one η)
  let w := fun η => kappa η ^ (2*j+1) * ‖z η‖ ^ 2
  have hm : Measurable w := by unfold w kappa rho; fun_prop
  have hb : w ≤ᵐ[volume] moment (j+1) F + moment j G := by
    filter_upwards [he] with η h
    have h' := mul_le_mul_of_nonneg_left
      (endpoint_le h.1.1 h.1.2.1 h.2 (hk η)) (pow_nonneg (hk η).le (2*j))
    simpa only [w, Pi.add_apply, moment, Nat.mul_add, mul_one, pow_add, pow_one,
      mul_add, ← mul_assoc] using h'
  have hi := (hf.add hg).mono' hm.aestronglyMeasurable (by
    filter_upwards [hb] with η h
    rwa [Real.norm_of_nonneg (show 0 ≤ w η from mul_nonneg
      (pow_nonneg (hk η).le _) (sq_nonneg _))])
  refine ⟨(memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mpr ?_,hi,?_⟩
  · apply hi.mono' (by fun_prop)
    filter_upwards [] with η
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (k_one η))
  · unfold energy
    rw [← integral_add hf hg]
    exact integral_mono_ae hi (hf.add hg) hb

theorem weak_sub {u v a b : L2 n} {i : Fin (n+1)}
    (hu : weakPartial i u a) (hv : weakPartial i v b) : weakPartial i (u-v) (a-b) := by
  intro φ hp hc hs
  let : IsLocallyFiniteMeasure (volumeX n) := by unfold volumeX euclideanVolume; infer_instance
  have diff (x y : L2 n) (ψ : E (n+1) → ℂ) (hm : MemLp ψ 2 (volumeX n)) :
      (∫ t, (x-y : L2 n) t * ψ t ∂volumeX n) =
      (∫ t, x t * ψ t ∂volumeX n) - ∫ t, y t * ψ t ∂volumeX n := by
    erw [← integral_sub ((Lp.memLp x).integrable_mul hm) ((Lp.memLp y).integrable_mul hm)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub x y] with t ht
    erw [ht]; simp [sub_mul]
  have hd : Continuous (coordDeriv i φ) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [diff a b φ (hp.continuous.memLp_of_hasCompactSupport hc),
    diff u v _ (hd.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)),
    hu φ hp hc hs, hv φ hp hc hs, neg_sub_neg, neg_sub]

def subGraph (u v : H2 n) : H2 n :=
  ⟨(⟨(u.val.1.val.1 - v.val.1.val.1,fun i => u.val.1.val.2 i - v.val.1.val.2 i),
    fun i => weak_sub (u.val.1.property i) (v.val.1.property i)⟩,
    fun i j => u.val.2 i j - v.val.2 i j),fun i j => weak_sub (u.property i j) (v.property i j)⟩

theorem sub_norm (u v : H2 n) : h2Norm (subGraph u v) ^ 2 = graphDistSq2 u v := by
  rw [h2Norm, Real.sq_sqrt (by positivity), h1Norm, Real.sq_sqrt (by positivity)]
  rfl

theorem ep_sub {f' g' : ℝ → ℂ} {z z' : ℂ}
    (h : sliceEndpoint f g z) (h' : sliceEndpoint f' g' z')
    (hg : MemLp g 2 halfLine) (hg' : MemLp g' 2 halfLine)
    {a b : ℝ → ℂ} (ha : a =ᵐ[halfLine] f - f') (hb : b =ᵐ[halfLine] g - g') :
    sliceEndpoint a b (z-z') := by
  unfold sliceEndpoint at *
  filter_upwards [ha,h,h',ae_restrict_mem (μ := volume) measurableSet_Ioi] with t he hf hf' ht
  have sub : Ioc 0 t ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  have hi {u : ℝ → ℂ} (hu : MemLp u 2 halfLine) : IntegrableOn u (Ioc 0 t) := by
    have hm := hu.mono_measure (Measure.restrict_mono sub le_rfl)
    exact hm.integrable (by norm_num)
  rw [he, Pi.sub_apply,hf,hf']
  simp only [intervalIntegral.integral_of_le (le_of_lt ht)]
  erw [integral_congr_ae (hb.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))),
    integral_sub (hi hg) (hi hg')]
  abel

theorem primitive_bound {t : ℝ} (ht : 0 < t) (hg : MemLp g 2 halfLine) :
    ‖∫ s in (0:ℝ)..t, g s‖ ^ 2 ≤ t * ∫ s, ‖g s‖ ^ 2 ∂halfLine := by
  rw [intervalIntegral.integral_of_le ht.le]
  let a := ‖∫ s in Ioc 0 t, g s‖
  have sub : Ioc 0 t ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have hm := hg.mono_measure (Measure.restrict_mono sub le_rfl)
  have hi := (hm.integrable (by norm_num)).norm
  have hs := hg.norm.integrable_sq
  have he : (∫ s in Ioc 0 t, 2*a * ‖g s‖) ≤
      ∫ s in Ioc 0 t, a^2/t + t * ‖g s‖^2 := by
    apply integral_mono (hi.const_mul _)
      ((integrable_const _).add (hm.norm.integrable_sq.const_mul _))
    intro s
    change 2*a * ‖g s‖ ≤ a^2/t + t * ‖g s‖^2
    rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    nlinarith [sq_nonneg (a - t * ‖g s‖)]
  rw [integral_const_mul, integral_add (integrable_const _) (hm.norm.integrable_sq.const_mul _),
    integral_const_mul, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left ht.le,
    smul_eq_mul, mul_div_cancel₀ _ ht.ne'] at he
  have h₁ : a ≤ ∫ s in Ioc 0 t, ‖g s‖ := norm_integral_le_integral_norm _
  have h₂ := setIntegral_mono_set hs (Eventually.of_forall fun _ => sq_nonneg _) sub.eventuallyLE
  change a^2 ≤ _
  change (∫ s in Ioc 0 t, ‖g s‖ ^ 2) ≤ ∫ s, ‖g s‖ ^ 2 ∂halfLine at h₂
  nlinarith [mul_le_mul_of_nonneg_left h₂ ht.le, show 0 ≤ a from norm_nonneg _]

def inc (G : Freq n) (p : E n × ℝ) := ∫ s in Ioc (0:ℝ) p.2, G (p.1,s)

theorem inc_meas (G : Freq n) : StronglyMeasurable (inc G) := by
  unfold inc
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply StronglyMeasurable.integral_prod_right
  exact ((Lp.stronglyMeasurable G).comp_measurable
    (show Measurable (fun p : (E n × ℝ) × ℝ => (p.1.1,p.2)) by fun_prop)).indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd))

theorem heights {F G : Freq n} {a : ySpace n}
    (he : ∀ᵐ η, sliceEndpoint (fun t => F (η,t)) (fun t => G (η,t)) (a η)) :
    ∀ᵐ t ∂halfLine, ∀ᵐ η, F (η,t) = a η + inc G (η,t) := by
  apply right_ae (p := fun p => F p = a p.1 + inc G p)
  apply (Measure.ae_prod_iff_ae_ae ((Lp.stronglyMeasurable F).measurableSet_eq_fun
    (((Lp.stronglyMeasurable a).comp_measurable measurable_fst).add (inc_meas G)))).mpr
  filter_upwards [he] with η h
  unfold sliceEndpoint at h
  filter_upwards [h,ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht hp
  rw [intervalIntegral.integral_of_le (le_of_lt hp)] at ht
  exact ht

theorem height_bound {G : Freq n} {a b : ySpace n} {t : ℝ} (ht : 0 < t)
    (he : ∀ᵐ η, b η = a η + inc G (η,t)) :
    ‖b-a‖^2 ≤ t * ‖G‖^2 := by
  rw [← lp_square, ← lp_square G, integral_prod _ (Lp.memLp G).norm.integrable_sq,
    ← integral_const_mul]
  apply integral_mono_ae (Lp.memLp (b-a)).norm.integrable_sq
    ((Lp.memLp G).norm.integrable_sq.integral_prod_left.const_mul t)
  filter_upwards [he,Lp.coeFn_sub b a,
    P102.Trace.MemLp_sections (by norm_num) (by simp) (time_mem G)] with η h hd hm
  rw [hd, Pi.sub_apply,h,add_sub_cancel_left]
  simpa only [inc, intervalIntegral.integral_of_le ht.le, timeFn] using primitive_bound ht hm

theorem point_cont (y : E n) : Continuous (point y) := by
  suffices h : Continuous (fun t i => point y t i) from
    (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp h
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simp only [point_last]; exact continuous_id
  | cast i => simp only [point_cast]; exact continuous_const

variable {T : ySpace n ≃L[ℂ] ySpace n}

set_option maxHeartbeats 800000 in
theorem classical_value {F G : Freq n} {a : ySpace n} {u : L2 n}
    (hr : relation T u F)
    (he : ∀ᵐ η, sliceEndpoint (fun t => F (η,t)) (fun t => G (η,t)) (T a η))
    {w : E (n+1) → ℂ} (hc : ContinuousOn w (Xclosed n)) (hw : ⇑u =ᵐ[volumeX n] w) :
    ⇑a =ᵐ[volume] fun y => w (point y 0) := by
  have hx := right_ae ((phys_preserving n).quasiMeasurePreserving.ae hw)
  have hh : ∀ᵐ t ∂halfLine, ∃ p : ySpace n, (⇑p =ᵐ[volume] fun y => w (point y t)) ∧
      ‖T p - T a‖ ^ 2 ≤ t * ‖G‖ ^ 2 := by
    filter_upwards [hr.toTransform.2,hx,heights he,ae_restrict_mem (μ := volume) measurableSet_Ioi]
      with t h ht hv hp
    obtain ⟨hm,hf⟩ := h
    exact ⟨hm.toLp,hm.coeFn_toLp.trans ht,height_bound hp (hf.trans hv)⟩
  obtain ⟨t,ht,hl⟩ := P102.Trace.exists_good_heights hh
  choose p hp hq using fun j => (ht j).2
  have hl' := tendsto_nhdsWithin_iff.mp hl |>.1
  have hlim : Tendsto (fun j => T (p j)) atTop (𝓝 (T a)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hsq := squeeze_zero (fun j => sq_nonneg ‖T (p j) - T a‖) hq
      (show Tendsto (fun j => t j * ‖G‖ ^ 2) atTop (𝓝 0) by
        simpa using hl'.mul_const (‖G‖ ^ 2))
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  have hlim' : Tendsto p atTop (𝓝 a) := by
    simpa [Function.comp_def] using (T.symm.continuous.tendsto _).comp hlim
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hlim').exists_seq_tendsto_ae
  filter_upwards [hs,ae_all_iff.mpr hp] with y hy hpy
  have hpt : Tendsto (fun j => point y (t j)) atTop (𝓝[Xclosed n] (point y 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((point_cont y).tendsto _).comp hl',Eventually.of_forall fun j => ?_⟩
    simpa [Xclosed] using (ht j).1.le
  have htend := (hc (point y 0) (by simp [Xclosed])).tendsto.comp (hpt.comp hσ.tendsto_atTop)
  exact tendsto_nhds_unique hy (htend.congr' (Eventually.of_forall fun j => (hpy (σ j)).symm))

theorem closed_unique (n : ℕ) : UniqueDiffOn ℝ (Xclosed n) := by
  have cv : Convex ℝ (Xclosed n) :=
    convex_halfSpace_ge (f := fun x : E (n+1) => x (Fin.last n))
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
  have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
  exact uniqueDiffOn_convex cv ⟨point (0 : E n) 1,
    interior_maximal (show X n ⊆ Xclosed n from fun x h => (show 0 < x (Fin.last n) from h).le) ho
      (by simp [X])⟩

theorem normal_classical {F G : Freq n} {b : ySpace n} {u : H2 n}
    (hr : relation T (u.val.1.val.2 (Fin.last n)) F)
    (he : ∀ᵐ η, sliceEndpoint (fun t => F (η,t)) (fun t => G (η,t)) (-(T b η)))
    {w : E (n+1) → ℂ} (hc : compactSmoothUpTo w) (hw : representsH2 u w) :
    ⇑b =ᵐ[volume] outward w := by
  let d := fun x => fderivWithin ℝ w (Xclosed n) x (EuclideanSpace.single (Fin.last n) (1:ℝ))
  have hd : ContinuousOn d (Xclosed n) :=
    (hc.1.continuousOn_fderivWithin (closed_unique n) (by simp)).clm_apply continuousOn_const
  have ha : ⇑(u.val.1.val.2 (Fin.last n)) =ᵐ[volumeX n] d := by
    filter_upwards [hw.1.2 (Fin.last n),
      ae_restrict_mem (μ := euclideanVolume _) (measurable_X n)] with x hx ht
    have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
    have hs : Xclosed n ∈ 𝓝 x := mem_of_superset (ho.mem_nhds ht) (fun x h => (show 0 < x (Fin.last n) from h).le)
    rw [hx]
    unfold d
    rw [fderivWithin_of_mem_nhds hs]
    rfl
  have hh : ∀ᵐ η, sliceEndpoint (fun t => F (η,t)) (fun t => G (η,t)) (T (-b) η) := by
    rw [map_neg]
    filter_upwards [he,Lp.coeFn_neg (T b)] with η h hn
    rw [hn]; exact h
  filter_upwards [classical_value hr hh hd ha,Lp.coeFn_neg b] with y hy hn
  rw [hn, Pi.neg_apply] at hy
  change b y = -d (point y 0)
  rw [← hy,neg_neg]

structure System (n : ℕ) where
  S : SliceTransform n
  hp : normalized S.T
  A : L2 n → Freq n
  rel : ∀ u, relation S.T u (A u)
  eq : ∀ u, S.A u = Function.curry (A u)

set_option maxHeartbeats 1200000 in
theorem system_exists (n : ℕ) : Nonempty (System n) := by
  obtain ⟨T,ha,hp⟩ := exists_yTransform n
  choose A hr using exists_relation hp ha
  have hm (u : L2 n) : ∀ᵐ η, MemLp (fun t => A u (η,t)) 2 halfLine :=
    P102.Trace.MemLp_sections (by norm_num) (by simp) (time_mem (A u))
  have hs {u v : L2 n} {i : Fin (n+1)} (h : weakPartial i u v) :=
    ((weak_slices hp ha A hr h).and (hm u)).and (hm v)
  refine ⟨⟨⟨T, ha, fun u => Function.curry (A u), fun u => (hr u).toTransform,
    fun u => (zero_moment hp (hr u).toTransform).1,
    fun u => (zero_moment hp (hr u).toTransform).2, ?_, ?_⟩,hp,A,hr,fun _ => rfl⟩⟩
  · intro i u v h
    exact (hs h).mono fun _ e => e.1.1.horizontal e.1.2 e.2
  · intro u v h
    exact (hs h).mono fun _ e => e.1.1.vertical e.1.2 e.2

variable (R : System n)

theorem System.sub (u v : L2 n) :
    ∀ᵐ η, R.S.A (u-v) η =ᵐ[halfLine] R.S.A u η - R.S.A v η := by
  have h := relation.dist_eq R.hp (R.rel (u-v)) ((R.rel u).sub (R.rel v))
  rw [dist_self,mul_zero,dist_eq_zero] at h
  rw [R.eq,R.eq,R.eq,h]
  exact Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (R.A u) (R.A v))

namespace System
abbrev U (u : H2 n) := u.val.1.val.1
abbrev V (u : H2 n) := u.val.1.val.2 (Fin.last n)
abbrev W (u : H2 n) := u.val.2 (Fin.last n) (Fin.last n)

def good (u : H2 n) (a b : ySpace n) : Prop :=
  ∀ᵐ η, sliceEndpoint (R.S.A (U u) η) (R.S.A (V u) η) (R.S.T a η) ∧
    sliceEndpoint (R.S.A (V u) η) (R.S.A (W u) η) (-(R.S.T b η))

theorem weak1 (u : H2 n) : ∀ᵐ η, weakTime (R.S.A (U u) η) (R.S.A (V u) η) :=
  R.S.vertical _ _ (u.val.1.property _)

theorem weak2 (u : H2 n) : ∀ᵐ η, weakTime (R.S.A (V u) η) (R.S.A (W u) η) :=
  R.S.vertical _ _ (u.property _ _)

theorem finite2 (u : H2 n) : Integrable (moment 2 (R.S.A (U u))) :=
  (R.S.energy_step u.val.1 1 (R.S.first _).1
    (fun i => (R.S.first (partialGraph u i.castSucc)).1)).1

theorem finite1 (u : H2 n) : Integrable (moment 1 (R.S.A (V u))) :=
  (R.S.first (partialGraph u (Fin.last n))).1

theorem lift (x y : L2 n) (j : ℕ)
    (hw : ∀ᵐ η, weakTime (R.S.A x η) (R.S.A y η))
    (hx : Integrable (moment (j+1) (R.S.A x))) (hy : Integrable (moment j (R.S.A y))) :
    ∃ a : ySpace n, ∀ᵐ η, sliceEndpoint (R.S.A x η) (R.S.A y η) (R.S.T a η) := by
  have h : ∀ᵐ η, weakTime (R.S.A x η) (R.S.A y η) ∧
      sliceEndpoint (R.S.A x η) (R.S.A y η) (value (R.A x) (R.A y) η) := by
    rw [R.eq,R.eq] at hw ⊢
    exact hw.mono fun η h => ⟨h,value_endpoint _ _ η h⟩
  have hm := (weighted (value_meas _ _) h j hx hy).1
  refine ⟨R.S.T.symm hm.toLp, ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  filter_upwards [h,hm.coeFn_toLp] with η hη he
  rw [he]; exact hη.2

theorem exists_good (u : H2 n) : ∃ a b, R.good u a b := by
  obtain ⟨a,ha⟩ := R.lift _ _ 1 (R.weak1 u) (R.finite2 u) (R.finite1 u)
  obtain ⟨b,hb⟩ := R.lift _ _ 0 (R.weak2 u) (R.finite1 u) (R.S.finite _)
  refine ⟨a,-b,?_⟩
  unfold good
  rw [map_neg]
  filter_upwards [ha,hb,Lp.coeFn_neg (R.S.T b)] with η h₁ h₂ he
  rw [he,Pi.neg_apply,neg_neg]
  exact ⟨h₁,h₂⟩

theorem bounds {u : H2 n} {a b : ySpace n} (h : R.good u a b) :
    traceBound 3 (R.S.T a) (h2Norm u ^ 2) ∧ traceBound 1 (R.S.T b) (h2Norm u ^ 2) := by
  have ha := (weighted (Lp.stronglyMeasurable (R.S.T a)).measurable
    ((R.weak1 u).and (h.mono fun _ e => e.1)) 1 (R.finite2 u) (R.finite1 u)).2
  have hb := (weighted (Lp.stronglyMeasurable (R.S.T b)).measurable.neg
    ((R.weak2 u).and (h.mono fun _ e => e.2)) 0 (R.finite1 u) (R.S.finite _)).2
  simp only [Pi.neg_apply,norm_neg] at hb
  have hx : energy 2 (R.S.A (U u)) + 2 * energy 1 (R.S.A (V u)) +
      energy 0 (R.S.A (W u)) ≤ 2 * ((2 * Real.pi)^n * h2Norm u ^ 2) := by
    rw [R.S.second_identity u]
    have hp : 0 ≤ (2 * Real.pi)^n := by positivity
    linarith only [mul_le_mul_of_nonneg_left (graph_comparison u).2 hp]
  have hn := energy_nonneg 1 (R.S.A (V u))
  refine ⟨⟨ha.1,ha.2.trans ?_⟩,⟨hb.1,hb.2.trans ?_⟩⟩
  · linarith only [hx,hn,energy_nonneg 0 (R.S.A (W u))]
  · linarith only [hx,hn,energy_nonneg 2 (R.S.A (U u))]

theorem good_sub {u v : H2 n} {a b c d : ySpace n}
    (h : R.good u a b) (h' : R.good v c d) :
    R.good (subGraph u v) (a-c) (b-d) := by
  unfold good
  rw [map_sub,map_sub]
  filter_upwards [h,h',R.weak2 u,R.weak2 v,R.sub (U u) (U v),R.sub (V u) (V v),
    R.sub (W u) (W v),Lp.coeFn_sub (R.S.T a) (R.S.T c),Lp.coeFn_sub (R.S.T b) (R.S.T d)]
    with η hu hv h₁ h₂ hx hy hz ha hb
  rw [ha,hb,Pi.sub_apply,Pi.sub_apply,neg_sub,← neg_sub_neg (R.S.T b η) (R.S.T d η)]
  exact ⟨ep_sub hu.1 hv.1 h₁.1 h₂.1 hx hy,
    ep_sub hu.2 hv.2 h₁.2.1 h₂.2.1 hy hz⟩

theorem agree {u : H2 n} {a b : ySpace n} (h : R.good u a b)
    (f : E (n+1) → ℂ) (hc : compactSmoothUpTo f) (hf : representsH2 u f) :
    (⇑a =ᵐ[volume] fun y => f (point y 0)) ∧ ⇑b =ᵐ[volume] outward f := by
  unfold good at h
  simp only [R.eq, Function.curry_apply] at h
  exact ⟨classical_value (R.rel (U u)) (G := R.A (V u)) (h.mono fun _ e => e.1)
    hc.1.continuousOn hf.1.1, normal_classical (R.rel (V u)) (G := R.A (W u))
      (h.mono fun _ e => e.2) hc hf⟩

end System
end Trace

theorem halfTrace : Expected.halfTrace := by
  intro n
  obtain ⟨R⟩ := Trace.system_exists n
  choose a b h using R.exists_good
  refine ⟨R.S.T,a,b,R.S.agrees,R.hp,fun u => ⟨?_,R.agree (h u),
    (R.bounds (h u)).1,(R.bounds (h u)).2,?_⟩⟩
  · exact ⟨_,_,_,R.S.slices u.val.1,R.S.represents _,(R.weak2 u).and (h u)⟩
  · intro v
    rw [← Trace.sub_norm u v]
    exact R.bounds (R.good_sub (h u) (h v))

end JointExpansions.AN19.Flat
