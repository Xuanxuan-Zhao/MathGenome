import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PoissonMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakHalfTrace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate
namespace JointExpansions.AN19.Flat
variable {n : ℕ} {k : ℝ} {a : E n → ℂ}

lemma massRoot_lower (_hk : 0 < k) (x : E n) : k ≤ massRoot k x := by
  unfold massRoot
  exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma massRoot_upper (x : E n) (k : ℝ) :
    massRoot k x ≤ Real.sqrt (1+k^2) * rho x := by
  unfold massRoot rho
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (k * ‖x‖)])

lemma massCurve (k : ℝ) (ha : MemLp a 2 volume) :
    ∃ U : ℝ → ySpace n, ContinuousOn U (Ici 0) ∧
      ∀ t, 0 ≤ t → ⇑(U t) =ᵐ[volume] massProfile k a t := by
  have hb (t : ℝ) (ht : 0 ≤ t) (x : E n) : ‖massProfile k a t x‖ ≤ ‖a x‖ := by
    rw [massProfile, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) ht))
  have hm (t : ℝ) (ht : 0 ≤ t) : MemLp (massProfile k a t) 2 volume := by
    refine ha.mono ?_ (Eventually.of_forall (hb t ht))
    have hc : Continuous (fun x : E n => Real.exp (-massRoot k x * t)) := by
      unfold massRoot; fun_prop
    exact hc.aestronglyMeasurable.smul ha.aestronglyMeasurable
  let U : ℝ → ySpace n := fun t => if ht : 0 ≤ t then (hm t ht).toLp _ else 0
  have he (t : ℝ) (ht : 0 ≤ t) : ⇑(U t) =ᵐ[volume] massProfile k a t := by
    unfold U
    rw [dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  have hd (t : Ici (0 : ℝ)) : ∀ᵐ x, ‖U t x‖^2 ≤ ‖a x‖^2 := by
    filter_upwards [he t t.property] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _ t.property x) 2
  refine ⟨U,?_,he⟩
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro t
  apply tendsto_of_subseq_tendsto
  intro r hr
  refine ⟨id, dominatedY ha.norm.integrable_sq (fun j => hd (r j)) (hd t) ?_⟩
  filter_upwards [he _ t.property,ae_all_iff.mpr fun j => he _ (r j).property] with x hx hy
  change Tendsto (fun j => U (r j) x) atTop (𝓝 (U t x))
  simp only [hy,hx]
  exact (show Continuous (fun s : Ici (0:ℝ) => massProfile k a s x) by
    unfold massProfile; fun_prop).continuousAt.tendsto.comp hr

lemma massWeightedCurve (k s : ℝ) (ha : MemLp (sobolevWeight s a) 2 volume) :
    ∃ U : ℝ → ySpace n, ContinuousOn U (Ici 0) ∧
      ∀ t, 0 ≤ t → ⇑(U t) =ᵐ[volume] sobolevWeight s (massProfile k a t) := by
  obtain ⟨U,hc,he⟩ := massCurve k ha
  refine ⟨U,hc,fun t ht => (he t ht).trans (Eventually.of_forall fun x => ?_)⟩
  exact smul_comm _ _ _

lemma massData (ha : MemLp (sobolevWeight (1/2) a) 2 volume) :
    MemLp a 2 volume := by
  have hp (x : E n) : 1 ≤ rho x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hc : Continuous (fun x : E n => (Real.sqrt (rho x))⁻¹) := by
    apply Continuous.inv₀ (by unfold rho; fun_prop)
    intro x
    have := hp x
    positivity
  have he : a = fun x => (Real.sqrt (rho x))⁻¹ • sobolevWeight (1/2) a x := by
    funext x
    rw [sobolevWeight, ← Real.sqrt_eq_rpow, inv_smul_smul₀]
    have := hp x
    positivity
  refine ha.mono ?_ ?_
  · rw [he]; exact hc.aestronglyMeasurable.smul ha.aestronglyMeasurable
  · filter_upwards with x
    rw [sobolevWeight, ← Real.sqrt_eq_rpow, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.le_sqrt_of_sq_le (by simpa using hp x))

lemma massFlux_mem (k : ℝ) (ha : MemLp (sobolevWeight (1/2) a) 2 volume) :
    MemLp (sobolevWeight (-(1/2)) (massFlux k a)) 2 volume := by
  have h := massData ha
  have hp (x : E n) : 0 < rho x := by unfold rho; positivity
  have hc : Continuous (fun x : E n => (Real.sqrt (rho x))⁻¹) :=
    (show Continuous (fun x : E n => Real.sqrt (rho x)) by unfold rho; fun_prop).inv₀
      (fun x => (Real.sqrt_pos.2 (hp x)).ne')
  have hd : Continuous (@massRoot n k) := by unfold massRoot; fun_prop
  apply (ha.const_smul (Real.sqrt (1+k^2))).mono
  · unfold sobolevWeight massFlux
    simp_rw [Real.rpow_neg (hp _).le, ← Real.sqrt_eq_rpow]
    exact hc.aestronglyMeasurable.smul (hd.aestronglyMeasurable.smul h.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.smul_apply, sobolevWeight, massFlux, Real.rpow_neg (hp x).le,
    ← Real.sqrt_eq_rpow, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ massRoot k x from Real.sqrt_nonneg _)]
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (hp x))]
  calc
    _ ≤ Real.sqrt (1+k^2) * rho x * ‖a x‖ :=
      mul_le_mul_of_nonneg_right (massRoot_upper x k) (norm_nonneg _)
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt (hp x).le]
      ring

lemma realizeWeighted {s : ℝ} (ha : MemLp (sobolevWeight s a) 2 volume) :
    ∃ g : SobolevSpace n s, isSobolevRepresentative s g.val a := by
  obtain ⟨e,he⟩ := SobolevCore.core n
  let c := SobolevCore.factor n
  have hc : c ≠ 0 := by unfold c SobolevCore.factor; positivity
  let v : ySpace n := ha.toLp _
  let g := e s (c • v)
  obtain ⟨b,hb⟩ := g.property
  have h := (he s).2.2.1 g b hb
  unfold g at h
  rw [Equiv.symm_apply_apply] at h
  have heq : a =ᵐ[volume] b := by
    filter_upwards [h,Lp.coeFn_smul c v,ha.coeFn_toLp] with x hx hy hz
    have h1 : c • v x = c • sobolevWeight s b x := hy.symm.trans hx
    have h2 : sobolevWeight s a x = sobolevWeight s b x :=
      hz.symm.trans (smul_right_injective _ hc h1)
    exact smul_right_injective _ (by unfold rho; positivity : rho x ^ s ≠ 0) h2
  refine ⟨g,ha,fun φ => ⟨(hb.2 φ).1.congr ?_, (hb.2 φ).2.trans (integral_congr_ae ?_)⟩⟩
  all_goals exact heq.symm.mul (EventuallyEq.refl _ ⇑φ)

lemma profileSquare (k : ℝ) (a : E n → ℂ) (x : E n) (t : ℝ) :
    ‖massProfile k a t x‖^2 = Real.exp (-(2 * massRoot k x) * t) * ‖a x‖^2 := by
  rw [massProfile, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf

lemma profileIntegral (hk : 0 < k) (a : E n → ℂ) (x : E n) :
    (∫ t, ‖massProfile k a t x‖^2 ∂halfLine) = ‖a x‖^2 / (2 * massRoot k x) := by
  have hp := hk.trans_le (massRoot_lower hk x)
  simp_rw [profileSquare]
  rw [integral_mul_const, integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero,Real.exp_zero]
  field_simp

abbrev bulk (k : ℝ) (a : E n → ℂ) (p : E n × ℝ) := massProfile k a p.2 p.1

lemma bulkMem (hk : 0 < k) (ha : AEStronglyMeasurable a volume)
    (hi : Integrable (fun x => ‖a x‖^2 / (2 * massRoot k x))) :
    MemLp (bulk k a) 2 (volume.prod halfLine) := by
  have hc : Continuous (fun p : E n × ℝ => Real.exp (-massRoot k p.1 * p.2)) := by
    unfold massRoot; fun_prop
  have hm : AEStronglyMeasurable (bulk k a) (volume.prod halfLine) :=
    hc.aestronglyMeasurable.smul (ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  constructor
  · filter_upwards with x
    have hp := hk.trans_le (massRoot_lower hk x)
    simp only [Pi.pow_apply,bulk,profileSquare]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * massRoot k x) < 0) 0).mul_const _
  · simp only [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),bulk,profileIntegral hk]
    exact hi

lemma bulkDataMem (hk : 0 < k) (ha : MemLp (sobolevWeight (1/2) a) 2 volume) :
    MemLp (bulk k a) 2 (volume.prod halfLine) := by
  have h := massData ha
  apply bulkMem hk h.aestronglyMeasurable
  have hc : Continuous (@massRoot n k) := by unfold massRoot; fun_prop
  refine (h.norm.integrable_sq.div_const (2*k)).mono' ?_ ?_
  · exact ((h.aestronglyMeasurable.norm.pow 2).aemeasurable.div
      (measurable_const.mul hc.measurable).aemeasurable).aestronglyMeasurable
  filter_upwards with x
  have hp := hk.trans_le (massRoot_lower hk x)
  have hle := massRoot_lower hk x
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

lemma bulkFluxMem (hk : 0 < k) (ha : MemLp (sobolevWeight (1/2) a) 2 volume) :
    MemLp (bulk k (massFlux k a)) 2 (volume.prod halfLine) := by
  have hc : Continuous (@massRoot n k) := by unfold massRoot; fun_prop
  apply bulkMem hk (hc.aestronglyMeasurable.smul (massData ha).aestronglyMeasurable)
  have h : Integrable (fun x => massRoot k x * ‖a x‖^2) := by
    apply (ha.norm.integrable_sq.const_mul (Real.sqrt (1+k^2))).mono'
      (hc.aestronglyMeasurable.mul ((massData ha).aestronglyMeasurable.norm.pow 2))
    filter_upwards with x
    have hp := hk.trans_le (massRoot_lower hk x)
    change ‖massRoot k x * ‖a x‖^2‖ ≤ Real.sqrt (1+k^2) * ‖sobolevWeight (1/2) a x‖^2
    rw [Real.norm_of_nonneg (by positivity), squareWeight, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (massRoot_upper x k) (sq_nonneg _)
  apply (h.div_const 2).congr
  filter_upwards with x
  have hp := hk.trans_le (massRoot_lower hk x)
  change massRoot k x * ‖a x‖^2 / 2 = ‖massRoot k x • a x‖^2 / (2 * massRoot k x)
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  field_simp

def tangentialData (i : Fin n) (a : E n → ℂ) (x : E n) := Complex.I * (x i : ℂ) * a x

lemma bulkTangentialMem (hk : 0 < k) (ha : MemLp (sobolevWeight (1/2) a) 2 volume)
    (i : Fin n) : MemLp (bulk k (tangentialData i a)) 2 (volume.prod halfLine) := by
  refine (bulkFluxMem hk ha).mono ?_ ?_
  · have hc : Continuous (fun p : E n × ℝ => Complex.I * (p.1 i : ℂ)) := by fun_prop
    have he : bulk k (tangentialData i a) = fun p => Complex.I * (p.1 i : ℂ) * bulk k a p := by
      funext p
      simp only [bulk, massProfile, tangentialData, mul_smul_comm]
    rw [he]
    exact hc.aestronglyMeasurable.mul (bulkDataMem hk ha).aestronglyMeasurable
  filter_upwards with p
  have hp := hk.trans_le (massRoot_lower hk p.1)
  have hb : ‖p.1 i‖ ≤ massRoot k p.1 :=
    (PiLp.norm_apply_le p.1 i).trans (Real.le_sqrt_of_sq_le (by nlinarith))
  simp only [bulk,massProfile,massFlux,tangentialData,norm_smul,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  gcongr

abbrev massScale (n : ℕ) : ℂ := ((2 * (Real.pi : ℂ)) ^ n)⁻¹

structure MassTransform (n : ℕ) where
  T : ySpace n ≃L[ℂ] ySpace n
  forward : isYTransform T
  backward : ∀ (f : E n → ℂ) (hf : MemLp f 2 volume), Integrable f →
    ⇑(T.symm hf.toLp) =ᵐ[volume] inverseFourier f
  pairing : ∀ f g, hermitian f g = massScale n * hermitian (T f) (T g)

namespace MassTransform
variable (M : MassTransform n)

lemma exists_transform (n : ℕ) : Nonempty (MassTransform n) := by
  obtain ⟨T,h,hp⟩ := FourierScale.plancherel n
  exact ⟨T,fun f hf hi => (h f hf hi).1,fun f hf hi => (h f hf hi).2,hp⟩

lemma norm_eq : normalized M.T := by
  intro u
  have he := M.pairing u u
  unfold hermitian massScale at he
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hn : (2 * (Real.pi : ℂ))^n ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi)^n ≠ 0 by positivity)
  apply Complex.ofReal_injective
  push_cast
  change (RCLike.ofReal (K := ℂ) ‖M.T u‖)^2 = _ * (RCLike.ofReal (K := ℂ) ‖u‖)^2
  rw [he, mul_inv_cancel_left₀ hn]

lemma inverse_ae (u : ySpace n) :
    ⇑(M.T.symm u) =ᵐ[volume] fun x => massScale n * M.T u (-x) := by
  have hc : u ∈ closure {v : ySpace n | Integrable (⇑v)} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨f, hcp, hf, hcont, hm⟩ :=
      (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
        (by simp) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    refine ⟨hm.toLp _, (hcont.integrable_of_hasCompactSupport hcp).congr hm.coeFn_toLp.symm, ?_⟩
    rw [Lp.dist_def, eLpNorm_congr_ae
      ((EventuallyEq.refl _ (⇑u)).sub hm.coeFn_toLp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_lt
      (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)
  obtain ⟨v,hi,ht⟩ := mem_closure_iff_seq_limit.mp hc
  have h (j : ℕ) : ⇑(M.T.symm (v j)) =ᵐ[volume] fun x => massScale n * M.T (v j) (-x) := by
    have hf := M.forward _ (Lp.memLp (v j)) (hi j)
    have hb := M.backward _ (Lp.memLp (v j)) (hi j)
    rw [Lp.toLp_coeFn] at hf hb
    filter_upwards [hb,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hf]
      with x hx hy
    change M.T (v j) (-x) = fourier _ (-x) at hy
    rw [hx,hy]
    simp [inverseFourier,fourier,dot,inner_neg_right,real_inner_comm x,massScale]
  obtain ⟨σ,hσ,hs⟩ := ySubseq ((M.T.continuous.tendsto _).comp ht)
  obtain ⟨τ,hτ,hr⟩ := ySubseq (((M.T.symm.continuous.tendsto _).comp ht).comp hσ.tendsto_atTop)
  filter_upwards [hr,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hs,
    ae_all_iff.mpr h] with x hx hy he
  exact tendsto_nhds_unique_of_eventuallyEq hx
    ((hy.comp hτ.tendsto_atTop).const_mul (massScale n))
    (Eventually.of_forall fun j => he _)

lemma synthesize {F : E n → ℝ → ℂ} (hf : MemLp (Function.uncurry F) 2 (volume.prod halfLine)) :
    ∃ u : L2 n, hasYTransform M.T u F := by
  let e := fun x : E (n+1) => ((splitLast n x).2,(splitLast n x).1)
  have he : MeasurePreserving e (volumeX n) (volume.prod halfLine) :=
    Measure.measurePreserving_swap.comp (splitLast_preserving n)
  let w := (hf.comp_measurePreserving he).toLp _
  have hw : phys w =ᵐ[volume.prod halfLine] Function.uncurry F := by
    filter_upwards [(phys_preserving n).quasiMeasurePreserving.ae
      (hf.comp_measurePreserving he).coeFn_toLp] with p hp
    simpa only [Function.comp_apply,e,splitLast_point] using! hp
  obtain ⟨v,hv⟩ := exists_relation M.norm_eq M.forward w
  let r := fun p : E n × ℝ => (-p.1,p.2)
  have hr : MeasurePreserving r (volume.prod halfLine) (volume.prod halfLine) :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id halfLine)
  have hu := ((Lp.memLp v).comp_measurePreserving (hr.comp he)).const_smul (massScale n)
  let u := hu.toLp _
  have hu' : phys u =ᵐ[volume.prod halfLine] fun p => massScale n * v (-p.1,p.2) := by
    filter_upwards [(phys_preserving n).quasiMeasurePreserving.ae hu.coeFn_toLp] with p hp
    simpa only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,e,r,splitLast_point] using! hp
  refine ⟨u,hf,?_⟩
  filter_upwards [hv, right_ae hw,right_ae hu',sectionLp_ae (phys_mem w),
    sectionLp_ae (Lp.memLp v), P102.Trace.MemLp_sections (by norm_num) (by simp) (phys_mem u)]
    with t ht hw' hut hwt hvt hm
  refine ⟨hm,?_⟩
  have h1 : hm.toLp _ = M.T.symm (sectionLp volume (phys w) t) := by
    apply Lp.ext
    refine hm.coeFn_toLp.trans (EventuallyEq.trans (g := fun x => massScale n * v (-x,t)) hut ?_)
    refine EventuallyEq.trans ?_ (M.inverse_ae _).symm
    rw [ht]
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hvt]
      with x hx
    exact congrArg (massScale n * ·) hx.symm
  erw [h1,ContinuousLinearEquiv.apply_symm_apply]
  exact EventuallyEq.trans hwt hw'

lemma slices {u : L2 n} (h : hasYTransform M.T u (fun x t => massProfile k a t x))
    (ha : MemLp a 2 volume) :
    ∃ S : ℝ → ySpace n, (ContinuousOn S (Ici 0) ∧
      ∀ᵐ t ∂halfLine, ⇑(S t) =ᵐ[volume] fun y => u (point y t)) ∧
      ∀ t, 0 ≤ t → ⇑(M.T (S t)) =ᵐ[volume] massProfile k a t := by
  obtain ⟨V,hc,he⟩ := massCurve k ha
  refine ⟨fun t => M.T.symm (V t),⟨M.T.symm.continuous.comp_continuousOn hc,?_⟩,?_⟩
  · filter_upwards [h.2,ae_restrict_mem measurableSet_Ioi] with t ht hp
    obtain ⟨hm,ht⟩ := ht
    have eq : M.T (hm.toLp _) = V t := Lp.ext (ht.trans (he t (le_of_lt hp)).symm)
    rw [← eq,ContinuousLinearEquiv.symm_apply_apply]
    exact hm.coeFn_toLp
  · simpa only [ContinuousLinearEquiv.apply_symm_apply] using he

def testTime (k : ℝ) (φ : E (n+1) → ℂ) (x : E n) :=
  ∫ t, (Real.exp (-massRoot k x * t) : ℂ) * conj (tangentialFourier φ x t) ∂halfLine

def testPairingX (u : L2 n) (φ : E (n+1) → ℂ) := ∫ x, u x * conj (φ x) ∂volumeX n

lemma pair {u : L2 n} (h : hasYTransform M.T u (fun x t => massProfile k a t x))
    {φ : E (n+1) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => a x * testTime k φ x) ∧
    testPairingX u φ = massScale n * ∫ x, a x * testTime k φ x := by
  have hm : MemLp φ 2 (volumeX n) := by unfold volumeX euclideanVolume; exact hc.memLp_of_hasCompactSupport hs
  let w := hm.toLp _
  obtain ⟨v,hv⟩ := exists_relation M.norm_eq M.forward w
  let B := fun p : E n × ℝ => bulk k a p * conj (v p)
  have hi : Integrable B (volume.prod halfLine) :=
    h.1.integrable_mul ((Lp.memLp v).star)
  have he : (fun x => ∫ t, B (x,t) ∂halfLine) =ᵐ[volume] fun x => a x * testTime k φ x := by
    filter_upwards [hv.formula M.forward hc hs hm.coeFn_toLp] with x hx
    rw [testTime,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx] with t ht
    simp only [B,bulk,massProfile,Complex.real_smul,ht]
    ring
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [← integral_congr_ae he, ← integral_prod _ hi,integral_prod_symm _ hi,
    ← integral_const_mul]
  let A := fun x => u x * conj (φ x)
  have hai : Integrable A (volumeX n) := (Lp.memLp u).integrable_mul hm.star
  unfold testPairingX
  erw [← (splitLast_preserving n).symm.integral_comp' A,
    integral_prod _ ((splitLast_preserving n).symm.integrable_comp_of_integrable hai)]
  apply integral_congr_ae
  filter_upwards [h.2,hv,sectionLp_ae (phys_mem w),sectionLp_ae (Lp.memLp v),
    right_ae ((phys_preserving n).quasiMeasurePreserving.ae hm.coeFn_toLp)] with t ht hvt hw hv' hw'
  obtain ⟨hu,heq⟩ := ht
  have hp := M.pairing (hu.toLp _) (sectionLp volume (phys w) t)
  rw [hvt] at hp
  unfold hermitian at hp
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at hp
  refine Eq.trans ?_ (hp.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hw,hw'] with y hy hy' hz
    change w (point y t) = φ (point y t) at hz
    simp only [Function.comp_apply,splitLast_symm,A,RCLike.inner_apply,hy,hy',phys,hz]
  · congr 1
    apply integral_congr_ae
    filter_upwards [heq,hv'] with x hx hx'
    simp only [RCLike.inner_apply,hx,hx',B,bulk]

include M in
lemma timeMem {φ : E (n+1) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∀ᵐ x, MemLp (tangentialFourier φ x) 2 halfLine := by
  have hm : MemLp φ 2 (volumeX n) := by
    unfold volumeX euclideanVolume
    exact hc.memLp_of_hasCompactSupport hs
  obtain ⟨v,hv⟩ := exists_relation M.norm_eq M.forward (hm.toLp _)
  filter_upwards [hv.formula M.forward hc hs hm.coeFn_toLp,
    P102.Trace.MemLp_sections (by norm_num) (by simp) (time_mem v)] with x he ht
  exact ht.ae_eq he

include M in
lemma horizontal (k : ℝ) {φ : E (n+1) → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (i : Fin n) :
    ∀ᵐ x, testTime k (coordDeriv i.castSucc φ) x =
      -(Complex.I * (x i : ℂ)) * testTime k φ x := by
  have hd : Continuous (coordDeriv i.castSucc φ) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  filter_upwards [M.timeMem hc.continuous hs,M.timeMem hd (hs.fderiv_apply ℝ _)] with x h g
  have he := (smooth_identity hc hs x i.castSucc).horizontal h g
  unfold testTime
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

lemma point_line (y : E n) (t : ℝ) :
    point y t = point y 0 + t • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext i
  cases i using Fin.lastCases <;> simp

lemma normalIntegral {φ : E (n+1) → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x, coordDeriv (Fin.last n) φ x ∂volumeX n) = -∫ y, φ (point y 0) := by
  have hd : Continuous (coordDeriv (Fin.last n) φ) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (coordDeriv (Fin.last n) φ) (volumeX n) := by
    unfold volumeX euclideanVolume
    exact (hd.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _)).restrict
  erw [← (splitLast_preserving n).symm.integral_comp' (coordDeriv (Fin.last n) φ),
    integral_prod_symm _ ((splitLast_preserving n).symm.integrable_comp_of_integrable hi),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  let L := fun t : ℝ => point y t
  have hl : ContDiff ℝ 1 L := by
    unfold L
    rw [show (fun t : ℝ => point y t) = _ from funext (point_line y)]
    fun_prop
  have hs' : HasCompactSupport (φ ∘ L) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hs.isCompact.image (PiLp.proj (𝕜 := ℝ) 2 (fun _ => ℝ) (Fin.last n)).continuous)
    intro t ht
    exact ⟨point y t,subset_tsupport φ ht, point_last y t⟩
  have hd' (t : ℝ) : HasDerivAt L (EuclideanSpace.single (Fin.last n) (1 : ℝ)) t := by
    have he : L = fun s : ℝ => point y 0 + s • EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
      funext (point_line y)
    rw [he]
    simpa using (((hasDerivAt_id' t).smul_const
      (EuclideanSpace.single (Fin.last n) (1 : ℝ))).const_add (point y 0))
  refine Eq.trans (integral_congr_ae ?_) (hs'.integral_Ioi_deriv_eq
    ((hc.of_le (by simp)).comp hl) 0)
  filter_upwards with t
  rw [Function.comp_apply,splitLast_symm]
  exact (((hc.differentiable (by simp) (L t)).hasFDerivAt.comp_hasDerivAt t (hd' t)).deriv).symm

def decay (r t : ℝ) : ℂ := Real.exp (-r * t)

lemma decay_smooth (r : ℝ) : ContDiff ℝ ∞ (decay r) := by
  exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-r*t)) by fun_prop)

lemma wavePair (k : ℝ) {φ : E (n+1) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (η : E n) :
    (∫ x, φ x * wave η (decay (massRoot k η)) x ∂volumeX n) = conj (testTime k φ η) := by
  let w := wave η (decay (massRoot k η))
  have hi : Integrable (fun x => φ x * w x) (volumeX n) := by
    unfold volumeX euclideanVolume
    exact ((hc.mul (wave_smooth η (decay_smooth _)).continuous).integrable_of_hasCompactSupport
      hs.mul_right).restrict
  erw [← (splitLast_preserving n).symm.integral_comp' (fun x => φ x * w x),
    integral_prod _ ((splitLast_preserving n).symm.integrable_comp_of_integrable hi),
    testTime, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul,starRingEnd_self_apply,Complex.conj_ofReal,tangentialFourier,fourier,
    euclideanVolume,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_apply,splitLast_symm,w,wave,phase_point,point_last,decay]
  ring

lemma vertical (k : ℝ) {φ : E (n+1) → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (η : E n) :
    testTime k (coordDeriv (Fin.last n) φ) η = (massRoot k η : ℂ) * testTime k φ η -
      conj (tangentialFourier φ η 0) := by
  let i := Fin.last n
  let r := massRoot k η
  let w := wave η (decay r)
  have hw : ContDiff ℝ ∞ w := wave_smooth _ (decay_smooth _)
  have hd : Continuous (coordDeriv i φ) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have dw (x : E (n+1)) : coordDeriv i w x = -(r : ℂ) * w x := by
    have he : deriv (decay r) = fun t => -(r : ℂ) * decay r t := by
      funext t
      unfold decay
      simpa [decay,mul_comm] using (((hasDerivAt_id' t).const_mul (-r)).exp.ofReal_comp.deriv)
    rw [show w = wave η (decay r) from rfl,wave_diff η (decay_smooth _),he]
    simp [factor,i,normal,wave]
    ring
  have eq : coordDeriv i (φ * w) = fun x =>
      coordDeriv i φ x * w x - (r : ℂ) * (φ x * w x) := by
    funext x
    have hx := dw x
    unfold coordDeriv at hx ⊢
    rw [fderiv_mul ((hc.differentiable (by simp)) x) ((hw.differentiable (by simp)) x)]
    simp only [add_apply,smul_apply,smul_eq_mul,hx]
    ring
  have hb : (fun y => φ (point y 0) * w (point y 0)) =
      fun y => Complex.exp (-Complex.I * (dot y η : ℂ)) * φ (point y 0) := by
    funext y
    simp [w,wave,phase_point,decay,mul_comm]
  have h0 := normalIntegral (hc.mul hw) (show HasCompactSupport (φ * w) from hs.mul_right)
  have hi {g : E (n+1) → ℂ} (hg : Continuous g) (hs' : HasCompactSupport g) :
      Integrable (fun x => g x * w x) (volumeX n) := by
    unfold volumeX euclideanVolume
    exact ((hg.mul hw.continuous).integrable_of_hasCompactSupport hs'.mul_right).restrict
  change (∫ x, coordDeriv i (φ * w) x ∂volumeX n) = _ at h0
  rw [eq,integral_sub (hi hd (hs.fderiv_apply ℝ _)) ((hi hc.continuous hs).const_mul _),
    integral_const_mul,hb] at h0
  erw [wavePair k hd (hs.fderiv_apply ℝ _) η,wavePair k hc.continuous hs η] at h0
  apply (starRingEnd ℂ).injective
  rw [map_sub,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  change _ - (massRoot k η : ℂ) * _ = -tangentialFourier φ η 0 at h0
  linear_combination h0

def coeff (k : ℝ) (i : Fin (n+1)) (x : E n) : ℂ :=
  factor x i - normal n i * (massRoot k x : ℂ)

@[simp] lemma coeff_last (k : ℝ) (x : E n) :
    coeff k (Fin.last n) x = -(massRoot k x : ℂ) := by simp [coeff,factor,normal]

@[simp] lemma coeff_cast (k : ℝ) (x : E n) (i : Fin n) :
    coeff k i.castSucc x = Complex.I * (x i : ℂ) := by simp [coeff,factor,normal]

lemma bulkDeriv (hk : 0 < k) (ha : MemLp (sobolevWeight (1/2) a) 2 volume)
    (i : Fin (n+1)) :
    MemLp (bulk k (fun x => coeff k i x * a x)) 2 (volume.prod halfLine) := by
  cases i using Fin.lastCases with
  | cast i => simpa only [coeff_cast,tangentialData] using! bulkTangentialMem hk ha i
  | last =>
    refine (bulkFluxMem hk ha).neg.ae_eq (Eventually.of_forall fun p => ?_)
    simp [bulk,massProfile,massFlux,Complex.real_smul]

lemma boundaryZero {φ : E (n+1) → ℂ} (hs : tsupport φ ⊆ X n) (x : E n) :
    tangentialFourier φ x 0 = 0 := by
  have he (y : E n) : φ (point y 0) = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hs _) (by simp [X]))
  simp [tangentialFourier,fourier,he]

include M in
lemma interiorTime (k : ℝ) {φ : E (n+1) → ℂ} (hc : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hx : tsupport φ ⊆ X n) (i : Fin (n+1)) :
    ∀ᵐ x, testTime k (coordDeriv i φ) x = -coeff k i x * testTime k φ x := by
  cases i using Fin.lastCases with
  | cast i => simpa only [coeff_cast] using M.horizontal k hc hs i
  | last =>
    filter_upwards with x
    simp [vertical k hc hs x,boundaryZero hx]

lemma weakDeriv {u v : L2 n} {i : Fin (n+1)}
    (hu : hasYTransform M.T u (fun x t => massProfile k a t x))
    (hv : hasYTransform M.T v (fun x t => massProfile k (fun y => coeff k i y * a y) t x)) :
    weakPartial i u v := by
  intro φ hc hs hx
  let ψ := Complex.conjCLE ∘ φ
  have hψ : ContDiff ℝ ∞ ψ := Complex.conjCLE.contDiff.comp hc
  have ht : tsupport ψ ⊆ tsupport φ :=
    tsupport_comp_subset (g := Complex.conjCLE) (map_zero _) _
  have hψs : HasCompactSupport ψ := hs.of_isClosed_subset (isClosed_tsupport _) ht
  have hd : Continuous (coordDeriv i ψ) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpair : testPairingX v ψ = -testPairingX u (coordDeriv i ψ) := by
    rw [(M.pair hv hψ.continuous hψs).2,(M.pair hu hd (hψs.fderiv_apply ℝ _)).2,
      ← mul_neg, ← integral_neg]
    congr 1
    apply integral_congr_ae
    filter_upwards [M.interiorTime k hψ hψs (ht.trans hx) i] with x he
    rw [he]
    ring
  have hdψ (x : E (n+1)) : coordDeriv i ψ x = conj (coordDeriv i φ x) := by
    unfold coordDeriv ψ
    rw [fderiv_comp x Complex.conjCLE.differentiable.differentiableAt
      (hc.differentiable (by simp) x)]
    rw [Complex.conjCLE.hasFDerivAt.fderiv]
    rfl
  unfold testPairingX at hpair
  simp only [hdψ,ψ,Function.comp_apply,Complex.conjCLE_apply,starRingEnd_self_apply] at hpair
  exact hpair

include M in
lemma greenPoint (k : ℝ) (a : E n → ℂ) {φ : E (n+1) → ℂ} (hc : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) :
    ∀ᵐ x, (∑ i : Fin (n+1), coeff k i x * a x * testTime k (coordDeriv i φ) x) +
      (k : ℂ)^2 * (a x * testTime k φ x) =
      massFlux k a x * conj (tangentialFourier φ x 0) := by
  filter_upwards [ae_all_iff.mpr fun i => M.horizontal k hc hs i] with x hx
  have hd (i : Fin n) : coeff k i.castSucc x * a x * testTime k (coordDeriv i.castSucc φ) x =
      ((x i : ℂ)^2) * (a x * testTime k φ x) := by
    rw [coeff_cast,hx]
    linear_combination -((x i : ℂ)^2 * a x * testTime k φ x) * Complex.I_sq
  have he : (∑ i : Fin n, (x i : ℂ)^2) = (‖x‖ : ℂ)^2 := by
    exact_mod_cast (EuclideanSpace.real_norm_sq_eq x).symm
  have hr : (massRoot k x : ℂ)^2 = (‖x‖ : ℂ)^2 + (k : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ ‖x‖^2+k^2))
  rw [Fin.sum_univ_castSucc]
  simp_rw [hd]
  rw [← Finset.sum_mul, he,coeff_last,vertical k hc hs x,massFlux,Complex.real_smul]
  linear_combination -(a x * testTime k φ x) * hr

lemma green {u : H1 n}
    (hu : hasYTransform M.T u.val.1 (fun x t => massProfile k a t x))
    (hv : ∀ i, hasYTransform M.T (u.val.2 i)
      (fun x t => massProfile k (fun y => coeff k i y * a y) t x)) :
    massGreen k u (massFlux k a) := by
  intro φ hc hs
  let A := fun x => a x * testTime k φ x
  let B := fun i x => coeff k i x * a x * testTime k (coordDeriv i φ) x
  have hp := M.pair hu hc.continuous hs
  have hd (i : Fin (n+1)) : Continuous (coordDeriv i φ) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb (i : Fin (n+1)) := M.pair (hv i) (hd i) (hs.fderiv_apply ℝ _)
  have hi (i : Fin (n+1)) (_ : i ∈ Finset.univ) : Integrable (B i) := (hb i).1
  have hj := integrable_finsetSum Finset.univ hi
  have hm := hp.1.const_mul ((k : ℂ)^2)
  have he := M.greenPoint k a hc hs
  have eq : massForm k u φ = massScale n * ∫ x, massFlux k a x * conj (tangentialFourier φ x 0) := by
    change (∑ i, testPairingX (u.val.2 i) (coordDeriv i φ)) +
      (k : ℂ)^2 * testPairingX u.val.1 φ = _
    rw [← integral_congr_ae he,integral_add hj hm,integral_finsetSum _ hi,integral_const_mul,
      hp.2]
    simp_rw [fun i => (hb i).2]
    unfold B
    rw [← Finset.mul_sum]
    ring
  refine ⟨fun hx => ?_,(hj.add hm).congr he,eq⟩
  simp [eq,boundaryZero hx]

end MassTransform

theorem poissonMass : Expected.poissonMass := by
  intro n k hk
  obtain ⟨M⟩ := MassTransform.exists_transform n
  refine ⟨M.T,M.forward,?_⟩
  intro f a ha
  have hm : MemLp (sobolevWeight (1/2) a) 2 volume := ha.1
  obtain ⟨u,hu⟩ := M.synthesize (F := fun x t => massProfile k a t x) (bulkDataMem hk hm)
  choose v hv using fun i => M.synthesize
    (F := fun x t => massProfile k (fun y => MassTransform.coeff k i y * a y) t x)
    (MassTransform.bulkDeriv hk hm i)
  let U : H1 n := ⟨(u,v),fun i => M.weakDeriv hu (hv i)⟩
  obtain ⟨S,hs,hs'⟩ := M.slices hu (massData hm)
  obtain ⟨W,hw,hw'⟩ := massWeightedCurve k _ hm
  have hb := massFlux_mem k hm
  obtain ⟨N,hn,hn'⟩ := massWeightedCurve k _ hb
  refine ⟨U,S,W,N,hs,hs',hw,hw',?_,hn,hn',realizeWeighted hb,M.green hu hv⟩
  have he : (fun η t => -massProfile k (massFlux k a) t η) =
      (fun x t => massProfile k (fun y => MassTransform.coeff k (Fin.last n) y * a y) t x) := by
    funext x t
    simp [massProfile,massFlux,Complex.real_smul]
  rw [he]
  exact hv _

end JointExpansions.AN19.Flat
