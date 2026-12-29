import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology ComplexConjugate
namespace JointExpansions.AN19.Flat
open Trace Trace.System
namespace Poisson
variable {n : ℕ} (R : System n)
set_option maxHeartbeats 800000

abbrev c (n : ℕ) := ((2 * (Real.pi : ℂ)) ^ n)⁻¹

theorem starCont : Continuous (star : ySpace n → ySpace n) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro f g
  rw [Lp.dist_def,Lp.dist_def]
  congr 1
  rw [eLpNorm_congr_ae ((Lp.coeFn_star f).sub (Lp.coeFn_star g)), ← star_sub,eLpNorm_star]

/-- Extend the L¹ ∩ L² inverse formula to L² by continuity of conjugation. -/
theorem inverse (v : ySpace n) :
    R.S.T.symm v = c n • star (R.S.T (star v)) := by
  obtain ⟨T,ht,_⟩ := FourierScale.plancherel n
  have dense (x : ySpace n) : x ∈ closure {a : ySpace n | Integrable (⇑a)} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨f,hc,hf,hd,hm⟩ := (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le
      (by simp) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    refine ⟨hm.toLp _, (hd.integrable_of_hasCompactSupport hc).congr hm.coeFn_toLp.symm, ?_⟩
    rw [Lp.dist_def, eLpNorm_congr_ae ((EventuallyEq.refl _ (⇑x)).sub hm.coeFn_toLp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_lt
      (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)
  have eq : R.S.T = T := by
    apply DFunLike.ext
    intro x
    refine Set.EqOn.closure (f := ⇑R.S.T) (g := ⇑T) ?_ R.S.T.continuous T.continuous (dense x)
    intro a ha
    have h := Lp.ext ((R.S.agrees _ (Lp.memLp a) ha).trans (ht _ (Lp.memLp a) ha).1.symm)
    simpa using h
  rw [eq]
  refine Set.EqOn.closure (f := ⇑T.symm) (g := fun w => c n • star (T (star w)))
    ?_ T.symm.continuous ((continuous_const (y := c n)).smul (starCont.comp (T.continuous.comp starCont))) (dense v)
  intro a ha
  have h₁ := (ht _ (Lp.memLp a) ha).2
  have h₂ := (ht _ (Lp.memLp a).star (Complex.conjCLE.toContinuousLinearMap.integrable_comp ha)).1
  have hs : (Lp.memLp a).star.toLp _ = star a := Lp.ext
    ((Lp.memLp a).star.coeFn_toLp.trans (Lp.coeFn_star a).symm)
  rw [hs] at h₂
  simp only [Lp.toLp_coeFn] at h₁
  apply Lp.ext
  refine h₁.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [h₂,Lp.coeFn_star (T (star a))] with x hx hy
  simp only [Pi.smul_apply,hy,Pi.star_apply,hx,smul_eq_mul, inverseFourier,fourier,
    Complex.star_def, ← integral_conj,c]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  simp [← Complex.exp_conj, dot, real_inner_comm y x]

abbrev split (n : ℕ) := (splitLast n).trans (MeasurableEquiv.prodComm)

theorem preserve : MeasurePreserving (split n) (volumeX n) (volume.prod halfLine) :=
  Measure.measurePreserving_swap.comp (splitLast_preserving n)

theorem ontoPhys (v : Freq n) : ∃ u : L2 n, phys u =ᵐ[volume.prod halfLine] ⇑v := by
  have h := (Lp.memLp v).comp_measurePreserving preserve
  refine ⟨h.toLp _, ?_⟩
  have he := (phys_preserving n).quasiMeasurePreserving.ae h.coeFn_toLp
  filter_upwards [he] with p hp
  simp only [Function.comp_apply,split,MeasurableEquiv.trans_apply,splitLast_point] at hp
  exact hp

/-- Apply the forward transform to conjugated data and undo the normalization. -/
theorem onto (v : Freq n) : ∃ u, R.A u = v := by
  obtain ⟨w,hw⟩ := ontoPhys (star v)
  obtain ⟨u,hu⟩ := ontoPhys (c n • star (R.A w))
  have hr : relation R.S.T u v := by
    filter_upwards [right_ae hu,right_ae hw,right_ae (Lp.coeFn_star v),
      right_ae (Lp.coeFn_smul (c n) (star (R.A w))), right_ae (Lp.coeFn_star (R.A w)),
      sectionLp_ae (phys_mem u),sectionLp_ae (phys_mem w),sectionLp_ae (Lp.memLp v),
      sectionLp_ae (Lp.memLp (R.A w)),R.rel w] with t a b d e f g h i j k
    have he : sectionLp volume (phys w) t = star (sectionLp volume v t) := by
      apply Lp.ext
      filter_upwards [h,b,d,i,Lp.coeFn_star (sectionLp volume v t)] with x h1 h2 h3 h4 h5
      simp only [h1,h2,h3,h5,Pi.star_apply,h4]
    rw [← ContinuousLinearEquiv.eq_symm_apply, inverse R, ← he,k]
    apply Lp.ext
    filter_upwards [g,a,e,f,j,Lp.coeFn_smul (c n) (star (sectionLp volume (R.A w) t)),
      Lp.coeFn_star (sectionLp volume (R.A w) t)] with x h1 h2 h3 h4 h5 h6 h7
    simp only [h1,h2,h3,h6,Pi.smul_apply,h4,h7,Pi.star_apply,h5]
  exact ⟨u, dist_eq_zero.mp (by rw [relation.dist_eq R.hp (R.rel u) hr,dist_self,mul_zero])⟩

theorem sub (u v : L2 n) : R.A (u-v) = R.A u - R.A v := by
  have h := relation.dist_eq R.hp (R.rel (u-v)) ((R.rel u).sub (R.rel v))
  rw [dist_self,mul_zero,dist_eq_zero] at h
  exact h

theorem smul (z : ℂ) (u : L2 n) : R.A (z • u) = z • R.A u := by
  have hs : phys (z • u) =ᵐ[volume.prod halfLine] z • phys u :=
    (phys_preserving n).quasiMeasurePreserving.ae (Lp.coeFn_smul z u)
  have h : relation R.S.T (z • u) (z • R.A u) := by
    filter_upwards [R.rel u,right_ae hs,right_ae (Lp.coeFn_smul z (R.A u)),
      sectionLp_ae (phys_mem u), sectionLp_ae (phys_mem (z • u)),
      sectionLp_ae (Lp.memLp (R.A u)),sectionLp_ae (Lp.memLp (z • R.A u))]
      with t ht a b d e f g
    have he : sectionLp volume (phys (z • u)) t = z • sectionLp volume (phys u) t := by
      apply Lp.ext
      filter_upwards [a,d,e,Lp.coeFn_smul z (sectionLp volume (phys u) t)] with x h1 h2 h3 h4
      simp only [h3,h1,h4,Pi.smul_apply,h2]
    rw [he,map_smul,ht]
    apply Lp.ext
    filter_upwards [b,f,g,Lp.coeFn_smul z (sectionLp volume (R.A u) t)] with x h1 h2 h3 h4
    simp only [h3,h1,h4,Pi.smul_apply,h2]
  exact dist_eq_zero.mp (by rw [relation.dist_eq R.hp (R.rel _) h,dist_self,mul_zero])

def lin : L2 n →ₗ[ℂ] Freq n :=
  { toFun := R.A
    map_add' := fun x y => by
      have h := sub R (x+y) y
      rw [add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm
    map_smul' := smul R }

theorem normsq (x : L2 n) : ‖lin R x‖ ^ 2 = (2 * Real.pi)^n * ‖x‖ ^ 2 := by
  have h := R.S.norm x
  rw [R.eq] at h
  change ‖R.A x‖ ^ 2 = _
  rw [← lp_square, integral_prod _ (Lp.memLp _).norm.integrable_sq]
  simpa [energy,moment,Function.curry] using h

theorem polar {B C : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] (A : B →ₗ[ℂ] C)
    (r : ℝ) (hr : ∀ x, ‖A x‖ ^ 2 = r * ‖x‖ ^ 2) (x y : B) :
    inner ℂ (A x) (A y) = (r : ℂ) * inner ℂ x y := by
  have hc (v : B) : (RCLike.ofReal (K := ℂ) ‖A v‖)^2 =
      (r : ℂ) * (RCLike.ofReal (K := ℂ) ‖v‖)^2 := by
    change (‖A v‖ : ℂ)^2 = _ * (‖v‖ : ℂ)^2
    exact_mod_cast hr v
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
  simp only [← map_smul, ← map_add, ← map_sub,hc]
  ring

theorem pairing (x y : L2 n) :
    inner ℂ (R.A x) (R.A y) = (2 * (Real.pi : ℂ))^n * inner ℂ x y := by
  have h := polar (lin R) _ (normsq R) x y
  push_cast at h
  exact h

def e (η : E n) (t : ℝ) : ℂ := Real.exp (-t * kappa η)
def m (i : Fin (n+1)) (η : E n) : ℂ := factor η i - normal n i * (kappa η : ℂ)

theorem de (η : E n) (t : ℝ) :
    HasDerivAt (e η) (-(kappa η : ℂ) * e η t) t := by
  unfold e
  simpa [mul_comm] using (((hasDerivAt_id' t).neg.mul_const (kappa η)).exp.ofReal_comp)

theorem es (η : E n) : ContDiff ℝ ∞ (e η) := by
  exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t * kappa η)) by fun_prop)

theorem dw (η : E n) (i : Fin (n+1)) (x : E (n+1)) :
    coordDeriv i (wave η (e η)) x = conj (m i η) * wave η (e η) x := by
  rw [wave_diff η (es η)]
  have hn : conj (normal n i) = normal n i := by unfold normal; split <;> simp
  simp only [wave,m,map_sub,map_mul,hn,factor,Complex.conj_I,Complex.conj_ofReal,
    (de η _).deriv]
  ring

theorem wi (η : E n) {f : E (n+1) → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ X n) :
    (∫ x, f x * wave η (e η) x) = timePair (tangentialFourier f η) (e η) := by
  have hm := (splitLast_preserving n).symm
  have hi : Integrable (fun x => f x * wave η (e η) x) (volumeX n) :=
    ((hf.mul (wave_smooth η (es η)).continuous).integrable_of_hasCompactSupport (μ := volume) hc.mul_right).restrict
  calc
    _ = ∫ x, f x * wave η (e η) x ∂volumeX n := by
      rw [volumeX,euclideanVolume,← integral_indicator (measurable_X n)]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ X n
      · rw [Set.indicator_of_mem hx]
      · simp [hx,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
    _ = _ := by
      erw [← hm.integral_comp' (fun x => f x * wave η (e η) x), integral_prod _
        (hm.integrable_comp_of_integrable hi)]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [tangentialFourier,fourier,euclideanVolume,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [Function.comp_apply,splitLast_symm,wave,phase_point,point_last]
      ring

/-- Integration by parts against one decaying plane wave. The test function
vanishes near the boundary, so the wave itself needs no cutoff. -/
theorem ibp (η : E n) (i : Fin (n+1)) {f : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ X n) :
    timePair (tangentialFourier (coordDeriv i f) η) (e η) =
      -(conj (m i η) * timePair (tangentialFourier f η) (e η)) := by
  have hd : Continuous (coordDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw := wave_smooth η (es η)
  have hwd : Continuous (coordDeriv i (wave η (e η))) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (coordDeriv i f) := hc.fderiv_apply ℝ _
  have h : (∫ x, f x * coordDeriv i (wave η (e η)) x) =
      -(∫ x, coordDeriv i f x * wave η (e η) x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hd.mul hw.continuous).integrable_of_hasCompactSupport hdc.mul_right)
      ((hf.continuous.mul hwd).integrable_of_hasCompactSupport hc.mul_right)
      ((hf.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hw.differentiable (by simp) x)
  rw [← wi η hd hdc ((tsupport_fderiv_apply_subset ℝ _).trans hs),
    ← wi η hf.continuous hc hs,← neg_eq_iff_eq_neg,← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [dw]; ring

/-- The tangential transform has amplitude a times the normal exponential.
The amplitude need not itself belong to L² for second derivatives. -/
def Profile (a : E n → ℂ) (u : L2 n) : Prop :=
  ∀ᵐ η, (fun t => R.A u (η,t)) =ᵐ[halfLine] fun t => e η t * a η

variable {R} {a : E n → ℂ} {u v : L2 n}

theorem Profile.test (hu : Profile R a u) {f : E (n+1) → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (2 * (Real.pi : ℂ))^n * (∫ x, f x * conj (u x) ∂volumeX n) =
      ∫ η, timePair (tangentialFourier f η) (e η) * conj (a η) := by
  have hm : MemLp f 2 (volumeX n) :=
    (hf.memLp_of_hasCompactSupport (μ := volume) hc).restrict (X n)
  let w := hm.toLp f
  have he : (∫ x, f x * conj (u x) ∂volumeX n) = inner ℂ u w := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, show w x = f x from hx]
  rw [he,← pairing R,MeasureTheory.L2.inner_def, integral_prod _
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [hu,(R.rel w).formula R.S.agrees hf hc hm.coeFn_toLp] with η h k
  rw [timePair,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [h,k] with t ht kt
  change R.A u (η,t) = _ at ht
  change R.A w (η,t) = _ at kt
  simp only [RCLike.inner_apply,ht,kt,e,map_mul,Complex.conj_ofReal,mul_assoc]

theorem Profile.weak (hu : Profile R a u) (i : Fin (n+1))
    (hv : Profile R (fun η => m i η * a η) v) : weakPartial i u v := by
  intro φ hp hc hs
  let f := Complex.conjCLE ∘ φ
  have hf : ContDiff ℝ ∞ f := Complex.conjCLE.contDiff.comp hp
  have hfc : HasCompactSupport f := hc.comp_left (map_zero Complex.conjCLE)
  have hfs : tsupport f ⊆ X n :=
    (tsupport_comp_subset (map_zero Complex.conjCLE) φ).trans hs
  have hd : Continuous (coordDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd' (x) : coordDeriv i f x = conj (coordDeriv i φ x) := by
    unfold coordDeriv f
    rw [fderiv_comp _ (Complex.conjCLE.differentiable _) (hp.differentiable (by simp) _),
      ContinuousLinearEquiv.fderiv]
    rfl
  have hz : (2 * (Real.pi : ℂ))^n ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi)^n ≠ 0 by positivity)
  apply (starRingEnd ℂ).injective
  rw [map_neg,← integral_conj,← integral_conj]
  simp only [map_mul]
  simp_rw [mul_comm (conj (v _)),mul_comm (conj (u _)),← hd']
  apply mul_left_cancel₀ hz
  change _ * (∫ x, f x * conj (v x) ∂volumeX n) = _
  rw [hv.test hf.continuous hfc,mul_neg,hu.test hd (hfc.fderiv_apply ℝ _),← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with η
  rw [ibp η i hf hfc hfs,map_mul]
  ring

theorem pos (η : E n) : 0 < kappa η := lt_of_lt_of_le zero_lt_one (k_one η)

theorem sq (η : E n) (z : ℂ) :
    Integrable (fun t => ‖e η t * z‖ ^ 2) halfLine ∧
    (∫ t, ‖e η t * z‖ ^ 2 ∂halfLine) = ‖z‖ ^ 2 / (2 * kappa η) := by
  have hk : -2 * kappa η < 0 := mul_neg_of_neg_of_pos (by norm_num) (pos η)
  have h (t : ℝ) : ‖e η t * z‖ ^ 2 = Real.exp (-2 * kappa η * t) * ‖z‖ ^ 2 := by
    rw [norm_mul,mul_pow,e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      pow_two,← Real.exp_add]
    ring_nf
  simp_rw [h]
  refine ⟨(integrableOn_exp_mul_Ioi hk 0).mul_const _, ?_⟩
  rw [integral_mul_const,integral_exp_mul_Ioi hk]
  simp
  ring

theorem realize (R : System n) {g : ySpace n} (hg : Integrable (boundaryDensity 3 g))
    (ha : Measurable a) (hb : ∀ η, ‖a η‖ ≤ kappa η ^ 2 * ‖g η‖) :
    ∃ u, Profile R a u := by
  let F : E n × ℝ → ℂ := fun p => e p.1 p.2 * a p.1
  have hf : Measurable F := by unfold F e kappa rho; fun_prop
  have hm : MemLp F 2 (volume.prod halfLine) := by
    rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    apply (integrable_prod_iff (hf.stronglyMeasurable.norm.pow 2).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun η => (sq η (a η)).1, ?_⟩
    have he (η : E n) : (∫ t, ‖‖F (η,t)‖ ^ 2‖ ∂halfLine) =
        ‖a η‖ ^ 2 / (2 * kappa η) := by
      simp only [Real.norm_eq_abs,abs_pow,abs_norm]
      exact (sq η (a η)).2
    change Integrable (fun η => ∫ t, ‖‖F (η,t)‖ ^ 2‖ ∂halfLine) volume
    simp_rw [he]
    apply hg.mono' (by apply Measurable.aestronglyMeasurable; unfold kappa rho; fun_prop)
    filter_upwards [] with η
    have hk := pos η
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    unfold boundaryDensity
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hb η) 2,
      show 0 ≤ kappa η ^ 4 * ‖g η‖ ^ 2 by positivity]
  obtain ⟨u,hu⟩ := onto R (hm.toLp _)
  exact ⟨u,by unfold Profile; rw [hu]; exact Measure.ae_ae_of_ae_prod hm.coeFn_toLp⟩

@[simp] theorem ml (η : E n) : m (Fin.last n) η = -(kappa η : ℂ) := by
  simp [m,factor,normal]

@[simp] theorem mtan (i : Fin n) (η : E n) : m i.castSucc η = Complex.I * (η i : ℂ) := by
  simp [m,factor,normal]

theorem mm (i : Fin (n+1)) : Measurable (m i) := by
  cases i using Fin.lastCases with
  | last => simp only [funext (@ml n)]; unfold kappa rho; fun_prop
  | cast i => simp only [funext (mtan i)]; fun_prop

theorem mb (i : Fin (n+1)) (η : E n) : ‖m i η‖ ≤ kappa η := by
  cases i using Fin.lastCases with
  | last => simp [abs_of_pos (pos η)]
  | cast i =>
    rw [mtan,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    exact le_trans (PiLp.norm_apply_le η i)
      (Real.le_sqrt_of_sq_le (by nlinarith))

structure Jet (R : System n) (g : ySpace n) (w : H2 n) : Prop where
  base : Profile R g (U w)
  first : ∀ i, Profile R (fun η => m i η * g η) (w.val.1.val.2 i)
  second : ∀ i j, Profile R (fun η => m i η * (m j η * g η)) (w.val.2 i j)

theorem construct (R : System n) (g : DirichletData R.S.T) :
    ∃ w, Jet R (R.S.T g.val) w := by
  let b := R.S.T g.val
  have hb : Measurable (⇑b) := (Lp.stronglyMeasurable b).measurable
  obtain ⟨u,hu⟩ := realize R g.property hb (fun η =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (k_one η)))
  have h1 (i : Fin (n+1)) : ∃ v, Profile R (fun η => m i η * b η) v := by
    apply realize R g.property ((mm i).mul hb)
    intro η
    simp only [Pi.mul_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((mb i η).trans (by nlinarith [k_one η])) (norm_nonneg _)
  have h2 (i j : Fin (n+1)) : ∃ v, Profile R (fun η => m i η * (m j η * b η)) v := by
    apply realize R g.property ((mm i).mul ((mm j).mul hb))
    intro η
    simp only [Pi.mul_apply]
    rw [norm_mul,norm_mul,← mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mb i η) (mb j η) (norm_nonneg _) (pos η).le)
      (norm_nonneg _)
  choose v hv using h1
  choose w hw using h2
  exact ⟨⟨(⟨(u,v),fun i => hu.weak i (hv i)⟩,w),fun i j => (hv j).weak i (hw i j)⟩,hu,hv,hw⟩

theorem Profile.slice (h : Profile R a u) :
    ∀ᵐ η, R.S.A u η =ᵐ[halfLine] fun t => e η t * a η := by
  rw [R.eq]; exact h

theorem Profile.subProfile {b d : E n → ℂ} (h : Profile R a u) (k : Profile R b v)
    (hd : ∀ᵐ η, d η = a η - b η) : Profile R d (u-v) := by
  unfold Profile
  rw [sub]
  filter_upwards [h,k,hd,Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (R.A u) (R.A v))]
    with η h1 h2 h3 h4
  filter_upwards [h1,h2,h4] with t ht kt lt
  simp only [lt,Pi.sub_apply,ht,kt,h3,mul_sub]

variable {g : ySpace n} {w : H2 n}

theorem Jet.diff {b : ySpace n} {v : H2 n} (h : Jet R g w) (k : Jet R b v) :
    Jet R (g-b) (subGraph w v) := by
  refine ⟨h.base.subProfile k.base (Lp.coeFn_sub _ _),fun i =>
    (h.first i).subProfile (k.first i) ?_, fun i j =>
    (h.second i j).subProfile (k.second i j) ?_⟩ <;>
    filter_upwards [Lp.coeFn_sub g b] with η he <;> simp only [he,Pi.sub_apply,mul_sub]

theorem Profile.energy_eq (h : Profile R a u) (j : ℕ) :
    energy j (R.S.A u) = ∫ η, kappa η ^ (2*j) * (‖a η‖ ^ 2 / (2 * kappa η)) := by
  apply integral_congr_ae
  filter_upwards [h.slice] with η he
  rw [moment,← (sq η (a η)).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

/-- Each of the three weighted energies contributes half the boundary integral.
The mixed term occurs twice in the comparison graph norm. -/
theorem Jet.bound (h : Jet R g w) :
    (2 * Real.pi)^n * h2Norm w ^ 2 ≤ 2 * ∫ η, boundaryDensity 3 g η := by
  apply le_trans (mul_le_mul_of_nonneg_left (graph_comparison w).1 (by positivity))
  rw [← R.S.second_identity]
  let B := ∫ η, boundaryDensity 3 g η
  have e0 : energy 2 (R.S.A (U w)) = B / 2 := by
    unfold B
    rw [h.base.energy_eq,← integral_div]
    apply integral_congr_ae
    filter_upwards [] with η
    have hk := pos η
    unfold boundaryDensity
    field_simp
    ring
  have e1 : energy 1 (R.S.A (V w)) = B / 2 := by
    unfold B
    rw [(h.first (Fin.last n)).energy_eq,← integral_div]
    apply integral_congr_ae
    filter_upwards [] with η
    have hk := pos η
    rw [ml,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    unfold boundaryDensity
    field_simp
  have e2 : energy 0 (R.S.A (W w)) = B / 2 := by
    unfold B
    rw [(h.second (Fin.last n) (Fin.last n)).energy_eq,← integral_div]
    apply integral_congr_ae
    filter_upwards [] with η
    have hk := pos η
    rw [ml,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    unfold boundaryDensity
    field_simp
    ring
  change energy 2 (R.S.A (U w)) + 2 * energy 1 (R.S.A (V w)) + energy 0 (R.S.A (W w)) ≤ 2 * B
  linarith

theorem Profile.unique (h : Profile R a u) (k : Profile R a v) : u = v := by
  have hz := (h.subProfile (d := fun _ => 0) k (Eventually.of_forall fun _ => (sub_self _).symm)).energy_eq 0
  rw [R.S.norm] at hz
  have hp : (2 * Real.pi)^n ≠ 0 := by positivity
  simpa [hp,sub_eq_zero] using hz

theorem sum_m (η : E n) : ∑ i, m i η * m i η = 1 := by
  rw [Fin.sum_univ_castSucc,ml]
  have H (i : Fin n) : m i.castSucc η * m i.castSucc η = -((η i : ℂ)^2) := by
    rw [mtan,← pow_two,mul_pow,Complex.I_sq,neg_one_mul]
  simp_rw [H]
  rw [Finset.sum_neg_distrib,neg_mul_neg,← pow_two,← Complex.ofReal_pow,
    kappa,rho,Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

theorem Jet.eq_zero (h : Jet R g w) : weakL w = 0 := by
  have add (x y : L2 n) : R.A (x+y) = R.A x + R.A y := map_add (lin R) x y
  have hs (s : Finset (Fin (n+1))) :
      Profile R (fun η => (∑ i ∈ s, m i η * m i η) * g η) (∑ i ∈ s, w.val.2 i i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,zero_mul]
      have hz : R.A 0 = 0 := map_zero (lin R)
      unfold Profile
      rw [hz]
      simp only [mul_zero]
      exact Measure.ae_ae_of_ae_prod (Lp.coeFn_zero _ _ _)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      unfold Profile
      rw [add]
      filter_upwards [h.second i i,ih,Measure.ae_ae_of_ae_prod
        (Lp.coeFn_add (R.A (w.val.2 i i)) (R.A (∑ j ∈ s, w.val.2 j j)))] with η a b c
      filter_upwards [a,b,c] with t ha hb hc
      simp only [hc,Pi.add_apply,ha,hb]
      ring
  have ht := hs Finset.univ
  simp only [sum_m,one_mul] at ht
  exact sub_eq_zero.mpr (h.base.unique ht)

theorem endpoint_eq (η : E n) {f d : ℝ → ℂ} {z b : ℂ}
    (hf : f =ᵐ[halfLine] fun t => e η t * b)
    (hd : d =ᵐ[halfLine] fun t => e η t * (m (Fin.last n) η * b))
    (he : sliceEndpoint f d z) : z = b := by
  have calcI (t : ℝ) (ht : 0 ≤ t) :
      (∫ s in (0:ℝ)..t, d s) = e η t * b - b := by
    let q := fun s => e η s * (m (Fin.last n) η * b)
    have hh (s : ℝ) : HasDerivAt (fun y => e η y * b) (q s) s := by
      convert (de η s).mul_const b using 1
      unfold q
      rw [ml]; ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ => hh x) (((es η).continuous.mul continuous_const).intervalIntegrable _ _)
    have ez : e η 0 = 1 := by simp [e]
    rw [ez,one_mul] at hi
    refine Eq.trans ?_ hi
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    exact integral_congr_ae (hd.filter_mono (ae_mono (Measure.restrict_mono
      (show Ioc 0 t ⊆ Ioi (0:ℝ) from fun _ hx => hx.1) le_rfl)))
  have hh : (∫ _ in Ioc (0:ℝ) 1, z) = ∫ _ in Ioc (0:ℝ) 1, b := by
    apply integral_congr_ae
    have hle := ae_mono (Measure.restrict_mono
      (show Ioc 0 1 ⊆ Ioi (0:ℝ) from fun _ hx => hx.1) (le_refl (volume : Measure ℝ)))
    unfold sliceEndpoint at he
    filter_upwards [he.filter_mono hle,hf.filter_mono hle,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t a c ht
    rw [c,calcI t ht.1.le] at a
    linear_combination -a
  simpa [Real.volume_real_Ioc] using hh

theorem Jet.traces {d b : ySpace n} (h : Jet R g w) (k : R.good w d b) :
    R.S.T d = g ∧ (⇑(R.S.T b) =ᵐ[volume] fun η => (kappa η : ℂ) * g η) := by
  have he := ((k.and h.base.slice).and (h.first (Fin.last n)).slice).and
    (h.second (Fin.last n) (Fin.last n)).slice
  constructor
  · apply Lp.ext
    filter_upwards [he] with η hh
    exact endpoint_eq η hh.1.1.2 hh.1.2 hh.1.1.1.1
  · filter_upwards [he] with η hh
    have ht := endpoint_eq η hh.1.2 hh.2 hh.1.1.1.2
    simpa using ht

theorem Jet.transform (h : Jet R g w) :
    hasYTransform R.S.T (U w) (poissonProfile g) := by
  have hm : Measurable (Function.uncurry (poissonProfile g)) := by
    have hg := (Lp.stronglyMeasurable g).measurable
    unfold Function.uncurry poissonProfile kappa rho
    fun_prop
  have he : ⇑(R.A (U w)) =ᵐ[volume.prod halfLine] Function.uncurry (poissonProfile g) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable hm)).mpr h.base
  refine ⟨(Lp.memLp _).ae_eq he, ?_⟩
  filter_upwards [(R.rel (U w)).toTransform.2,right_ae he] with t ht heq
  obtain ⟨p,hp⟩ := ht
  exact ⟨p,hp.trans heq⟩

end Poisson

theorem tracePoisson : Expected.tracePoisson := by
  intro n
  obtain ⟨R⟩ := Trace.system_exists n
  choose d b ht using R.exists_good
  choose K hk using Poisson.construct R
  refine ⟨R.S.T,d,b,K,R.S.agrees,R.hp,R.S.second_estimate,?_,?_⟩
  · intro u
    refine ⟨R.agree (ht u),(R.bounds (ht u)).1,(R.bounds (ht u)).2,fun v => ?_⟩
    rw [← Trace.sub_norm]
    exact R.bounds (R.good_sub (ht u) (ht v))
  · intro g
    obtain ⟨h1,h2⟩ := (hk g).traces (ht (K g))
    refine ⟨(hk g).transform,(hk g).eq_zero,R.S.T.injective h1,h2,(hk g).bound,fun v => ?_⟩
    rw [map_sub,← Trace.sub_norm]
    exact ((hk g).diff (hk v)).bound

end JointExpansions.AN19.Flat
