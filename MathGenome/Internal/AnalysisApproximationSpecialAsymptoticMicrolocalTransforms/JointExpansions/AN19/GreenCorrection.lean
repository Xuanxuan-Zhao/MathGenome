import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfResolvent
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GreenCorrection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D01_04

noncomputable section
open MeasureTheory Filter
namespace JointExpansions.AN19.Flat.Green
open Trace
variable {n : ℕ}
set_option maxHeartbeats 800000

theorem slice_bound (η : E n) (f : ℝ → ℂ) (hf : MemLp f 2 halfLine) :
    kappa η * ‖∫ s, Poisson.e η s * f s ∂halfLine‖^2 ≤
      (∫ s, ‖f s‖^2 ∂halfLine) / 2 := by
  have hs := Poisson.sq η 1
  simp only [mul_one,norm_one,one_pow] at hs
  have he : MemLp (Poisson.e η) 2 halfLine :=
    (memLp_two_iff_integrable_sq_norm (Poisson.es η).continuous.aestronglyMeasurable).mpr hs.1
  have eq : (∫ s, Poisson.e η s * f s ∂halfLine) =
      inner ℂ he.toLp hf.toLp := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he.coeFn_toLp,hf.coeFn_toLp] with s a b
    rw [RCLike.inner_apply,a,b]
    unfold Poisson.e
    rw [Complex.conj_ofReal,mul_comm]
  have ns (g : ℝ → ℂ) (h : MemLp g 2 halfLine) :
      ‖h.toLp‖^2 = ∫ s, ‖g s‖^2 ∂halfLine := by
    rw [← lp_square]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with s a
    rw [a]
  have hk := Poisson.pos η
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) he.toLp hf.toLp) 2) hk.le)
  rw [mul_pow,ns,ns,hs.2]
  exact le_of_eq (by field_simp)

theorem transfer_exists (R : System n) : ∃ T, transfer R.S.T R.S.A T := by
  suffices ∀ f : L2 n, ∃ a : ySpace n,
      ⇑(R.S.T a) =ᵐ[volume] laplace (R.S.A f) ∧
      Integrable (boundaryDensity 1 (R.S.T a)) ∧
      (∫ η, boundaryDensity 1 (R.S.T a) η) ≤ (2 * Real.pi)^n * ‖f‖^2 / 2 by
    choose T ht using this
    exact ⟨T,fun f => ⟨R.S.represents f,ht f⟩⟩
  intro f
  let z := laplace (R.S.A f)
  have hz : Measurable z := by
    unfold z laplace
    rw [R.eq]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply StronglyMeasurable.mul _ (Lp.stronglyMeasurable _)
    unfold kappa rho
    fun_prop
  have hm : ∀ᵐ η, MemLp (R.S.A f η) 2 halfLine := by
    rw [R.eq]
    exact P102.Trace.MemLp_sections (by norm_num) (by simp) (time_mem (R.A f))
  let w := fun η => kappa η * ‖z η‖^2
  have hb : w ≤ᵐ[volume] (fun η => moment 0 (R.S.A f) η / 2) := by
    filter_upwards [hm] with η h
    simpa only [moment,mul_zero,pow_zero,one_mul] using
      (show w η ≤ (∫ s, ‖R.S.A f η s‖^2 ∂halfLine) / 2 from slice_bound η _ h)
  have hi : Integrable w := by
    apply ((R.S.finite f).div_const 2).mono' (by
      apply Measurable.aestronglyMeasurable
      unfold w kappa rho
      fun_prop)
    filter_upwards [hb] with η h
    have hk := Poisson.pos η
    rwa [Real.norm_of_nonneg (show 0 ≤ w η by unfold w; positivity)]
  have hl : MemLp z 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mpr
    apply hi.mono' (by fun_prop)
    filter_upwards [] with η
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (k_one η)
  refine ⟨R.S.T.symm hl.toLp,?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have he : boundaryDensity 1 hl.toLp =ᵐ[volume] w := by
    filter_upwards [hl.coeFn_toLp] with η a
    simp [boundaryDensity,w,a]
  refine ⟨hl.coeFn_toLp,hi.congr he.symm,?_⟩
  rw [integral_congr_ae he,← R.S.norm,energy,← integral_div]
  exact integral_mono_ae hi ((R.S.finite f).div_const _) hb


theorem negative_profile {Y : Transform n} {u : L2 n} {a : ySpace n}
    (hu : hasYTransform Y u (poissonProfile a))
    (F : E n → ℝ → ℂ)
    (h : ∀ᵐ η, ∀ t, F η t = -(poissonProfile a η t)) :
    hasYTransform Y (-u) F := by
  constructor
  · apply hu.1.neg.ae_eq
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := halfLine)).ae h] with p hp
    exact (hp p.2).symm
  · have he : phys (-u) =ᵐ[volume.prod halfLine] -phys u :=
      (phys_preserving n).quasiMeasurePreserving.ae (Lp.coeFn_neg u)
    filter_upwards [hu.2,right_ae he] with t ht heq
    obtain ⟨p,hp⟩ := ht
    have hm : MemLp (fun y => (-u) (point y t)) 2 volume :=
      p.neg.ae_eq (EventuallyEq.symm heq)
    refine ⟨hm,?_⟩
    have eq : hm.toLp = -p.toLp := by
      apply Lp.ext
      filter_upwards [hm.coeFn_toLp,heq,Lp.coeFn_neg p.toLp,p.coeFn_toLp] with y hy h1 h2 h3
      rw [hy,h2,Pi.neg_apply,h3]
      exact h1
    rw [eq,map_neg]
    filter_upwards [Lp.coeFn_neg (Y p.toLp),hp,h] with η h1 h2 h3
    rw [h1,Pi.neg_apply,h2,h3]

theorem kernel_factor {Y : Transform n} {u : L2 n} {a : ySpace n}
    (hu : hasYTransform Y u (poissonProfile a))
    (A : E n → ℝ → ℂ) (c : E n → ℂ)
    (ha : ∀ᵐ η, a η = -(c η * laplace A η)) :
    hasYTransform Y (-u) (fun η t =>
      ∫ s, c η * (Real.exp (-kappa η * (t+s)) : ℂ) * A η s ∂halfLine) := by
  apply negative_profile hu
  filter_upwards [ha] with η he
  intro t
  rw [poissonProfile,he,mul_neg,neg_neg,laplace,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [show -kappa η * (t+s) = -t*kappa η + -s*kappa η by ring,
    Real.exp_add,Complex.ofReal_mul]
  ring

theorem robin_multiplier (Y : Transform n) {β : ℝ} (hb : 0 ≤ β) :
    ∃ M : Data Y 1 → DirichletData Y, ∀ g,
      (∀ᵐ η, Y (M g).val η = ((kappa η : ℂ) + β)⁻¹ * Y g.val η) ∧
      (∫ η, boundaryDensity 3 (Y (M g).val) η) ≤
        ∫ η, boundaryDensity 1 (Y g.val) η := by
  suffices ∀ g : Data Y 1, ∃ a : DirichletData Y,
      (∀ᵐ η, Y a.val η = ((kappa η : ℂ) + β)⁻¹ * Y g.val η) ∧
      (∫ η, boundaryDensity 3 (Y a.val) η) ≤
        ∫ η, boundaryDensity 1 (Y g.val) η by
    choose M h using this
    exact ⟨M,h⟩
  intro g
  let z := fun η => ((kappa η : ℂ) + β)⁻¹ * Y g.val η
  have hz : Measurable z := by
    have ha := (Lp.stronglyMeasurable (Y g.val)).measurable
    unfold z kappa rho
    fun_prop
  let w := fun η => kappa η ^ 3 * ‖z η‖ ^ 2
  have hw : w ≤ boundaryDensity 1 (Y g.val) := by
    intro η
    have hk := Poisson.pos η
    unfold w z boundaryDensity
    rw [pow_one,norm_mul,norm_inv,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk.le (show kappa η ≤ kappa η + β by linarith) 2) hk.le]
  have hi : Integrable w := by
    apply g.property.mono' (by
      apply Measurable.aestronglyMeasurable
      unfold w kappa rho
      fun_prop)
    filter_upwards [] with η
    have hk := Poisson.pos η
    rw [Real.norm_of_nonneg (show 0 ≤ w η by unfold w; positivity)]
    exact hw η
  have hl : MemLp z 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mpr
    apply hi.mono' (by fun_prop)
    filter_upwards [] with η
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (k_one η))
  have he : boundaryDensity 3 (Y (Y.symm hl.toLp)) =ᵐ[volume] w := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    filter_upwards [hl.coeFn_toLp] with η a
    simp [boundaryDensity,w,a]
  refine ⟨⟨Y.symm hl.toLp,hi.congr he.symm⟩,?_,?_⟩
  · simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact hl.coeFn_toLp
  · exact (integral_congr_ae he).le.trans (integral_mono hi g.property hw)

theorem dirichlet_kernel {Y : Transform n} {u : L2 n} {a : ySpace n}
    (hu : hasYTransform Y u (poissonProfile a))
    (A : E n → ℝ → ℂ) (ha : ∀ᵐ η, a η = laplace A η / (2 * kappa η)) :
    hasYTransform Y (-u) (fun η t =>
      ∫ s, -(Real.exp (-kappa η * (t+s)) : ℂ) / (2 * kappa η) * A η s ∂halfLine) := by
  have h := kernel_factor hu A (fun η => -1 / (2 * (kappa η : ℂ))) (by
    filter_upwards [ha] with η hη
    rw [hη]
    ring)
  convert h using 1
  funext η t
  apply integral_congr_ae
  filter_upwards [] with s
  ring

theorem robin_kernel {Y : Transform n} {u : L2 n} {a d b : ySpace n}
    (hu : hasYTransform Y u (poissonProfile a))
    (A : E n → ℝ → ℂ) (β : ℝ)
    (hm : ∀ᵐ η, a η = ((kappa η : ℂ) + β)⁻¹ * Y (b + (β : ℂ) • d) η)
    (hq : ∀ᵐ η, Y d η = laplace A η / (2 * kappa η) ∧
      Y b η = -(laplace A η) / 2) :
    hasYTransform Y (-u) (fun η t =>
      ∫ s, ((kappa η : ℂ) - β) / (kappa η + (β : ℂ)) *
        Real.exp (-kappa η * (t+s)) / (2 * kappa η) * A η s ∂halfLine) := by
  have h := kernel_factor hu A
    (fun η => ((kappa η : ℂ) - β) / (kappa η + (β : ℂ)) / (2 * kappa η)) (by
      rw [map_add,map_smul] at hm
      filter_upwards [hm,hq,Lp.coeFn_add (Y b) ((β : ℂ) • Y d),
        Lp.coeFn_smul (β : ℂ) (Y d)] with η he hη h1 h2
      rw [he,h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,hη.1,hη.2]
      have hk : (kappa η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Poisson.pos η).ne'
      field_simp
      ring)
  convert h using 1
  funext η t
  apply integral_congr_ae
  filter_upwards [] with s
  ring


section PastProof
open ExpandedFA.Sobolev.OneDimensional Set
open scoped Topology

theorem exp_mem (η : E n) : MemLp (Poisson.e η) 2 halfLine := by
  apply (memLp_two_iff_integrable_sq_norm (Poisson.es η).continuous.aestronglyMeasurable).mpr
  simpa only [mul_one] using (Poisson.sq η 1).1

theorem laplace_derivative (η : E n) {f g : ℝ → ℂ} {z : ℂ}
    (hf : MemLp f 2 halfLine) (hg : MemLp g 2 halfLine) (hz : sliceEndpoint f g z) :
    (∫ t, Poisson.e η t * g t ∂halfLine) =
      (kappa η : ℂ) * (∫ t, Poisson.e η t * f t ∂halfLine) - z := by
  let v := fun t => z + prim g t
  have hv : MemLp v 2 halfLine := hf.ae_eq (ep_prim hz)
  have hc : Continuous v := continuous_const.add (prim_cont hg)
  let e := Poisson.e η
  have he : Continuous e := (Poisson.es η).continuous
  let d := fun t => -(kappa η : ℂ) * e t * v t + e t * Trace.ext g t
  have hd : LocallyIntegrable d volume :=
    (((continuous_const.mul he).mul hc).locallyIntegrable).add ((localExt hg).continuous_mul he)
  have hder : ∀ᵐ t ∂volume, HasDerivAt (fun x => e x * v x) (d t) t := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (localExt hg)] with t ht
    have h : HasDerivAt v (Trace.ext g t) t := (ht 0).const_add z
    exact (Poisson.de η t).mul h
  have ht (b : ℝ) : (∫ t in (0:ℝ)..b, d t) = e b * v b - z := by
    have ha : AbsolutelyContinuousOnInterval v 0 b :=
      (show LipschitzWith 0 (fun _ : ℝ => z) from LipschitzWith.const z).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (integral_primitive_absolutelyContinuous (fun _ _ =>
          ((localExt hg).integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0 b 0)
    have h1 : AbsolutelyContinuousOnInterval e 0 b :=
      ((Poisson.es η).of_le (by simp) |>.contDiffOn).absolutelyContinuousOnInterval
    have h2 : AbsolutelyContinuousOnInterval (fun x => e x * v x) 0 b := h1.smul ha
    have h3 := integral_eq_sub_of_absolutelyContinuous_of_ae_hasDerivAt h2 hd
      (hder.mono (fun _ h _ => h))
    simpa [v,prim,e,Poisson.e] using h3
  have heq : d =ᵐ[halfLine] fun t => -(kappa η : ℂ) * (e t * f t) + e t * g t := by
    filter_upwards [ep_prim hz,ae_restrict_mem (μ := volume) measurableSet_Ioi] with t h ht
    change f t = v t at h
    simp [d,h,Trace.ext,ht,mul_assoc]
  have h1 := ((exp_mem η).integrable_mul hf).const_mul (-(kappa η : ℂ))
  have h2 := (exp_mem η).integrable_mul hg
  have hi : Integrable d halfLine := (h1.add h2).congr heq.symm
  have lim := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).add_const z
  have hl : Tendsto (fun b => e b * v b) atTop (𝓝 ((∫ t, d t ∂halfLine) + z)) := by
    refine lim.congr' (Eventually.of_forall fun b => ?_)
    exact (congrArg (· + z) (ht b)).trans (sub_add_cancel _ _)
  have hif : IntegrableAtFilter (fun b => e b * v b) atTop :=
    ⟨Ioi 0,Ioi_mem_atTop _,(exp_mem η).integrable_mul hv⟩
  have hz' := IntegrableAtFilter.eq_zero_of_tendsto hif (by
    intro s hs
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb) hl
  erw [integral_congr_ae heq,integral_add h1 h2,integral_const_mul] at hz'
  simp only [Pi.mul_apply] at hz'
  linear_combination hz'

open Trace.System

theorem normal_equation (R : System n) (u : H2 n) :
    ∀ᵐ η, R.S.A (weakL u) η =ᵐ[halfLine] fun t =>
      (kappa η : ℂ)^2 * R.S.A (U u) η t - R.S.A (W u) η t := by
  let a := fun i : Fin n => u.val.2 i.castSucc i.castSucc
  have h1 := ae_all_iff.mpr fun i : Fin n =>
    R.S.horizontal i _ _ (u.val.1.property i.castSucc)
  have h2 := ae_all_iff.mpr fun i : Fin n =>
    R.S.horizontal i _ _ (u.property i.castSucc i.castSucc)
  have hs : ∀ᵐ η, R.S.A (∑ i, a i) η =ᵐ[halfLine]
      fun t => ∑ i, R.S.A (a i) η t := by
    simp only [R.eq, Function.curry_apply]
    rw [show R.A (∑ i, a i) = ∑ i, R.A (a i) from map_sum (Poisson.lin R) a _]
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Lp.coeFn_finsetSum Finset.univ (fun i => R.A (a i)))] with η hh
    filter_upwards [hh] with t ht
    rw [Function.curry_apply,ht,Finset.sum_apply]
  have he : weakL u = U u - (∑ i, a i) - W u := by
    rw [weakL,Fin.sum_univ_castSucc,← sub_sub]
  rw [he]
  filter_upwards [R.sub (U u - ∑ i, a i) (W u),R.sub (U u) (∑ i, a i),hs,h1,h2]
    with η p q r s v
  filter_upwards [p,q,r,ae_all_iff.mpr s,ae_all_iff.mpr v] with t hp hq hr h1 h2
  rw [hp,Pi.sub_apply,hq,Pi.sub_apply,hr]
  have hh (i : Fin n) : R.S.A (a i) η t =
      -((η i : ℂ)^2) * R.S.A (U u) η t := by
    unfold a U
    rw [h2 i,h1 i,← mul_assoc,← pow_two,mul_pow,Complex.I_sq,neg_one_mul]
  simp_rw [hh]
  rw [← Finset.sum_mul,Finset.sum_neg_distrib,← Complex.ofReal_pow,kappa,rho,
    Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

theorem positive_trace {R : System n} {u : H2 n} {d b : ySpace n}
    (h : R.good u d b) :
    ∀ᵐ η, laplace (R.S.A (weakL u)) η =
      (kappa η : ℂ) * R.S.T d η - R.S.T b η := by
  filter_upwards [h,R.weak1 u,R.weak2 u,normal_equation R u] with η hz ha hb he
  have h1 := laplace_derivative η ha.1 ha.2.1 hz.1
  have h2 := laplace_derivative η hb.1 hb.2.1 hz.2
  have heq : laplace (R.S.A (weakL u)) η =
      ∫ t, (kappa η : ℂ)^2 * (Poisson.e η t * R.S.A (U u) η t) -
        Poisson.e η t * R.S.A (W u) η t ∂halfLine := by
    unfold laplace
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht,Poisson.e]
    ring
  erw [heq,integral_sub (((exp_mem η).integrable_mul ha.1).const_mul _)
    ((exp_mem η).integrable_mul hb.2.1),integral_const_mul]
  simp only [Pi.mul_apply]
  rw [h2,h1]
  ring

theorem endpoint_pair {R : System n} {u : H2 n} {d b : ySpace n}
    (h : R.good u d b)
    (hneg : ∀ᵐ η, (kappa η : ℂ) * R.S.T d η + R.S.T b η = 0) :
    ∀ᵐ η, R.S.T d η = laplace (R.S.A (weakL u)) η / (2 * kappa η) ∧
      R.S.T b η = -(laplace (R.S.A (weakL u)) η) / 2 := by
  filter_upwards [positive_trace h,hneg] with η hp hn
  have hk : (kappa η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Poisson.pos η).ne'
  rw [hp]
  constructor
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hk)]
    linear_combination hn
  · linear_combination hn / 2

theorem shift_endpoint {f g v w : ℝ → ℂ} {a b : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hg : MemLp g 2 halfLine) (hw : MemLp w 2 halfLine)
    (ha : sliceEndpoint f g a) (hb : sliceEndpoint v w b)
    (he : f =ᵐ[halfLine] fun t => v (t+s)) :
    b + prim w s = a := by
  have hp : QuasiMeasurePreserving (fun t => t+s) halfLine halfLine :=
    (measurePreserving_add_right volume s).quasiMeasurePreserving.restrict
      (fun _ h => add_pos_of_pos_of_nonneg h hs)
  have eq : (fun t => b + prim w (t+s)) =ᵐ[halfLine] fun t => a + prim g t :=
    by filter_upwards [hp.ae (ep_prim hb),he,ep_prim ha] with t a1 a2 a3; exact a1.symm.trans (a2.symm.trans a3)
  have hc : Continuous (fun t => b + prim w (t+s)) :=
    continuous_const.add ((prim_cont hw).comp (continuous_id.add continuous_const))
  have hd : Continuous (fun t => a + prim g t) := continuous_const.add (prim_cont hg)
  have h := (Measure.eqOn_open_of_ae_eq eq isOpen_Ioi hc.continuousOn hd.continuousOn).closure hc hd
  simpa [prim] using h (show (0:ℝ) ∈ closure (Ioi (0:ℝ)) by simp [closure_Ioi])

theorem ac_prim {g : ℝ → ℂ} (hg : MemLp g 2 halfLine) (z : ℂ) (s : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => z + prim g t) 0 s :=
  (show LipschitzWith 0 (fun _ : ℝ => z) from LipschitzWith.const z).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (integral_primitive_absolutelyContinuous (fun _ _ =>
      ((localExt hg).integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0 s 0)

theorem propagate (η : E n) {s : ℝ} (hs : 0 ≤ s)
    {f g h : ℝ → ℂ} {a b : ℂ}
    (hg : MemLp g 2 halfLine) (hh : MemLp h 2 halfLine)
    (ha : sliceEndpoint f g a) (hb : sliceEndpoint g h b)
    (he : ∀ᵐ t ∂halfLine, t ≤ s → (kappa η : ℂ)^2 * f t - h t = 0) :
    (Real.exp (s * kappa η) : ℂ) * ((kappa η : ℂ) * (a + prim g s) - (b + prim h s)) =
      (kappa η : ℂ) * a - b := by
  let F := fun t => a + prim g t
  let G := fun t => b + prim h t
  let e := fun t : ℝ => (Real.exp (t * kappa η) : ℂ)
  let D := fun t => e t * ((kappa η : ℂ) * F t - G t)
  have hac : AbsolutelyContinuousOnInterval e 0 s :=
    ContDiffOn.absolutelyContinuousOnInterval ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 1 (fun t : ℝ => Real.exp (t * kappa η)) by fun_prop)).contDiffOn)
  have hd : AbsolutelyContinuousOnInterval D 0 s :=
    hac.smul (((ac_prim hg a s).const_smul (kappa η : ℂ)).sub (ac_prim hh b s))
  have hz : ∀ᵐ t ∂volume, t ∈ uIcc 0 s → HasDerivAt D 0 t := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0, _root_.LocallyIntegrable.ae_hasDerivAt_integral (localExt hg),
      _root_.LocallyIntegrable.ae_hasDerivAt_integral (localExt hh),
      ae_imp_of_ae_restrict (ep_prim ha),ae_imp_of_ae_restrict (ep_prim hb),
      ae_imp_of_ae_restrict he] with t ht x y p q r
    intro hts
    rw [uIcc_of_le hs] at hts
    have ht' : t ∈ Ioi (0:ℝ) := lt_of_le_of_ne hts.1 (Ne.symm ht)
    have hf' : HasDerivAt F (Trace.ext g t) t := (x 0).const_add a
    have hg' : HasDerivAt G (Trace.ext h t) t := (y 0).const_add b
    have de : HasDerivAt e ((kappa η : ℂ) * e t) t := by
      simpa [e,mul_comm] using (((hasDerivAt_id' t).mul_const (kappa η)).exp.ofReal_comp)
    convert de.mul ((hf'.const_mul (kappa η : ℂ)).sub hg') using 1
    have hf : f t = F t := p ht'
    have hgg : g t = G t := q ht'
    simp only [Pi.sub_apply,Trace.ext,indicator_of_mem ht',← hf,← hgg]
    linear_combination -(e t) * r ht' hts.2
  obtain ⟨c,hc⟩ := hd.const_of_ae_hasDerivAt_zero hz
  simpa [D,e,F,G,prim] using (hc s right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm

def Slides (s : ℝ) (u v : L2 n) : Prop :=
  ∀ᵐ t ∂halfLine, ∀ᵐ y, u (point y t) = v (point y (t+s))

theorem slide_freq (R : System n) {s : ℝ} (hs : 0 ≤ s) {u v : L2 n} (h : Slides s u v) :
    ∀ᵐ η, R.S.A u η =ᵐ[halfLine] fun t => R.S.A v η (t+s) := by
  have hp : QuasiMeasurePreserving (fun t => t+s) halfLine halfLine :=
    (measurePreserving_add_right volume s).quasiMeasurePreserving.restrict
      (fun _ h => add_pos_of_pos_of_nonneg h hs)
  apply (Measure.ae_ae_comm ?_).mpr
  · filter_upwards [h,(R.S.represents u).2,hp.ae (R.S.represents v).2] with t ht hu hv
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    have he : a.toLp = b.toLp := Lp.ext (a.coeFn_toLp.trans (EventuallyEq.trans ht b.coeFn_toLp.symm))
    rw [he] at ha
    exact ha.symm.trans hb
  · rw [R.eq,R.eq]
    exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable (R.A v)).measurable.comp
        (show Measurable (fun p : E n × ℝ => (p.1,p.2+s)) by fun_prop))

def Blank (s : ℝ) (v : L2 n) : Prop :=
  ∀ᵐ t ∂halfLine, t ≤ s → ∀ᵐ y, v (point y t) = 0

theorem blank_freq (R : System n) {s : ℝ} {u : L2 n} (h : Blank s u) :
    ∀ᵐ η, ∀ᵐ t ∂halfLine, t ≤ s → R.S.A u η t = 0 := by
  apply (Measure.ae_ae_comm ?_).mpr
  · filter_upwards [h,(R.S.represents u).2] with t ht hu
    obtain ⟨a,ha⟩ := hu
    by_cases hts : t ≤ s
    · have he : a.toLp = 0 := Lp.ext (a.coeFn_toLp.trans
        (EventuallyEq.trans (ht hts) (Lp.coeFn_zero _ _ _).symm))
      rw [he,map_zero] at ha
      exact (ha.symm.trans (Lp.coeFn_zero _ _ _)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hts h).elim
  · rw [R.eq]
    simp only [Function.curry_apply,imp_iff_not_or]
    exact (measurableSet_le measurable_snd measurable_const).compl.union
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)

def Past (u : H2 n) : Prop := ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∃ v : H2 n,
    h2Norm v^2 ≤ C ∧ Slides s (U u) (U v) ∧ Slides s (V u) (V v) ∧ Blank s (weakL v)

theorem past_trace {R : System n} {u : H2 n} {d b : ySpace n}
    (h : R.good u d b) (hp : Past u) :
    ∀ᵐ η, (kappa η : ℂ) * R.S.T d η + R.S.T b η = 0 := by
  obtain ⟨C,hp⟩ := hp
  let D := fun η => (kappa η : ℂ) * R.S.T d η + R.S.T b η
  let w := fun η => ‖D η‖^2
  have hw : Measurable w := by
    have hd := (Lp.stronglyMeasurable (R.S.T d)).measurable
    have hb := (Lp.stronglyMeasurable (R.S.T b)).measurable
    unfold w D kappa rho
    fun_prop
  have estimate (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun η => s^2 * w η) ∧
      (∫ η, s^2 * w η) ≤ 8 * (2 * Real.pi)^n * C := by
    obtain ⟨v,hv,h0,h1,h2⟩ := hp s hs
    obtain ⟨a,c,hv'⟩ := R.exists_good v
    obtain ⟨ha,hc⟩ := R.bounds hv'
    have hi := (ha.1.add hc.1).const_mul (2:ℝ)
    have he : ∀ᵐ η, (Real.exp (s * kappa η) : ℂ) * D η =
        (kappa η : ℂ) * R.S.T a η + R.S.T c η := by
      filter_upwards [h,hv',slide_freq R hs h0,slide_freq R hs h1,blank_freq R h2,
        normal_equation R v,R.weak1 u,R.weak1 v,R.weak2 u,R.weak2 v]
        with η p q ef eg ez en a1 a2 b1 b2
      have ea := shift_endpoint hs a1.2.1 a2.2.1 p.1 q.1 ef
      have eb := shift_endpoint hs b1.2.1 b2.2.1 p.2 q.2 eg
      have pr := propagate η hs a2.2.1 b2.2.1 q.1 q.2 (by
        filter_upwards [en,ez] with t ht hz
        exact fun le => ht.symm.trans (hz le))
      rw [ea,eb,sub_neg_eq_add,sub_neg_eq_add] at pr
      exact pr
    have le : (fun η => s^2 * w η) ≤ᵐ[volume] fun η =>
        2 * (boundaryDensity 3 (R.S.T a) η + boundaryDensity 1 (R.S.T c) η) := by
      filter_upwards [he] with η e
      have hk := k_one η
      have hn : s ≤ ‖(Real.exp (s * kappa η) : ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        nlinarith [Real.add_one_le_exp (s * kappa η)]
      have aux (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
          sq_nonneg (‖x‖-‖y‖)]
      unfold w boundaryDensity
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hn 2) (sq_nonneg _)).trans ?_
      rw [← mul_pow,← norm_mul,e]
      apply (aux _ _).trans
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_one]
      have h3 : kappa η ^ 2 ≤ kappa η ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (kappa η))]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
        (le_mul_of_one_le_left (sq_nonneg _) hk)) (by norm_num)
    have hj : Integrable (fun η => s^2 * w η) := by
      apply hi.mono' (by fun_prop)
      filter_upwards [le] with η l
      rw [Real.norm_of_nonneg (show 0 ≤ s^2 * w η by unfold w; positivity)]
      exact l
    refine ⟨hj,(integral_mono_ae hj hi le).trans ?_⟩
    erw [integral_const_mul,integral_add ha.1 hc.1]
    linarith only [ha.2,hc.2,mul_le_mul_of_nonneg_left hv (show 0 ≤ (2 * Real.pi)^n by positivity)]
  have hi : Integrable w := by simpa using (estimate 1 zero_le_one).1
  have hn : 0 ≤ᵐ[volume] w := Eventually.of_forall fun _ => sq_nonneg _
  have hz : (∫ η, w η) = 0 := by
    have hp := integral_nonneg_of_ae hn
    by_contra! hne
    have hpos := lt_of_le_of_ne hp (Ne.symm hne)
    obtain ⟨s,hs⟩ := exists_gt (max 1 (8 * (2 * Real.pi)^n * C / ∫ η, w η))
    have a := (max_lt_iff.mp hs).1
    have l := (estimate s (by linarith)).2
    rw [integral_const_mul] at l
    nlinarith [mul_le_mul_of_nonneg_right (show s ≤ s^2 by nlinarith) hp,
      (div_lt_iff₀ hpos).mp (max_lt_iff.mp hs).2]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz] with η e
  simpa [w,D] using e
open SobolevCore HalfResolvent P102.Specs.U3.TemperedFourier
open scoped ContDiff
open private res resPair resMem resBound extZero extMem from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfResolvent

private def shiftedRes (n : ℕ) (s : ℝ) : Hilbert (n+1) →ₗ[ℂ] L2 n :=
  (res n).toLinearMap.comp (Lp.compMeasurePreservingₗᵢ ℂ
    (shift (point (0 : E n) (-s))) (shift_preserving _)).toLinearMap

private lemma shiftedBound (s : ℝ) (f : Hilbert (n+1)) :
    ‖shiftedRes n s f‖ ≤ ‖f‖ :=
  (resBound _).trans (Lp.norm_compMeasurePreserving f (shift_preserving _)).le

private lemma shiftedPair (s : ℝ) (f : Hilbert (n+1)) (φ : E (n+1) → ℂ)
    (h : tsupport φ ⊆ X n) :
    (∫ x, shiftedRes n s f x * φ x ∂volumeX n) =
    ∫ x, f x * φ (x - point (0 : E n) (-s)) := by
  let z := point (0 : E n) (-s)
  let g := Lp.compMeasurePreserving (shift z) (shift_preserving z) f
  change (∫ x, res n g x * φ x ∂volumeX n) = _
  rw [resPair g φ (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@h x) hx)),
    ← (shift_preserving z).integral_comp (show MeasurableEmbedding (shift z) from
      (Homeomorph.addRight z).isClosedEmbedding.measurableEmbedding)
      (fun x => f x * φ (x-z))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (shift_preserving z)] with x hx
  change g x = f (x+z) at hx
  change g x * φ x = f (x+z) * φ (x+z-z)
  rw [hx,add_sub_cancel_right]

open LineDeriv in
private lemma shiftedPartial (s : ℝ) (i : Fin (n+1)) (u v : Hilbert (n+1))
    (h : derivative_value i (regularLp_value u) = regularLp_value v) :
    weakPartial i (shiftedRes n s u) (shiftedRes n s v) := by
  intro φ hp hc hs
  rw [shiftedPair s v φ hs,shiftedPair s u (coordDeriv i φ) ((tsupport_fderiv_apply_subset ℝ _).trans hs)]
  let z := point (0 : E n) (-s)
  let ψ := (hc.comp_homeomorph (Homeomorph.subRight z)).toSchwartzMap
    (hp.comp (contDiff_id.sub contDiff_const))
  have e : regularLp_value v ψ = regularLp_value u
      (-(lineDerivOp (P102.U3.coordinateVector i) ψ)) :=
    congrArg (fun a : Tempered (n+1) => a ψ) h.symm
  rw [((TemperedTransform.l2 v).1 ψ).2, ((TemperedTransform.l2 u).1 _).2] at e
  simp only [SchwartzMap.neg_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,
    mul_neg,integral_neg,P102.U3.coordinateVector,EuclideanSpace.basisFun_apply] at e
  change (∫ x, v x * φ (x-z)) =
    -(∫ x, u x * coordDeriv i (fun y => φ (y-z)) x) at e
  simpa only [coordDeriv,fderiv_comp_sub] using e

private lemma shiftedFormula (s : ℝ) (u : Hilbert (n+1)) :
    ∀ᵐ t ∂halfLine, ∀ᵐ y, shiftedRes n s u (point y t) = u (point y (t-s)) := by
  let z := point (0 : E n) (-s)
  have he : ⇑(shiftedRes n s u) =ᵐ[volumeX n] fun x => u (x+z) :=
    (resMem (Lp.compMeasurePreserving (shift z) (shift_preserving z) u)).coeFn_toLp.trans
      (ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving u (shift_preserving z)))
  filter_upwards [right_ae ((phys_preserving n).quasiMeasurePreserving.ae he)] with t ht
  filter_upwards [ht] with y hy
  have eq : point y t + z = point y (t-s) := by
    ext i
    cases i using Fin.lastCases <;> simp [z,sub_eq_add_neg]
  exact hy.trans (congrArg (⇑u) eq)

private lemma shiftedSlides {s : ℝ} (hs : 0 ≤ s) (u : Hilbert (n+1)) :
    Slides s (res n u) (shiftedRes n s u) := by
  have hp : QuasiMeasurePreserving (fun t => t+s) halfLine halfLine :=
    (measurePreserving_add_right volume s).quasiMeasurePreserving.restrict
      (fun _ h => add_pos_of_pos_of_nonneg h hs)
  filter_upwards [hp.ae (shiftedFormula s u),
    right_ae ((phys_preserving n).quasiMeasurePreserving.ae (resMem u).coeFn_toLp)]
    with t ht hu
  filter_upwards [ht,hu] with y hy h
  rw [hy,add_sub_cancel_right]
  exact h

private lemma shiftedBlank (s : ℝ) (f : L2 n) : Blank s (shiftedRes n s (extZero n f)) := by
  let z := point (0 : E n) (-s)
  have he : ∀ᵐ x ∂volumeX n, extZero n f (x+z) = (X n).indicator f (x+z) :=
    ae_restrict_of_ae ((shift_preserving z).quasiMeasurePreserving.ae (extMem f).coeFn_toLp)
  filter_upwards [right_ae ((phys_preserving n).quasiMeasurePreserving.ae he),
    shiftedFormula s (extZero n f)] with t ht hu
  intro h
  filter_upwards [ht,hu] with y hy h'
  have eq : point y t + z = point y (t-s) := by
    ext i
    cases i using Fin.lastCases <;> simp [z,sub_eq_add_neg]
  change extZero n f (point y t + z) = (X n).indicator f (point y t + z) at hy
  rw [h',← eq,hy,indicator_of_notMem]
  rw [eq]
  simpa [X] using sub_nonpos.mpr h

private theorem past_of_full {x : Hilbert (n+1)}
    {v : Fin (n+1) → Hilbert (n+1)} {z : Fin (n+1) → Fin (n+1) → Hilbert (n+1)}
    {f : L2 n} {u : H2 n}
    (hv : ∀ j, derivative_value j (regularLp_value x) = regularLp_value (v j))
    (hz : ∀ i j, derivative_value i (regularLp_value (v j)) = regularLp_value (z i j))
    (he : x - ∑ j, z j j = extZero n f)
    (hu : U u = res n x) (hu' : V u = res n (v (Fin.last n))) : Past u := by
  refine ⟨(‖x‖^2 + ∑ i, ‖v i‖^2) + ∑ i, ∑ j, ‖z i j‖^2,?_⟩
  intro s hs
  let r := shiftedRes n s
  let a : H1 n := ⟨(r x,fun j => r (v j)),fun j => shiftedPartial s j x (v j) (hv j)⟩
  let w : H2 n := ⟨(a,fun i j => r (z i j)),fun i j => shiftedPartial s i (v j) (z i j) (hz i j)⟩
  refine ⟨w,?_,hu.symm ▸ shiftedSlides hs x,hu'.symm ▸ shiftedSlides hs (v _),?_⟩
  · have bound (g : Hilbert (n+1)) : ‖r g‖^2 ≤ ‖g‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (shiftedBound s g) 2
    rw [h2Norm,Real.sq_sqrt (by positivity),h1Norm,Real.sq_sqrt (by positivity)]
    exact add_le_add (add_le_add (bound x) (Finset.sum_le_sum fun i _ => bound (v i)))
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound (z i j))
  · change Blank s (r x - ∑ j, r (z j j))
    rw [← map_sum,← map_sub,he]
    exact shiftedBlank s f

end PastProof

section Resolvent
open SobolevCore WeakSobolev HalfResolvent P102.Specs.U3.TemperedFourier
open private R from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private U T down contract repr base from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev
open private Q qSynth Rinj Unorm derivatives res extZero weakRes resBound extBound
  qBound resExt resMem extMem mult multMem uq Uae from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfResolvent

private theorem derivative_bound {d : ℕ} (f g : Hilbert d) (i j : Option (Fin d))
    (he : step i (step j (regularLp_value (Q d f))) = regularLp_value g) :
    ‖g‖ ≤ ‖f‖ := by
  have hT : T 2 (regularLp_value (Q d f)) = R d (U d f) :=
    (repr 2 _ _).mpr (by simpa using qSynth f)
  obtain ⟨v,hv,h1⟩ := contract Complex.I Complex.norm_I j (U d f)
  obtain ⟨w,hw,h2⟩ := contract Complex.I Complex.norm_I i v
  have heq : U d g = w := by
    apply Rinj
    rw [← base,← he]
    ext φ
    erw [down 0 _ i φ,down 1 _ j,hT,h2,h1]
    rfl
  have h := pow_le_pow_left₀ (norm_nonneg _) (hw.trans hv) 2
  rw [← heq,Unorm,Unorm] at h
  have h' := le_of_mul_le_mul_left h (by positivity)
  nlinarith [norm_nonneg g,norm_nonneg f]

private theorem half_bounded (f : L2 n) :
    ∃ u : H2 n, u.val.1.val.1 = res n (Q (n+1) (extZero n f)) ∧ weakL u = f ∧ Past u ∧
      h2Norm u ^ 2 ≤ (1 + (n+1 : ℝ) + (n+1 : ℝ)^2) * ‖f‖^2 := by
  obtain ⟨v,z,hv,hz,he⟩ := derivatives (extZero n f)
  let x := Q (n+1) (extZero n f)
  let a : H1 n := ⟨(res n x, fun j => res n (v j)), fun j => weakRes j x (v j) (hv j)⟩
  let u : H2 n := ⟨(a, fun i j => res n (z i j)), fun i j => weakRes i (v j) (z i j) (hz i j)⟩
  refine ⟨u,rfl,?_,past_of_full (u := u) hv hz he rfl rfl,?_⟩
  · change res n (Q (n+1) (extZero n f)) - ∑ j, res n (z j j) = f
    rw [← map_sum,← map_sub,he,resExt]
  have bound (g : Hilbert (n+1)) (h : ‖g‖ ≤ ‖extZero n f‖) :
      ‖res n g‖^2 ≤ ‖f‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((resBound g).trans (h.trans (extBound f))) 2
  have b1 (j : Fin (n+1)) : ‖a.val.2 j‖^2 ≤ ‖f‖^2 :=
    bound _ (derivative_bound _ (v j) none (some j) (hv j))
  have b2 (i j : Fin (n+1)) : ‖u.val.2 i j‖^2 ≤ ‖f‖^2 := by
    apply bound (z i j)
    apply derivative_bound _ _ (some i) (some j)
    change derivative_value i (derivative_value j _) = _
    rw [hv,hz]
  rw [h2Norm,Real.sq_sqrt (by positivity),h1Norm,Real.sq_sqrt (by positivity)]
  refine le_trans (add_le_add (add_le_add (bound x (qBound _))
    (Finset.sum_le_sum fun j _ => b1 j))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => b2 i j)) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem bounded_truncated (n : ℕ) :
    ∃ (q : L2 n → H2 n) (C : ℝ), truncated q ∧ (∀ f, Past (q f)) ∧
      ∀ f, h2Norm (q f)^2 ≤ C * ‖f‖^2 := by
  choose q hq using @half_bounded n
  refine ⟨q,1 + (n+1 : ℝ) + (n+1 : ℝ)^2,?_,fun f => (hq f).2.2.1,fun f => (hq f).2.2.2⟩
  refine ⟨Q (n+1),res n,extZero n,?_,fun f => (resMem f).coeFn_toLp,
    fun f => (extMem f).coeFn_toLp,fun f => ⟨(hq f).1,(hq f).2.1⟩⟩
  intro f
  have h : U (n+1) (Q (n+1) f) = mult (n+1) (U (n+1) f) := uq f
  have ha := Uae (Q (n+1) f)
  rw [h] at ha
  filter_upwards [ha,(multMem (U (n+1) f)).1.coeFn_toLp,Uae f] with ξ h1 h2 h3
  exact h1.symm.trans (h2.trans (congrArg (HalfResolvent.symbol ξ * ·) h3))

end Resolvent

theorem good_unique {R : System n} {u : H2 n} {a b c d : ySpace n}
    (h : R.good u a b) (h' : R.good u c d) : a = c ∧ b = d := by
  have eq {f g : ℝ → ℂ} {z z' : ℂ} (hz : sliceEndpoint f g z)
      (hz' : sliceEndpoint f g z') : z = z' := by
    have : (ae halfLine).NeBot := ae_neBot.mpr (by simp [halfLine,Measure.restrict_eq_zero])
    obtain ⟨t,ht,ht'⟩ := (hz.and hz').exists
    exact add_right_cancel (ht.symm.trans ht')
  constructor
  · apply R.S.T.injective
    apply Lp.ext
    filter_upwards [h,h'] with η h1 h2
    exact eq h1.1 h2.1
  · apply R.S.T.injective
    apply Lp.ext
    filter_upwards [h,h'] with η h1 h2
    exact neg_injective (eq h1.2 h2.2)

theorem weakL_sub (u v : H2 n) : weakL (subGraph u v) = weakL u - weakL v := by
  simp only [weakL,subGraph,Finset.sum_sub_distrib]
  abel

theorem sub_bound (u v : H2 n) :
    h2Norm (subGraph u v)^2 ≤ 2 * (h2Norm u^2 + h2Norm v^2) := by
  have h (a b : L2 n) : ‖a-b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,
      sq_nonneg (‖a‖ - ‖b‖)]
  rw [sub_norm,h2Norm,h2Norm,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    h1Norm,h1Norm,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine le_trans (add_le_add (add_le_add (h u.val.1.val.1 v.val.1.val.1)
    (Finset.sum_le_sum fun i _ => h (u.val.1.val.2 i) (v.val.1.val.2 i)))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      h (u.val.2 i j) (v.val.2 i j))) ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact le_of_eq (by ring)

def mass (j : ℕ) (a : ySpace n) : ℝ := ∫ η, boundaryDensity j a η

theorem mass_nonneg (j : ℕ) (a : ySpace n) : 0 ≤ mass j a := by
  apply integral_nonneg
  intro η
  have hk := Poisson.pos η
  unfold boundaryDensity
  positivity

theorem solve_by_subtraction {Y : Transform n} {A : L2 n → E n → ℝ → ℂ}
    {q : L2 n → H2 n} {K : DirichletData Y → H2 n}
    {j : ℕ} {B : H2 n → ySpace n} {m : E n → ℂ} {J : E n → ℝ → ℝ → ℂ}
    {C D H : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hq : ∀ f, weakL (q f) = f ∧ h2Norm (q f)^2 ≤ C * ‖f‖^2)
    (hk : ∀ a, weakL (K a) = 0 ∧ h2Norm (K a)^2 ≤ D * mass 3 (Y a.val))
    (hb : ∀ u, Integrable (boundaryDensity j (Y (B u))))
    (hb' : ∀ u, mass j (Y (B u)) ≤ H * h2Norm u ^ 2)
    (hs : ∀ u v, B (subGraph u v) = B u - B v)
    (M : Data Y j → DirichletData Y)
    (hm : ∀ g, (∀ᵐ η, Y (M g).val η = m η * Y g.val η) ∧
      mass 3 (Y (M g).val) ≤ mass j (Y g.val))
    (hi : ∀ g, B (K (M g)) = g.val)
    (hj : ∀ f, hasYTransform Y (-(K (M ⟨B (q f),hb (q f)⟩)).val.1.val.1)
      (fun η t => ∫ s, J η t s * A f η s ∂halfLine)) :
    solves Y A q K j B m J := by
  let p := fun f => (⟨B (q f),hb (q f)⟩ : Data Y j)
  refine ⟨M,hb,2*C + 4*D*H*C + 4*D,
    fun f g => subGraph (q f) (subGraph (K (M (p f))) (K (M g))),
    fun g => (hm g).1,fun f => ⟨hj f,fun g => ⟨?_,?_,?_,?_⟩⟩⟩
  · change (q f).val.1.val.1 - ((K (M (p f))).val.1.val.1 - (K (M g)).val.1.val.1) = _
    abel
  · rw [weakL_sub,weakL_sub,(hq f).1,(hk _).1,(hk _).1,sub_self,sub_zero]
  · rw [hs,hs,hi,hi]
    exact sub_sub_cancel _ _
  · have bound (a : Data Y j) : h2Norm (K (M a))^2 ≤ D * mass j (Y a.val) :=
      (hk _).2.trans (mul_le_mul_of_nonneg_left (hm a).2 hd)
    have e : h2Norm (K (M (p f)))^2 ≤ D * (H * (C * ‖f‖^2)) :=
      (bound (p f)).trans (mul_le_mul_of_nonneg_left
        ((hb' (q f)).trans (mul_le_mul_of_nonneg_left (hq f).2 hh)) hd)
    refine (sub_bound _ _).trans ?_
    have h := sub_bound (K (M (p f))) (K (M g))
    change _ ≤ _ * (‖f‖^2 + mass j (Y g.val))
    have hn := mass_nonneg j (Y g.val)
    linarith only [h,e,bound g,(hq f).2,
      show 0 ≤ 4*D*‖f‖^2 by positivity,
      show 0 ≤ (2*C + 4*D*H*C) * mass j (Y g.val) by positivity]
theorem robin_bound {Y : Transform n} {d b : ySpace n} {r : ℝ}
    (hd : traceBound 3 (Y d) r) (hb : traceBound 1 (Y b) r) (β : ℝ) :
    Integrable (boundaryDensity 1 (Y (b + (β : ℂ) • d))) ∧
    mass 1 (Y (b + (β : ℂ) • d)) ≤ (4 * (1 + β^2) * (2 * Real.pi)^n) * r := by
  let w := boundaryDensity 1 (Y (b + (β : ℂ) • d))
  have hw : Measurable w := by
    have := (Lp.stronglyMeasurable (Y (b + (β : ℂ) • d))).measurable
    unfold w boundaryDensity kappa rho
    fun_prop
  have he : w ≤ᵐ[volume] fun η =>
      2 * (boundaryDensity 1 (Y b) η + β^2 * boundaryDensity 3 (Y d) η) := by
    unfold w boundaryDensity
    rw [map_add,map_smul]
    filter_upwards [Lp.coeFn_add (Y b) ((β : ℂ) • Y d),Lp.coeFn_smul (β : ℂ) (Y d)]
      with η h1 h2
    rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,pow_one]
    have hk := Poisson.pos η
    have hn (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
        sq_nonneg (‖x‖-‖y‖)]
    apply (mul_le_mul_of_nonneg_left (hn _ _) hk.le).trans
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have h3 : kappa η ≤ kappa η ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ kappa η ^ 2 from one_le_pow₀ (k_one η)) hk.le]
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ β^2 * ‖Y d η‖^2 by positivity)]
  have hi := (hb.1.add (hd.1.const_mul (β^2))).const_mul (2:ℝ)
  have h : Integrable w := by
    apply hi.mono' hw.aestronglyMeasurable
    filter_upwards [he] with η hη
    have hk := Poisson.pos η
    rw [Real.norm_of_nonneg (show 0 ≤ w η by unfold w boundaryDensity; positivity)]
    exact hη
  refine ⟨h,(integral_mono_ae h hi he).trans ?_⟩
  erw [integral_const_mul,integral_add hb.1 (hd.1.const_mul _),integral_const_mul]
  linarith only [hb.2,mul_le_mul_of_nonneg_left hd.2 (sq_nonneg β)]

theorem correction : Expected.correction := by
  intro n
  obtain ⟨R⟩ := system_exists n
  obtain ⟨T,ht⟩ := transfer_exists R
  obtain ⟨q,C,hq,hpast,hc⟩ := bounded_truncated n
  choose d b hg using R.exists_good
  choose K hk using Poisson.construct R
  have he (f : L2 n) := endpoint_pair (hg (q f)) (past_trace (hg (q f)) (hpast f))
  have he' (f : L2 n) : weakL (q f) = f := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hq
    exact (h f).2
  simp only [he'] at he
  have hs (u v) := good_unique (hg (subGraph u v)) (R.good_sub (hg u) (hg v))
  have hq' (f) : weakL (q f) = f ∧ h2Norm (q f)^2 ≤ |C| * ‖f‖^2 := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hq
    exact ⟨(h f).2,(hc f).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))⟩
  have hk' (g) : weakL (K g) = 0 ∧ h2Norm (K g)^2 ≤
      (2 / (2 * Real.pi)^n) * mass 3 (R.S.T g.val) := by
    refine ⟨(hk g).eq_zero,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact (hk g).bound
  have kt (g) := (hk g).traces (hg (K g))
  refine ⟨R.S.T,R.S.A,T,q,d,b,K,R.S.agrees,R.hp,ht,hq,?_,fun g => (hk g).transform,?_,?_,?_⟩
  · intro u
    refine ⟨R.agree (hg u),(R.bounds (hg u)).1,(R.bounds (hg u)).2,fun v => ?_⟩
    rw [← sub_norm]
    exact R.bounds (R.good_sub (hg u) (hg v))
  · intro f
    filter_upwards [he f,(ht f).2.1] with η h hη
    rw [hη]
    exact h
  · refine solve_by_subtraction (abs_nonneg _) (by positivity)
      (show 0 ≤ 2 * (2 * Real.pi)^n by positivity) hq' hk'
      (fun u => (R.bounds (hg u)).1.1) (fun u => ?_) (fun u v => (hs u v).1)
      (fun g => g) (fun g => ⟨Eventually.of_forall fun η => (one_mul _).symm,le_rfl⟩)
      (fun g => R.S.T.injective (kt g).1) ?_
    · rw [mul_assoc]
      exact (R.bounds (hg u)).1.2
    · intro f
      exact dirichlet_kernel (hk _).transform _ ((he f).mono fun _ h => h.1)
  · intro β hβ
    obtain ⟨M,hm⟩ := robin_multiplier R.S.T hβ
    have hr (u) := robin_bound (R.bounds (hg u)).1 (R.bounds (hg u)).2 β
    refine solve_by_subtraction (abs_nonneg _) (by positivity)
      (show 0 ≤ 4 * (1 + β^2) * (2 * Real.pi)^n by positivity) hq' hk'
      (fun u => (hr u).1) (fun u => (hr u).2) ?_ M hm ?_ ?_
    · intro u v
      rw [(hs u v).1,(hs u v).2,smul_sub]
      abel
    · intro g
      apply R.S.T.injective
      rw [map_add,map_smul,(kt (M g)).1]
      apply Lp.ext
      filter_upwards [(hm g).1,(kt (M g)).2,
        Lp.coeFn_add (R.S.T (b (K (M g)))) ((β : ℂ) • R.S.T (M g).val),
        Lp.coeFn_smul (β : ℂ) (R.S.T (M g).val)] with η a c h1 h2
      have hn : (kappa η : ℂ) + β ≠ 0 := by
        rw [← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (Poisson.pos η) hβ).ne'
      rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,c,← add_mul,a,mul_inv_cancel_left₀ hn]
    · intro f
      exact robin_kernel (hk _).transform _ β (hm _).1 (he f)

end JointExpansions.AN19.Flat.Green
