import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C05_WEYL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Mollify
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RadialMeans
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open MeasureTheory TopologicalSpace Filter Metric Set
open scoped ENNReal Topology ContDiff
namespace FourVolumes.AN05
namespace Weyl
open Radial Mollify
variable {n : ℕ} {U : Opens (Cn n)} (T : ScalarDistribution U ℂ)
  (hT : ∀ j, distZBar j T = 0)

include hT in
lemma smooth_holo (k : GlobalTest n ℂ) :
    HolomorphicOn (smoothBy T k) (convolutionDomain U k) := by
  obtain ⟨ho,hc,hd⟩ := mollifyInterior T k
  apply holomorphicOfCR ho (hc.of_le (by simp))
  intro z hz j
  have h := DFunLike.congr_fun (hT j) (reflectedTest U k z hz)
  simp only [distZBar, smul_apply, smul_eq_mul,
    add_apply, zero_apply, mul_eq_zero,
    inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
  rw [partialZBar, partialX, partialY, (hd _ _ hz).1, (hd _ _ hz).1,
    smoothBy_eq _ k hz, smoothBy_eq _ k hz]
  exact (congrArg (· / (2 : ℂ)) h).trans (zero_div _)

lemma kernel (n : ℕ) : ∃ ρ : GlobalTest n ℝ, ProbabilityKernel ρ ∧ IsRadialMollifier ρ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let g := fun x : Cn n => b (euclideanLength x ^ 2)
  have hg : ContDiff ℝ ∞ g := by
    unfold g euclideanLength
    simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have H (j : Fin n) : ContDiff ℝ ∞ (fun x : Cn n => ‖x j‖ ^ 2) := (contDiff_norm_sq ℂ).comp (show ContDiff ℝ ∞ (fun x : Cn n => x j) by fun_prop)
    exact b.contDiff.comp (ContDiff.sum (fun j _ => H j))
  have hs : Function.support g ⊆ euclideanBall 0 1 := by
    intro x hx
    have h : euclideanLength x ^ 2 ∈ Function.support b := hx
    rw [b.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    change euclideanLength (x - 0) < 1
    rw [sub_zero]
    change euclideanLength x ^ 2 < 1 at h
    nlinarith
  have ht : tsupport g ⊆ euclideanClosedBall 0 1 :=
    closure_minimal (fun x hx => show euclideanDist x 0 ≤ 1 from (show euclideanDist x 0 < 1 from hs hx).le) (compact 0 zero_le_one).isClosed
  have hc : HasCompactSupport g := (compact 0 zero_le_one).of_isClosed_subset (isClosed_tsupport _) ht
  have hp : 0 < ∫ x, g x := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => b.nonneg)
      (hg.continuous.integrable_of_hasCompactSupport hc)).mpr
    apply hg.continuous.isOpen_support.measure_pos volume
    exact ⟨0, by simp [Function.mem_support,g,euclideanLength,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]⟩
  let ρ : GlobalTest n ℝ := ⟨fun x => g x / ∫ y, g y, hg.div_const _,
    hc.comp_left (g := fun t => t / ∫ y, g y) (zero_div _), subset_univ _⟩
  have hs' : Function.support ρ ⊆ Function.support g :=
    fun _ hx he => hx (by change g _ / _ = 0; rw [he, zero_div])
  have hi : (∫ x, ρ x ∂lebesgueVolume n) = 1 := by
    change (∫ x, g x / ∫ y, g y) = 1
    rw [integral_div, div_self hp.ne']
  have hn : ∀ x, 0 ≤ ρ x := fun _ => div_nonneg b.nonneg hp.le
  refine ⟨ρ, ⟨hn,(closure_mono hs').trans ht,hi⟩, ρ.contDiff, hn, ?_, hs'.trans hs, hi⟩
  intro x y h
  change b (euclideanLength x ^ 2) / _ = b (euclideanLength y ^ 2) / _
  rw [h]

variable {ρ : GlobalTest n ℝ} (hr : IsRadialMollifier ρ)

include hr in
lemma mean {D : Set (Cn n)} {f : Cn n → ℂ} (ho : IsOpen D) (hf : HolomorphicOn f D)
    {a : Cn n} {r : ℝ} (hr' : 0 < r) (hd : euclideanClosedBall a r ⊆ D) :
    (∫ y, scaledKernel ℂ ρ r (a-y) * f y ∂lebesgueVolume n) = f a := by
  let μ := (ballLaw n).withDensity (fun x => ENNReal.ofReal (ρ x))
  obtain ⟨hl,hp⟩ := mollifierLaw hr
  have : IsProbabilityMeasure μ := hp
  obtain ⟨h₁,h₂⟩ := holomorphicMeans ho hf
  obtain ⟨i₁,e₁⟩ := h₁ hr'.le hd μ hl
  obtain ⟨i₂,e₂⟩ := h₂ hr'.le hd μ hl
  have hi : Integrable (fun x => f (a + r • x)) μ := by
    exact (i₁.ofReal.add (i₂.ofReal.mul_const Complex.I)).congr (Eventually.of_forall fun x => Complex.re_add_im (f (a + r • x)))
  have he : (∫ x, f (a + r • x) ∂μ) = f a := by
    apply Complex.ext
    · exact (integral_re hi).symm.trans (by simpa using e₁)
    · exact (integral_im hi).symm.trans (by simpa using e₂)
  unfold μ ballLaw at he
  rw [integral_withDensity_eq_integral_toReal_smul ρ.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _, setIntegral_eq_integral_of_forall_compl_eq_zero] at he
  · simp_rw [ENNReal.toReal_ofReal (hr.2.1 _)] at he
    change (∫ y, scaledKernel ℂ ρ r (a-y) * f y) = f a
    rw [← integral_add_left_eq_self _ a]
    let g := fun x => ρ x • f (a + r • x)
    have hd' : Module.finrank ℝ (Cn n) = 2*n := by
      simp [Cn, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
    calc
      _ = ∫ y, (r⁻¹ ^ (2*n)) • g (r⁻¹ • y) := by
        apply integral_congr_ae
        filter_upwards with y
        have hneg : ρ (-(r⁻¹ • y)) = ρ (r⁻¹ • y) :=
          hr.2.2.1 _ _ (by simp [euclideanLength])
        simp [scaled_apply hr', g, smul_inv_smul₀ hr'.ne', hneg, Complex.real_smul, mul_assoc]
      _ = f a := by
        rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg _ g hr'.le, hd',
          smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr'.ne'), one_smul]
        exact he
  · intro x hx
    have hz : ρ x = 0 := by by_contra h; exact hx (hr.2.2.2.1 h)
    simp [hz]

variable (hp : ProbabilityKernel ρ)

include hT hr hp in
lemma local_limit {K : Set (Cn n)} (hc : IsCompact K) (hu : K ⊆ U) :
    ∃ k : GlobalTest n ℂ, K ⊆ convolutionDomain U k ∧
      TendstoUniformlyOn (fun ε => smoothBy T (scaledKernel ℂ ρ ε))
        (smoothBy T k) (𝓝[>] (0 : ℝ)) K := by
  obtain ⟨r,hr',hs⟩ := hc.exists_cthickening_subset_open U.isOpen hu
  let k := scaledKernel ℂ ρ r
  have ha (x) (hx : x ∈ K) : (fun y => x-y) ⁻¹' tsupport k ⊆ cthickening r K := by
    intro y hy
    have h := scaled_support ℂ hp hr' (show x-y ∈ tsupport k from hy)
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at h
    exact mem_cthickening_of_dist_le y x r K hx h
  have hk : K ⊆ convolutionDomain U k := fun x hx => (ha x hx).trans hs
  let ψ := fun x : K => reflectedTest U k x (hk x.property)
  have ht : ∀ φ ∈ range ψ, tsupport φ ⊆ cthickening r K := by
    rintro _ ⟨x,rfl⟩
    change tsupport (k ∘ (Homeomorph.subLeft x.val)) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact ha _ x.property
  have hb : ∀ m : ℕ, ∃ C : ℝ, ∀ φ ∈ range ψ, ∀ y, ‖iteratedFDeriv ℝ m φ y‖ ≤ C := by
    intro m
    let g := fun x => k (-x)
    have hg : ContDiff ℝ ∞ g := k.contDiff.comp contDiff_id.neg
    have hcg : HasCompactSupport g := k.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
    obtain ⟨C,hC⟩ := (hcg.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
      (hg.continuous_iteratedFDeriv (by simp))
    refine ⟨C, ?_⟩
    rintro _ ⟨x,rfl⟩ y
    have he : ⇑(ψ x) = fun z => g (z - x.val) := by
      funext z
      change k (x.val - z) = k (-(z - x.val))
      rw [neg_sub]
    rw [he, iteratedFDeriv_comp_sub]
    exact hC _
  obtain ⟨hd,hlim⟩ := mollifyTests T ρ hp _ hc.cthickening hs
  refine ⟨k,hk, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro d hd'
  filter_upwards [hd, Metric.tendstoUniformlyOn_iff.mp (hlim _ ht hb) d hd'] with ε he h
  intro x hx
  have hsub : euclideanClosedBall x r ⊆ convolutionDomain U (scaledKernel ℂ ρ ε) := by
    intro y hy
    apply he
    apply mem_cthickening_of_dist_le y x r K hx
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hr'.le).mpr
    intro i
    exact le_trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => ‖(y-x) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) hy
  rw [smoothBy_eq _ k (hk hx), ← mean hr (domain_open _) (smooth_holo T hT _) hr' hsub]
  exact h _ (mem_range_self (f := ψ) ⟨x,hx⟩)

end Weyl

open Weyl Mollify

theorem distributionalHolomorphicity {n : ℕ} {U : Opens (Cn n)}
    (T : ScalarDistribution U ℂ) (hT : ∀ j, distZBar j T = 0) :
    ∃ f : Cn n → ℂ, HolomorphicOn f U ∧
      ∃ hf : LocallyIntegrableOn f U (lebesgueVolume n), T = regularDistribution U f hf := by
  obtain ⟨ρ,hp,hr⟩ := kernel n
  let F := fun ε => smoothBy T (scaledKernel ℂ ρ ε)
  let f := fun x => limUnder (𝓝[>] (0 : ℝ)) (fun ε => F ε x)
  have hd : DifferentiableOn ℂ f U := by
    intro x hx
    obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
    obtain ⟨k,hk,hl⟩ := local_limit T hT hr hp (isCompact_closedBall x r) hs
    have he : f =ᶠ[𝓝 x] smoothBy T k := by
      filter_upwards [closedBall_mem_nhds x hr'] with y hy
      exact (hl.tendsto_at hy).limUnder_eq
    have ho := domain_open (U := U) k
    have hx' := hk (mem_closedBall_self hr'.le)
    exact ((((holomorphicIff ho).mp (smooth_holo T hT k)).differentiableAt
      (ho.mem_nhds hx')).congr_of_eventuallyEq he).differentiableWithinAt
  have hi : LocallyIntegrableOn f U (lebesgueVolume n) :=
    hd.continuousOn.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  refine ⟨f,(holomorphicIff U.isOpen).mpr hd,hi,?_⟩
  apply ContinuousLinearMap.ext
  intro φ
  rw [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hi]
  apply tendsto_nhds_unique (mollifyTest T ρ hp φ)
  obtain ⟨k,hk,hl⟩ := local_limit T hT hr hp φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn φ.hasCompactSupport
    ((mollifyInterior T k).2.1.continuousOn.mono hk)
  change Tendsto (fun ε => ∫ x, φ x * F ε x ∂lebesgueVolume n)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, φ x * f x ∂lebesgueVolume n))
  unfold lebesgueVolume
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (1+C))
  · filter_upwards [eventually_domain ℂ hp φ.hasCompactSupport φ.tsupport_subset] with ε he
    suffices Continuous (fun x => φ x * F ε x) from this.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have h := mollifyInterior T (scaledKernel ℂ ρ ε)
      exact φ.continuous.continuousAt.mul
        (h.2.1.continuousOn.continuousAt (h.1.mem_nhds (he hx)))
    · apply continuousAt_const.congr
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact (show (0 : ℂ) = φ y * F ε y by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl 1 zero_lt_one] with ε he
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : x ∈ tsupport φ
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := he x hx
      rw [dist_comm, dist_eq_norm] at h
      exact (norm_le_norm_sub_add (F ε x) (smoothBy T k x)).trans (add_le_add h.le (hC x hx))
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul, zero_mul]
  · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const _
  · filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · exact tendsto_const_nhds.mul (tendsto_nhds_limUnder ⟨_, hl.tendsto_at hx⟩)
    · simp [image_eq_zero_of_notMem_tsupport hx]

end FourVolumes.AN05
